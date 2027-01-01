## drnim-nim: verificador de contratos em Nim puro (fatias 1-2).
##
## Lê um arquivo Nim anotado com contratos simples:
##   proc soma(a, b: openArray[int]) {.requires: a.len == b.len.} =
##     for i in 0 ..< a.len:
##       echo a[i] + b[i]
##
## e prova com o Z3 (via SMT-LIB) as obrigações de:
##   - índice seguro: 0 <= i < x.len em cada acesso x[i]
##   - contrato de chamada: o `requires` de quem é chamado
##
## O ponto da fatia 1: o `requires` vale DENTRO do corpo da função.
## É o caso que o DrNim oficial não provou no teste de 2026-12-30.
## Fatia 2: `ensures` gera obrigação no retorno e compõe entre funções
## (quem chama usa o `ensures` de quem foi chamado, ex.: fac(g()));
## `while` com `invariant` prova índice seguro dentro do loop.
## Fatia 3: divisão por zero (`div`/`mod`), overflow de inteiro em
## `+ - *` e `-x` (o DrNim oficial não prova overflow) e `ensures`
## por caminho em if/else (o `else` vale com a condição negada).
## Fatia 4: overflow também com operando de vetor (`a[i] + b[i]`)
## quando o contexto traz faixa dos elementos (`requires`/`assume`
## mencionando `a[i]`), `{.assume: ...}` como fato, e o caso
## `low(int) div -1` junto da obrigação de divisão segura.
## Fatia 5: kernel de soma ponderada provado inteiro — índice,
## multiplicação, acumulação (`total += peso[i] * base[i]`) e
## `inc i` — com invariante de acumulador (`total <= i * teto`).
## `+=`/`-=`/`inc`/`dec` geram obrigação de overflow, a manutenção
## do invariante usa substituição composta (o `i` novo não reescreve
## o `peso[i]` já inserido) e `x.len <= high(int)` entra no contexto
## (len é int; é o que prova `inc i` com `i < x.len`).
## Fatia 6: código fora do subset não passa mais em silêncio —
## `uncheckedParts` lista o que NÃO foi conferido (construção fora
## do subset, chamada desconhecida, overflow de vetor sem faixa
## escrita, float, campo de objeto, aninhamento etc.) e a CLI sai
## com código 3 quando sobra parte não conferida, mesmo com todas
## as obrigações geradas provadas.
## Fatia 7: aplicação num trecho real (ravel do torchnim) — sem
## contrato o índice refuta, com contrato prova inteiro.
## Fatia 8: overflow de conta com valor vindo de chamada usa o
## `ensures` de quem foi chamado como faixa (a substituição da
## fatia 2 já gerava a obrigação; o aviso da fatia 6 é que ainda
## marcava como não conferido). Aviso só resta quando a chamada
## não tem `ensures`, é recursiva ou tem nº de argumentos errado —
## nesses casos o retorno não vira variável conhecida.
## Fatia 9: aplicação num segundo trecho real (fjLiteral do
## fastjson) fechou três buracos que ele expôs: acesso dentro da
## condição de if/elif/while gera obrigação de índice (antes só
## a aritmética da condição era conferida); a negação de uma
## guarda com `return` no topo do proc vale nas linhas seguintes
## (`if i + lit.len > s.len: return` é o que protege o loop
## depois); e parâmetro agrupado com vírgula e tipos diferentes
## (`s, lit: openArray[int], i: int`) é lido inteiro.

import std/[os, osproc, strutils, tables, sets, sequtils, algorithm]

# ---------- tradução de expressão Nim simples -> SMT-LIB ----------

type
  TokKind = enum tkNum, tkIdent, tkOp, tkEnd
  Tok = object
    kind: TokKind
    text: string
  Parser = object
    toks: seq[Tok]
    pos: int
    vars: HashSet[string]

proc tokenize(s: string): seq[Tok] =
  var i = 0
  while i < s.len:
    let c = s[i]
    if c in Whitespace: inc i; continue
    if c.isDigit:
      var j = i
      while j < s.len and s[j].isDigit: inc j
      result.add Tok(kind: tkNum, text: s[i..<j]); i = j; continue
    if c.isAlphaAscii or c == '_':
      var j = i
      while j < s.len and (s[j].isAlphaNumeric or s[j] == '_'): inc j
      var name = s[i..<j]
      # a.len -> a_len ; result.len -> result_len
      if j + 4 <= s.len and s[j..j+3] == ".len" and
         (j + 4 == s.len or not (s[j+4].isAlphaNumeric or s[j+4] == '_')):
        name &= "_len"; j += 4
      result.add Tok(kind: tkIdent, text: name); i = j; continue
    let two = if i + 1 < s.len: s[i..i+1] else: ""
    if two in ["==", "!=", "<=", ">=", ".."]:
      result.add Tok(kind: tkOp, text: two); i += 2; continue
    result.add Tok(kind: tkOp, text: $c); inc i
  result.add Tok(kind: tkEnd, text: "")

proc peek(p: Parser): Tok =
  if p.pos < p.toks.len: p.toks[p.pos] else: Tok(kind: tkEnd, text: "")
proc next(p: var Parser): Tok =
  result = p.peek()
  if p.pos < p.toks.len: inc p.pos

proc parseExpr(p: var Parser): string  # forward

proc elemVar(base, idxSmt: string): string =
  ## a[i] vira a variável a_at_i no Z3 (fatia 4): cada acesso distinto
  ## é um valor desconhecido próprio; faixa escrita sobre a[i] no
  ## requires/assume limita exatamente essa variável.
  result = base & "_at_"
  for c in idxSmt:
    result &= (if c.isAlphaNumeric or c == '_': c else: '_')

proc parseAtom(p: var Parser): string =
  let t = p.next()
  case t.kind
  of tkNum: result = t.text
  of tkIdent:
    if t.text == "true": result = "true"
    elif t.text == "false": result = "false"
    elif p.peek().text == "[":
      discard p.next()  # '['
      let idx = p.parseExpr()
      discard p.next()  # ']'
      result = elemVar(t.text, idx)
      p.vars.incl result
    else:
      p.vars.incl t.text
      result = t.text
  of tkOp:
    if t.text == "(":
      result = p.parseExpr()
      discard p.next()  # ')'
      if p.peek().text == "[":
        # (a)[i] vindo de substituição de parâmetro
        discard p.next()
        let idx = p.parseExpr()
        discard p.next()
        result = elemVar(result, idx)
        p.vars.incl result
    elif t.text == "-":
      result = "(- " & p.parseAtom() & ")"
    else: result = "0"
  of tkEnd: result = "0"

proc parseTerm(p: var Parser): string =
  result = p.parseAtom()
  while p.peek().text in ["*", "div", "mod"] and
        p.peek().kind in {tkOp, tkIdent}:
    let op = p.next().text
    let rhs = p.parseAtom()
    result = "(" & (if op == "*": "*" elif op == "div": "div" else: "mod") &
             " " & result & " " & rhs & ")"

proc parseSum(p: var Parser): string =
  result = p.parseTerm()
  while p.peek().kind == tkOp and p.peek().text in ["+", "-"]:
    let op = p.next().text
    let rhs = p.parseTerm()
    result = "(" & op & " " & result & " " & rhs & ")"

proc parseCmp(p: var Parser): string =
  result = p.parseSum()
  while p.peek().kind == tkOp and p.peek().text in ["==", "!=", "<", ">", "<=", ">="]:
    let op = p.next().text
    let rhs = p.parseSum()
    let sop = case op
      of "==": "="
      of "!=": "distinct"
      else: op
    result = "(" & sop & " " & result & " " & rhs & ")"

proc parseExpr(p: var Parser): string =
  # and / or / not / implies (->)
  if p.peek().kind == tkIdent and p.peek().text == "not":
    discard p.next()
    return "(not " & p.parseExpr() & ")"
  result = p.parseCmp()
  while p.peek().kind == tkIdent and p.peek().text in ["and", "or"]:
    let op = p.next().text
    let rhs = p.parseCmp()
    result = "(" & op & " " & result & " " & rhs & ")"

proc toSmt*(expr: string, vars: var HashSet[string]): string =
  var p = Parser(toks: tokenize(expr), pos: 0, vars: vars)
  result = p.parseExpr()
  vars = p.vars

# ---------- modelo do arquivo anotado ----------

type
  ProcInfo = object
    name: string
    params: seq[string]
    requires: string      # "" se não tem
    ensures: string
    body: seq[tuple[lineNo: int, indent: int, text: string]]
  Obligation = object
    desc*: string
    context*: seq[string]  # expressões Nim assumidas verdadeiras
    goal*: string          # expressão Nim a provar

proc extractPragma(line, key: string): string =
  let marker = key & ":"
  let idx = line.find(marker)
  if idx < 0: return ""
  var rest = line[idx + marker.len .. ^1].strip()
  # corta no fechamento do pragma .} ou } ou = final, e também no
  # próximo pragma do mesmo bloco ({.requires: x, ensures: y.})
  for stop in [".}", "}", ", requires:", ", ensures:", ", invariant:"]:
    let j = rest.find(stop)
    if j >= 0: rest = rest[0..<j].strip()
  if rest.endsWith("="): rest = rest[0..^2].strip()
  rest

proc splitTopLevel(s: string): seq[string] =
  ## fatia 9: separa parâmetros por ',' e ';' sem quebrar dentro
  ## de []/()/{} — `s, lit: openArray[int], i: int` e
  ## `a: array[3, int]` precisam dessa leitura.
  var depth = 0
  var cur = ""
  for c in s:
    if c in "([{": inc depth
    elif c in ")]}": dec depth
    if c in ",;" and depth == 0:
      result.add cur.strip(); cur = ""
    else:
      cur &= c
  if cur.strip().len > 0: result.add cur.strip()

proc parseProcs(src: string): seq[ProcInfo] =
  var cur: ProcInfo
  var inProc = false
  let lines = src.splitLines()
  for i, raw in lines:
    let line = raw.strip()
    if line.startsWith("proc ") or line.startsWith("func "):
      if inProc: result.add cur
      cur = ProcInfo(body: @[])
      inProc = true
      let afterKw = line.splitWhitespace()[1]
      cur.name = afterKw.split('(')[0].strip(chars = {'*'})
      # parâmetros entre o primeiro '(' e o ')' correspondente
      let openIdx = line.find('(')
      if openIdx >= 0:
        var depth = 0; var closeIdx = -1
        for j in openIdx ..< line.len:
          if line[j] == '(': inc depth
          elif line[j] == ')':
            dec depth
            if depth == 0: closeIdx = j; break
        if closeIdx > openIdx:
          let inside = line[openIdx+1 ..< closeIdx]
          # nomes sem tipo ainda (`s` em `s, lit: T, i: int`)
          # esperam o tipo do grupo seguinte (fatia 9)
          var pending: seq[string] = @[]
          for group in splitTopLevel(inside):
            let colon = group.find(':')
            let namesPart = if colon >= 0: group[0..<colon] else: group
            for n in namesPart.split(','):
              let nm = n.strip().strip(chars = {'*'})
              if nm.len > 0 and nm[0].isAlphaAscii: pending.add nm
            if colon >= 0:
              for nm in pending: cur.params.add nm
              pending = @[]
          for nm in pending: cur.params.add nm
      cur.requires = extractPragma(line, "requires")
      cur.ensures = extractPragma(line, "ensures")
    elif inProc:
      if line.len == 0 or line.startsWith("#"): continue
      # linha sem indentação encerra o proc (código de topo)
      if raw.len > 0 and raw[0] notin Whitespace:
        result.add cur; inProc = false
        continue
      cur.body.add (i + 1, raw.len - raw.strip(leading=true, trailing=false).len, line)
  if inProc: result.add cur

# ---------- geração de obrigações ----------

proc findAccesses(line: string): seq[tuple[arr, idx: string]] =
  ## acha acessos x[expr] simples (sem aninhamento de colchetes)
  var i = 0
  while i < line.len:
    if line[i].isAlphaAscii or line[i] == '_':
      var j = i
      while j < line.len and (line[j].isAlphaNumeric or line[j] == '_'): inc j
      let name = line[i..<j]
      if j < line.len and line[j] == '[' and name notin ["openArray", "seq", "array"]:
        var depth = 0; var k = j; var closeIdx = -1
        while k < line.len:
          if line[k] == '[': inc depth
          elif line[k] == ']':
            dec depth
            if depth == 0: closeIdx = k; break
          inc k
        if closeIdx > j:
          result.add (name, line[j+1..<closeIdx].strip())
          i = closeIdx + 1
          continue
      i = j
    else:
      inc i

proc substitute(expr: string, subs: Table[string, string]): string =
  ## troca parâmetros pelos argumentos (palavra inteira, incl. param.len)
  var i = 0
  while i < expr.len:
    if expr[i].isAlphaAscii or expr[i] == '_':
      var j = i
      while j < expr.len and (expr[j].isAlphaNumeric or expr[j] == '_'): inc j
      let name = expr[i..<j]
      let hasLen = expr.continuesWith(".len", j) and
        (j + 4 >= expr.len or not (expr[j+4].isAlphaNumeric or expr[j+4] == '_'))
      if name in subs:
        if hasLen:
          result &= subs[name] & ".len"; i = j + 4
        elif j < expr.len and expr[j] == '[' and
             subs[name].allCharsInSet(Letters + Digits + {'_'}):
          # a[i] com a := x vira x[i] (faixa de elemento, fatia 4)
          result &= subs[name]; i = j
        else:
          result &= "(" & subs[name] & ")"; i = j
      else:
        result &= name; i = j
    else:
      result &= expr[i]; inc i

proc splitArgs(s: string): seq[string] =
  var depth = 0; var cur = ""
  for c in s:
    if c in "([": inc depth
    elif c in ")]": dec depth
    if c == ',' and depth == 0:
      result.add cur.strip(); cur = ""
    else:
      cur &= c
  if cur.strip().len > 0: result.add cur.strip()

type
  CallSite = object
    name: string
    args: seq[string]
    start, stop: int  # intervalo [start, stop) do texto da chamada na linha

proc findCalls(line: string, byName: Table[string, ProcInfo],
               selfName: string): seq[CallSite] =
  ## todas as chamadas nome(args) a procs conhecidos, incl. aninhadas
  for name, callee in byName:
    if name == selfName: continue
    var searchFrom = 0
    while true:
      let idx = line.find(name & "(", searchFrom)
      if idx < 0: break
      searchFrom = idx + name.len
      if idx > 0 and (line[idx-1].isAlphaNumeric or line[idx-1] == '_'):
        continue
      let openIdx = idx + name.len
      var depth = 0; var closeIdx = -1
      for j in openIdx ..< line.len:
        if line[j] == '(': inc depth
        elif line[j] == ')':
          dec depth
          if depth == 0: closeIdx = j; break
      if closeIdx < 0: continue
      let args = if closeIdx == openIdx + 1: newSeq[string]()
                 else: splitArgs(line[openIdx+1..<closeIdx])
      if args.len == callee.params.len:
        result.add CallSite(name: name, args: args, start: idx,
                            stop: closeIdx + 1)

proc mentionsVar(expr, name: string): bool =
  var i = 0
  while i < expr.len:
    if expr[i].isAlphaAscii or expr[i] == '_':
      var j = i
      while j < expr.len and (expr[j].isAlphaNumeric or expr[j] == '_'): inc j
      if expr[i..<j] == name: return true
      i = j
    else: inc i

proc dropFactsAbout(facts: var seq[string], name: string) =
  facts = facts.filterIt(not mentionsVar(it, name))

proc parseAssignment(line: string): tuple[target, rhs: string, ok: bool] =
  ## let x = expr | var x = expr | x = expr | result = expr
  ## (não confunde com ==, <=, >=, !=, +=)
  var s = line
  for kw in ["let ", "var "]:
    if s.startsWith(kw): s = s[kw.len..^1].strip(); break
  var i = 0
  while i < s.len and (s[i].isAlphaNumeric or s[i] == '_'): inc i
  if i == 0: return
  let target = s[0..<i]
  var rest = s[i..^1].strip()
  # declaração com tipo: let x: int = expr
  if rest.startsWith(":"):
    let eq = rest.find('=')
    if eq < 0: return
    rest = rest[eq..^1]
  if rest.startsWith("=") and not rest.startsWith("=="):
    return (target, rest[1..^1].strip(), true)

proc updateOf(line: string): tuple[target, newExpr: string, ok: bool] =
  ## efeito de uma linha sobre uma variável: inc x, dec x, x += e,
  ## x -= e, x = e. newExpr é a expressão do valor NOVO em termos do velho.
  for kw in ["inc ", "dec "]:
    if line.startsWith(kw):
      let rest = line[kw.len..^1].strip()
      let name = rest.split({',', ' '})[0]
      let amount = if ',' in rest: rest.split(',', 1)[1].strip()
                   else: "1"
      return (name, name & (if kw == "inc ": " + (" else: " - (") &
              amount & ")", true)
  let (target, rhs, ok) = parseAssignment(line)
  if ok: return (target, rhs, true)
  for op in ["+=", "-="]:
    let idx = line.find(op)
    if idx > 0:
      let name = line[0..<idx].strip()
      if name.len > 0 and name.allCharsInSet(
          Letters + Digits + {'_'}):
        return (name, name & " " & op[0] & " (" &
                line[idx+2..^1].strip() & ")", true)

# ---------- fatia 3: divisão por zero e overflow ----------
# Varre as expressões aritméticas de uma linha e gera uma obrigação
# por operação: divisor != 0 em div/mod, e resultado dentro da faixa
# do int de 64 bits em + - * e -x. Operando que vem de acesso a vetor
# (a[i]) sem faixa no contexto não gera obrigação de overflow (valor
# fora do subset; limite documentado) — por isso o exemplo certo das
# fatias anteriores, com a[i] + b[i], continua com as mesmas
# obrigações. Chamada com ensures já chega aqui substituída por
# variável conhecida (fatia 8), então entra na prova.

type
  # kind: "div" (expr=divisor, aux=dividendo) ou "overflow" (aux="")
  ArithOb = tuple[kind, expr, aux: string]
  ATok = object
    text: string
    isNum, isIdent: bool
  AParser = object
    toks: seq[ATok]
    pos: int
    obs: seq[ArithOb]
    elemFacts: HashSet[string]  # acessos com faixa no contexto (fatia 4)

const ArithKeywords = ["echo", "return", "let", "var", "const", "if",
  "elif", "else", "while", "for", "in", "and", "or", "not", "discard",
  "inc", "dec", "result_of", "true", "false", "of", "case", "when"]

proc arithTokens(line: string): seq[ATok] =
  var s = line
  # apaga literais de string (não confundir "+" dentro de texto)
  var inStr = false
  for i in 0..<s.len:
    if s[i] == '"': inStr = not inStr; s[i] = ' '
    elif inStr: s[i] = ' '
  var i = 0
  while i < s.len:
    let c = s[i]
    if c in Whitespace: inc i; continue
    if c.isDigit:
      var j = i
      while j < s.len and (s[j].isDigit or s[j] == '_'): inc j
      result.add ATok(text: s[i..<j].replace("_", ""), isNum: true)
      i = j; continue
    if c.isAlphaAscii or c == '_':
      var j = i
      while j < s.len and (s[j].isAlphaNumeric or s[j] == '_'): inc j
      var name = s[i..<j]
      if s.continuesWith(".len", j):
        name &= ".len"; j += 4
      result.add ATok(text: name, isIdent: true)
      i = j; continue
    let three = if i + 2 < s.len: s[i..i+2] else: ""
    let two = if i + 1 < s.len: s[i..i+1] else: ""
    if three == "..<":
      result.add ATok(text: three); i += 3; continue
    if two in ["==", "!=", "<=", ">=", "+=", "-=", "..", "->"]:
      result.add ATok(text: two); i += 2; continue
    result.add ATok(text: $c); inc i

proc aPeek(p: AParser): string =
  if p.pos < p.toks.len: p.toks[p.pos].text else: ""

type ANode = tuple[text: string, simple: bool]

proc parseAExpr(p: var AParser): ANode  # forward

proc parseAAtom(p: var AParser): ANode =
  if p.pos >= p.toks.len: return ("0", true)
  let t = p.toks[p.pos]
  if t.isNum:
    inc p.pos; return (t.text, true)
  if t.text == "(":
    inc p.pos
    let inner = p.parseAExpr()
    if p.aPeek() == ")": inc p.pos
    return ("(" & inner.text & ")", inner.simple)
  if t.isIdent and t.text notin ArithKeywords and
     t.text notin ["div", "mod"]:
    inc p.pos
    if p.aPeek() == "[":
      # acesso a vetor: o índice é varrido; o valor só entra na prova
      # de overflow se o contexto traz faixa desse elemento (fatia 4),
      # senão continua fora do subset e não gera obrigação
      inc p.pos
      let idx = p.parseAExpr()
      if p.aPeek() == "]": inc p.pos
      let access = t.text & "[" & idx.text & "]"
      return (access, access in p.elemFacts)
    if p.aPeek() == "(":
      # chamada: idem, argumentos são varridos
      inc p.pos
      var args: seq[string] = @[]
      while p.pos < p.toks.len and p.aPeek() != ")":
        args.add p.parseAExpr().text
        if p.aPeek() == ",": inc p.pos else: break
      if p.aPeek() == ")": inc p.pos
      return (t.text & "(" & args.join(", ") & ")", false)
    return (t.text, true)
  inc p.pos
  (t.text, false)

proc parseAUnary(p: var AParser): ANode =
  if p.aPeek() == "-":
    inc p.pos
    let inner = p.parseAUnary()
    let text = "-(" & inner.text & ")"
    if inner.simple and not inner.text.allCharsInSet(Digits):
      p.obs.add ("overflow", text, "")
    return (text, inner.simple)
  if p.aPeek() == "+":
    inc p.pos
    return p.parseAUnary()
  p.parseAAtom()

proc parseAMul(p: var AParser): ANode =
  result = p.parseAUnary()
  while p.aPeek() in ["*", "div", "mod"]:
    let op = p.aPeek(); inc p.pos
    let rhs = p.parseAUnary()
    let text = "(" & result.text & " " & op & " " & rhs.text & ")"
    if op in ["div", "mod"]:
      p.obs.add ("div", rhs.text, result.text)
    elif result.simple and rhs.simple and
         not (result.text.allCharsInSet(Digits) and
              rhs.text.allCharsInSet(Digits)):
      p.obs.add ("overflow", text, "")
    result = (text, result.simple and rhs.simple)

proc parseAExpr(p: var AParser): ANode =
  result = p.parseAMul()
  while p.aPeek() in ["+", "-"]:
    let op = p.aPeek(); inc p.pos
    let rhs = p.parseAMul()
    let text = "(" & result.text & " " & op & " " & rhs.text & ")"
    if result.simple and rhs.simple and
       not (result.text.allCharsInSet(Digits) and
            rhs.text.allCharsInSet(Digits)):
      p.obs.add ("overflow", text, "")
    result = (text, result.simple and rhs.simple)

proc arithObligations(line: string,
                      ctx: seq[string] = @[]): seq[ArithOb] =
  ## obrigações aritméticas de uma linha, sem repetir a mesma operação.
  ## Acesso a vetor mencionado no contexto (faixa de elemento no
  ## requires/assume) entra como operando provável de overflow.
  var p = AParser(toks: arithTokens(line))
  for c in ctx:
    for (arr, idx) in findAccesses(c):
      p.elemFacts.incl arr & "[" & idx & "]"
  # fatia 5: acumulação e incremento também estouram — `total += e`,
  # `total -= e`, `inc i`, `dec i` geram a obrigação do resultado.
  # Sem isso, desligar checagem com base na prova deixaria o
  # acumulador (justo o que mais cresce) fora da prova.
  let trimmed = line.strip()
  for kw in ["inc ", "dec "]:
    if trimmed.startsWith(kw):
      let (name, newExpr, okU) = updateOf(trimmed)
      if okU:
        p.obs.add ("overflow", "(" & newExpr & ")", "")
  for op in ["+=", "-="]:
    let idx = trimmed.find(op)
    if idx > 0:
      let name = trimmed[0..<idx].strip()
      if name.len > 0 and name.allCharsInSet(Letters + Digits + {'_'}):
        let rhs = trimmed[idx+2..^1].strip()
        var rp = AParser(toks: arithTokens(rhs),
                         elemFacts: p.elemFacts)
        let node = rp.parseAExpr()
        for ob in rp.obs:
          if ob notin p.obs: p.obs.add ob
        if node.simple:
          p.obs.add ("overflow",
                     "(" & name & " " & op[0] & " (" & rhs & "))", "")
      break
  while p.pos < p.toks.len:
    let t = p.toks[p.pos]
    let startsExpr = t.isNum or t.text in ["(", "-"] or
      (t.isIdent and t.text notin ArithKeywords and
       t.text notin ["div", "mod"])
    if startsExpr:
      let before = p.pos
      discard p.parseAExpr()
      if p.pos == before: inc p.pos
    else:
      inc p.pos
  for ob in p.obs:
    if ob notin result: result.add ob

const IntLow = "-9223372036854775808"
const IntHigh = "9223372036854775807"

proc scopeForNames(p: var ProcInfo) =
  ## O SMT usa nomes planos. Só renomeia identificadores que escondem
  ## outro no for. Em "for i in 0 ..< i", o limite lê o i de fora.
  type Binding = tuple[indent: int, isFor: bool, name, alias: string]
  var bindings: seq[Binding] = @[]
  for bl in p.body.mitems:
    while bindings.len > 0 and (bl.indent < bindings[^1].indent or
        (bindings[^1].isFor and bl.indent == bindings[^1].indent)):
      discard bindings.pop()
    let isFor = bl.text.startsWith("for ")
    var name = ""
    if isFor and " in " in bl.text:
      name = bl.text[4 ..< bl.text.find(" in ")].strip()
    elif bl.text.startsWith("let ") or bl.text.startsWith("var "):
      name = parseAssignment(bl.text).target
    # O lado direito ainda enxerga os nomes do escopo anterior.
    let start = if name.len > 0: bl.text.find(name, 4) + name.len else: 0
    var tail = bl.text[start..^1]
    for b in bindings.reversed:
      if b.alias != b.name:
        tail = tail.replaceWord(b.name, b.alias)
    if name.len == 0:
      bl.text = tail
      continue
    let shadow = (isFor or bindings.anyIt(it.isFor)) and
                 (name in p.params or bindings.anyIt(it.name == name))
    let alias = if shadow: "__for_" & $bl.lineNo & "_" & name else: name
    bl.text = bl.text[0 ..< start - name.len] & alias & tail
    bindings.add (bl.indent, isFor, name, alias)

proc obligations*(src: string): seq[Obligation] =
  var procs = parseProcs(src)
  var byName = initTable[string, ProcInfo]()
  for p in procs: byName[p.name] = p

  for p in procs.mitems:
    scopeForNames(p)
    var baseCtx: seq[string] = @[]
    # tamanhos nunca negativos e len é int (fatia 5: o teto é o que
    # prova `inc i` quando a condição diz `i < x.len`)
    for param in p.params:
      baseCtx.add param & ".len >= 0"
      baseCtx.add param & ".len <= " & IntHigh
    # O PONTO DA FATIA 1: requires vale dentro do corpo
    if p.requires.len > 0: baseCtx.add p.requires

    var facts: seq[string] = @[]  # igualdades/ensures valendo daqui pra frente
    var resultExpr = ""           # última atribuição a result (p/ ensures)
    # fatia 3: ensures por caminho. Cada return dentro de if/else e cada
    # atribuição a result cobrindo os dois ramos vira um caminho com a
    # condição do ramo (else = condição negada) e os fatos daquele ponto.
    type EnsPath = tuple[kind, label, expr: string,
                         ctx: seq[string]]
    var ensuresPaths: seq[EnsPath] = @[]
    var fallthroughCtx: seq[string] = @[]  # condição p/ cair no fim
    var branchCovered = false  # if/else já cobriu todos os caminhos

    # fatia 3: divisão por zero e overflow de uma linha
    template emitArith(lineNo: int, line: string, ctxIn: seq[string]) =
      for (kind, expr, aux) in arithObligations(line, ctxIn):
        if kind == "div":
          # divisor != 0 e o caso especial low(int) div -1 (fatia 4),
          # que estoura mesmo com divisor diferente de zero
          result.add Obligation(
            desc: "linha " & $lineNo & ": divisão segura, divisor (" &
                  expr & ") != 0 e sem low(int) div -1",
            context: ctxIn,
            goal: "(" & expr & ") != 0 and ((" & aux & ") != " &
                  IntLow & " or (" & expr & ") != -1)")
        else:
          result.add Obligation(
            desc: "linha " & $lineNo & ": sem overflow em " & expr,
            context: ctxIn,
            goal: IntLow & " <= " & expr & " and " & expr &
                  " <= " & IntHigh)

    # emite obrigações de uma linha; se persist, atribuição/ensures da
    # linha passam a valer nas linhas seguintes (composição)
    template emitLine(lineNo: int, line: string, ctxIn: seq[string],
                      persist: bool) =
      var ctx = ctxIn
      var effective = line
      let (target, rhs, isAssign) = parseAssignment(line)
      # chamadas com ensures: o retorno vira variável conhecida.
      # fac(g()): g() vira __ret_g_N e o ensures de g entra no contexto;
      # let x = g(): o ensures entra com result := x e persiste.
      let calls = findCalls(line, byName, p.name)
      var freshFacts: seq[string] = @[]
      var replacements: seq[tuple[start, stop: int, text: string]] = @[]
      for k, call in calls:
        let callee = byName[call.name]
        if callee.ensures.len == 0: continue
        var retVar = "__ret_" & call.name & "_" & $lineNo & "_" & $k
        var persists = false
        if isAssign and rhs == line[call.start..<call.stop]:
          retVar = target; persists = persist
        elif line.startsWith("return ") and
             line[7..^1].strip() == line[call.start..<call.stop]:
          retVar = "result"; persists = persist
        var subs = initTable[string, string]()
        for i, param in callee.params: subs[param] = call.args[i]
        subs["result"] = retVar
        let fact = substitute(callee.ensures, subs)
        ctx.add fact
        if persists: freshFacts.add fact
        replacements.add (call.start, call.stop, retVar)
      # aplica substituições de trás pra frente (não invalida índices)
      for r in replacements.reversed:
        effective = effective[0..<r.start] & r.text &
                    effective[r.stop..^1]

      emitArith(lineNo, effective, ctx)

      # obrigações de índice
      for (arr, idx) in findAccesses(effective):
        result.add Obligation(
          desc: "linha " & $lineNo & ": índice seguro em " & arr &
                "[" & idx & "]",
          context: ctx,
          goal: "0 <= " & idx & " and " & idx & " < " & arr & ".len")

      # obrigações de contrato de chamada (incl. chamada aninhada)
      for call in findCalls(effective, byName, p.name):
        let callee = byName[call.name]
        if callee.requires.len == 0: continue
        var subs = initTable[string, string]()
        for i, param in callee.params: subs[param] = call.args[i]
        result.add Obligation(
          desc: "linha " & $lineNo & ": contrato de " & call.name &
                "(" & call.args.join(", ") & ")",
          context: ctx,
          goal: substitute(callee.requires, subs))
      # chamada sem parênteses: positivo -3 | positivo x
      for name, callee in byName:
        if callee.requires.len == 0 or name == p.name: continue
        if effective.startsWith(name & " ") and
           callee.params.len == 1:
          var subs = initTable[string, string]()
          subs[callee.params[0]] = effective[name.len+1..^1].strip()
          result.add Obligation(
            desc: "linha " & $lineNo & ": contrato de " & name &
                  "(" & subs[callee.params[0]] & ")",
            context: ctx,
            goal: substitute(callee.requires, subs))

      if persist:
        let (updTarget, updExpr, isUpdate) = updateOf(line)
        if isUpdate:
          facts.dropFactsAbout(updTarget)
          # Não reavaliar um result antigo com o valor novo de uma dependência.
          if mentionsVar(resultExpr, updTarget): resultExpr = ""
          if updTarget == "result" and not inBranchNow:
            resultExpr = updExpr
          elif isAssign and findCalls(rhs, byName, p.name).len == 0:
            facts.add target & " == (" & rhs & ")"
        for f in freshFacts: facts.add f

    # Os limites do iterador são fatos locais. Ao sair, restauramos
    # só os fatos que continuam válidos mesmo com zero ou várias voltas.
    type ForScope = tuple[indent: int, facts: seq[string], resultExpr: string]
    var forScopes: seq[ForScope] = @[]
    var ifCtx: seq[string] = @[]     # contexto do if corrente (1 nível)
    var ifIndent = -1
    var inBranchNow = false          # linha corrente está num ramo if/else
    # estado do ramo if/else corrente (fatia 3)
    var branchConds: seq[string] = @[]     # condições do if/elif
    var branchLabel = "if"                 # if | elif | else
    var preBranchFacts: seq[string] = @[]
    var branchModified: seq[string] = @[]
    var branchAssign: seq[EnsPath] = @[]   # result = expr por ramo
    var branchHasElse = false
    var branchReturned: seq[string] = @[]  # rótulos de ramo com return
    # fatia 9: indentação do corpo do proc — guarda com return só
    # propaga fato no topo do proc (dentro de loop, o fato falaria
    # da volta corrente e vazaria pra fora dela)
    var bodyIndent = high(int)
    for bl in p.body:
      if bl.indent < bodyIndent: bodyIndent = bl.indent

    template closeBranch() =
      ## fecha o if/else: fatos voltam ao de antes (menos variáveis
      ## mudadas num ramo) e atribuições a result viram caminhos.
      if ifIndent >= 0:
        facts = preBranchFacts
        for m in branchModified: facts.dropFactsAbout(m)
        # fatia 9: guarda com return — o que vale em TODOS os
        # caminhos que sobrevivem ao if/else vira fato pras linhas
        # seguintes. `if i + lit.len > s.len: return 0` deixa
        # `not (i + lit.len > s.len)` valendo no loop depois, que
        # é exatamente a proteção do fjLiteral do fastjson.
        # Interseção dos contextos sobreviventes: if que só
        # atribui (sem return) não deixa fato nenhum, como deve.
        if ifIndent == bodyIndent and branchReturned.len > 0:
          var survivors: seq[seq[string]] = @[]
          if "if" notin branchReturned:
            survivors.add @[branchConds[0]]
          if branchConds.len > 1 and "elif" notin branchReturned:
            survivors.add @["not (" & branchConds[0] & ")",
                            branchConds[1]]
          if branchHasElse and "else" notin branchReturned:
            survivors.add branchConds.mapIt("not (" & it & ")")
          if not branchHasElse:
            survivors.add branchConds.mapIt("not (" & it & ")")
          if survivors.len > 0:
            for f in survivors[0]:
              var everywhere = true
              for s in survivors[1..^1]:
                if f notin s: everywhere = false
              # fato sobre variável mudada num ramo sobrevivente
              # falaria do valor velho: não propaga
              for m in branchModified:
                if mentionsVar(f, m): everywhere = false
              if everywhere and f notin facts: facts.add f
        let labels = branchAssign.mapIt(it.label)
        var leaves = @["if"]
        if branchConds.len > 1: leaves.add "elif"
        if branchHasElse: leaves.add "else"
        let covered = branchHasElse and leaves.allIt(
          it in branchReturned or it in labels)
        if covered:
          for pa in branchAssign: ensuresPaths.add pa
          branchCovered = true
          fallthroughCtx = @[]
        elif branchAssign.len > 0:
          for pa in branchAssign: ensuresPaths.add pa
          # caminho que cai no fim: negação das condições não cobertas
          fallthroughCtx = branchConds.mapIt("not (" & it & ")")
          if branchHasElse: fallthroughCtx = @[branchConds[0]]
        elif branchReturned.len > 0 and not branchHasElse:
          fallthroughCtx = branchConds.mapIt("not (" & it & ")")
        elif branchReturned.len > 0 and branchHasElse and
             "else" notin branchReturned:
          fallthroughCtx = branchConds.mapIt("not (" & it & ")")
        ifCtx = @[]; ifIndent = -1; branchConds = @[]
        branchAssign = @[]; branchModified = @[]
        branchHasElse = false; branchReturned = @[]

    template closeForsAt(nextIndent: int) =
      while forScopes.len > 0 and nextIndent <= forScopes[^1].indent:
        if ifIndent > forScopes[^1].indent: closeBranch()
        let scope = forScopes.pop()
        facts = scope.facts
        resultExpr = scope.resultExpr

    var bi = 0
    while bi < p.body.len:
      let (lineNo, indent, line) = p.body[bi]
      inc bi
      closeForsAt(indent)
      if line.startsWith("for "):
        # fatia 9: for depois de uma guarda fecha o ramo antes,
        # pra negação da guarda valer dentro do loop
        if ifIndent >= 0 and indent <= ifIndent: closeBranch()
        # for i in 0 ..< a.len:   |   for i in 0 .. a.len-1:
        # Um for pode executar zero ou varias voltas. Fatos de uma
        # atribuicao no corpo nao valem na entrada de outra volta nem
        # apos o loop; os limites do iterador so valem no bloco.
        var modified: seq[string] = @[]
        var scan = bi
        while scan < p.body.len and p.body[scan].indent > indent:
          let (t, _, okU) = updateOf(p.body[scan].text)
          if okU and t notin modified: modified.add t
          inc scan
        for m in modified:
          facts.dropFactsAbout(m)
          if m == "result" or mentionsVar(resultExpr, m):
            resultExpr = ""
        if "result" in modified:
          # Atribuições anteriores podem ser sobrescritas, retornos não.
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
          fallthroughCtx = @[]
        forScopes.add (indent, facts, resultExpr)
        let inIdx = line.find(" in ")
        if inIdx >= 0:
          let rest = line[inIdx+4 .. ^1].strip(chars = {':', ' '})
          let varName = line[4..<inIdx].strip()
          facts.dropFactsAbout(varName)
          if "..<" in rest:
            let parts = rest.split("..<")
            facts.add varName & " >= " & parts[0].strip()
            facts.add varName & " < " & parts[1].strip()
          elif ".." in rest:
            let parts = rest.split("..")
            facts.add varName & " >= " & parts[0].strip()
            facts.add varName & " <= " & parts[1].strip()
        continue
      if line.startsWith("while "):
        if ifIndent >= 0 and indent <= ifIndent: closeBranch()
        # while cond:  +  {.invariant: expr.} na 1ª linha do bloco
        # (ou na própria linha do while)
        var cond = line[6..^1].strip()
        var invariant = extractPragma(line, "invariant")
        if invariant.len > 0:
          let pIdx = cond.find("{.")
          if pIdx >= 0: cond = cond[0..<pIdx].strip()
        cond = cond.strip(chars = {':', ' '})
        var blockLines: seq[tuple[lineNo, indent: int, text: string]] = @[]
        while bi < p.body.len and p.body[bi].indent > indent:
          blockLines.add p.body[bi]; inc bi
        var bodyLines: seq[tuple[lineNo, indent: int, text: string]] = @[]
        for bl in blockLines:
          if "invariant:" in bl.text:
            if invariant.len == 0:
              invariant = extractPragma(bl.text, "invariant")
          else:
            bodyLines.add bl
        # variáveis que o loop muda: fato antigo sobre elas não vale dentro
        var modified: seq[string] = @[]
        for bl in bodyLines:
          let (t, _, okU) = updateOf(bl.text)
          if okU and t notin modified: modified.add t
        var stableFacts = facts
        for m in modified: stableFacts.dropFactsAbout(m)
        if invariant.len > 0:
          # 1) invariante vale na entrada (com os fatos de antes do loop)
          result.add Obligation(
            desc: "linha " & $lineNo & ": invariante vale na entrada" &
                  " do while",
            context: baseCtx & facts,
            goal: invariant)
          # 2) invariante se mantém: compõe os efeitos do corpo em
          # termos das variáveis da entrada da volta e aplica de uma
          # vez só (fatia 5). Substituir um por um reescrevia o `i`
          # dentro do `peso[i]` já inserido pelo `total += ...`
          # quando o `inc i` vinha depois — o termo viraria
          # `peso[i + 1]`, fora da faixa escrita, e a manutenção do
          # invariante do acumulador refutava à toa.
          var composed = initTable[string, string]()
          for bl in bodyLines:
            let (t, newExpr, okU) = updateOf(bl.text)
            if okU:
              composed[t] = substitute(newExpr, composed)
          let invAfter = substitute(invariant, composed)
          result.add Obligation(
            desc: "linha " & $lineNo & ": invariante se mantém no while",
            context: baseCtx & stableFacts & @[invariant, cond],
            goal: invAfter)
        # 3) dentro do loop valem invariante + condição
        var innerCtx = baseCtx & stableFacts & @[cond]
        if invariant.len > 0: innerCtx.add invariant
        # fatia 9: condição também gera obrigação de índice e de
        # contrato de chamada, não só de aritmética
        inBranchNow = false
        emitLine(lineNo, cond, baseCtx & facts, false)
        for bl in bodyLines:
          emitLine(bl.lineNo, bl.text, innerCtx, false)
        # depois do loop, fato sobre variável mudada não vale mais;
        # o invariante continua valendo (se o loop termina)
        for m in modified: facts.dropFactsAbout(m)
        if invariant.len > 0: facts.add invariant
        continue
      if line.startsWith("if "):
        closeBranch()
        let cond = line[3..^1].strip(chars = {':', ' '})
        # fatia 9: `if s[i + k] != lit[k]:` confere os dois índices
        inBranchNow = false
        emitLine(lineNo, cond, baseCtx & facts, false)
        branchConds = @[cond]
        branchLabel = "if"
        preBranchFacts = facts
        ifCtx = @[cond]
        ifIndent = indent
        continue
      if (line.startsWith("elif ") or line.startsWith("else")) and
         ifIndent >= 0 and indent == ifIndent:
        # else/elif: vale a negação das condições anteriores
        facts = preBranchFacts
        if line.startsWith("elif "):
          let cond = line[5..^1].strip(chars = {':', ' '})
          inBranchNow = false
          emitLine(lineNo, cond, baseCtx & facts &
                   branchConds.mapIt("not (" & it & ")"), false)
          ifCtx = branchConds.mapIt("not (" & it & ")") & @[cond]
          branchConds.add cond
          branchLabel = "elif"
        else:
          ifCtx = branchConds.mapIt("not (" & it & ")")
          branchLabel = "else"
          branchHasElse = true
        continue
      if ifIndent >= 0 and indent <= ifIndent:
        closeBranch()
      inBranchNow = ifIndent >= 0 and indent > ifIndent
      if inBranchNow:
        let (mt, _, mok) = updateOf(line)
        if mok and mt notin branchModified: branchModified.add mt
      if line.startsWith("{.assume:"):
        # fatia 4: fato assumido daqui pra frente (ex.: faixa dos
        # elementos dentro do loop). Quem escreve assume assume o
        # risco: a prova vale se o fato for verdade.
        let assumed = extractPragma(line, "assume")
        if assumed.len > 0: facts.add assumed
        continue
      if line.startsWith("return "):
        let expr = line[7..^1].strip()
        if inBranchNow or forScopes.len > 0:
          # O return sai do proc, mas o for também pode não executar.
          let label = if inBranchNow: branchLabel else: "for"
          ensuresPaths.add ("return", label, expr, facts & ifCtx)
          if forScopes.len == 0 and branchLabel notin branchReturned:
            branchReturned.add branchLabel
        else:
          resultExpr = expr
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
        emitLine(lineNo, line, baseCtx & facts & ifCtx, true)
        continue
      let (aTarget, aRhs, aOk) = parseAssignment(line)
      # Um if/else no for só cobre a volta atual, nunca o caminho vazio.
      if forScopes.len == 0 and aOk and aTarget == "result":
        if inBranchNow:
          branchAssign = branchAssign.filterIt(it.label != branchLabel)
          branchAssign.add ("assign", branchLabel, aRhs, facts & ifCtx)
        else:
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
      emitLine(lineNo, line, baseCtx & facts & ifCtx, true)
    closeForsAt(0)
    closeBranch()

    # FATIA 2+3: ensures gera obrigação no retorno — uma por caminho
    # quando há if/else devolvendo/atribuindo valores diferentes
    if p.ensures.len > 0:
      for pa in ensuresPaths:
        var ctx = baseCtx & pa.ctx
        if findCalls(pa.expr, byName, p.name).len == 0:
          ctx.add "result == (" & pa.expr & ")"
        result.add Obligation(
          desc: "retorno de " & p.name & ": ensures (" & p.ensures &
                ") [caminho " & pa.label & "]",
          context: ctx,
          goal: p.ensures)
      if ensuresPaths.len == 0 or not branchCovered:
        var ctx = baseCtx & facts & fallthroughCtx
        # se result veio de chamada com ensures, o fato já está em facts
        if resultExpr.len > 0 and
           findCalls(resultExpr, byName, p.name).len == 0:
          ctx.add "result == (" & resultExpr & ")"
        result.add Obligation(
          desc: "retorno de " & p.name & ": ensures (" & p.ensures & ")" &
                (if ensuresPaths.len > 0: " [caminho fim]" else: ""),
          context: ctx,
          goal: p.ensures)

# ---------- fatia 6: o que NÃO foi conferido ----------
# O verificador lê um subset por texto. Antes desta fatia, código
# fora do subset era ignorado em silêncio: "8/8 provadas" podia
# conviver com um `case`, um float ou um overflow de vetor sem
# faixa que ninguém conferiu. `uncheckedParts` varre o arquivo e
# lista, linha a linha, tudo que ficou fora da prova. A CLI imprime
# como NÃO CONFERIDO e sai com código 3 se sobrar qualquer item —
# prova completa é obrigações provadas E lista vazia.
# A varredura é conservadora no sentido honesto: na dúvida, avisa.
# Ela não gera obrigação nova nem muda as contagens das fatias 1-5.

proc stripStringsComments(line: string): string =
  ## apaga literais de string e comentário (não confundir "+" em texto)
  result = line
  var inStr = false
  var i = 0
  while i < result.len:
    let c = result[i]
    if inStr:
      result[i] = ' '
      if c == '\\' and i + 1 < result.len:
        result[i + 1] = ' '; inc i
      elif c == '"': inStr = false
    elif c == '"':
      inStr = true; result[i] = ' '
    elif c == '#':
      for j in i..<result.len: result[j] = ' '
      break
    inc i

proc firstWord(s: string): string =
  var i = 0
  while i < s.len and (s[i].isAlphaNumeric or s[i] == '_'): inc i
  s[0..<i]

proc wordsIn(s: string): seq[string] =
  var i = 0
  while i < s.len:
    if s[i].isAlphaAscii or s[i] == '_':
      var j = i
      while j < s.len and (s[j].isAlphaNumeric or s[j] == '_'): inc j
      result.add s[i..<j]; i = j
    else: inc i

const UnsupportedStmts = ["case", "try", "except", "finally", "template",
  "macro", "iterator", "method", "converter", "defer", "block", "when",
  "asm", "raise", "yield", "break", "continue", "object", "enum",
  "tuple", "concept", "static", "addr", "cast"]
const UnsupportedWords = ["shl", "shr", "xor", "notin", "is", "of", "as",
  "ref", "ptr", "nil", "new", "sizeof", "typeof", "high", "low", "addr",
  "cast"]
# tipos fora do subset (float/string/bool/...) são avisados na
# declaração (parâmetro, retorno, let/var), não de novo aqui
const AllowedTypes = ["int", "openArray[int]", "seq[int]"]

proc uncheckedParts*(src: string): seq[string] =
  ## lista do que o verificador não conferiu, "linha N: motivo".
  ## Vazia = o arquivo inteiro está dentro do subset conferido.
  let procs = parseProcs(src)
  var known = initHashSet[string]()
  var byName = initTable[string, ProcInfo]()
  for p in procs:
    known.incl p.name
    byName[p.name] = p

  type Block = tuple[indent: int, kind: string, elifs: int]
  var stack: seq[Block] = @[]
  var mode = "none"          # none | proc | other (bloco de topo)
  var elemRanges: seq[tuple[access: string, depth: int]] = @[]
  var prevBodyCode = ""
  var procBodyLines = 0
  var procSigLine = 0
  var procName = ""

  template warn(lineNo: int, motivo, trecho: string) =
    var t = trecho.strip()
    if t.len > 72: t = t[0..<72] & "..."
    result.add "linha " & $lineNo & ": " & motivo &
               (if t.len > 0: " — " & t else: "")

  template scanExpr(lineNo: int, code, trecho: string,
                    inSignature: bool) =
    ## operadores, campos, float e chamadas fora do subset numa linha
    if '/' in code:
      warn(lineNo, "divisão com `/` (float) não é conferida; " &
           "inteiro conferido é `div`/`mod`", trecho)
    for op in ["*=", "/=", "%=", "^", "&", "|", "$", "@", "~", "%"]:
      if op in code:
        warn(lineNo, "operador `" & op & "` fora do subset, " &
             "não conferido", trecho)
        break
    var i = 0
    while i < code.len:
      let c = code[i]
      if c.isDigit and i + 2 < code.len and code[i + 1] == '.' and
         code[i + 2].isDigit:
        warn(lineNo, "número float fora do subset, não conferido",
             trecho)
        break
      if c == '\'':
        warn(lineNo, "literal de caractere fora do subset, " &
             "não conferido", trecho)
        break
      if c == '.' and i + 1 < code.len and
         (code[i + 1].isAlphaAscii or code[i + 1] == '_'):
        var j = i + 1
        while j < code.len and
              (code[j].isAlphaNumeric or code[j] == '_'): inc j
        let field = code[i + 1..<j]
        # {.requires: ...} é pragma do subset, não campo
        if field != "len" and not (i > 0 and code[i - 1] == '{'):
          warn(lineNo, "acesso a campo/método `." & field &
               "` fora do subset, não conferido", trecho)
          break
        i = j; continue
      inc i
    for w in wordsIn(code):
      if w in UnsupportedWords and
         not (inSignature and w in ["seq", "openArray"]):
        warn(lineNo, "`" & w & "` fora do subset, não conferido",
             trecho)
        break
    # chamadas: desconhecida não tem contrato nem ensures conferidos.
    # Conhecida COM ensures entra na prova de overflow: a substituição
    # da fatia 2 troca a chamada por variável e o ensures vira a faixa
    # no contexto (fatia 8) — ensures fraco refuta, não avisa. Sem
    # ensures, recursiva ou com nº de argumentos errado, o retorno
    # não vira variável conhecida e o overflow da conta não gera
    # obrigação: aí avisa.
    var k = 0
    var uncoveredCall = ""
    while k < code.len:
      if code[k].isAlphaAscii or code[k] == '_':
        var j = k
        while j < code.len and
              (code[j].isAlphaNumeric or code[j] == '_'): inc j
        let name = code[k..<j]
        var m = j
        while m < code.len and code[m] == ' ': inc m
        if m < code.len and code[m] == '(' and
           not (k > 0 and code[k - 1] == '.'):
          if name in known:
            if not inSignature:
              let callee = byName[name]
              var depth = 0; var closeIdx = -1
              for t in m..<code.len:
                if code[t] == '(': inc depth
                elif code[t] == ')':
                  dec depth
                  if depth == 0: closeIdx = t; break
              let argCount =
                if closeIdx < 0: -1
                elif code[m + 1..<closeIdx].strip().len == 0: 0
                else: splitArgs(code[m + 1..<closeIdx]).len
              if callee.ensures.len == 0 or name == procName or
                 argCount != callee.params.len:
                uncoveredCall = name
          elif name notin ["echo", "requires", "ensures", "invariant",
                           "assume", "if", "elif", "while", "for",
                           "return", "not", "and", "or"]:
            warn(lineNo, "chamada a `" & name & "` sem contrato " &
                 "conhecido: retorno e efeitos não conferidos", trecho)
        k = j
      else: inc k
    if uncoveredCall.len > 0 and
       ('+' in code or '*' in code or ") -" in code or
        "- " & uncoveredCall in code or
        "-" & uncoveredCall in code or
        "div" in wordsIn(code) or "mod" in wordsIn(code)):
      warn(lineNo, "conta com valor vindo de chamada a `" &
           uncoveredCall & "` não é conferida por inteiro (sem " &
           "ensures utilizável como faixa do retorno)", trecho)
    # índice aninhado a[b[i]]: o acesso interno não ganha obrigação
    for (arr, idx) in findAccesses(code):
      if '[' in idx:
        warn(lineNo, "índice aninhado em " & arr & "[" & idx &
             "]: o acesso interno não é conferido", trecho)
        break

  template scanVectorOverflow(lineNo: int, code, trecho: string) =
    ## a[i] + b[i] sem faixa escrita do elemento não gera obrigação
    ## de overflow (fatia 4): avisar em vez de passar em silêncio.
    ## Só quando o acesso é operando de + - * (não em a[i + 1], onde
    ## a conta é do índice e essa sim gera obrigação).
    var i = 0
    while i < code.len:
      if code[i].isAlphaAscii or code[i] == '_':
        var j = i
        while j < code.len and
              (code[j].isAlphaNumeric or code[j] == '_'): inc j
        let name = code[i..<j]
        if j < code.len and code[j] == '[' and
           name notin ["openArray", "seq", "array"]:
          var depth = 0; var k = j; var closeIdx = -1
          while k < code.len:
            if code[k] == '[': inc depth
            elif code[k] == ']':
              dec depth
              if depth == 0: closeIdx = k; break
            inc k
          if closeIdx > j:
            let access = name & "[" &
                         code[j + 1..<closeIdx].strip() & "]"
            var before = i - 1
            while before >= 0 and code[before] in " (": dec before
            var after = closeIdx + 1
            while after < code.len and code[after] in " )": inc after
            let operand =
              (before >= 0 and code[before] in "+-*") or
              (after < code.len and code[after] in "+-*")
            var ranged = false
            for (acc, _) in elemRanges:
              if acc == access: ranged = true
            if operand and not ranged:
              warn(lineNo, "overflow de " & access & " não " &
                   "conferido (sem faixa do elemento no " &
                   "requires/assume)", trecho)
            i = closeIdx + 1
            continue
        i = j
      else: inc i

  let lines = src.splitLines()
  for idx, raw in lines:
    let lineNo = idx + 1
    let code = stripStringsComments(raw)
    let line = code.strip()
    let trecho = raw.strip()  # trecho do aviso mostra a linha real
    if line.len == 0: continue
    let indent = raw.len - raw.strip(leading = true,
                                     trailing = false).len
    if indent == 0:
      # fecha o proc anterior: corpo vazio não conferiu nada
      if mode == "proc" and procBodyLines == 0:
        warn(procSigLine, "proc `" & procName & "` sem corpo " &
             "analisado", "")
      stack = @[]; elemRanges = @[]; prevBodyCode = ""
      if line.startsWith("proc ") or line.startsWith("func "):
        mode = "proc"; procBodyLines = 0; procSigLine = lineNo
        procName = firstWord(line.splitWhitespace()[1])
        if not line.endsWith("="):
          warn(lineNo, "assinatura em várias linhas ou sem corpo " &
               "na mesma linha: contrato pode não ser lido", trecho)
        # genérico proc nome[T](...)
        let afterName = line.find(procName) + procName.len
        if afterName < line.len and line[afterName] == '[':
          warn(lineNo, "proc genérico fora do subset, não conferido",
               trecho)
        for pragma in ["inline", "noinline", "raises", "tags",
                       "discardable", "exportc", "importc", "cdecl",
                       "gcsafe", "sideEffect", "noreturn",
                       "deprecated", "used"]:
          if pragma in wordsIn(line):
            warn(lineNo, "pragma `" & pragma & "` ignorado pelo " &
                 "verificador", trecho)
            break
        # tipos dos parâmetros e do retorno
        let openIdx = line.find('(')
        if openIdx >= 0:
          var depth = 0; var closeIdx = -1
          for j in openIdx..<line.len:
            if line[j] == '(': inc depth
            elif line[j] == ')':
              dec depth
              if depth == 0: closeIdx = j; break
          if closeIdx > openIdx:
            let inside = line[openIdx + 1..<closeIdx]
            if '=' in inside:
              warn(lineNo, "valor padrão de parâmetro não é " &
                   "conferido", trecho)
            # fatia 9: vírgula também separa grupo de tipo
            # (`s, lit: openArray[int], i: int`), sem quebrar
            # dentro de array[3, int]
            for group in splitTopLevel(inside):
              let colon = group.find(':')
              if colon >= 0:
                var typ = group[colon + 1..^1].strip()
                let eq = typ.find('=')
                if eq >= 0: typ = typ[0..<eq].strip()
                if typ notin AllowedTypes and
                   not (typ.startsWith("array[") and
                        typ.endsWith(", int]")):
                  warn(lineNo, "tipo de parâmetro `" & typ &
                       "` fora do subset, não conferido", trecho)
            var rest = line[closeIdx + 1..^1].strip()
            if rest.startsWith(":"):
              var ret = rest[1..^1].strip()
              for stop in ["{.", "="]:
                let sIdx = ret.find(stop)
                if sIdx >= 0: ret = ret[0..<sIdx].strip()
              if ret.len > 0 and ret != "int":
                warn(lineNo, "tipo de retorno `" & ret &
                     "` fora do subset, não conferido", trecho)
        scanExpr(lineNo, code, trecho, true)
        for (arr, ix) in findAccesses(
            extractPragma(line, "requires")):
          elemRanges.add (arr & "[" & ix & "]", 0)
      elif line.startsWith("import ") or line.startsWith("from "):
        mode = "other"  # import sozinho não executa; chamada avisa
      else:
        mode = "other"
        warn(lineNo, "código de topo fora de proc não é conferido",
             line)
      continue
    if mode != "proc":
      continue  # dentro de bloco de topo já avisado na 1ª linha
    inc procBodyLines
    let fw = firstWord(line)
    let isElseElif = fw in ["elif", "else"]
    if not isElseElif:
      while stack.len > 0 and stack[^1].indent >= indent:
        discard stack.pop()
    elemRanges = elemRanges.filterIt(it.depth <= stack.len)
    # linha de continuação de expressão em várias linhas
    if prevBodyCode.len > 0:
      let prev = prevBodyCode.strip()
      var parens = 0
      for c in prev:
        if c == '(': inc parens
        elif c == ')': dec parens
      if parens > 0 or prev.endsWith(",") or prev.endsWith("+") or
         prev.endsWith("*") or prev.endsWith(" and") or
         prev.endsWith(" or"):
        warn(lineNo, "expressão em várias linhas: a continuação " &
             "não é conferida como parte da conta", trecho)
    prevBodyCode = code

    if fw in UnsupportedStmts:
      warn(lineNo, "`" & fw & "` fora do subset, não conferido", trecho)
      if line.endsWith(":") or fw == "case":
        stack.add (indent, fw, 0)
      scanExpr(lineNo, code, trecho, false)
      continue
    if line.startsWith("{."):
      if line.startsWith("{.assume:"):
        for (arr, ix) in findAccesses(extractPragma(line, "assume")):
          elemRanges.add (arr & "[" & ix & "]", stack.len)
      elif line.startsWith("{.invariant:"):
        for (arr, ix) in findAccesses(
            extractPragma(line, "invariant")):
          elemRanges.add (arr & "[" & ix & "]", stack.len)
      else:
        warn(lineNo, "pragma fora do subset, ignorado", trecho)
      scanExpr(lineNo, code, trecho, false)
      continue
    if fw == "for":
      var nested = false
      for b in stack:
        if b.kind == "while": nested = true
      if nested:
        warn(lineNo, "`for` dentro de `while` não é conferido " &
             "com o contexto do loop de fora", trecho)
      let inIdx = line.find(" in ")
      var okFor = false
      if inIdx >= 0:
        let varPart = line[4..<inIdx].strip()
        let rest = line[inIdx + 4..^1]
        okFor = ',' notin varPart and ("..<" in rest or ".." in rest)
      if not okFor:
        warn(lineNo, "`for` fora do formato conferido " &
             "(`for i in A ..< B:`): índice do loop não é " &
             "garantido", trecho)
      stack.add (indent, "for", 0)
    elif fw == "while":
      var nested = false
      for b in stack:
        if b.kind in ["while", "if", "for"]: nested = true
      if nested:
        warn(lineNo, "`while` aninhado não é conferido com o " &
             "contexto do bloco de fora", trecho)
      if "invariant:" in line:
        for (arr, ix) in findAccesses(
            extractPragma(line, "invariant")):
          elemRanges.add (arr & "[" & ix & "]", stack.len + 1)
      stack.add (indent, "while", 0)
      for (arr, ix) in findAccesses(line):
        elemRanges.add (arr & "[" & ix & "]", stack.len)
    elif fw == "if":
      var nested = false
      for b in stack:
        if b.kind in ["while", "if"]: nested = true
      if nested:
        warn(lineNo, "`if` aninhado não é conferido com o " &
             "contexto do bloco de fora", trecho)
      stack.add (indent, "if", 0)
      for (arr, ix) in findAccesses(line):
        elemRanges.add (arr & "[" & ix & "]", stack.len)
    elif fw == "elif":
      if stack.len > 0 and stack[^1].kind == "if":
        stack[^1].elifs += 1
        if stack[^1].elifs > 1:
          warn(lineNo, "segundo `elif` em diante não é conferido " &
               "por caminho", trecho)
      else:
        warn(lineNo, "`elif` sem `if` correspondente no subset",
             line)
    elif fw == "else":
      if stack.len == 0 or stack[^1].kind != "if":
        warn(lineNo, "`else` sem `if` correspondente no subset " &
             "(ex.: else de case/try)", trecho)
    # atribuições fora do formato simples
    if fw in ["let", "var", "const"]:
      let rest = line[fw.len..^1].strip()
      if rest.startsWith("(") or
         (',' in rest.split('=')[0] and ':' notin rest.split('=')[0]):
        warn(lineNo, "declaração múltipla/desestruturação fora " &
             "do subset, não conferida", trecho)
      let colon = rest.find(':')
      let eq = rest.find('=')
      if colon >= 0 and (eq < 0 or colon < eq):
        var typ = rest[colon + 1..^1].strip()
        let eq2 = typ.find('=')
        if eq2 >= 0: typ = typ[0..<eq2].strip()
        if typ notin AllowedTypes and typ.len > 0:
          warn(lineNo, "tipo declarado `" & typ & "` fora do " &
               "subset, não conferido", trecho)
    else:
      # escrita em vetor/campo: a[i] = x, x.campo = 1, a[i] += 1
      let name = firstWord(line)
      if name.len > 0 and name.len < line.len and
         line[name.len] in "[." and
         ('=' in line) and "==" notin line:
        warn(lineNo, "escrita em vetor/campo não é conferida " &
             "(o verificador não modela a memória)", trecho)
      if fw in ["inc", "dec"]:
        let rest = line[fw.len..^1].strip()
        if not rest.split({',', ' '})[0].allCharsInSet(
            Letters + Digits + {'_'}):
          warn(lineNo, "`" & fw & "` em alvo que não é variável " &
               "simples não é conferido", trecho)
    scanExpr(lineNo, code, trecho, false)
    scanVectorOverflow(lineNo, code, trecho)
  if mode == "proc" and procBodyLines == 0:
    warn(procSigLine, "proc `" & procName & "` sem corpo analisado",
         "")

# ---------- Z3 ----------

proc checkWithZ3*(ob: Obligation, z3Path: string):
    tuple[proved: bool, counterexample: string] =
  var vars = initHashSet[string]()
  var smt = ""
  var asserts: seq[string] = @[]
  for c in ob.context:
    asserts.add "(assert " & toSmt(c, vars) & ")"
  let goalSmt = toSmt(ob.goal, vars)
  for v in vars:
    smt &= "(declare-const " & v & " Int)\n"
  for a in asserts: smt &= a & "\n"
  smt &= "(assert (not " & goalSmt & "))\n"
  # Fatia 5: o check-sat puro trava (>2 min) na manutenção do
  # invariante do acumulador, que mistura termo não-linear
  # (peso[i] * base[i]) com teto por volta; a tática qflia do Z3
  # prova em milissegundos e refuta a variante falsa (conferido).
  # Ela não entrega modelo, então `sat` roda de novo no modo puro
  # para pegar o contraexemplo; `unknown` também cai pro puro,
  # com timeout para nunca travar pra sempre.
  let (tacticOut, _) = execCmdEx(z3Path & " -in", input =
    "(set-option :timeout 30000)\n" & smt &
    "(check-sat-using (then simplify solve-eqs qflia))\n")
  if tacticOut.strip().startsWith("unsat"):
    return (true, "")
  var plain = "(set-option :timeout 30000)\n" & smt & "(check-sat)\n"
  if vars.len > 0:
    plain &= "(get-value (" & toSeq(vars).join(" ") & "))\n"
  let (outp, code) = execCmdEx(z3Path & " -in", input = plain)
  discard code
  if outp.strip().startsWith("unsat"):
    (true, "")
  elif outp.strip().startsWith("sat"):
    # contraexemplo: linhas do modelo depois do "sat"
    let lines = outp.strip().splitLines()
    (false, if lines.len > 1: lines[1..^1].join(" ") else: "")
  elif tacticOut.strip().startsWith("sat"):
    (false, "refutado pela tática qflia; modelo não obtido no modo puro")
  else:
    (false, "Z3 respondeu: " & outp.strip())

proc defaultZ3*(): string =
  let env = getEnv("DRNIM_Z3")
  if env.len > 0: return env
  "z3"

when isMainModule:
  var z3Path = defaultZ3()
  var file = ""
  for arg in commandLineParams():
    if arg.startsWith("--z3="): z3Path = arg[5..^1]
    else: file = arg
  if file.len == 0:
    echo "uso: drnim_nim [--z3=caminho] arquivo.nim"
    quit(2)
  let src = readFile(file)
  let obs = obligations(src)
  let unchecked = uncheckedParts(src)
  var proved = 0; var refuted = 0
  for ob in obs:
    let (ok, cex) = checkWithZ3(ob, z3Path)
    if ok:
      inc proved
      echo "PROVADO   ", ob.desc
    else:
      inc refuted
      echo "REFUTADO  ", ob.desc
      if cex.len > 0: echo "          contraexemplo: ", cex
  for u in unchecked:
    echo "NÃO CONFERIDO ", u
  echo "total: ", obs.len, " obrigações, ", proved, " provadas, ",
       refuted, " refutadas, ", unchecked.len, " não conferidos"
  # 0 = provado inteiro; 1 = refutado; 3 = obrigações ok mas sobrou
  # parte fora do subset sem conferir (fatia 6: nunca sucesso mudo)
  quit(if refuted > 0: 1 elif unchecked.len > 0: 3 else: 0)
