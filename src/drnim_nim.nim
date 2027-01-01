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
          for group in inside.split(';'):
            let colon = group.find(':')
            let namesPart = if colon >= 0: group[0..<colon] else: group
            for n in namesPart.split(','):
              let nm = n.strip().strip(chars = {'*'})
              if nm.len > 0 and nm[0].isAlphaAscii: cur.params.add nm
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
# (a[i]) ou de chamada não gera obrigação de overflow (valor fora do
# subset; limite documentado) — por isso o exemplo certo das fatias
# anteriores, com a[i] + b[i], continua com as mesmas obrigações.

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

proc obligations*(src: string): seq[Obligation] =
  let procs = parseProcs(src)
  var byName = initTable[string, ProcInfo]()
  for p in procs: byName[p.name] = p

  for p in procs:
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
          if updTarget == "result" and not inBranchNow:
            resultExpr = updExpr
          elif isAssign and findCalls(rhs, byName, p.name).len == 0:
            facts.add target & " == (" & rhs & ")"
        for f in freshFacts: facts.add f

    var loopCtx: seq[string] = @[]   # contexto do for corrente
    var forIndent = -1
    var afterForFacts: seq[string] = @[]
    var afterForResult = ""
    template closeFor() =
      if forIndent >= 0:
        facts = afterForFacts
        resultExpr = afterForResult
        loopCtx = @[]
        forIndent = -1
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

    template closeBranch() =
      ## fecha o if/else: fatos voltam ao de antes (menos variáveis
      ## mudadas num ramo) e atribuições a result viram caminhos.
      if ifIndent >= 0:
        facts = preBranchFacts
        for m in branchModified: facts.dropFactsAbout(m)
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

    var bi = 0
    while bi < p.body.len:
      let (lineNo, indent, line) = p.body[bi]
      inc bi
      if forIndent >= 0 and indent <= forIndent:
        if ifIndent > forIndent: closeBranch()
        closeFor()
      if line.startsWith("for "):
        # for i in 0 ..< a.len:   |   for i in 0 .. a.len-1:
        # Um for pode executar zero ou varias voltas. Fatos de uma
        # atribuicao no corpo nao valem na entrada de outra volta nem
        # apos o loop; os limites do iterador so valem no bloco.
        closeFor()
        forIndent = indent
        var modified: seq[string] = @[]
        var scan = bi
        while scan < p.body.len and p.body[scan].indent > indent:
          let (t, _, okU) = updateOf(p.body[scan].text)
          if okU and t notin modified: modified.add t
          inc scan
        for m in modified: facts.dropFactsAbout(m)
        afterForFacts = facts
        afterForResult = if modified.len == 0: resultExpr else: ""
        resultExpr = afterForResult
        loopCtx = @[]
        let inIdx = line.find(" in ")
        if inIdx >= 0:
          let rest = line[inIdx+4 .. ^1].strip(chars = {':', ' '})
          let varName = line[4..<inIdx].strip()
          facts.dropFactsAbout(varName)
          if "..<" in rest:
            let parts = rest.split("..<")
            loopCtx.add varName & " >= " & parts[0].strip()
            loopCtx.add varName & " < " & parts[1].strip()
          elif ".." in rest:
            let parts = rest.split("..")
            loopCtx.add varName & " >= " & parts[0].strip()
            loopCtx.add varName & " <= " & parts[1].strip()
        continue
      if line.startsWith("while "):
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
        emitArith(lineNo, cond, baseCtx & facts)
        inBranchNow = false
        for bl in bodyLines:
          emitLine(bl.lineNo, bl.text, innerCtx, false)
        # depois do loop, fato sobre variável mudada não vale mais;
        # o invariante continua valendo (se o loop termina)
        for m in modified: facts.dropFactsAbout(m)
        if invariant.len > 0: facts.add invariant
        loopCtx = @[]
        continue
      if line.startsWith("if "):
        closeBranch()
        let cond = line[3..^1].strip(chars = {':', ' '})
        emitArith(lineNo, cond, baseCtx & facts & loopCtx)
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
          emitArith(lineNo, cond, baseCtx & facts & loopCtx &
                    branchConds.mapIt("not (" & it & ")"))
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
        if inBranchNow:
          ensuresPaths.add ("return", branchLabel, expr,
                            facts & ifCtx)
          if branchLabel notin branchReturned:
            branchReturned.add branchLabel
        else:
          resultExpr = expr
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
        emitLine(lineNo, line, baseCtx & facts & loopCtx & ifCtx, true)
        continue
      let (aTarget, aRhs, aOk) = parseAssignment(line)
      if aOk and aTarget == "result":
        if inBranchNow:
          branchAssign = branchAssign.filterIt(it.label != branchLabel)
          branchAssign.add ("assign", branchLabel, aRhs, facts & ifCtx)
        else:
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
      emitLine(lineNo, line, baseCtx & facts & loopCtx & ifCtx, true)
    closeBranch()
    closeFor()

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
  let obs = obligations(readFile(file))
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
  echo "total: ", obs.len, " obrigações, ", proved, " provadas, ",
       refuted, " refutadas"
  quit(if refuted > 0: 1 else: 0)
