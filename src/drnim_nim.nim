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
## Fatia 10: contexto aninhado — `if` dentro de `if` e `for`
## dentro de `for` (e as combinações if/for, `while` dentro de
## if/for) enxergam as condições e limites dos blocos de fora,
## em pilha por indentação. Antes o contexto de fora se perdia
## e código válido refutava (o `if` aninhado era avisado).
## Atribuir a uma variável apaga os fatos de contexto que falam
## dela (guarda não vale depois de `i = 9999`), e `ensures` por
## caminho só dispensa o caminho do fim quando o if/else que
## cobre é o mais externo e está fora de loop. O escopo de
## `for` do PR #4 (iterador sombreado renomeado, fato de dentro
## do loop não vaza, zero voltas conferido) fica preservado.
## `while` dentro de `while` e if/for dentro de `while`
## continuam avisados.
## Fatia 11: aplicação num trecho real da montadora PoE2
## (`arquivo[idxCelula(gi, pi, fi)]`, arquivo dimensionado
## `grupos.len * perfis.len * faixasEhp.len`) fechou o buraco
## que ele expôs: `for gi, g in grupos:` (enumerado, forma dos
## dois chamadores reais) era avisado e o índice refutava.
## Agora `for i, v in a:` com `a` parâmetro do proc entra na
## prova: `0 <= i < a.len` e `v == a[i]` valem no corpo, com o
## mesmo escopo/sombreamento do `for` de intervalo. Enumerado
## sobre tabela/local ou com desestruturação (`for i, (lo, hi)
## in faixas:`) continua avisado — lá a 1ª variável não é
## índice garantido. O mesmo trecho expôs outro buraco:
## chamada com `ensures` era substituída antes de gerar a
## obrigação de contrato, então o `requires` de quem tem os
## dois nunca era cobrado de quem chama; agora é (e o
## ensures da própria chamada não prova o contrato dela).
## Fatia 12: contexto dentro de `while` — `while` dentro de
## `while`, `if` dentro de `while` e `for` dentro de `while`
## enxergam condição/invariante do loop de fora, limites de
## `for` e condições de `if`, na mesma pilha da fatia 10. O
## `while` deixou de ser lido em bloco plano: fato de contexto
## que fala de variável atribuída dentro do loop é apagado na
## entrada (não vale na volta seguinte) e na saída (não vale
## depois do loop), salvo o que o invariante restabelece —
## invariante provado na entrada e na manutenção vira fato
## depois do loop. A manutenção do invariante agora é por
## caminho: `if` dentro do corpo gera um caminho por ramo e
## loop aninhado vira valor desconhecido (havoc) mais o
## invariante dele e a condição negada na saída; compor os
## efeitos em bloco plano provaria coisa falsa (atribuição
## condicional misturada com incondicional, ou incremento
## dentro de loop interno contado uma vez só).
## Fatia 13: `for v in a:` só com o elemento (sem índice), com
## `a` parâmetro do proc, entra na prova — era avisado como não
## conferido. No corpo, `v` é o elemento corrente: a faixa
## esquemática de elemento escrita no `requires`/`assume`
## (`a[i] >= 0 and a[i] <= 1000`, com `i` nome esquemático, não
## parâmetro nem variável ligada) vale para `v`, como no
## enumerado da fatia 11 vale via `v == a[i]`. Sem faixa escrita
## a obrigação de overflow de `v + 1` é gerada e refuta com
## contraexemplo, igual ao enumerado — não é aviso. O escopo é
## o mesmo do `for` de intervalo/enumerado (sombreamento
## renomeado, fato de dentro não vaza, zero voltas conferido):
## atribuir a `v` (ou ao vetor, ou a variável citada na faixa)
## apaga a faixa derivada, e `assume` depois de atribuir a `v`
## não a restabelece. Sobre não-parâmetro (local/tabela/
## expressão) e com desestruturação de tupla (`for (lo, hi) in
## faixas:`, `for i, (lo, hi) in faixas:`) continua avisado.
## Fatia 15 (1ª parte): tupla/pairs sobre parâmetro —
## `for (i, v) in pairs(a):` e `for i, v in pairs(a):`, com
## `a` parâmetro do proc, são a mesma semântica do enumerado
## da fatia 11 (0 <= i < a.len, v == a[i], faixa esquemática
## vale para v, escopo/sombreamento, zero voltas, break/
## continue da fatia 14) e entram na prova normalizados para
## ele. `for` sobre local continua NÃO CONFERIDO (sem modelo
## seguro de estado/aliasing), e pairs sobre local/tabela/
## expressão, mpairs, items com tupla, tupla de 3 ou
## desestruturação aninhada seguem avisados: semântica não
## coberta não vira prova.
## Fatia 15 (2ª parte, estreita): só `let` local `seq[int]`
## inicializado por literal inteiro (vazio só com tipo
## explícito), origem única, sem alias/escape/escrita/
## chamada/sombreamento ambíguos, entra na prova com
## comprimento e faixa de valores do literal e zero voltas
## separado. `var`, array, newSeq, cópia de parâmetro,
## openArray local, mutação, alias, chamada envolvendo o
## local e origem incerta seguem NÃO CONFERIDO.
## Fatia 16: diagnóstico opt-in (`--diagnostico` /
## `uncheckedDiagnostics`) classifica os avisos já existentes
## com código estável de motivo e agrupamento, sem mudar
## semântica, saída padrão, obrigações ou exit codes.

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
    pairsParams: seq[string] # exact immutable zero-based vector parameters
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
              let typ = group[colon + 1..^1].strip()
              for nm in pending:
                cur.params.add nm
                if typ in ["openArray[int]", "seq[int]"]:
                  cur.pairsParams.add nm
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

proc mentionsVarOutsideBrackets(expr, name: string): bool =
  ## fatia 12: como mentionsVar, mas ignorando o nome dentro de
  ## colchetes. Faixa de elemento no requires (`peso[i] >= 0`) é
  ## esquemática — vale pro elemento corrente, qualquer que seja
  ## o `i` da volta — então atribuir a `i` não apaga a faixa;
  ## já `i >= 0` no requires fala do `i` de antes da atribuição
  ## e tem que cair. Se o vetor muda (`peso = ...`), o nome fora
  ## do colchete aparece e a faixa cai junto.
  var depth = 0
  var i = 0
  while i < expr.len:
    if expr[i] == '[': inc depth; inc i; continue
    if expr[i] == ']': dec depth; inc i; continue
    if expr[i].isAlphaAscii or expr[i] == '_':
      var j = i
      while j < expr.len and (expr[j].isAlphaNumeric or expr[j] == '_'): inc j
      if depth == 0 and expr[i..<j] == name: return true
      i = j
    else: inc i

proc splitAndPieces(f: string): seq[string] =
  ## pedaços de um fato separados por `and` no nível de cima
  var depth = 0
  var start = 0
  var i = 0
  while i < f.len:
    if f[i] == '(': inc depth
    elif f[i] == ')': dec depth
    elif depth == 0 and f.continuesWith(" and ", i):
      result.add f[start..<i]
      i += 5
      start = i
      continue
    inc i
  result.add f[start..^1]

proc withoutMentioning(facts: seq[string], name: string,
                       outsideOnly: bool = false): seq[string] =
  ## tira os fatos que falam de `name`, pedaço a pedaço: um fato
  ## `i >= 0 and total <= teto` perde só o pedaço do `total` quando
  ## total muda — apagar o fato inteiro perderia o `i >= 0` junto
  ## (foi o que quebrou o `inc i` do kernel da fatia 5).
  for f in facts:
    for part in splitAndPieces(f):
      let p = part.strip()
      let mentions = if outsideOnly:
                       mentionsVarOutsideBrackets(p, name)
                     else:
                       mentionsVar(p, name)
      if p.len > 0 and not mentions:
        result.add p

proc dropFactsAbout(facts: var seq[string], name: string) =
  facts = withoutMentioning(facts, name)

proc rangeOpAtTopLevel(rest: string): int =
  ## posição do `..`/`..<` de um intervalo `A ..< B`, só no
  ## nível de cima: em `for v in a[0 .. 1]:` o `..` está dentro
  ## dos colchetes (fatia de vetor, expressão) e não é intervalo
  ## do loop — essa forma continua avisada (fatia 13)
  var depth = 0
  var i = 0
  while i + 1 < rest.len:
    if rest[i] in "([": inc depth
    elif rest[i] in ")]": dec depth
    elif depth == 0 and rest[i] == '.' and rest[i + 1] == '.':
      return i
    inc i
  -1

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

proc pairsName(n: string): string =
  # Conservative Nim style-insensitive identifier comparison.
  n.toLowerAscii.replace("_", "")

proc pairsBuiltinScopeSafe(src: string): bool =
  # The textual checker cannot resolve imported or user-defined overloads,
  # even on a perfectly valid openArray/seq parameter. Refuse these files
  # rather than pretending our normalized iterator is system.pairs.
  for raw in src.splitLines():
    let line = raw.strip()
    if line.len == 0 or line.startsWith("#"): continue
    let words = line.splitWhitespace()
    if words[0] in ["import", "from", "include", "iterator", "template", "macro"]:
      return false
    if words[0] in ["proc", "func"] and words.len > 1 and
       pairsName(words[1].split('(')[0].strip(chars = {'*'})) == "pairs":
      return false
  true

proc parsePairsFor(line: string):
    tuple[idx, elem, arr: string, ok: bool] =
  ## Fatia 15: reconhece só as formas de pairs com semântica
  ## idêntica ao enumerado da fatia 11:
  ##   for (i, v) in pairs(a):
  ##   for i, v in pairs(a):
  ## nomes simples e distintos, vetor identificador simples.
  ## Qualquer outra forma (tupla de 3, desestruturação
  ## aninhada, pairs de expressão, mpairs/items) não casa e
  ## continua avisada pelo uncheckedParts.
  if not line.startsWith("for ") or not line.endsWith(":"):
    return
  let inIdx = line.find(" in ")
  if inIdx < 0: return
  var varPart = line[4..<inIdx].strip()
  if varPart.startsWith("(") and varPart.endsWith(")"):
    varPart = varPart[1..^2].strip()
  let nomes = varPart.split(',').mapIt(it.strip())
  if nomes.len != 2: return
  for n in nomes:
    if n.len == 0 or not (n[0].isAlphaAscii or n[0] == '_') or
       not n.allCharsInSet(Letters + Digits + {'_'}) or
       n in ["result", "pairs", "mpairs", "items", "for", "in"]:
      return
  if pairsName(nomes[0]) == pairsName(nomes[1]) or
     nomes.anyIt(pairsName(it) == "pairs"): return
  let rest = line[inIdx + 4 .. ^2].strip()  # sem o ':' final
  if not rest.startsWith("pairs(") or not rest.endsWith(")"):
    return
  let arr = rest[6..^2].strip()
  if arr.len == 0 or not (arr[0].isAlphaAscii or arr[0] == '_') or
     not arr.allCharsInSet(Letters + Digits + {'_'}) or
     arr in ["result", "pairs", "mpairs", "items"]:
    return
  (nomes[0], nomes[1], arr, true)

proc firstWord(s: string): string =
  var i = 0
  while i < s.len and (s[i].isAlphaNumeric or s[i] == '_'): inc i
  s[0..<i]

# ---------- fatia 15 (2ª parte, estreita): let literal ----------
# Só `let b: seq[int] = @[1, 2, 3]`, `let b = @[1, 2, 3]` e
# `let b: seq[int] = @[]`, na indentação direta do proc, origem
# única e nenhum uso ambíguo no corpo inteiro. Qualquer outra
# forma (var, array, newSeq, cópia, openArray local, mutação,
# alias, escape, chamada envolvendo o local, elemento não
# literal, sombreamento) não é elegível: o loop não ganha fato
# nenhum e o uncheckedParts avisa. Conservador de propósito.

type LitLocal = object
  name: string
  lineNo: int
  values: seq[string]  # literais normalizados (sem `_`)

proc parseLitLocalDecl(line: string):
    tuple[name: string, values: seq[string], ok: bool] =
  if not line.startsWith("let "): return
  let rest = line[4..^1].strip()
  var i = 0
  while i < rest.len and (rest[i].isAlphaNumeric or rest[i] == '_'):
    inc i
  if i == 0 or not (rest[0].isAlphaAscii or rest[0] == '_'): return
  let name = rest[0..<i]
  if name in ["result", "pairs", "mpairs", "items", "for", "in",
              "let", "var", "const"]: return
  var tail = rest[i..^1].strip()
  var explicitType = false
  if tail.startsWith(":"):
    let eq = tail.find('=')
    if eq < 0: return
    let typ = tail[1..<eq].replace(" ", "")
    if typ != "seq[int]": return
    explicitType = true
    tail = tail[eq..^1].strip()
  if not tail.startsWith("=") or tail.startsWith("=="): return
  let rhs = tail[1..^1].strip()
  if not rhs.startsWith("@[") or not rhs.endsWith("]"): return
  let inside = rhs[2..^2].strip()
  var values: seq[string] = @[]
  if inside.len == 0:
    if not explicitType: return  # vazio só com tipo explícito
  else:
    for part in inside.split(','):
      let e = part.strip()
      var digits = e
      var sign = ""
      if digits.startsWith("-") or digits.startsWith("+"):
        sign = if digits[0] == '-': "-" else: ""
        digits = digits[1..^1]
      if digits.len == 0 or
         not digits.allCharsInSet(Digits + {'_'}) or
         digits.startsWith("_") or digits.endsWith("_") or
         "__" in digits:
        return
      let norm = digits.replace("_", "")
      # faixa do int de 64 bits: literal fora dela nem compila
      # como int no subset; não inventar valor
      try:
        discard parseBiggestInt(sign & norm)
      except ValueError:
        return
      values.add sign & norm
  (name, values, true)

proc litLocalFacts(lit: LitLocal): seq[string] =
  result.add lit.name & ".len == " & $lit.values.len
  if lit.values.len > 0:
    var mn = lit.values[0]
    var mx = lit.values[0]
    for v in lit.values:
      if parseBiggestInt(v) < parseBiggestInt(mn): mn = v
      if parseBiggestInt(v) > parseBiggestInt(mx): mx = v
    # faixa esquemática: transfere para o elemento do loop
    # pela mesma leitura da fatia 13; acesso direto ganha fato
    # próprio em emitLine, este nome não é índice de ninguém
    result.add lit.name & "[__lit_k] >= " & mn & " and " &
               lit.name & "[__lit_k] <= " & mx
    for i, v in lit.values:
      result.add lit.name & "[" & $i & "] == " & v

proc wordOccurrences(line, name: string): seq[int] =
  ## posições de identificadores com o mesmo nome (comparação
  ## conservadora estilo pairsName: variante de caixa/`_` conta)
  var i = 0
  while i < line.len:
    if line[i].isAlphaAscii or line[i] == '_':
      var j = i
      while j < line.len and
            (line[j].isAlphaNumeric or line[j] == '_'): inc j
      if pairsName(line[i..<j]) == pairsName(name):
        result.add i
      i = j
    else: inc i

proc litUseAllowed(line, name: string): bool =
  ## Toda ocorrência do local numa linha (que não é a declaração)
  ## precisa ser leitura modelada: alvo de for conferido,
  ## `b.len` fora de chamada, ou `b[idx]` lido fora de chamada
  ## e sem escrita. O resto (alias, escape, chamada, mutação,
  ## campo, nome pelado) desqualifica o local inteiro.
  let code = stripStringsComments(line).strip()
  let occ = wordOccurrences(code, name)
  if occ.len == 0: return true
  if code.startsWith("for "):
    let inIdx = code.find(" in ")
    if inIdx < 0: return false
    let varPart = code[4..<inIdx].strip()
    let rest = code[inIdx + 4..^1].strip(chars = {':', ' '})
    # variável do loop com o mesmo nome: sombreamento ambíguo
    for n in varPart.strip(chars = {'(', ')'}).split(','):
      if pairsName(n.strip()) == pairsName(name): return false
    if rest == name:
      # for v in b: | for i, v in b:
      let nomes = varPart.split(',').mapIt(it.strip())
      return nomes.len in [1, 2] and nomes.allIt(
        it.len > 0 and it.allCharsInSet(Letters + Digits + {'_'})) and
        (nomes.len == 1 or pairsName(nomes[0]) != pairsName(nomes[1]))
    let pf = parsePairsFor(code)
    if pf.ok and pf.arr == name: return true
    # for i in A ..< b.len: (leitura do comprimento no limite)
    if occ.len == 1 and code.continuesWith(".len", occ[0] + name.len):
      return true
    return false
  if code.startsWith("{."):
    return false  # assume/invariant falando do local: fora
  for pos in occ:
    let after = pos + name.len
    # dentro de chamada? '(' aberto antes, com nome de função
    var depth = 0
    var inCall = false
    var k = 0
    while k < pos:
      if code[k] == '(':
        inc depth
        var m = k - 1
        while m >= 0 and code[m] == ' ': dec m
        if m >= 0 and (code[m].isAlphaNumeric or code[m] == '_'):
          inCall = true
      elif code[k] == ')':
        dec depth
        if depth == 0: inCall = false
      inc k
    if inCall: return false
    if code.continuesWith(".len", after):
      let tail = code[after + 4..^1].strip()
      if tail.startsWith("(") or tail.startsWith("=") or
         tail.startsWith("."):
        return false
      continue
    if after < code.len and code[after] == '[':
      var d = 0; var closeIdx = -1
      for t in after..<code.len:
        if code[t] == '[': inc d
        elif code[t] == ']':
          dec d
          if d == 0: closeIdx = t; break
      if closeIdx < 0: return false
      # índice falando do próprio local: não modelado
      if wordOccurrences(code[after..closeIdx], name).len > 0:
        return false
      let tail = code[closeIdx + 1..^1].strip()
      if tail.startsWith("=") and not tail.startsWith("=="):
        return false  # escrita em elemento
      if tail.startsWith("+=") or tail.startsWith("-=") or
         tail.startsWith("*=") or tail.startsWith("."):
        return false
      continue
    return false  # nome pelado: alias/escape/chamada/mutação
  true

proc literalBuiltinScopeSafe(src: string): bool =
  # Literal length and values depend on system.seq, system.int and
  # the built-in construction, indexing, length and iteration operators.
  # Without Nim name resolution, refuse imported definitions, other
  # top-level declarations and potentially overlapping declarations.
  if not pairsBuiltinScopeSafe(src): return false
  const names = ["len", "items", "pairs", "mpairs", "seq", "int"]
  for raw in src.splitLines():
    let code = stripStringsComments(raw).strip()
    if code.len == 0: continue
    let words = code.splitWhitespace()
    if words[0] in ["proc", "func"]:
      if words.len < 2: return false
      let name = firstWord(words[1])
      if name.len == 0 or pairsName(name) in names: return false
    elif raw[0] notin {' ', '\t'}:
      return false
    elif words[0] in ["type", "let", "var", "const"] and words.len > 1:
      let name = firstWord(words[1])
      if pairsName(name) in names: return false
  true

proc literalLocals(p: ProcInfo, knownProcs: HashSet[string]):
    seq[LitLocal] =
  ## locais elegíveis do proc, analisando o corpo inteiro antes
  ## de qualquer prova: uma única declaração, sem sombra, e
  ## todo uso posterior modelado.
  if p.body.len == 0: return
  if p.params.anyIt(pairsName(it) in ["len", "items", "pairs", "mpairs", "seq", "int"]): return
  let minIndent = p.body.mapIt(it.indent).min()
  # nomes ligados em qualquer ponto (declaração ou variável de
  # for): repetir o nome em outro lugar é sombreamento ambíguo
  var bindings: seq[tuple[name: string, lineNo: int]] = @[]
  for bl in p.body:
    let code = stripStringsComments(bl.text).strip()
    for kw in ["let ", "var ", "const "]:
      if code.startsWith(kw):
        let nm = firstWord(code[kw.len..^1].strip())
        if nm.len > 0: bindings.add (nm, bl.lineNo)
        break
    if code.startsWith("for ") and " in " in code:
      let varPart = code[4..<code.find(" in ")].strip()
        .strip(chars = {'(', ')'})
      for n in varPart.split(','):
        let nm = n.strip()
        if nm.len > 0 and
           nm.allCharsInSet(Letters + Digits + {'_'}):
          bindings.add (nm, bl.lineNo)
  for bl in p.body:
    let code = stripStringsComments(bl.text).strip()
    let (name, values, ok) = parseLitLocalDecl(code)
    if not ok: continue
    if bl.indent != minIndent: continue
    if p.params.anyIt(pairsName(it) == pairsName(name)): continue
    if knownProcs.anyIt(pairsName(it) == pairsName(name)): continue
    if pairsName(name) == "pairs": continue
    if bindings.countIt(pairsName(it.name) == pairsName(name)) != 1:
      continue
    if p.requires.len > 0 and
       wordOccurrences(p.requires, name).len > 0: continue
    if p.ensures.len > 0 and
       wordOccurrences(p.ensures, name).len > 0: continue
    var eligible = true
    for other in p.body:
      if other.lineNo == bl.lineNo: continue
      let ocode = stripStringsComments(other.text).strip()
      if wordOccurrences(ocode, name).len == 0: continue
      if other.lineNo < bl.lineNo or
         not litUseAllowed(ocode, name):
        eligible = false
        break
    if eligible:
      result.add LitLocal(name: name, lineNo: bl.lineNo,
                          values: values)

proc elemRangeFacts(sourceFacts: seq[string], arr, elem: string,
                    bannedIdx: seq[string],
                    onlyMarkedAssume: bool): seq[string] =
  ## Fatia 13: faixa esquemática de elemento (`a[i] <= 1000` no
  ## requires/assume, `i` nome esquemático) vale para o elemento
  ## corrente `v` do `for v in a:` — e, pela mesma leitura, para
  ## o `v` do enumerado quando o nome esquemático não é o índice
  ## do loop. Só transfere pedaço em que todo acesso é `arr[idx]`
  ## com `idx` identificador simples fora de `bannedIdx`
  ## (parâmetro/local/iterador ligado é elemento específico, não
  ## faixa de todos: `a[0]` e `a[j]` com `j` parâmetro não
  ## transferem), o nome esquemático não aparece fora dos
  ## colchetes e o pedaço não fala de `elem` por fora. Acesso a
  ## outro vetor no mesmo pedaço também não transfere
  ## (conservador). O fato derivado cita `arr` junto
  ## (`((v <= 1000) and (a.len >= 0))`, um pedaço só) para os
  ## mecanismos de apagar fato pegarem atribuição a `v`, ao
  ## vetor ou a variável citada na faixa. Com
  ## `onlyMarkedAssume`, só lê fato vindo de `{.assume: ...}`
  ## (guardado marcado como `((pedaço) and true)`): igualdade de
  ## atribuição (`x == a[i]`), guarda de `if` e `ensures` falam
  ## de um elemento específico e nunca viram faixa de `v`.
  for fact in sourceFacts:
    for piece0 in splitAndPieces(fact):
      var piece = piece0.strip()
      if onlyMarkedAssume:
        if not (piece.startsWith("((") and
                piece.endsWith(") and true)")):
          continue
        piece = piece[2 ..< piece.len - ") and true)".len].strip()
      let accesses = findAccesses(piece)
      if accesses.len == 0: continue
      var ok = true
      for (arr2, idx) in accesses:
        if arr2 != arr or idx in bannedIdx or idx.len == 0 or
           not (idx[0].isAlphaAscii or idx[0] == '_') or
           not idx.allCharsInSet(Letters + Digits + {'_'}):
          ok = false
        elif mentionsVarOutsideBrackets(piece, idx):
          ok = false
      if mentionsVarOutsideBrackets(piece, elem):
        ok = false
      if not ok: continue
      var transformed = ""
      var i = 0
      while i < piece.len:
        if piece[i].isAlphaAscii or piece[i] == '_':
          var j = i
          while j < piece.len and
                (piece[j].isAlphaNumeric or piece[j] == '_'): inc j
          let name = piece[i..<j]
          if name == arr and j < piece.len and piece[j] == '[':
            var depth = 0; var k = j; var closeIdx = -1
            while k < piece.len:
              if piece[k] == '[': inc depth
              elif piece[k] == ']':
                dec depth
                if depth == 0: closeIdx = k; break
              inc k
            if closeIdx > j:
              transformed &= elem
              i = closeIdx + 1
              continue
          transformed &= name
          i = j
        else:
          transformed &= piece[i]
          inc i
      let derived = "((" & transformed & ") and (" & arr &
                    ".len >= 0))"
      if derived notin result: result.add derived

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

# ---------- fatia 12: manutenção de invariante por caminho ----------
# Antes o corpo do while era composto em bloco plano: todos os
# efeitos aplicados uma vez, em sequência. Com if/for/while dentro
# isso prova coisa falsa — atribuição condicional composta como
# se sempre executasse, incremento de loop interno contado uma
# vez só. Agora a manutenção executa o corpo simbolicamente por
# caminho: if abre um caminho por ramo (condição/negação no
# contexto), loop aninhado apaga (havoc) as variáveis que muda e
# deixa o invariante dele + condição negada como fato de saída,
# return encerra o caminho sem obrigação (o loop não continua),
# break/continue encerram com obrigação (o invariante tem que
# valer no ponto da saída/volta). Muitos ramos (>32 caminhos)
# colapsam num caminho só com havoc de tudo que o corpo muda:
# conservador, pode refutar à toa, nunca prova errado.

const UnsupportedStmts = ["case", "try", "except", "finally", "template",
  "macro", "iterator", "method", "converter", "defer", "block", "when",
  "asm", "raise", "yield", "object", "enum",
  "tuple", "concept", "static", "addr", "cast"]
# fatia 14: break/continue sem rótulo, dentro de while/for (só
# if entre eles e o loop), entram na prova. Fora de loop, com
# rótulo ou dentro de construção não modelada (block/case/try)
# continuam NÃO CONFERIDO no uncheckedParts.

type
  BodyLine = tuple[lineNo: int, indent: int, text: string]
  MaintPath = object
    subs: Table[string, string]  # valor atual em termos da entrada
    facts: seq[string]           # fatos do caminho, idem
    returned: bool               # saiu do proc: sem obrigação
    done: bool                   # return/break/continue: para aqui

proc modifiedIn(lines: seq[BodyLine]): seq[string] =
  for bl in lines:
    let (t, _, okU) = updateOf(bl.text)
    if okU and t notin result: result.add t

proc parseWhileLine(line: string): tuple[cond, invariant: string] =
  result.cond = line[6..^1].strip()
  result.invariant = extractPragma(line, "invariant")
  if result.invariant.len > 0:
    let pIdx = result.cond.find("{.")
    if pIdx >= 0: result.cond = result.cond[0..<pIdx].strip()
  result.cond = result.cond.strip(chars = {':', ' '})

proc invariantOfBody(body: seq[BodyLine]): string =
  ## invariante é a linha {.invariant: ...} no nível direto do
  ## corpo do while; invariante dentro de if/for aninhado não é
  ## do while (o uncheckedParts avisa essa posição)
  if body.len == 0: return ""
  let lvl = body[0].indent
  for bl in body:
    if bl.indent == lvl and bl.text.startsWith("{.invariant:"):
      return extractPragma(bl.text, "invariant")

proc collectBlock(lines: seq[BodyLine], idx: var int,
                  indent: int): seq[BodyLine] =
  while idx < lines.len and lines[idx].indent > indent:
    result.add lines[idx]; inc idx

proc maintFresh(counter: var int, lineNo: int, name: string): string =
  inc counter
  "__havoc_" & $lineNo & "_" & name & "_" & $counter

proc capMaintPaths(paths: seq[MaintPath], havocAll: seq[string],
                   lineNo: int, counter: var int): seq[MaintPath] =
  if paths.len <= 32: return paths
  var collapsed = MaintPath(subs: initTable[string, string]())
  for v in havocAll:
    collapsed.subs[v] = maintFresh(counter, lineNo, v)
  @[collapsed]

proc processMaint(lines: seq[BodyLine], initial: seq[MaintPath],
                  byName: Table[string, ProcInfo], selfName: string,
                  havocAll: seq[string],
                  counter: var int): seq[MaintPath] =
  result = initial
  var idx = 0
  while idx < lines.len:
    let bl = lines[idx]; inc idx
    let line = bl.text
    if line.startsWith("{.invariant:"):
      continue
    if line.startsWith("{.assume:"):
      let assumed = extractPragma(line, "assume")
      if assumed.len > 0:
        for path in result.mitems:
          if not path.done:
            path.facts.add substitute(assumed, path.subs)
      continue
    if line.startsWith("if "):
      var branches: seq[tuple[cond: string, body: seq[BodyLine]]] = @[]
      var hasElse = false
      branches.add (line[3..^1].strip(chars = {':', ' '}),
                    collectBlock(lines, idx, bl.indent))
      while idx < lines.len and lines[idx].indent == bl.indent and
            (lines[idx].text.startsWith("elif ") or
             lines[idx].text.startsWith("else")):
        let kw = lines[idx]; inc idx
        let body = collectBlock(lines, idx, bl.indent)
        if kw.text.startsWith("elif "):
          branches.add (kw.text[5..^1].strip(chars = {':', ' '}), body)
        else:
          hasElse = true
          branches.add ("", body)
      var newPaths: seq[MaintPath] = @[]
      for path in result:
        if path.done:
          newPaths.add path
          continue
        var negs: seq[string] = @[]
        for (cond, body) in branches:
          var p2 = path
          for n in negs:
            p2.facts.add substitute("not (" & n & ")", path.subs)
          if cond.len > 0:
            p2.facts.add substitute(cond, path.subs)
          newPaths &= processMaint(body, @[p2], byName, selfName,
                                   havocAll, counter)
          if cond.len > 0: negs.add cond
        if not hasElse:
          var p2 = path
          for n in negs:
            p2.facts.add substitute("not (" & n & ")", path.subs)
          newPaths.add p2
      result = capMaintPaths(newPaths, havocAll, bl.lineNo, counter)
      continue
    if line.startsWith("for ") or line.startsWith("while "):
      let body = collectBlock(lines, idx, bl.indent)
      let modVars = modifiedIn(body)
      # Fatia 14: um break pode sair enquanto a condição ainda vale.
      # Na dúvida (inclusive break de loop mais interno), não usar
      # a condição negada como fato na saída deste while.
      let mayBreak = body.anyIt(mentionsVar(it.text, "break"))
      var cond, invariant = ""
      if line.startsWith("while "):
        (cond, invariant) = parseWhileLine(line)
        if invariant.len == 0: invariant = invariantOfBody(body)
      for path in result.mitems:
        if path.done: continue
        for v in modVars:
          path.subs[v] = maintFresh(counter, bl.lineNo, v)
        if line.startsWith("while "):
          # Na saída do loop interno vale o invariante dele; a
          # condição negada só vale quando não há saída por break.
          # Valores de saída: havoc nas variáveis mudadas.
          if invariant.len > 0:
            path.facts.add substitute(invariant, path.subs)
          if not mayBreak:
            path.facts.add substitute("not (" & cond & ")", path.subs)
      continue
    if line.startsWith("return ") or line == "return":
      for path in result.mitems:
        if not path.done:
          path.done = true
          path.returned = true
      continue
    if line == "break" or line == "continue" or
       line.startsWith("break ") or line.startsWith("continue "):
      for path in result.mitems:
        if not path.done: path.done = true
      continue
    let fw = block:
      var i = 0
      while i < line.len and (line[i].isAlphaNumeric or line[i] == '_'):
        inc i
      line[0..<i]
    if fw in UnsupportedStmts:
      # construção fora do subset (avisada): apaga o que o bloco
      # dela muda, sem inventar fato nenhum
      let body = collectBlock(lines, idx, bl.indent)
      let modVars = modifiedIn(body)
      for path in result.mitems:
        if path.done: continue
        for v in modVars:
          path.subs[v] = maintFresh(counter, bl.lineNo, v)
      continue
    let (target, newExpr, isUpdate) = updateOf(line)
    if isUpdate:
      for path in result.mitems:
        if path.done: continue
        # chamada no lado direito: com ensures vira variável
        # conhecida + fato da promessa; sem ensures utilizável
        # (desconhecida, recursiva, argumentos errados) o valor
        # novo é desconhecido — havoc, nunca a expressão crua
        let calls = findCalls(newExpr, byName, selfName)
        var expr = newExpr
        var callFacts: seq[string] = @[]
        var replacements: seq[tuple[start, stop: int, text: string]] = @[]
        var havoc = false
        for k, call in calls:
          let callee = byName[call.name]
          if callee.ensures.len == 0:
            havoc = true
            break
          let retVar = maintFresh(counter, bl.lineNo,
                                  "ret_" & call.name)
          var subs = initTable[string, string]()
          for i, param in callee.params:
            subs[param] = substitute(call.args[i], path.subs)
          subs["result"] = retVar
          callFacts.add substitute(callee.ensures, subs)
          replacements.add (call.start, call.stop, retVar)
        if not havoc:
          # qualquer outra chamada nome(...) que sobrou na
          # expressão não tem promessa utilizável
          var i = 0
          while i < expr.len and not havoc:
            if expr[i].isAlphaAscii or expr[i] == '_':
              var j = i
              while j < expr.len and
                    (expr[j].isAlphaNumeric or expr[j] == '_'): inc j
              if j < expr.len and expr[j] == '(' and
                 expr[i..<j] notin ["not", "and", "or"]:
                var known = false
                for r in replacements:
                  if r.start == i: known = true
                if not known: havoc = true
              i = j
            else: inc i
        if havoc:
          path.subs[target] = maintFresh(counter, bl.lineNo, target)
        else:
          for r in replacements.reversed:
            expr = expr[0..<r.start] & r.text & expr[r.stop..^1]
          path.subs[target] = substitute(expr, path.subs)
          path.facts &= callFacts
      continue
    # qualquer outra linha (echo, discard, chamada solta) não
    # muda variável local no subset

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

proc scopeForNames(p: var ProcInfo, builtinPairsSafe: bool,
                   litNames: seq[string] = @[]) =
  ## O SMT usa nomes planos. Só renomeia identificadores que escondem
  ## outro no for. Em "for i in 0 ..< i", o limite lê o i de fora.
  type Binding = tuple[indent: int, isFor: bool, name, alias: string]
  var bindings: seq[Binding] = @[]
  for bl in p.body.mitems:
    while bindings.len > 0 and (bl.indent < bindings[^1].indent or
        (bindings[^1].isFor and bl.indent == bindings[^1].indent)):
      discard bindings.pop()
    # Only normalize when the built-in zero-based iterator is unambiguous
    # in our restricted source subset and the name is still a parameter.
    let pf = parsePairsFor(bl.text)
    if pf.ok and builtinPairsSafe and
       (pf.arr in p.pairsParams or pf.arr in litNames) and
       not p.params.anyIt(pairsName(it) == "pairs") and
       not bindings.anyIt(pairsName(it.name) == "pairs" or
         (pairsName(it.name) == pairsName(pf.arr) and
          pf.arr notin litNames)):
      bl.text = "for " & pf.idx & ", " & pf.elem & " in " &
                pf.arr & ":"
    let isFor = bl.text.startsWith("for ")
    # fatia 11: `for i, v in a:` liga dois nomes (índice e
    # elemento); cada um sombreia/renomeia como o iterador
    # simples. Nome que não é identificador simples (ex.:
    # desestruturação `(lo, hi)`) fica de fora e continua
    # avisado pelo uncheckedParts.
    var names: seq[string] = @[]
    if isFor and " in " in bl.text:
      for n in bl.text[4 ..< bl.text.find(" in ")].split(','):
        let nm = n.strip()
        if nm.len > 0 and nm.allCharsInSet(Letters + Digits + {'_'}):
          names.add nm
        else:
          names = @[]
          break
    elif bl.text.startsWith("let ") or bl.text.startsWith("var "):
      let nm = parseAssignment(bl.text).target
      if nm.len > 0: names.add nm
    # O lado direito ainda enxerga os nomes do escopo anterior.
    let start = if isFor and names.len > 0:
                  bl.text.find(" in ")
                elif names.len > 0:
                  bl.text.find(names[0], 4) + names[0].len
                else: 0
    var tail = bl.text[start..^1]
    for b in bindings.reversed:
      if b.alias != b.name:
        tail = tail.replaceWord(b.name, b.alias)
    if names.len == 0:
      bl.text = tail
      continue
    var aliases: seq[string] = @[]
    for name in names:
      let shadow = (isFor or bindings.anyIt(it.isFor)) and
                   (name in p.params or
                    bindings.anyIt(it.name == name))
      aliases.add(if shadow: "__for_" & $bl.lineNo & "_" & name
                  else: name)
    if isFor:
      bl.text = "for " & aliases.join(", ") & tail
    else:
      bl.text = bl.text[0 ..< start - names[0].len] & aliases[0] & tail
    for k, name in names:
      bindings.add (bl.indent, isFor, name, aliases[k])

proc obligations*(src: string): seq[Obligation] =
  var procs = parseProcs(src)
  var byName = initTable[string, ProcInfo]()
  for p in procs: byName[p.name] = p

  let builtinPairsSafe = pairsBuiltinScopeSafe(src)
  let builtinLiteralSafe = literalBuiltinScopeSafe(src)
  var knownProcs = initHashSet[string]()
  for name in byName.keys: knownProcs.incl name
  for p in procs.mitems:
    # fatia 15b: elegibilidade analisada no corpo original,
    # antes de renomear sombras do for
    let lits = if builtinLiteralSafe: literalLocals(p, knownProcs) else: @[]
    var litByName = initTable[string, LitLocal]()
    for lit in lits: litByName[lit.name] = lit
    scopeForNames(p, builtinPairsSafe, lits.mapIt(it.name))
    var baseFacts: seq[string] = @[]
    # tamanhos nunca negativos e len é int (fatia 5: o teto é o que
    # prova `inc i` quando a condição diz `i < x.len`)
    for param in p.params:
      baseFacts.add param & ".len >= 0"
      baseFacts.add param & ".len <= " & IntHigh
    # O PONTO DA FATIA 1: requires vale dentro do corpo.
    # Fatia 12: baseFacts é mutável — pedaço do requires que
    # fala de variável atribuída depois cai (descreve o valor
    # de entrada); faixa de elemento `a[i]` é esquemática e
    # fica enquanto o vetor não muda (mentionsVarOutsideBrackets).
    if p.requires.len > 0: baseFacts.add p.requires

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
    # fatia 10: pilhas de contexto por indentação. Cada if/else e
    # cada for abertos guardam o próprio contexto; a linha corrente
    # enxerga todos os blocos que a contêm, não só o mais interno.
    type BranchState = object
      indent: int
      conds: seq[string]      # condições do if/elif
      label: string           # if | elif | else (ramo corrente)
      preFacts: seq[string]   # fatos de antes do if
      modified: seq[string]   # variáveis mudadas em algum ramo
      assign: seq[EnsPath]    # result = expr por ramo
      hasElse: bool
      returned: seq[string]   # rótulos de ramo com return
      exited: seq[string]     # fatia 14: ramo com break/continue
      loopsAtEntry: int       # loops abertos quando o if abriu
      modifiedByLabel: Table[string, seq[string]]
      # contexto de fora na entrada do if: atribuição num ramo
      # que sai (break/continue/return) não executou no caminho
      # que chega depois do if, então o pedaço de contexto que
      # ela apagou volta no fechamento (fatia 14)
      savedBranchCtx: seq[seq[string]]
      savedLoopCtx: seq[seq[string]]
      savedWhileCtx: seq[seq[string]]
      savedBaseFacts: seq[string]
      ctx: seq[string]        # contexto do ramo corrente
    type LoopState = object
      indent: int
      varName: string
      elemVar: string         # fatia 13: elemento do for ("" se não há)
      elemArray: string       # vetor iterado do elemento
      ctx: seq[string]        # limites da variável do loop
      modified: seq[string]   # variáveis mudadas dentro do loop
      savedFacts: seq[string] # fatos de antes do loop (restaurar)
      savedResultExpr: string
      # fatia 12: contexto de fora na entrada, pra restaurar na
      # saída sem os pedaços sobre variável mudada no loop
      savedBranchCtx: seq[seq[string]]
      savedLoopCtx: seq[seq[string]]
      savedWhileCtx: seq[seq[string]]
      savedBaseFacts: seq[string]
    type WhileState = object
      indent: int
      cond: string
      invariant: string
      ctx: seq[string]        # condição + invariante do loop
      modified: seq[string]   # variáveis mudadas no corpo inteiro
      savedFacts: seq[string] # fatos de antes do loop
      savedResultExpr: string
      keepResultExpr: bool    # result antigo vale no caminho de 0 voltas
      savedBranchCtx: seq[seq[string]]
      savedLoopCtx: seq[seq[string]]
      savedWhileCtx: seq[seq[string]]
      savedBaseFacts: seq[string]
    var branches: seq[BranchState] = @[]
    var loops: seq[LoopState] = @[]
    var whiles: seq[WhileState] = @[]
    var maintCounter = 0      # nomes frescos do havoc (fatia 12)
    var inBranchNow = false   # linha corrente está num ramo if/else
    # fatia 13: locais declarados com let/var (nome + indentação
    # da declaração). Local com o mesmo nome de um parâmetro
    # sombreia o parâmetro: `for v in a:` sobre ele não é o
    # parâmetro e não entra na prova (o uncheckedParts avisa).
    # Sai da lista ao dedentar abaixo da declaração.
    var localsDeclared: seq[tuple[name: string, indent: int]] = @[]
    # fatia 14: código morto depois de break/continue no mesmo
    # bloco não executa: não emite obrigação, não muda fato,
    # resultExpr nem caminho de ensures (return depois de
    # break não cobre ramo nenhum). A região morta vai até
    # dedentar abaixo da indentação do break/continue;
    # elif/else de if aberto dentro dela continua morto.
    var deadIndent = -1
    var deadBlocks: seq[int] = @[]
    # blocos de construção fora do subset abertos (case/block/
    # try...): break dentro deles não é o break do loop no
    # subset, então não marca guarda nem entra sem aviso
    var otherBlocks: seq[int] = @[]

    template loopCtxAll(): seq[string] =
      ## limites de todos os for abertos; variável sombreada pelo
      ## for de dentro esconde o limite do de fora (mesmo nome,
      ## variável diferente — misturar os dois provaria errado)
      block:
        var acc: seq[string] = @[]
        var seen: seq[string] = @[]
        for li in countdown(loops.len - 1, 0):
          if loops[li].varName notin seen:
            seen.add loops[li].varName
            acc = loops[li].ctx & acc
        acc

    template branchCtxAll(): seq[string] =
      block:
        var acc: seq[string] = @[]
        for b in branches: acc &= b.ctx
        acc

    template branchCtxOuter(): seq[string] =
      ## contexto dos ifs de fora, sem o ramo corrente (elif/else)
      block:
        var acc: seq[string] = @[]
        for bi2 in 0 ..< branches.len - 1: acc &= branches[bi2].ctx
        acc

    template whileCtxAll(): seq[string] =
      ## condição + invariante de todos os while abertos (fatia 12)
      block:
        var acc: seq[string] = @[]
        for w in whiles: acc &= w.ctx
        acc

    template loopBetweenCurrentBranch(): bool =
      ## A return/result assignment inside a nested loop is not necessarily
      ## executed: the loop may have zero iterations. Such a path may be
      ## checked individually, but cannot cover the enclosing if branch.
      block:
        var nestedLoop = false
        if branches.len > 0:
          for l in loops:
            if l.indent > branches[^1].indent: nestedLoop = true
          for w in whiles:
            if w.indent > branches[^1].indent: nestedLoop = true
        nestedLoop

    template snapshotCtx(): tuple[branch, loop, whileCtx: seq[seq[string]]] =
      (branches.mapIt(it.ctx), loops.mapIt(it.ctx),
       whiles.mapIt(it.ctx))

    template filterOuterCtx(modified: seq[string]) =
      ## na entrada de um loop, contexto de fora que fala de
      ## variável mudada dentro dele não vale nas voltas
      ## seguintes (fatia 12): apaga os pedaços agora; a saída
      ## restaura o snapshot sem esses pedaços
      for m in modified:
        for b in branches.mitems:
          b.ctx = withoutMentioning(b.ctx, m)
        for l in loops.mitems:
          l.ctx = withoutMentioning(l.ctx, m)
        for w in whiles.mitems:
          w.ctx = withoutMentioning(w.ctx, m)
        baseFacts = withoutMentioning(baseFacts, m, outsideOnly = true)

    template restoreOuterCtx(savedBranch, savedLoop,
                             savedWhile: seq[seq[string]],
                             savedBase: seq[string],
                             modified: seq[string]) =
      ## na saída do loop o contexto de fora volta, menos os
      ## pedaços sobre variável mudada lá dentro: fato de fora
      ## não vale depois do loop, salvo o que o invariante
      ## restabeleceu como fato (fatia 12)
      for i in 0 ..< min(savedBranch.len, branches.len):
        branches[i].ctx = savedBranch[i]
        for m in modified:
          branches[i].ctx = withoutMentioning(branches[i].ctx, m)
      for i in 0 ..< min(savedLoop.len, loops.len):
        loops[i].ctx = savedLoop[i]
        for m in modified:
          loops[i].ctx = withoutMentioning(loops[i].ctx, m)
      for i in 0 ..< min(savedWhile.len, whiles.len):
        whiles[i].ctx = savedWhile[i]
        for m in modified:
          whiles[i].ctx = withoutMentioning(whiles[i].ctx, m)
      baseFacts = savedBase
      for m in modified:
        baseFacts = withoutMentioning(baseFacts, m, outsideOnly = true)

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
      # fatia 15b: acesso direto ao local literal ganha a faixa
      # real dos valores (e o valor exato, se o índice é literal
      # dentro do comprimento) só nesta linha
      for (arrA, idxA) in findAccesses(line):
        if arrA in litByName and litByName[arrA].values.len > 0:
          let vals = litByName[arrA].values
          var mn = vals[0]; var mx = vals[0]
          for v in vals:
            if parseBiggestInt(v) < parseBiggestInt(mn): mn = v
            if parseBiggestInt(v) > parseBiggestInt(mx): mx = v
          ctx.add arrA & "[" & idxA & "] >= " & mn & " and " &
                  arrA & "[" & idxA & "] <= " & mx
          try:
            let iv = parseBiggestInt(idxA.strip())
            if iv >= 0 and iv < vals.len:
              ctx.add arrA & "[" & idxA & "] == " & vals[iv.int]
          except ValueError:
            discard
      var effective = line
      let (target, rhs, isAssign) = parseAssignment(line)
      # chamadas com ensures: o retorno vira variável conhecida.
      # fac(g()): g() vira __ret_g_N e o ensures de g entra no contexto;
      # let x = g(): o ensures entra com result := x e persiste.
      let calls = findCalls(line, byName, p.name)
      var freshFacts: seq[string] = @[]
      var replacements: seq[tuple[start, stop: int, text: string]] = @[]
      var retVars: seq[string] = @[]  # paralelo a calls ("" sem ensures)
      var ensureFacts: seq[string] = @[]  # idem, fato do ensures
      for k, call in calls:
        let callee = byName[call.name]
        if callee.ensures.len == 0:
          retVars.add ""
          ensureFacts.add ""
          continue
        var retVar = "__ret_" & call.name & "_" & $lineNo & "_" & $k
        var persists = false
        if isAssign and rhs == line[call.start..<call.stop]:
          retVar = target; persists = persist
        elif line.startsWith("return ") and
             line[7..^1].strip() == line[call.start..<call.stop]:
          retVar = "result"; persists = persist
        retVars.add retVar
        var subs = initTable[string, string]()
        for i, param in callee.params: subs[param] = call.args[i]
        subs["result"] = retVar
        let fact = substitute(callee.ensures, subs)
        ensureFacts.add fact
        ctx.add fact
        if persists: freshFacts.add fact
        replacements.add (call.start, call.stop, retVar)
      # Substitui apenas intervalos máximos, não sobrepostos, na
      # ordem direita-esquerda real. Uma chamada externa substituída
      # já cobre o texto da interna; reescrever ambos com offsets
      # antigos causa IndexDefect ou texto incorreto. Os retornos das
      # internas continuam disponíveis para os requires abaixo.
      var maximalReplacements: seq[tuple[start, stop: int, text: string]] = @[]
      for r in replacements:
        var contained = false
        for other in replacements:
          if other.start < r.start and other.stop > r.stop:
            contained = true
        if not contained: maximalReplacements.add r
      maximalReplacements.sort(proc(a, b: tuple[start, stop: int, text: string]): int =
        cmp(b.start, a.start))
      for r in maximalReplacements:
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

      # obrigações de contrato de chamada (incl. chamada
      # aninhada). Fatia 11: vem das chamadas ORIGINAIS, não
      # da linha efetiva — chamada com ensures era substituída
      # pela variável de retorno e o requires de quem foi
      # chamado nunca era cobrado de quem chama (o faixaDe da
      # montadora tem requires E ensures: dava pra usar a
      # promessa violando o contrato, exit 0). Chamada interna
      # com ensures dentro de um argumento vira a variável de
      # retorno dela no objetivo, igual na linha efetiva.
      for k, call in calls:
        let callee = byName[call.name]
        if callee.requires.len == 0: continue
        # Um contrato deve valer antes da sua própria chamada.
        # Só o contexto de entrada e ensures de chamadas estritamente
        # contidas nos argumentos podem ser usados: estas já produziram
        # valores para os argumentos e têm seus próprios requires
        # conferidos separadamente. Promessas da própria chamada, de
        # chamadas irmãs ou externas são proibidas aqui; de outro modo
        # duas chamadas inválidas poderiam provar-se por contradição.
        # A dependência por contenção estrita é acíclica.
        var ctxContrato = ctxIn
        for k2, inner in calls:
          if inner.start > call.start and inner.stop < call.stop and
             ensureFacts[k2].len > 0:
            ctxContrato.add ensureFacts[k2]
        var subs = initTable[string, string]()
        for i, param in callee.params: subs[param] = call.args[i]
        var goal = substitute(callee.requires, subs)
        for k2, inner in calls:
          if retVars[k2].len == 0 or inner.start <= call.start or
             inner.stop >= call.stop: continue
          let innerText = line[inner.start..<inner.stop]
          let pos = goal.find(innerText)
          if pos >= 0:
            goal = goal[0..<pos] & retVars[k2] &
                   goal[pos + innerText.len..^1]
        result.add Obligation(
          desc: "linha " & $lineNo & ": contrato de " & call.name &
                "(" & call.args.join(", ") & ")",
          context: ctxContrato,
          goal: goal)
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

    template closeBranch() =
      ## fecha o if/else mais interno: fatos voltam ao de antes
      ## (menos variáveis mudadas num ramo) e atribuições a result
      ## viram caminhos de ensures.
      if branches.len > 0:
        let br = branches[^1]
        let depth = branches.len
        discard branches.pop()
        facts = br.preFacts
        for m in br.modified: facts.dropFactsAbout(m)
        # fatia 14: contexto de fora volta ao da entrada do if,
        # menos pedaços sobre variável mudada num ramo que
        # SOBREVIVE (chega depois do if). Mudança em ramo que
        # saiu por break/continue/return não executou no
        # caminho sobrevivente: `inc i; continue` não apaga o
        # invariante pras linhas depois do if. Sem sobrevivente
        # (todos os ramos saíram), apaga tudo que foi mudado.
        block:
          let goneAll = br.returned & br.exited
          var leavesAll = @["if"]
          if br.conds.len > 1: leavesAll.add "elif"
          if br.hasElse: leavesAll.add "else"
          var survivorVars: seq[string] = @[]
          var hasSurvivor = not br.hasElse
          for leaf in leavesAll:
            if leaf notin goneAll:
              hasSurvivor = true
              for v in br.modifiedByLabel.getOrDefault(leaf):
                if v notin survivorVars: survivorVars.add v
          let filterVars = if hasSurvivor: survivorVars
                           else: br.modified
          for i in 0 ..< min(br.savedBranchCtx.len, branches.len):
            branches[i].ctx = br.savedBranchCtx[i]
            for m in filterVars:
              branches[i].ctx =
                withoutMentioning(branches[i].ctx, m)
          for i in 0 ..< min(br.savedLoopCtx.len, loops.len):
            loops[i].ctx = br.savedLoopCtx[i]
            for m in filterVars:
              loops[i].ctx = withoutMentioning(loops[i].ctx, m)
          for i in 0 ..< min(br.savedWhileCtx.len, whiles.len):
            whiles[i].ctx = br.savedWhileCtx[i]
            for m in filterVars:
              whiles[i].ctx = withoutMentioning(whiles[i].ctx, m)
          baseFacts = br.savedBaseFacts
          for m in filterVars:
            baseFacts = withoutMentioning(baseFacts, m,
                                         outsideOnly = true)
        # guarda com return: o que vale em TODOS os caminhos que
        # sobrevivem ao if/else vira fato pras linhas seguintes
        # (fatia 9). Fatia 12: vale também dentro de for/while —
        # o fato mora em `facts`, que o fechamento do loop e do
        # if de fora restauram, então ele só alcança as linhas
        # seguintes da mesma volta/ramo, nunca depois do loop
        # nem o topo da volta seguinte (a guarda é relida antes
        # do uso em cada volta).
        # fatia 14: ramo que sai por break/continue também não
        # alcança a linha depois do if (na mesma volta), então
        # a negação da guarda vale ali igual ao return. Isso
        # NÃO cobre o ensures: break/continue não devolvem
        # valor, o caminho de zero voltas e o de saída normal
        # continuam conferidos separadamente.
        let gone = br.returned & br.exited
        if gone.len > 0 and br.conds.len > 0:
          var survivors: seq[seq[string]] = @[]
          if "if" notin gone:
            survivors.add @[br.conds[0]]
          if br.conds.len > 1 and "elif" notin gone:
            survivors.add @["not (" & br.conds[0] & ")",
                            br.conds[1]]
          if br.hasElse and "else" notin gone:
            survivors.add br.conds.mapIt("not (" & it & ")")
          if not br.hasElse:
            survivors.add br.conds.mapIt("not (" & it & ")")
          if survivors.len > 0:
            for f in survivors[0]:
              var everywhere = true
              for s in survivors[1..^1]:
                if f notin s: everywhere = false
              # fato sobre variável mudada num ramo sobrevivente
              # falaria do valor velho: não propaga
              for m in br.modified:
                if mentionsVar(f, m): everywhere = false
              if everywhere and f notin facts: facts.add f
        # caminhos de atribuição deste if/else
        for pa in br.assign:
          if pa.kind != "covered": ensuresPaths.add pa
        let labels = br.assign.mapIt(it.label)
        var leaves = @["if"]
        if br.conds.len > 1: leaves.add "elif"
        if br.hasElse: leaves.add "else"
        let covered = br.hasElse and leaves.allIt(
          it in br.returned or it in labels)
        # loop entre o if de fora e este: o de dentro pode nunca
        # executar (zero voltas), então não cobre o ramo de fora
        var loopBetween = false
        if depth >= 2:
          for l in loops:
            if l.indent > branches[^1].indent: loopBetween = true
          for w in whiles:
            if w.indent > branches[^1].indent: loopBetween = true
        if covered and depth >= 2 and not loopBetween:
          # o if de dentro cobriu o ramo do de fora: marca sem
          # gerar obrigação nova (os caminhos de dentro já foram
          # registrados com o contexto de fora junto)
          branches[^1].assign = branches[^1].assign.filterIt(
            it.label != branches[^1].label)
          branches[^1].assign.add ("covered",
            branches[^1].label, "", newSeq[string]())
        if depth == 1 and loops.len == 0 and whiles.len == 0:
          # só o if mais externo decide o caminho que cai no fim;
          # e só dispensa esse caminho fora de loop (dentro de
          # for/while o loop pode rodar zero vezes e o if nunca
          # executar)
          if covered:
            branchCovered = true
            fallthroughCtx = @[]
          elif br.assign.len > 0:
            fallthroughCtx = br.conds.mapIt("not (" & it & ")")
            if br.hasElse: fallthroughCtx = @[br.conds[0]]
          elif br.returned.len > 0 and not br.hasElse:
            fallthroughCtx = br.conds.mapIt("not (" & it & ")")
          elif br.returned.len > 0 and br.hasElse and
               "else" notin br.returned:
            fallthroughCtx = br.conds.mapIt("not (" & it & ")")

    template popLoop() =
      ## fecha o for mais interno restaurando os fatos de antes
      ## dele: fato nascido dentro do loop não vale depois (pode
      ## ter rodado zero vezes, e variável mudada lá dentro pode
      ## ter outro valor aqui fora) — escopo do PR #4. Fatia 12:
      ## o contexto de fora volta sem os pedaços sobre variável
      ## mudada no loop.
      if loops.len > 0:
        let lp = loops[^1]
        discard loops.pop()
        facts = lp.savedFacts
        resultExpr = lp.savedResultExpr
        restoreOuterCtx(lp.savedBranchCtx, lp.savedLoopCtx,
                        lp.savedWhileCtx, lp.savedBaseFacts,
                        lp.modified)

    template popWhile() =
      ## fecha o while mais interno (fatia 12): fatos de antes
      ## voltam menos os que falam de variável mudada no corpo,
      ## mais o invariante (provado na entrada e na manutenção,
      ## ele vale na saída se o loop termina — é o que
      ## restabelece fato sobre variável mudada). Contexto de
      ## fora volta sem os pedaços sobre variável mudada.
      if whiles.len > 0:
        let wp = whiles[^1]
        discard whiles.pop()
        facts = wp.savedFacts
        for m in wp.modified: facts.dropFactsAbout(m)
        if wp.invariant.len > 0: facts.add wp.invariant
        resultExpr = if wp.keepResultExpr: wp.savedResultExpr
                     else: ""
        restoreOuterCtx(wp.savedBranchCtx, wp.savedLoopCtx,
                        wp.savedWhileCtx, wp.savedBaseFacts,
                        wp.modified)

    template closeContexts(threshold: int, inclusive: bool) =
      ## fecha if/for/while abertos na indentação da linha
      ## corrente ou mais fundo, do mais interno pro mais externo
      while true:
        let bIn = branches.len > 0 and
          (branches[^1].indent > threshold or
           (inclusive and branches[^1].indent == threshold))
        let lIn = loops.len > 0 and
          (loops[^1].indent > threshold or
           (inclusive and loops[^1].indent == threshold))
        let wIn = whiles.len > 0 and
          (whiles[^1].indent > threshold or
           (inclusive and whiles[^1].indent == threshold))
        let brIndent = if bIn: branches[^1].indent else: -1
        let loopIndent = if lIn: loops[^1].indent else: -1
        let whileIndent = if wIn: whiles[^1].indent else: -1
        if bIn and brIndent >= loopIndent and brIndent >= whileIndent:
          closeBranch()
        elif wIn and whileIndent >= loopIndent:
          popWhile()
        elif lIn:
          popLoop()
        else:
          break

    template trackUpdate(line: string) =
      ## depois de uma linha que muda uma variável: registra a
      ## mudança em todos os blocos abertos e apaga os fatos de
      ## contexto que falam dela (condição de if, limite de for,
      ## condição/invariante de while e pedaço do requires
      ## descrevem o valor de antes da atribuição)
      let (mt, _, mok) = updateOf(line)
      if mok:
        for b in branches.mitems:
          if mt notin b.modified: b.modified.add mt
          if mt notin b.modifiedByLabel.getOrDefault(b.label):
            b.modifiedByLabel.mgetOrPut(b.label, @[]).add mt
          b.ctx = withoutMentioning(b.ctx, mt)
        for l in loops.mitems:
          if mt notin l.modified: l.modified.add mt
          l.ctx = withoutMentioning(l.ctx, mt)
        for w in whiles.mitems:
          if mt notin w.modified: w.modified.add mt
          w.ctx = withoutMentioning(w.ctx, mt)
        baseFacts = withoutMentioning(baseFacts, mt,
                                      outsideOnly = true)

    var bi = 0
    while bi < p.body.len:
      let (lineNo, indent, line) = p.body[bi]
      inc bi
      localsDeclared = localsDeclared.filterIt(it.indent <= indent)
      if deadIndent >= 0:
        if indent < deadIndent:
          deadIndent = -1
          deadBlocks = @[]
        elif (line.startsWith("elif ") or line.startsWith("else")) and
             indent notin deadBlocks:
          # else/elif do if vivo dono do ramo do break: vivo
          deadIndent = -1
          deadBlocks = @[]
        else:
          if line.endsWith(":"):
            var di = 0
            while di < line.len and
                  (line[di].isAlphaNumeric or line[di] == '_'):
              inc di
            let dfw = line[0..<di]
            if dfw in ["if", "for", "while"] or
               dfw in UnsupportedStmts:
              deadBlocks.add indent
          continue
      otherBlocks = otherBlocks.filterIt(it < indent)
      if line.startsWith("elif ") or line.startsWith("else"):
        # fecha blocos mais fundos que o else (if/for de dentro do
        # ramo anterior); o if dono do else é o do topo da pilha
        closeContexts(indent, false)
        if branches.len > 0 and branches[^1].indent == indent:
          # else/elif: vale a negação das condições anteriores,
          # junto do contexto dos blocos de fora. O ramo
          # anterior não executou neste caminho: contexto de
          # fora volta ao da entrada do if (fatia 14).
          facts = branches[^1].preFacts
          block:
            let brE = branches[^1]
            for i in 0 ..< min(brE.savedBranchCtx.len,
                               branches.len - 1):
              branches[i].ctx = brE.savedBranchCtx[i]
            for i in 0 ..< min(brE.savedLoopCtx.len, loops.len):
              loops[i].ctx = brE.savedLoopCtx[i]
            for i in 0 ..< min(brE.savedWhileCtx.len, whiles.len):
              whiles[i].ctx = brE.savedWhileCtx[i]
            baseFacts = brE.savedBaseFacts
          let negs = branches[^1].conds.mapIt("not (" & it & ")")
          if line.startsWith("elif "):
            let cond = line[5..^1].strip(chars = {':', ' '})
            inBranchNow = false
            emitLine(lineNo, cond, baseFacts & facts & loopCtxAll() &
                     branchCtxOuter() & whileCtxAll() & negs, false)
            branches[^1].ctx = negs & @[cond]
            branches[^1].conds.add cond
            branches[^1].label = "elif"
          else:
            branches[^1].ctx = negs
            branches[^1].label = "else"
            branches[^1].hasElse = true
          continue
      # qualquer outra linha fecha os blocos abertos na mesma
      # indentação ou mais fundo (irmão anterior, bloco encerrado);
      # os de fora, com indentação menor, continuam valendo
      closeContexts(indent, true)
      if line.startsWith("for "):
        # for i in 0 ..< a.len:   |   for i in 0 .. a.len-1:
        # a linha do for também é conferida (conta/acesso no limite)
        inBranchNow = false
        emitLine(lineNo, line, baseFacts & facts & loopCtxAll() &
                 branchCtxAll() & whileCtxAll(), false)
        var ctx: seq[string] = @[]
        var varName = ""
        var elemName = ""
        var elemArray = ""
        let inIdx = line.find(" in ")
        if inIdx >= 0:
          let rest = line[inIdx+4 .. ^1].strip(chars = {':', ' '})
          let varPart = line[4..<inIdx].strip()
          # fatia 13: local com o mesmo nome sombreia o
          # parâmetro; iterar sobre ele não é iterar sobre o
          # parâmetro do contrato
          let restIsParam = rest in p.params and
            rest notin localsDeclared.mapIt(it.name)
          let restIsLit = rest in litByName
          if ',' in varPart:
            # fatia 11: `for i, v in a:` enumerado sobre
            # parâmetro do proc — i é índice de verdade e
            # v é o elemento. Sobre qualquer outra coisa
            # (tabela, local, desestruturação) não gera fato
            # nenhum e o uncheckedParts avisa: lá a primeira
            # variável pode não ser índice.
            let nomes = varPart.split(',').mapIt(it.strip())
            let exactPairsParam = builtinPairsSafe and
              ((restIsParam and rest in p.pairsParams) or restIsLit) and
              not p.params.anyIt(pairsName(it) == "pairs") and
              not localsDeclared.anyIt(pairsName(it.name) == "pairs" or
                (pairsName(it.name) == pairsName(rest) and
                 not restIsLit))
            if nomes.len == 2 and exactPairsParam and
               nomes.allIt(it.len > 0 and
                 it.allCharsInSet(Letters + Digits + {'_'})):
              varName = nomes[0]
              elemName = nomes[1]
              elemArray = rest
              ctx.add varName & " >= 0"
              ctx.add varName & " < " & rest & ".len"
              ctx.add elemName & " == " & rest & "[" & varName & "]"
          else:
            varName = varPart
            let rangeOp = rangeOpAtTopLevel(rest)
            if rangeOp >= 0 and rest.continuesWith("..<", rangeOp):
              ctx.add varName & " >= " & rest[0..<rangeOp].strip()
              ctx.add varName & " < " & rest[rangeOp + 3..^1].strip()
            elif rangeOp >= 0:
              ctx.add varName & " >= " & rest[0..<rangeOp].strip()
              ctx.add varName & " <= " & rest[rangeOp + 2..^1].strip()
            elif (restIsParam or
                  (restIsLit and builtinPairsSafe and
                   not p.params.anyIt(pairsName(it) == "pairs") and
                   not localsDeclared.anyIt(
                     pairsName(it.name) == "pairs"))) and
                 varPart.len > 0 and
                 varPart.allCharsInSet(
                   Letters + Digits + {'_'}):
              # fatia 13: `for v in a:` só elemento, com `a`
              # parâmetro do proc. Não há índice para limitar;
              # o que vale no corpo é a faixa esquemática do
              # elemento (derivada abaixo) — sem faixa, a
              # obrigação de overflow de `v + 1` refuta, como
              # no enumerado. Sobre não-parâmetro ou com
              # desestruturação não gera fato e o
              # uncheckedParts avisa.
              elemName = varPart
              elemArray = rest
        if elemName.len > 0:
          # fatia 15b: faixa real dos valores do literal vale
          # para o elemento corrente (citando o vetor, para
          # atribuição a v apagar o fato no trackUpdate)
          if elemArray in litByName and
             litByName[elemArray].values.len > 0:
            let vals = litByName[elemArray].values
            var mn = vals[0]; var mx = vals[0]
            for v in vals:
              if parseBiggestInt(v) < parseBiggestInt(mn): mn = v
              if parseBiggestInt(v) > parseBiggestInt(mx): mx = v
            ctx.add "((" & elemName & " >= " & mn & " and " &
                    elemName & " <= " & mx & ") and (" &
                    elemArray & ".len >= 0))"
          # faixa esquemática do requires vale para o elemento
          # corrente; a do assume anterior ao loop também, mas
          # lá nome ligado (local/iterador de fora) é elemento
          # específico e não transfere
          for f in elemRangeFacts(baseFacts, elemArray, elemName,
                                  p.params, false):
            if f notin ctx: ctx.add f
          var bannedAssume = p.params &
            localsDeclared.mapIt(it.name)
          for l in loops:
            bannedAssume.add l.varName
            bannedAssume.add l.elemVar
          for f in elemRangeFacts(facts, elemArray, elemName,
                                  bannedAssume, true):
            if f notin ctx: ctx.add f
        # escopo do PR #4: um for pode rodar zero ou várias voltas.
        # Fato sobre variável que o corpo muda não vale na entrada
        # de outra volta nem depois do loop; escrita em result no
        # corpo invalida o valor de antes (caminho de zero voltas
        # continua conferido, sem inventar caminho do loop).
        var bodyModified: seq[string] = @[]
        var scan = bi
        while scan < p.body.len and p.body[scan].indent > indent:
          let (t, _, okU) = updateOf(p.body[scan].text)
          if okU and t notin bodyModified: bodyModified.add t
          inc scan
        for m in bodyModified:
          facts.dropFactsAbout(m)
          if m == "result" or mentionsVar(resultExpr, m):
            resultExpr = ""
        if varName.len > 0: facts.dropFactsAbout(varName)
        if elemName.len > 0: facts.dropFactsAbout(elemName)
        if "result" in bodyModified:
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
          fallthroughCtx = @[]
        # fatia 12: contexto de fora (if/for/while/requires) que
        # fala de variável mudada no corpo não vale nas voltas
        # seguintes nem depois do for
        let (savedBranch, savedLoop, savedWhile) = snapshotCtx()
        let savedBase = baseFacts
        filterOuterCtx(bodyModified)
        # limite do próprio for falando de variável mudada no
        # corpo (`i < n` com `n` atribuído lá dentro) não vale
        # na volta seguinte; o iterador é religado a cada volta,
        # então pedaço só sobre ele fica
        for m in bodyModified:
          if m != varName and m != elemName:
            ctx = withoutMentioning(ctx, m)
        loops.add LoopState(indent: indent, varName: varName,
                            elemVar: elemName,
                            elemArray: elemArray,
                            ctx: ctx, modified: bodyModified,
                            savedFacts: facts,
                            savedResultExpr: resultExpr,
                            savedBranchCtx: savedBranch,
                            savedLoopCtx: savedLoop,
                            savedWhileCtx: savedWhile,
                            savedBaseFacts: savedBase)
        continue
      if line.startsWith("while "):
        # while cond:  +  {.invariant: expr.} na 1ª linha do bloco
        # (ou na própria linha do while). Fatia 12: o while entra
        # na pilha de contexto como if/for — o corpo é lido linha
        # a linha enxergando condição/invariante dele e dos blocos
        # de fora, então while dentro de while e if/for dentro de
        # while conferem de verdade. Fato de fora sobre variável
        # mudada no corpo é apagado na entrada (não vale na volta
        # seguinte) e não volta na saída; o invariante provado é
        # o que restabelece fato depois do loop.
        let (cond, invOnLine) = parseWhileLine(line)
        var blockLines: seq[BodyLine] = @[]
        var scanW = bi
        while scanW < p.body.len and p.body[scanW].indent > indent:
          blockLines.add p.body[scanW]; inc scanW
        var invariant = invOnLine
        if invariant.len == 0:
          invariant = invariantOfBody(blockLines)
        let modified = modifiedIn(blockLines)
        var stableFacts = facts
        for m in modified: stableFacts.dropFactsAbout(m)
        var outerCtx = loopCtxAll() & branchCtxAll() & whileCtxAll()
        for m in modified:
          outerCtx = withoutMentioning(outerCtx, m)
        var baseFiltered = baseFacts
        for m in modified:
          baseFiltered = withoutMentioning(baseFiltered, m,
                                           outsideOnly = true)
        if invariant.len > 0:
          # 1) invariante vale na entrada (com os fatos de antes e
          # o contexto de fora inteiro: na entrada ele ainda vale)
          result.add Obligation(
            desc: "linha " & $lineNo & ": invariante vale na entrada" &
                  " do while",
            context: baseFacts & facts & loopCtxAll() &
                     branchCtxAll() & whileCtxAll(),
            goal: invariant)
          # 2) invariante se mantém, um caminho por ramo do corpo
          # (fatia 12): if dentro gera caminho por ramo, loop
          # aninhado vira havoc + invariante dele. Substituir o
          # invariante pelos valores finais de cada caminho de
          # uma vez só preserva o `peso[i]` já inserido quando o
          # `inc i` vem depois (fatia 5).
          let paths = processMaint(
            blockLines,
            @[MaintPath(subs: initTable[string, string]())],
            byName, p.name, modified, maintCounter)
          let maintPaths = paths.filterIt(not it.returned)
          for pi, path in maintPaths:
            result.add Obligation(
              desc: "linha " & $lineNo &
                    ": invariante se mantém no while" &
                    (if maintPaths.len > 1:
                       " [caminho " & $(pi + 1) & "]" else: ""),
              context: baseFiltered & stableFacts & outerCtx &
                       @[invariant, cond] & path.facts,
              goal: substitute(invariant, path.subs))
        # 3) a condição é lida a cada volta: acesso/conta nela
        # confere com o contexto estável da volta (invariante +
        # fatos que sobrevivem ao corpo), não com o da entrada
        inBranchNow = false
        var condCtx = baseFiltered & stableFacts & outerCtx
        if invariant.len > 0: condCtx.add invariant
        emitLine(lineNo, cond, condCtx, false)
        # result mudado no corpo: atribuição simples fora de for
        # vira caminho de ensures registrado e o valor de antes
        # continua valendo no caminho de zero voltas; qualquer
        # outra escrita (inc/+=, atribuição dentro de for ou de
        # construção fora do subset) invalida o valor de antes
        var unrecordedResult = false
        var nestStack: seq[tuple[indent: int, kind: string]] = @[]
        for bl in blockLines:
          let isElseElif = bl.text.startsWith("elif ") or
                           bl.text.startsWith("else")
          while nestStack.len > 0 and
                (nestStack[^1].indent > bl.indent or
                 (nestStack[^1].indent == bl.indent and
                  not isElseElif)):
            discard nestStack.pop()
          let (rt, _, rokU) = updateOf(bl.text)
          if rokU and rt == "result":
            let (_, _, isPlainAssign) = parseAssignment(bl.text)
            var inForOrOther = false
            for ns in nestStack:
              if ns.kind notin ["if", "while"]:
                inForOrOther = true
            if not isPlainAssign or inForOrOther:
              unrecordedResult = true
          var fw = ""
          var fi = 0
          while fi < bl.text.len and
                (bl.text[fi].isAlphaNumeric or bl.text[fi] == '_'):
            inc fi
          fw = bl.text[0..<fi]
          if fw in ["if", "for", "while"] or
             fw in UnsupportedStmts:
            if not isElseElif:
              nestStack.add (bl.indent, fw)
        var keepResultExpr = not unrecordedResult
        for m in modified:
          if mentionsVar(resultExpr, m): keepResultExpr = false
        if unrecordedResult:
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
          fallthroughCtx = @[]
        let (savedBranch, savedLoop, savedWhile) = snapshotCtx()
        let savedBase = baseFacts
        let savedFactsW = facts
        let savedResultW = resultExpr
        filterOuterCtx(modified)
        facts = stableFacts
        if not keepResultExpr: resultExpr = ""
        var whileCtx = @[cond]
        if invariant.len > 0: whileCtx.add invariant
        whiles.add WhileState(indent: indent, cond: cond,
                              invariant: invariant, ctx: whileCtx,
                              modified: modified,
                              savedFacts: savedFactsW,
                              savedResultExpr: savedResultW,
                              keepResultExpr: keepResultExpr,
                              savedBranchCtx: savedBranch,
                              savedLoopCtx: savedLoop,
                              savedWhileCtx: savedWhile,
                              savedBaseFacts: savedBase)
        continue
      if line.startsWith("if "):
        let cond = line[3..^1].strip(chars = {':', ' '})
        # acesso na condição confere índice (fatia 9), com o
        # contexto dos blocos de fora junto (fatia 10)
        inBranchNow = false
        emitLine(lineNo, cond, baseFacts & facts & loopCtxAll() &
                 branchCtxAll() & whileCtxAll(), false)
        let (sbCtx, slCtx, swCtx) = snapshotCtx()
        branches.add BranchState(indent: indent, conds: @[cond],
          label: "if", preFacts: facts, modified: @[], assign: @[],
          hasElse: false, returned: @[], exited: @[],
          loopsAtEntry: loops.len + whiles.len,
          modifiedByLabel: initTable[string, seq[string]](),
          savedBranchCtx: sbCtx, savedLoopCtx: slCtx,
          savedWhileCtx: swCtx, savedBaseFacts: baseFacts,
          ctx: @[cond])
        continue
      inBranchNow = branches.len > 0
      if line.startsWith("{.invariant:"):
        # já lida na entrada do while dono dela (fatia 12); fora
        # do corpo direto de um while ela não vira fato — o
        # uncheckedParts avisa essa posição
        continue
      if line.startsWith("{.assume:"):
        # fato assumido daqui pra frente (ex.: faixa dos elementos
        # dentro do loop). Quem escreve assume assume o risco: a
        # prova vale se o fato for verdade. Fatia 13: cada pedaço
        # é guardado marcado (`((pedaço) and true)`) para a faixa
        # esquemática poder ser reconhecida como vinda de assume
        # — e só dela — ao transferir para o elemento corrente.
        let assumed = extractPragma(line, "assume")
        if assumed.len > 0:
          for piece in splitAndPieces(assumed):
            let p = piece.strip()
            if p.len > 0: facts.add "((" & p & ") and true)"
          # assume dentro de for de elemento/enumerado: a faixa
          # esquemática vale para o elemento corrente, salvo se
          # ele ou o vetor já foram atribuídos neste loop (aí
          # `v` não é mais o elemento de `a` e restabelecer a
          # faixa provaria coisa falsa)
          for l in loops:
            if l.elemVar.len == 0: continue
            if l.elemVar in l.modified or
               l.elemArray in l.modified: continue
            var bannedAssume = p.params &
              localsDeclared.mapIt(it.name)
            for l2 in loops:
              bannedAssume.add l2.varName
              bannedAssume.add l2.elemVar
            for f in elemRangeFacts(@[assumed], l.elemArray,
                                    l.elemVar, bannedAssume,
                                    false):
              if f notin facts: facts.add f
        continue
      if line == "break" or line == "continue" or
         line.startsWith("break ") or line.startsWith("continue "):
        # fatia 14: break/continue sem rótulo dentro de loop.
        # A manutenção do invariante (processMaint) já encerra
        # o caminho no ponto do break/continue com obrigação
        # de o invariante valer ali; aqui entram a guarda
        # (ramo que sai não alcança depois do if), o caminho
        # de ensures da saída por break e o código morto.
        # Fora de loop, com rótulo ou dentro de construção
        # não modelada, o uncheckedParts avisa (exit 3) e
        # nada aqui marca guarda.
        let plain = line == "break" or line == "continue"
        let inLoop = loops.len + whiles.len > 0
        var inOther = false
        for ob in otherBlocks:
          let loopIndent = max(
            if loops.len > 0: loops[^1].indent else: -1,
            if whiles.len > 0: whiles[^1].indent else: -1)
          if ob > loopIndent: inOther = true
        if plain and inLoop and not inOther:
          if branches.len > 0 and
             loops.len + whiles.len ==
               branches[^1].loopsAtEntry and
             branches[^1].label notin branches[^1].exited:
            # break/continue direto no ramo (sem loop novo
            # entre o if e ele): quem chega depois do if, na
            # mesma volta, não tomou este ramo. Break dentro
            # de for/while interno só sai daquele loop e não
            # marca o ramo de fora.
            var otherDeeper = false
            for ob in otherBlocks:
              if ob > branches[^1].indent: otherDeeper = true
            if not otherDeeper:
              branches[^1].exited.add branches[^1].label
          if line == "break" and resultExpr.len > 0 and
             findCalls(resultExpr, byName, p.name).len == 0:
            # caminho de saída por break no ensures, com o
            # contexto do ponto do break (condição do if,
            # invariante) — separado do caminho de zero voltas
            # e do de saída normal, que seguem no fallthrough.
            # Só quando result não foi mudado dentro de bloco
            # aberto: aí o valor corrente é o resultExpr e a
            # atribuição dentro do loop já virou caminho
            # próprio com o contexto dela.
            var resultTouched = false
            for b in branches:
              if "result" in b.modified: resultTouched = true
            for l in loops:
              if "result" in l.modified: resultTouched = true
            for w in whiles:
              if "result" in w.modified: resultTouched = true
            if not resultTouched:
              ensuresPaths.add ("break", "break", resultExpr,
                                baseFacts & facts &
                                branchCtxAll() & loopCtxAll() &
                                whileCtxAll())
        deadIndent = indent
        deadBlocks = @[]
        continue
      if line.startsWith("return "):
        let expr = line[7..^1].strip()
        if inBranchNow or loops.len > 0 or whiles.len > 0:
          let lbl = if branches.len > 0: branches[^1].label
                    elif whiles.len > 0: "while"
                    else: "for"
          ensuresPaths.add ("return", lbl, expr,
                            baseFacts & facts & branchCtxAll() &
                            loopCtxAll() & whileCtxAll())
          if branches.len > 0 and not loopBetweenCurrentBranch() and
             branches[^1].label notin branches[^1].returned:
            branches[^1].returned.add branches[^1].label
        else:
          resultExpr = expr
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
        emitLine(lineNo, line, baseFacts & facts & loopCtxAll() &
                 branchCtxAll() & whileCtxAll(), true)
        continue
      # fatia 15b: declaração do local literal elegível vira
      # fato (comprimento + faixa esquemática), sem obrigação
      # da linha em si e sem igualdade falsa com o literal
      block:
        var isLitDecl = false
        for lit in lits:
          if lit.lineNo == lineNo:
            isLitDecl = true
            for f in litLocalFacts(lit):
              if f notin facts: facts.add f
            localsDeclared.add (lit.name, indent)
        if isLitDecl: continue
      let (aTarget, aRhs, aOk) = parseAssignment(line)
      # result dentro de for não vira caminho próprio: a entrada
      # do loop já invalidou o valor de antes e o caminho que
      # sobra (zero voltas / valor desconhecido) é conferido no
      # fim — conservador, nunca prova errado (PR #4). Dentro de
      # while (fatia 12) vira caminho próprio com o contexto da
      # volta, e o valor de antes segue valendo no caminho de
      # zero voltas (restaurado no fechamento do while).
      if loops.len == 0 and aOk and aTarget == "result":
        if inBranchNow and not loopBetweenCurrentBranch():
          branches[^1].assign = branches[^1].assign.filterIt(
            it.label != branches[^1].label)
          branches[^1].assign.add ("assign", branches[^1].label,
            aRhs, baseFacts & facts & branchCtxAll() &
            loopCtxAll() & whileCtxAll())
        elif whiles.len > 0:
          ensuresPaths.add ("assign", "while", aRhs,
                            baseFacts & facts & branchCtxAll() &
                            loopCtxAll() & whileCtxAll())
        else:
          ensuresPaths = ensuresPaths.filterIt(it.kind == "return")
          branchCovered = false
      block:
        var oi = 0
        while oi < line.len and
              (line[oi].isAlphaNumeric or line[oi] == '_'):
          inc oi
        if line[0..<oi] in UnsupportedStmts and line.endsWith(":"):
          otherBlocks.add indent
      emitLine(lineNo, line, baseFacts & facts & loopCtxAll() &
               branchCtxAll() & whileCtxAll(), true)
      trackUpdate(line)
      # fatia 13: registra local declarado (let/var) para o
      # sombreamento de parâmetro ser reconhecido depois
      for kw in ["let ", "var "]:
        if line.startsWith(kw):
          let restDecl = line[kw.len..^1].strip()
          var di = 0
          while di < restDecl.len and
                (restDecl[di].isAlphaNumeric or
                 restDecl[di] == '_'):
            inc di
          if di > 0:
            localsDeclared.add (restDecl[0..<di], indent)
          break
    closeContexts(-1, true)

    # FATIA 2+3: ensures gera obrigação no retorno — uma por caminho
    # quando há if/else devolvendo/atribuindo valores diferentes
    if p.ensures.len > 0:
      for pa in ensuresPaths:
        # pa.ctx já traz o baseFacts do ponto do caminho (fatia
        # 12: o requires pode ter perdido pedaço depois dele)
        var ctx = pa.ctx
        if findCalls(pa.expr, byName, p.name).len == 0:
          ctx.add "result == (" & pa.expr & ")"
        result.add Obligation(
          desc: "retorno de " & p.name & ": ensures (" & p.ensures &
                ") [caminho " & pa.label & "]",
          context: ctx,
          goal: p.ensures)
      if ensuresPaths.len == 0 or not branchCovered:
        var ctx = baseFacts & facts & fallthroughCtx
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

proc wordsIn(s: string): seq[string] =
  var i = 0
  while i < s.len:
    if s[i].isAlphaAscii or s[i] == '_':
      var j = i
      while j < s.len and (s[j].isAlphaNumeric or s[j] == '_'): inc j
      result.add s[i..<j]; i = j
    else: inc i

const UnsupportedWords = ["shl", "shr", "xor", "notin", "is", "of", "as",
  "ref", "ptr", "nil", "new", "sizeof", "typeof", "high", "low", "addr",
  "cast"]
# tipos fora do subset (float/string/bool/...) são avisados na
# declaração (parâmetro, retorno, let/var), não de novo aqui
const AllowedTypes = ["int", "openArray[int]", "seq[int]"]

proc hiddenCallArgOperation(arg: string): bool =
  ## A conta pode estar depois de outra chamada, quando
  ## arithObligations não reconhece o operando. Aqui só precisamos
  ## detectar sintaticamente risco de perda de cobertura, não prová-lo.
  if findAccesses(arg).len > 0: return true
  let toks = arithTokens(arg)
  # Um único literal assinado não é uma conta dinâmica.
  if toks.len == 2 and toks[0].text in ["+", "-"] and toks[1].isNum:
    return false
  for tok in toks:
    if tok.text in ["+", "-", "*", "div", "mod"]:
      return true

proc uncheckedParts*(src: string): seq[string] =
  ## lista do que o verificador não conferiu, "linha N: motivo".
  ## Vazia = o arquivo inteiro está dentro do subset conferido.
  let procs = parseProcs(src)
  let builtinPairsSafe = pairsBuiltinScopeSafe(src)
  let builtinLiteralSafe = literalBuiltinScopeSafe(src)
  var known = initHashSet[string]()
  var byName = initTable[string, ProcInfo]()
  for p in procs:
    known.incl p.name
    byName[p.name] = p
  # fatia 15b: locais literais elegíveis por proc (nome único;
  # proc sobrecarregado com mesmo nome não entra)
  var litsByProc = initTable[string, seq[LitLocal]]()
  for p in procs:
    if builtinLiteralSafe and procs.countIt(it.name == p.name) == 1:
      litsByProc[p.name] = literalLocals(p, known)
  var litActive = initTable[string, LitLocal]()

  type Block = tuple[indent: int, kind: string, elifs: int]
  var stack: seq[Block] = @[]
  var mode = "none"          # none | proc | other (bloco de topo)
  var elemRanges: seq[tuple[access: string, depth: int]] = @[]
  var prevBodyCode = ""
  var procBodyLines = 0
  var procSigLine = 0
  var procName = ""
  # fatia 13: locais declarados (nome + indentação), para
  # local sombreando parâmetro não passar por parâmetro
  var localsU: seq[tuple[name: string, indent: int]] = @[]

  template warn(lineNo: int, motivo, trecho: string) =
    var t = trecho.strip()
    if t.len > 72: t = t[0..<72] & "..."
    result.add "linha " & $lineNo & ": " & motivo &
               (if t.len > 0: " — " & t else: "")

  template scanExpr(lineNo: int, code, trecho: string,
                    inSignature: bool) =
    ## operadores, campos, float e chamadas fora do subset numa linha
    # Substituir uma chamada com ensures pelo valor de retorno pode
    # ocultar acesso/conta no argumento. Enquanto o verificador não
    # verifica a avaliação completa desses argumentos, não declara
    # cobertura total da linha. Isto é aviso conservador, não prova.
    if not inSignature:
      for call in findCalls(code, byName, procName):
        if byName[call.name].ensures.len > 0:
          if call.args.anyIt(hiddenCallArgOperation(it)):
            warn(lineNo, "argumento com acesso/conta em chamada com " &
                 "ensures não é conferido integralmente", trecho)
            break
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
          elif name in ["pairs", "mpairs", "items"] and
               code.strip().startsWith("for "):
            # iterador na linha do for: quem avisa forma não
            # coberta é a conferência do próprio for (fatia 15:
            # só pairs(a) sobre parâmetro entra; o resto avisa
            # uma vez, sem duplicar como chamada desconhecida)
            discard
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
            if name in litActive and
               litActive[name].values.len > 0:
              ranged = true  # faixa real do literal (fatia 15b)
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
      localsU = @[]; litActive.clear()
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
    localsU = localsU.filterIt(it.indent <= indent)
    let fw = firstWord(line)
    let isElseElif = fw in ["elif", "else"]
    if isElseElif:
      # else/elif fecha os blocos mais fundos; o dono é o if do topo
      while stack.len > 0 and stack[^1].indent > indent:
        discard stack.pop()
    else:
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

    if fw in ["break", "continue"]:
      # fatia 14: sem rótulo e com só `if` entre ele e o
      # while/for mais interno, entra na prova. Fora de loop,
      # com rótulo ou dentro de construção não modelada
      # (block/case/try: lá o break sai daquela construção,
      # não necessariamente do loop) continua avisado.
      if line != fw:
        warn(lineNo, "`" & fw & "` com rótulo fora do subset, " &
             "não conferido", trecho)
      else:
        var inLoop = false
        for bi in countdown(stack.len - 1, 0):
          if stack[bi].kind == "if":
            continue
          if stack[bi].kind in ["for", "while"]:
            inLoop = true
          break
        if not inLoop:
          warn(lineNo, "`" & fw & "` fora de loop ou dentro " &
               "de construção não modelada, não conferido",
               trecho)
      continue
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
        # fatia 12: invariante só é lido no corpo direto de um
        # while; dentro de if/for ou solto no proc ele não vira
        # fato nenhum, então avisa em vez de passar em silêncio
        if stack.len == 0 or stack[^1].kind != "while":
          warn(lineNo, "`invariant` fora do corpo direto de um " &
               "`while` não é conferido", trecho)
        for (arr, ix) in findAccesses(
            extractPragma(line, "invariant")):
          elemRanges.add (arr & "[" & ix & "]", stack.len)
      else:
        warn(lineNo, "pragma fora do subset, ignorado", trecho)
      scanExpr(lineNo, code, trecho, false)
      continue
    if fw == "for":
      # fatia 12: for dentro de while confere com o contexto do
      # loop de fora (condição/invariante), sem aviso
      let inIdx = line.find(" in ")
      var okFor = false
      if inIdx >= 0:
        let varPart = line[4..<inIdx].strip()
        let rest = line[inIdx + 4..^1]
        let alvo = rest.strip(chars = {':', ' '})
        # fatia 13: local com o mesmo nome sombreia o parâmetro
        let alvoIsParam = procName in byName and
          alvo in byName[procName].params and
          alvo notin localsU.mapIt(it.name)
        let alvoIsLit = alvo in litActive
        if ',' notin varPart:
          okFor = rangeOpAtTopLevel(rest) >= 0 or
            # fatia 13: `for v in a:` só elemento, com `a`
            # parâmetro do proc (a faixa esquemática do
            # requires/assume vale para `v`). Sobre
            # não-parâmetro continua avisado.
            (varPart.len > 0 and
             varPart.allCharsInSet(Letters + Digits + {'_'}) and
             (alvoIsParam or (alvoIsLit and builtinPairsSafe and
              procName in byName and
              not byName[procName].params.anyIt(
                pairsName(it) == "pairs") and
              not localsU.anyIt(pairsName(it.name) == "pairs"))))
        else:
          # fatia 11: enumerado `for i, v in a:` só entra
          # quando `a` é parâmetro do proc (no subset,
          # openArray/seq de int: i é índice, v é a[i]).
          # Tabela/local/desestruturação continua avisado.
          # Fatia 15: `for (i, v) in pairs(a):` e
          # `for i, v in pairs(a):` com `a` parâmetro (não
          # sombreado por local) são o mesmo enumerado.
          # pairs sobre local/tabela/expressão, mpairs,
          # items com tupla e tupla de 3 continuam avisados;
          # `for` sobre local segue NÃO CONFERIDO.
          let nomes = varPart.split(',')
          let pf = parsePairsFor(line)
          let pfIsParam = pf.ok and builtinPairsSafe and
            procName in byName and
            (pf.arr in byName[procName].pairsParams or
             pf.arr in litActive) and
            not byName[procName].params.anyIt(pairsName(it) == "pairs") and
            not localsU.anyIt(pairsName(it.name) == "pairs" or
              (pairsName(it.name) == pairsName(pf.arr) and
               pf.arr notin litActive))
          let implicitPairsSafe = builtinPairsSafe and
            ((alvoIsParam and alvo in byName[procName].pairsParams) or
             alvoIsLit) and
            not byName[procName].params.anyIt(pairsName(it) == "pairs") and
            not localsU.anyIt(pairsName(it.name) == "pairs" or
              (pairsName(it.name) == pairsName(alvo) and
               not alvoIsLit))
          okFor = (nomes.len == 2 and
            nomes.allIt(it.strip().len > 0 and
              it.strip().allCharsInSet(
                Letters + Digits + {'_'})) and
            implicitPairsSafe) or pfIsParam
      if not okFor:
        warn(lineNo, "`for` fora do formato conferido " &
             "(`for i in A ..< B:`, `for i, v in a:`, " &
             "`for v in a:` ou `for (i, v) in pairs(a):` " &
             "com `a` parâmetro): elemento/índice do loop " &
             "não é garantido", trecho)
      if inIdx >= 0:
        var names = line[4..<inIdx].strip()
        if names.startsWith("(") and names.endsWith(")"):
          names = names[1..^2]
        for n in names.split(','):
          let nm = n.strip()
          if nm.len > 0 and nm.allCharsInSet(Letters + Digits + {'_'}):
            localsU.add (nm, indent + 1)
      stack.add (indent, "for", 0)
    elif fw == "while":
      # fatia 12: while dentro de while/if/for enxerga o
      # contexto de fora, sem aviso
      if "invariant:" in line:
        for (arr, ix) in findAccesses(
            extractPragma(line, "invariant")):
          elemRanges.add (arr & "[" & ix & "]", stack.len + 1)
      stack.add (indent, "while", 0)
      for (arr, ix) in findAccesses(line):
        elemRanges.add (arr & "[" & ix & "]", stack.len)
    elif fw == "if":
      # fatia 12: if dentro de if/for/while enxerga o contexto
      # de fora, sem aviso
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
    var skipScan = false
    if fw in ["let", "var", "const"]:
      let rest = line[fw.len..^1].strip()
      # fatia 13: registra o local declarado (sombreamento)
      let declName = firstWord(rest)
      if declName.len > 0:
        localsU.add (declName, indent)
      if rest.startsWith("(") or
         (',' in rest.split('=')[0] and ':' notin rest.split('=')[0]):
        warn(lineNo, "declaração múltipla/desestruturação fora " &
             "do subset, não conferida", trecho)
      # fatia 15b: literal elegível entra sem aviso; literal
      # fora do escopo estreito avisa uma vez, aqui
      let (litName, _, litOk) = parseLitLocalDecl(line)
      if litOk:
        var eligibleLit: LitLocal
        var foundLit = false
        for lit in litsByProc.getOrDefault(procName):
          if lit.lineNo == lineNo:
            eligibleLit = lit; foundLit = true
        if foundLit:
          litActive[eligibleLit.name] = eligibleLit
        else:
          warn(lineNo, "local literal `" & litName & "` fora do " &
               "escopo estreito (origem/uso/sombra não modelados), " &
               "não conferido", trecho)
        skipScan = true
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
    if not skipScan:
      scanExpr(lineNo, code, trecho, false)
      scanVectorOverflow(lineNo, code, trecho)
  if mode == "proc" and procBodyLines == 0:
    warn(procSigLine, "proc `" & procName & "` sem corpo analisado",
         "")


# ---------- fatia 16: diagnóstico opt-in (sem semântica nova) ----------
# Só classifica, com código estável, os avisos que uncheckedParts
# já produziu. Não gera obrigação, fato nem aviso novo, não muda
# texto/exit code da saída padrão e não recomenda alterar código
# para obter prova. Código específico só quando o texto do aviso
# (ou o gate de literal) realmente sabe a causa; em dúvida,
# origem-uso-ambiguo, sem inventar causa.

type UncheckedDiagnostic* = object
  code*: string         # código estável do motivo
  explanation*: string  # explicação curta, sem recomendação
  unchecked*: string    # item original de uncheckedParts, intacto

proc diagnosticFor(builtinLiteralSafe: bool, item: string): UncheckedDiagnostic =
  result.unchecked = item
  let motivo = block:
    let colon = item.find(": ")
    let full = if colon >= 0: item[colon + 2..^1] else: item
    let excerpt = full.find(" — ")
    if excerpt >= 0: full[0..<excerpt] else: full
  template setDiag(c, e: string) =
    result.code = c; result.explanation = e; return
  if motivo.startsWith("local literal "):
    if not builtinLiteralSafe:
      setDiag("origem-ambigua",
        "o módulo tem import, declaração de topo ou nome que pode " &
        "sombrear tipo/operador do literal; o verificador textual " &
        "não resolve nomes, então não atribui fatos ao literal")
    setDiag("origem-uso-ambiguo",
      "o local literal ficou fora do escopo estreito e a causa " &
      "exata (origem, uso ou sombra) não é distinguida aqui")
  if motivo.startsWith("tipo de parâmetro") or
     motivo.startsWith("tipo de retorno") or
     motivo.startsWith("tipo declarado"):
    setDiag("tipo-fora-do-subset",
      "o tipo indicado não faz parte dos tipos modelados " &
      "nesta posição do subset")
  if motivo.startsWith("escrita em vetor/campo"):
    setDiag("mutacao-nao-modelada",
      "o verificador não modela memória nem escrita em elemento/campo")
  if motivo.startsWith("chamada a "):
    setDiag("chamada-sem-contrato",
      "a chamada não tem contrato conhecido neste arquivo; retorno " &
      "e efeitos ficam fora da prova")
  if motivo.startsWith("conta com valor vindo de chamada"):
    setDiag("chamada-sem-ensures-utilizavel",
      "sem ensures utilizável como faixa, o valor da chamada não " &
      "entra na prova de overflow")
  if motivo.startsWith("argumento com acesso/conta"):
    setDiag("argumento-nao-conferido",
      "acesso/conta dentro de argumento de chamada com ensures não " &
      "é avaliado integralmente pelo subset")
  if motivo.startsWith("overflow de "):
    setDiag("sem-faixa-de-elemento",
      "sem faixa do elemento escrita no requires/assume, o " &
      "overflow desse acesso não gera obrigação")
  if motivo.startsWith("número float") or motivo.startsWith("divisão com"):
    setDiag("float-fora-do-subset",
      "float não é modelado; inteiro conferido é div/mod")
  if motivo.startsWith("operador "):
    setDiag("operador-fora-do-subset",
      "esse operador não faz parte do subset conferido")
  if motivo.startsWith("acesso a campo"):
    setDiag("campo-fora-do-subset",
      "campo/método de objeto não é modelado")
  if motivo.startsWith("índice aninhado"):
    setDiag("indice-aninhado",
      "o acesso interno de índice aninhado não ganha obrigação")
  if motivo.startsWith("código de topo"):
    setDiag("codigo-de-topo",
      "só corpo de proc/func é analisado")
  if motivo.startsWith("proc genérico"):
    setDiag("generico-fora-do-subset",
      "genérico não é modelado pelo subset textual")
  if motivo.startsWith("pragma ") or
     motivo.startsWith("pragma fora"):
    setDiag("pragma-ignorado",
      "esse pragma não é lido pelo verificador")
  if motivo.startsWith("valor padrão"):
    setDiag("valor-padrao-nao-conferido",
      "valor padrão de parâmetro não entra no contexto")
  if motivo.startsWith("assinatura em várias linhas"):
    setDiag("assinatura-nao-modelada",
      "assinatura fora do formato de uma linha pode não ser lida")
  if "com rótulo" in motivo:
    setDiag("rotulo-nao-modelado",
      "break/continue com rótulo não é modelado")
  if "fora de loop ou dentro de construção" in motivo:
    setDiag("fluxo-nao-modelado",
      "break/continue fora de loop modelado não entra na prova")
  if motivo.startsWith("`invariant` fora"):
    setDiag("invariante-fora-de-posicao",
      "invariant só é lido no corpo direto de um while")
  if motivo.startsWith("`for` fora do formato"):
    setDiag("formato-de-for-nao-modelado",
      "esse formato de for (origem, alvo ou variáveis) não é o " &
      "formato conferido; a causa exata não é distinguida aqui")
  if motivo.startsWith("declaração múltipla"):
    setDiag("desestruturacao-nao-modelada",
      "declaração múltipla/desestruturação não é modelada")
  if motivo.startsWith("expressão em várias linhas"):
    setDiag("expressao-multilinha",
      "continuação de expressão não é conferida como parte da conta")
  if motivo.startsWith("segundo `elif`"):
    setDiag("elif-nao-conferido",
      "só o primeiro elif é conferido por caminho")
  if "sem `if` correspondente" in motivo:
    setDiag("fluxo-nao-modelado",
      "elif/else sem if correspondente no subset")
  if "alvo que não é variável simples" in motivo:
    setDiag("alvo-nao-simples",
      "inc/dec só é modelado em variável simples")
  if "sem corpo analisado" in motivo:
    setDiag("proc-sem-corpo",
      "proc sem corpo analisado não conferiu nada")
  if "fora do subset, não conferido" in motivo:
    setDiag("construcao-fora-do-subset",
      "essa construção não faz parte do subset conferido")
  setDiag("origem-uso-ambiguo",
    "o item ficou fora da prova e a causa exata não é " &
    "distinguida pelo diagnóstico")

proc classifyDiagnostics(src: string, items: seq[string]): seq[UncheckedDiagnostic] =
  if items.len == 0: return
  let builtinLiteralSafe = literalBuiltinScopeSafe(src)
  for item in items:
    result.add diagnosticFor(builtinLiteralSafe, item)

proc uncheckedDiagnostics*(src: string): seq[UncheckedDiagnostic] =
  ## Diagnóstico opt-in: um item por aviso de uncheckedParts, na
  ## mesma ordem e com o texto original intacto em `unchecked`.
  classifyDiagnostics(src, uncheckedParts(src))

proc groupDiagnostics(items: seq[UncheckedDiagnostic]):
    seq[tuple[code: string, count: int]] =
  for d in items:
    var found = false
    for g in result.mitems:
      if g.code == d.code:
        inc g.count; found = true; break
    if not found:
      result.add (d.code, 1)

proc diagnosticGroups*(src: string):
    seq[tuple[code: string, count: int]] =
  ## Agrupamento pela primeira ocorrência, somente opt-in.
  groupDiagnostics(uncheckedDiagnostics(src))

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
  var diagnostico = false
  for arg in commandLineParams():
    if arg.startsWith("--z3="): z3Path = arg[5..^1]
    elif arg == "--diagnostico": diagnostico = true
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
  if diagnostico:
    # fatia 16: seção opt-in depois da saída padrão intacta;
    # mesmo exit code, nenhuma obrigação/aviso novo
    echo "diagnóstico (opt-in):"
    let diagnostics = classifyDiagnostics(src, unchecked)
    for (code, count) in groupDiagnostics(diagnostics):
      echo "  ", code, ": ", count
    for d in diagnostics:
      echo "  [", d.code, "] ", d.unchecked, " | ", d.explanation
  # 0 = provado inteiro; 1 = refutado; 3 = obrigações ok mas sobrou
  # parte fora do subset sem conferir (fatia 6: nunca sucesso mudo)
  quit(if refuted > 0: 1 elif unchecked.len > 0: 3 else: 0)
