## Testes das fatias 1-10 do drnim-nim.
## Rodar da raiz do projeto:
##   nim c -r --path:src tests/test_drnim_nim.nim
import std/[strutils]
import drnim_nim

var checks = 0
proc check(cond: bool, nome: string) =
  inc checks
  if not cond:
    echo "FALHOU: ", nome
    quit(1)
  echo "ok ", checks, " - ", nome

let z3 = defaultZ3()

# 1) O caso que o DrNim oficial nao provou: b[i] dentro de soma
#    com requires a.len == b.len
let certo = obligations(readFile("examples/certo.nim"))
check(certo.len == 4, "certo gera 4 obrigacoes")
var provadas = 0
var provouB = false
for ob in certo:
  let (ok, _) = checkWithZ3(ob, z3)
  if ok: inc provadas
  if "b[i]" in ob.desc and ok: provouB = true
check(provadas == 4, "certo: 4/4 provadas")
check(provouB, "b[i] provado dentro de soma (o caso do DrNim oficial)")

# 2) Casos errados refutados com contraexemplo
let errado = obligations(readFile("examples/errado.nim"))
check(errado.len == 5, "errado gera 5 obrigacoes")
var refutadas: seq[string] = @[]
for ob in errado:
  let (ok, cex) = checkWithZ3(ob, z3)
  if not ok:
    refutadas.add ob.desc
    check(cex.len > 0, "contraexemplo presente: " & ob.desc)
check(refutadas.len == 3, "errado: 3 refutadas")
check(refutadas.join(" ").contains("contrato de soma"),
      "sem garantia de tamanhos: refutado")
check(refutadas.join(" ").contains("positivo(-3)"),
      "positivo(-3): refutado")
check(refutadas.join(" ").contains("a[a.len]"),
      "a[a.len] (depois do fim): refutado")

# 3) Sem requires, o mesmo b[i] NAO prova (a prova vem do contrato)
let semContrato = obligations("""
proc soma(a, b: openArray[int]) =
  for i in 0 ..< a.len:
    echo b[i]
""")
check(semContrato.len == 1, "sem contrato gera 1 obrigacao")
let (okSem, _) = checkWithZ3(semContrato[0], z3)
check(not okSem, "sem requires, b[i] nao prova")

# 4) Fatia 2: ensures gera obrigação e compõe entre funções
let ensCerto = obligations(readFile("examples/ensures_certo.nim"))
check(ensCerto.len == 3, "ensures certo gera 3 obrigacoes")
var ensProvadas = 0
for ob in ensCerto:
  let (ok, _) = checkWithZ3(ob, z3)
  if ok: inc ensProvadas
check(ensProvadas == 3,
      "ensures: retorno de g, fac(g()) e fac(x) provados")

# ensures falso é refutado no retorno
let ensFalso = obligations("""
proc g(): int {.ensures: result > 0.} =
  result = -5
""")
check(ensFalso.len == 1, "ensures falso gera 1 obrigacao")
let (okFalso, cexFalso) = checkWithZ3(ensFalso[0], z3)
check(not okFalso and cexFalso.len > 0,
      "ensures falso refutado com contraexemplo")

# sem ensures em g, fac(g()) NAO prova (a prova vem da promessa)
let semEnsures = obligations("""
proc g(): int =
  result = 10
proc fac(n: int) {.requires: n > 0.} =
  discard
proc usa() =
  fac(g())
""")
check(semEnsures.len == 1, "sem ensures gera 1 obrigacao")
let (okSemEns, _) = checkWithZ3(semEnsures[0], z3)
check(not okSemEns, "sem ensures, fac(g()) nao prova")

# 5) Fatia 2: while com invariant prova índice seguro no loop
# (fatia 5: o `inc i` gera a 4ª obrigação, overflow do incremento,
# provada porque i < a.len <= high(int))
let whileCerto = obligations(readFile("examples/while_certo.nim"))
check(whileCerto.len == 4, "while certo gera 4 obrigacoes")
var whileProvadas = 0
for ob in whileCerto:
  let (ok, _) = checkWithZ3(ob, z3)
  if ok: inc whileProvadas
check(whileProvadas == 4,
      "while: entrada, manutencao, a[i] e inc i provados")

# sem invariant, o mesmo a[i] NAO prova (falta i >= 0)
let semInv = obligations("""
proc percorre(a: openArray[int]) =
  var i = 0
  while i < a.len:
    echo a[i]
    inc i
""")
check(semInv.len == 2,
      "while sem invariant gera 2 obrigacoes (indice + inc)")
let (okSemInv, _) = checkWithZ3(semInv[0], z3)
check(not okSemInv, "sem invariant, a[i] no while nao prova")

# invariant fraco (nao diz i >= 0): entrada e manutencao provam,
# mas o indice nao
let invFraco = obligations("""
proc percorre(a: openArray[int]) =
  var i = 0
  while i < a.len:
    {.invariant: i <= a.len.}
    echo a[i]
    inc i
""")
check(invFraco.len == 4, "invariant fraco gera 4 obrigacoes")
var refutadasFraco: seq[string] = @[]
for ob in invFraco:
  let (ok, _) = checkWithZ3(ob, z3)
  if not ok: refutadasFraco.add ob.desc
check(refutadasFraco.len == 2 and
      refutadasFraco.join(" ").contains("a[i]") and
      refutadasFraco.join(" ").contains("sem overflow em (i + (1))"),
      "invariant fraco: indice e inc refutam (falta i >= 0)")

# invariant que nao se mantem (i < 3 quebra no inc) e refutado
let invQuebra = obligations("""
proc percorre(a: openArray[int]) =
  var i = 0
  while i < a.len:
    {.invariant: i < 3.}
    echo a[i]
    inc i
""")
var refutadasQuebra: seq[string] = @[]
for ob in invQuebra:
  let (ok, _) = checkWithZ3(ob, z3)
  if not ok: refutadasQuebra.add ob.desc
check(refutadasQuebra.join(" ").contains("se mantém"),
      "invariant que nao se mantem: refutado")

# 6) Fatia 3: divisão segura, overflow com faixa e ensures por caminho
let f3Certo = obligations(readFile("examples/fatia3_certo.nim"))
check(f3Certo.len == 7, "fatia3 certo gera 7 obrigacoes")
var f3Provadas = 0
var provouDiv, provouOverflow, provouElse = false
for ob in f3Certo:
  let (ok, _) = checkWithZ3(ob, z3)
  if ok: inc f3Provadas
  if ok and "divisão segura" in ob.desc: provouDiv = true
  if ok and "sem overflow" in ob.desc: provouOverflow = true
  if ok and "[caminho else]" in ob.desc: provouElse = true
check(f3Provadas == 7, "fatia3 certo: 7/7 provadas")
check(provouDiv, "divisao provada com requires b > 0")
check(provouOverflow, "overflow provado com faixa no requires")
check(provouElse, "ensures provado no caminho else (condicao negada)")

let f3Errado = obligations(readFile("examples/fatia3_errado.nim"))
check(f3Errado.len == 4, "fatia3 errado gera 4 obrigacoes")
var refutadasF3: seq[string] = @[]
for ob in f3Errado:
  let (ok, cex) = checkWithZ3(ob, z3)
  if not ok:
    refutadasF3.add ob.desc
    check(cex.len > 0, "contraexemplo presente: " & ob.desc)
check(refutadasF3.len == 3, "fatia3 errado: 3 refutadas")
let refF3 = refutadasF3.join(" ")
check("divisão segura" in refF3 and "sem overflow" in refF3 and
      "[caminho else]" in refF3,
      "refutados: divisao sem requires, overflow sem faixa, else errado")

# mod sem requires tambem nao prova
let modSem = obligations("""
proc resto(a, b: int): int =
  result = a mod b
""")
check(modSem.len == 1 and not checkWithZ3(modSem[0], z3).proved,
      "sem requires, a mod b nao prova (divisor pode ser zero)")

# multiplicacao: com faixa prova, sem faixa refuta
let mulFaixa = obligations("""
proc produto(a, b: int) {.requires: a >= -1000000 and a <= 1000000 and b >= -1000000 and b <= 1000000.} =
  result = a * b
""")
check(mulFaixa.len == 1 and checkWithZ3(mulFaixa[0], z3).proved,
      "overflow de a * b provado com faixa no requires")
let mulSem = obligations("""
proc produto(a, b: int): int =
  result = a * b
""")
check(mulSem.len == 1 and not checkWithZ3(mulSem[0], z3).proved,
      "sem faixa, overflow de a * b nao prova")
let subSem = obligations("""
proc diferenca(a, b: int): int =
  result = a - b
""")
check(subSem.len == 1 and not checkWithZ3(subSem[0], z3).proved,
      "sem faixa, overflow de a - b nao prova")

# ensures por caminho com atribuicao a result nos dois ramos
let assignCaminhos = obligations("""
proc absoluto(n: int) {.requires: n >= -1000000 and n <= 1000000, ensures: result >= 0.} =
  if n >= 0:
    result = n
  else:
    result = -n
""")
var assignProvadas = 0
for ob in assignCaminhos:
  if checkWithZ3(ob, z3).proved: inc assignProvadas
check(assignCaminhos.len == 3 and assignProvadas == 3,
      "ensures por caminho com result = nos dois ramos: 3/3")

# ensures so com if que retorna + caminho que cai no fim
let soIf = obligations("""
proc positivoOuUm(n: int) {.ensures: result > 0.} =
  if n > 0:
    return n
  result = 1
""")
var soIfProvadas = 0
for ob in soIf:
  if checkWithZ3(ob, z3).proved: inc soIfProvadas
check(soIf.len == 2 and soIfProvadas == 2,
      "ensures: caminho if e caminho fim provados")

# else usa a negacao: sem ela, devolver n no else nao provaria
let elseNegacao = obligations("""
proc negativoDe(n: int) {.ensures: result < 0.} =
  if n >= 0:
    return -1
  else:
    return n
""")
var elseProvadas = 0
for ob in elseNegacao:
  if checkWithZ3(ob, z3).proved: inc elseProvadas
check(elseNegacao.len == 2 and elseProvadas == 2,
      "else vale com a condicao negada (n < 0)")

# 7) Fatia 4: overflow de vetor com faixa de elemento/assume,
# low(int) div -1, codigo realista estilo montadora
let f4Certo = obligations(readFile("examples/fatia4_certo.nim"))
check(f4Certo.len == 12, "fatia4 certo gera 12 obrigacoes")
var f4Provadas = 0
var provouOverflowVetor, provouContratoFaixa = false
for ob in f4Certo:
  let (ok, _) = checkWithZ3(ob, z3)
  if ok: inc f4Provadas
  if ok and "sem overflow em (a[i] + b[i])" in ob.desc:
    provouOverflowVetor = true
  if ok and "contrato de somaAtributos" in ob.desc:
    provouContratoFaixa = true
check(f4Provadas == 12, "fatia4 certo: 12/12 provadas")
check(provouOverflowVetor,
      "overflow de a[i] + b[i] provado com faixa dos elementos")
check(provouContratoFaixa,
      "contrato com faixa de elemento cobrado de quem chama")

let f4Errado = obligations(readFile("examples/fatia4_errado.nim"))
check(f4Errado.len == 6, "fatia4 errado gera 6 obrigacoes")
var refutadasF4: seq[string] = @[]
for ob in f4Errado:
  let (ok, cex) = checkWithZ3(ob, z3)
  if not ok:
    refutadasF4.add ob.desc
    check(cex.len > 0, "contraexemplo presente: " & ob.desc)
check(refutadasF4.len == 2, "fatia4 errado: 2 refutadas")
let refF4 = refutadasF4.join(" ")
check("sem overflow em (a[i] + b[i])" in refF4 and
      "low(int) div -1" in refF4,
      "refutados: faixa sem teto e low(int) div -1")

# low(int) div -1: com dividendo limitado prova, mod -1 sem limite nao
let divMenosUmOk = obligations("""
proc divide(a, b: int) {.requires: a >= -1000000 and b == -1.} =
  result = a div b
""")
check(divMenosUmOk.len == 1 and
      checkWithZ3(divMenosUmOk[0], z3).proved,
      "a div -1 provado com dividendo limitado")
let modMenosUm = obligations("""
proc resto(a, b: int) {.requires: b == -1.} =
  result = a mod b
""")
check(modMenosUm.len == 1 and
      not checkWithZ3(modMenosUm[0], z3).proved,
      "a mod -1 sem limite nao prova (low(int) mod -1)")

# sem faixa de elemento, overflow de vetor nao gera obrigacao
# (so os 2 indices) — limite documentado, nao prova silenciosa
let vetorSemFaixa = obligations("""
proc soma(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]
""")
check(vetorSemFaixa.len == 2,
      "sem faixa de elemento: so obrigacoes de indice")

# assume fraco (sem teto) gera a obrigacao e ela refuta
let assumeFraco = obligations("""
proc soma(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    {.assume: a[i] >= 0 and b[i] >= 1.}
    echo a[i] + b[i]
""")
var assumeRefutou = false
for ob in assumeFraco:
  if "sem overflow" in ob.desc and
     not checkWithZ3(ob, z3).proved:
    assumeRefutou = true
check(assumeFraco.len == 3 and assumeRefutou,
      "assume sem teto: overflow de vetor refuta")

# 8) Fatia 5: kernel de soma ponderada provado inteiro (indice +
# multiplicacao + acumulacao + inc, invariante de acumulador) e o
# mesmo kernel sem teto de tamanho refutando so onde deve
let f5Certo = obligations(readFile("examples/fatia5_certo.nim"))
check(f5Certo.len == 8, "fatia5 certo gera 8 obrigacoes")
var f5Provadas = 0
var provouAcumulacao = false
for ob in f5Certo:
  let (ok, _) = checkWithZ3(ob, z3)
  if ok: inc f5Provadas
  if ok and "sem overflow em (total + (peso[i]" in ob.desc:
    provouAcumulacao = true
check(f5Provadas == 8, "fatia5 certo: 8/8 provadas")
check(provouAcumulacao,
      "acumulacao total += peso[i] * base[i] provada (invariante)")

let f5Errado = obligations(readFile("examples/fatia5_errado.nim"))
check(f5Errado.len == 8, "fatia5 errado gera 8 obrigacoes")
var refutadasF5: seq[string] = @[]
for ob in f5Errado:
  let (ok, cex) = checkWithZ3(ob, z3)
  if not ok:
    refutadasF5.add ob.desc
    check(cex.len > 0, "contraexemplo presente: " & ob.desc)
check(refutadasF5.len == 2, "fatia5 errado: 2 refutadas")
let refF5 = refutadasF5.join(" ")
check("sem overflow em (total +" in refF5 and "ensures" in refF5,
      "refutados: acumulacao sem teto de tamanho e ensures")

# += sem faixa nenhuma nao prova; inc sem limite tambem nao
let acumSemFaixa = obligations("""
proc acumula(total, x: int) =
  var t = total
  t += x
""")
check(acumSemFaixa.len == 1 and
      not checkWithZ3(acumSemFaixa[0], z3).proved,
      "sem faixa, overflow de t += x nao prova")
let incSemLimite = obligations("""
proc avanca(i: int) =
  var j = i
  inc j
""")
check(incSemLimite.len == 1 and
      not checkWithZ3(incSemLimite[0], z3).proved,
      "sem limite, overflow de inc j nao prova")

# 9) Fatia 6: fora do subset avisa, não passa em silêncio.
# Exemplos inteiros no subset: lista vazia. certo/errado têm
# a[i] + b[i] sem faixa do elemento: índice provado, overflow
# avisado como não conferido (2 acessos).
for f in ["examples/ensures_certo.nim", "examples/fatia3_certo.nim",
          "examples/fatia3_errado.nim", "examples/fatia4_certo.nim",
          "examples/fatia5_certo.nim", "examples/fatia5_errado.nim",
          "examples/while_certo.nim"]:
  check(uncheckedParts(readFile(f)).len == 0,
        "sem nao-conferido em " & f)
let certoU = uncheckedParts(readFile("examples/certo.nim"))
check(certoU.len == 2 and certoU.join(" ").contains("overflow de a[i]") and
      certoU.join(" ").contains("overflow de b[i]"),
      "certo: overflow de vetor sem faixa avisado (2)")
check(uncheckedParts(readFile("examples/fatia4_errado.nim")).len == 2,
      "fatia4 errado: somaSemFaixa avisada (2), com faixa nao")

let f6 = uncheckedParts(readFile("examples/fatia6_fora_do_subset.nim"))
let f6j = f6.join(" | ")
check(f6.len == 10, "fatia6 exemplo gera 10 nao-conferidos")
check("overflow de a[i]" in f6j and "`case`" in f6j and
      "tipo de parâmetro `float`" in f6j and
      "divisão com `/`" in f6j and "código de topo" in f6j,
      "fatia6: overflow sem faixa, case, float, /, topo avisados")

# construções fora do subset, uma por vez
proc warnsAbout(src, needle: string): bool =
  uncheckedParts(src).join(" | ").contains(needle)

check(warnsAbout("""
proc usa(a: openArray[int]): int =
  result = a[0] + desconhecida(a)
""", "sem contrato conhecido"),
      "chamada desconhecida avisada")
check(warnsAbout("""
proc g(): int =
  result = 1
proc usa(): int =
  result = g() + 1
""", "valor vindo de chamada"),
      "chamada sem ensures em conta avisada (fatia 8)")
check(warnsAbout("""
type Ponto = object
  x: int
""", "código de topo"),
      "type/object de topo avisado")
check(warnsAbout("""
proc usa(a: openArray[int]) =
  for x in a:
    echo x
""", "fora do formato conferido"),
      "for x in a avisado")
# fatia 10: if dentro de if entrou no subset (contexto em pilha);
# o que continua avisado e if/for/while dentro de while
check(not warnsAbout("""
proc usa(n: int): int =
  if n > 0:
    if n > 1:
      result = 2
    else:
      result = 1
  else:
    result = 0
""", "aninhado"),
      "if dentro de if sem aviso (fatia 10)")
check(warnsAbout("""
proc usa(n: int): int =
  while n > 0:
    if n > 1:
      result = 2
  result = n
""", "dentro de `while`"),
      "if dentro de while avisado")
check(warnsAbout("""
proc usa(a: openArray[int]) =
  a[0] = 1
""", "escrita em vetor/campo"),
      "escrita a[0] = avisada")
check(warnsAbout("""
proc usa(p: int): int =
  result = p.dano + 1
""", "campo/método `.dano`"),
      "campo de objeto avisado")
check(warnsAbout("""
proc usa(n: int): int =
  while n > 0:
    break
  result = n
""", "`break`"),
      "break avisado")
check(warnsAbout("""
proc generico[T](x: T): T =
  result = x
""", "genérico"),
      "proc generico avisado")
check(warnsAbout("""
proc usa(a: openArray[int]): int =
  result = a[a[0]]
""", "índice aninhado"),
      "indice aninhado avisado")
check(not warnsAbout("""
proc usa(a: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 10.} =
  for i in 0 ..< a.len:
    echo a[i + 1]
""", "overflow de a["),
      "a[i + 1] nao avisa overflow do elemento (conta e do indice)")

# 10) Fatia 7: trecho real do torchnim (ravel em tensor.nim).
# Como esta hoje, sem contrato, idx[i] refuta (idx pode ser
# mais curto que shape); com o contrato de mesmo tamanho e
# faixas de dimensao/indice, prova inteiro sem nao-conferido.
let ravelOrig = obligations(readFile("examples/fatia7_ravel_original.nim"))
check(ravelOrig.len == 2, "fatia7 ravel original gera 2 obrigacoes")
var ravelOrigProvadas = 0
var ravelIdxRefutou = false
for ob in ravelOrig:
  let (ok, cex) = checkWithZ3(ob, z3)
  if ok: inc ravelOrigProvadas
  if not ok and "idx[i]" in ob.desc and cex.len > 0:
    ravelIdxRefutou = true
check(ravelOrigProvadas == 1, "fatia7 ravel original: 1/2 provadas")
check(ravelIdxRefutou,
      "ravel sem contrato: idx[i] refutado com contraexemplo")
check(uncheckedParts(readFile("examples/fatia7_ravel_original.nim")).len == 2,
      "ravel original: overflow sem faixa avisado (2)")

let ravelContrato = obligations(
  readFile("examples/fatia7_ravel_contrato.nim"))
check(ravelContrato.len == 8, "fatia7 ravel com contrato gera 8 obrigacoes")
var ravelContratoProvadas = 0
for ob in ravelContrato:
  if checkWithZ3(ob, z3).proved: inc ravelContratoProvadas
check(ravelContratoProvadas == 8, "fatia7 ravel com contrato: 8/8 provadas")
check(uncheckedParts(readFile("examples/fatia7_ravel_contrato.nim")).len == 0,
      "ravel com contrato: sem nao-conferido")

# 11) Fatia 8: overflow com valor vindo de chamada usa o ensures
# como faixa. Com faixa escrita (0..1000) a conta prova inteira e
# nao sobra aviso; com ensures fraco (so > 0) refuta com
# contraexemplo em vez de avisar; sem ensures, recursiva ou com
# numero de argumentos errado, o aviso continua.
let f8 = obligations(readFile("examples/fatia8_chamada_com_faixa.nim"))
check(f8.len == 5, "fatia8 exemplo gera 5 obrigacoes")
var f8Provadas = 0
for ob in f8:
  if checkWithZ3(ob, z3).proved: inc f8Provadas
check(f8Provadas == 5, "fatia8: 5/5 provadas (ensures vira faixa)")
check(uncheckedParts(
        readFile("examples/fatia8_chamada_com_faixa.nim")).len == 0,
      "fatia8: sem nao-conferido")

let fraco = obligations("""
proc g(): int {.ensures: result > 0.} =
  result = 1
proc usa(): int =
  result = g() * g()
""")
var fracoRefutou = false
for ob in fraco:
  let (ok, cex) = checkWithZ3(ob, z3)
  if not ok and "overflow" in ob.desc and cex.len > 0:
    fracoRefutou = true
check(fracoRefutou,
      "ensures fraco: overflow de chamada refuta com contraexemplo")
check(uncheckedParts("""
proc g(): int {.ensures: result > 0.} =
  result = 1
proc usa(): int =
  result = g() * g()
""").len == 0,
      "ensures fraco: sem aviso, a refutacao e o aviso")
check(warnsAbout("""
proc f(n: int): int {.ensures: result >= 0 and result <= 10.} =
  result = f(n) + 1
""", "valor vindo de chamada"),
      "chamada recursiva em conta avisada")
check(warnsAbout("""
proc g(): int {.ensures: result >= 0 and result <= 10.} =
  result = 1
proc usa(): int =
  result = g(1) + 1
""", "valor vindo de chamada"),
      "chamada com argumentos a mais em conta avisada")
check(warnsAbout("""
proc g(): int =
  result = 1
proc usa(): int =
  result = -g()
""", "valor vindo de chamada"),
      "negacao de chamada sem ensures avisada")

# 12) Fatia 9: segundo trecho real (fjLiteral do fastjson).
# Sem contrato, so lit[k] prova: i negativo/huge refuta indice
# e overflows. Com o contrato implicito de quem chama
# (0 <= i <= s.len, literal ate 5), prova inteiro — a negacao
# da guarda com return protege o indice dentro da condicao
# do if interno, que agora tambem gera obrigacao.
let fjOrig = obligations(
  readFile("examples/fatia9_fjliteral_original.nim"))
check(fjOrig.len == 5, "fatia9 fjLiteral original gera 5 obrigacoes")
var fjOrigProvadas = 0
var fjIndiceRefutou = false
for ob in fjOrig:
  let (ok, cex) = checkWithZ3(ob, z3)
  if ok: inc fjOrigProvadas
  if not ok and "s[i + k]" in ob.desc and cex.len > 0:
    fjIndiceRefutou = true
check(fjOrigProvadas == 1, "fatia9 fjLiteral original: 1/5 provadas")
check(fjIndiceRefutou,
      "fjLiteral sem contrato: s[i + k] refutado com contraexemplo")
check(uncheckedParts(
        readFile("examples/fatia9_fjliteral_original.nim")).len == 0,
      "fjLiteral original: sem nao-conferido (parametro agrupado lido)")

let fjContrato = obligations(
  readFile("examples/fatia9_fjliteral_contrato.nim"))
check(fjContrato.len == 8,
      "fatia9 fjLiteral com contrato gera 8 obrigacoes")
var fjContratoProvadas = 0
for ob in fjContrato:
  if checkWithZ3(ob, z3).proved: inc fjContratoProvadas
check(fjContratoProvadas == 8,
      "fatia9 fjLiteral com contrato: 8/8 provadas")
check(uncheckedParts(
        readFile("examples/fatia9_fjliteral_contrato.nim")).len == 0,
      "fjLiteral com contrato: sem nao-conferido")

# guarda com return no topo: a negacao vale depois do if
let guarda = obligations("""
proc le(a: openArray[int], i: int): int {.requires: i >= 0.} =
  if i >= a.len:
    return 0
  result = a[i]
""")
check(guarda.len == 1 and checkWithZ3(guarda[0], z3).proved,
      "guarda com return: a[i] depois do if provado")
# if que so atribui (sem return) nao deixa fato: o mesmo a[i]
# continua refutando, como deve
let semGuarda = obligations("""
proc le(a: openArray[int], i: int): int {.requires: i >= 0.} =
  if i >= a.len:
    result = 0
  result = a[i]
""")
check(semGuarda.len == 1 and not checkWithZ3(semGuarda[0], z3).proved,
      "if sem return nao vira guarda: a[i] refuta")
# acesso dentro da condicao gera obrigacao de indice
let condicao = obligations("""
proc primeiro(a: openArray[int]): int =
  if a[0] > 0:
    return 1
  result = 0
""")
check(condicao.len == 1 and not checkWithZ3(condicao[0], z3).proved,
      "a[0] na condicao do if: indice conferido e refuta sem garantia")
# parametro agrupado com virgula e array com virgula interna
check(uncheckedParts("""
proc usa(a: array[3, int], i: int): int =
  result = i
""").len == 0,
      "array[3, int] e parametro agrupado sem aviso falso")

# Regressões de escopo do for: o solver deve refutar programas que
# têm uma divisão por zero alcançável, inclusive se o loop for vazio.
let forEscopo = obligations("""
proc vazio(a: int): int =
  for i in 0 ..< 0:
    discard
  result = 10 div a

proc atribuicao(n: int): int =
  var d = 0
  for i in 0 ..< n:
    d = 1
  result = 10 div d

proc outraVolta() =
  var d = 1
  for i in 0 ..< 2:
    echo 10 div d
    d = 0

proc seguro(a: int): int {.requires: a > 0.} =
  for i in 0 ..< 0:
    discard
  result = 10 div a
""")
check(forEscopo.len == 4, "for: quatro obrigacoes de divisao")
for i, ob in forEscopo:
  let (ok, cex) = checkWithZ3(ob, z3)
  if i < 3:
    check(not ok and cex.len > 0, "for: contraexemplo real " & $i)
  else:
    check(ok, "for: preserva requires valido apos o loop")

# Oraculo independente: o compilador/runtime Nim confirma os tres
# contraexemplos. Nao dependem de um resultado esperado do Z3.
proc runtimeVazio(a: int): int =
  for i in 0 ..< 0:
    discard
  result = 10 div a
proc runtimeAtribuicao(n: int): int =
  var d = 0
  for i in 0 ..< n:
    d = 1
  result = 10 div d
proc runtimeOutraVolta() =
  var d = 1
  for i in 0 ..< 2:
    discard 10 div d
    d = 0
for i in 0..2:
  var rejected = false
  try:
    case i
    of 0: discard runtimeVazio(0)
    of 1: discard runtimeAtribuicao(0)
    else: runtimeOutraVolta()
  except DivByZeroDefect:
    rejected = true
  check(rejected, "oraculo Nim: DivByZeroDefect " & $i)

# PR #4: conferir a quantidade de obrigações e exigir um modelo real
# para cada refutação. Erro de execução do solver não é contraexemplo.
proc checkFor(src: string, expected: openArray[bool], name: string) =
  let obs = obligations(src)
  check(uncheckedParts(src).len == 0 and obs.len == expected.len,
        "for: cobertura de " & name)
  for i, ob in obs:
    let (ok, model) = checkWithZ3(ob, z3)
    check(ok == expected[i] and (ok or model.startsWith("((")),
          "for: " & name & " / " & ob.desc)

checkFor("""
proc aninhado(a: openArray[int]) =
  for i in 0 ..< a.len:
    let d = 1
    for j in 0 ..< a.len:
      discard a[i] div d
      discard a[j]
    discard a[i] div d
""", [true, true, true, true, true], "fatos e limites dentro e depois")

checkFor("""
proc sombra() =
  for i in 1 .. 2:
    for i in 0 ..< 1:
      discard 10 div i
    discard 10 div i
""", [false, true], "iterador homônimo esconde o externo e depois sai")

checkFor("""
proc varios(d: int) =
  for i in 1 .. 2:
    for j in 1 .. 2:
      for k in 0 ..< 0:
        discard
    for m in 1 .. 2:
      discard 10 div i
  discard 10 div d
""", [true, false], "dedent múltiplo e laços irmãos sem vazamento")

checkFor("""
proc muda() =
  for i in 0 ..< 2:
    var d = 1
    for j in 0 ..< 2:
      discard 10 div d
      d = 0
    discard 10 div d
""", [false, false], "mutação interna invalida entrada e saída")

checkFor("""
proc constante(): int {.ensures: result == 1.} =
  result = 1
  for i in 0 ..< 2:
    let local = i
    discard local
""", [true], "result constante e declaração local")

checkFor("""
proc indep(x: int): int {.ensures: result == x.} =
  result = x
  var xx = 0
  for i in 0 ..< 2:
    for j in 0 ..< 2:
      xx = j
""", [true], "result depende de x, não de xx, até o fim do proc")

checkFor("""
proc dependente(): int {.ensures: result == 1.} =
  var x = 0
  result = x
  for i in 0 ..< 1:
    x = 1
  x = 1
""", [false], "result não pode ser reinterpretado com o novo x")

checkFor("""
proc antes(): int {.ensures: result == 1.} =
  var x = 0
  result = x
  x = 1
  for i in 0 ..< 1:
    let local = i
""", [false], "dependência alterada antes do for")

checkFor("""
proc escrito(): int {.ensures: result == 1.} =
  result = 1
  for i in 0 ..< 1:
    for j in 0 ..< 1:
      result = 2
""", [false], "escrita em result no laço interno")

checkFor("""
proc cedo(): int {.ensures: result == 1.} =
  result = 1
  for i in 0 ..< 1:
    let local = i
    return 2
""", [false, true], "return direto tem caminho próprio")

checkFor("""
proc vazio(): int {.ensures: result == 1.} =
  result = 0
  for i in 0 ..< 0:
    if i == 1:
      result = 1
    else:
      result = 1
""", [false], "if/else interno não cobre zero iterações")

checkFor("""
proc parametro(i: int) {.requires: i > 0.} =
  for j in 0 ..< 2:
    for i in 0 ..< 1:
      discard 10 div i
    discard 10 div i
""", [false, true], "requires do parâmetro não vale para o iterador")

checkFor("""
proc limite() =
  for i in 1 .. 2:
    for i in 0 ..< i:
      discard 10 div i
""", [false], "limite do for é avaliado antes de ligar o iterador")

checkFor("""
proc local(): int {.ensures: result == 1.} =
  let x = 1
  result = x
  for i in 0 ..< 2:
    let x = 0
    discard x
""", [true], "declaração local não muda a dependência externa")

checkFor("""
proc guarda(a: openArray[int], n: int): int =
  if n == 0:
    return 0
  for i in 0 ..< a.len:
    for j in 0 ..< a.len:
      if a[i] == a[j]:
        discard 10 div n
    discard a[i]
""", [true, true, true, true], "guarda e índices na condição aninhada")

checkFor("""
proc limites(): int {.ensures: result > 0.} =
  result = 1
  for i in 1 .. 2:
    for j in 1 .. 2:
      return i
""", [true, true], "return usa limites externos e preserva caminho vazio")

# 13) Fatia 10: contexto aninhado em pilha. If dentro de if e
# for dentro de for enxergam condicao/limite do bloco de fora;
# atribuir apaga o fato de contexto; ensures so dispensa o
# caminho do fim com if/else externo fora de loop. O escopo de
# for do PR #4 (acima) continua valendo junto.
let f10 = obligations(readFile("examples/fatia10_aninhado.nim"))
check(f10.len == 8, "fatia10 exemplo gera 8 obrigacoes")
var f10Provadas = 0
for ob in f10:
  if checkWithZ3(ob, z3).proved: inc f10Provadas
check(f10Provadas == 8, "fatia10: 8/8 provadas (contexto aninhado)")
check(uncheckedParts(readFile("examples/fatia10_aninhado.nim")).len == 0,
      "fatia10: sem nao-conferido")

# guarda nao vale depois de atribuir na variavel guardada
let invalida = obligations("""
proc le(a: openArray[int], i: int): int {.requires: a.len <= 1000.} =
  result = 0
  if i >= 0:
    if i < a.len:
      i = 9999
      result = a[i]
""")
check(invalida.len == 1 and not checkWithZ3(invalida[0], z3).proved,
      "atribuir apaga a guarda: a[i] depois de i = 9999 refuta")

# if/else de dentro cobrindo nao dispensa o caminho do fim do de fora
let cobertura = obligations("""
proc usa(a: openArray[int], i: int): int {.ensures: result >= 0.} =
  result = -1
  if i >= 0:
    if i < a.len:
      result = 1
    else:
      result = 2
""")
var coberturaRefutouFim = false
for ob in cobertura:
  let (ok, _) = checkWithZ3(ob, z3)
  if not ok and "caminho fim" in ob.desc: coberturaRefutouFim = true
check(cobertura.len == 3 and coberturaRefutouFim,
      "cobertura interna nao esconde o caminho do fim (result = -1)")

# if/else dentro de for nao dispensa o caminho de zero voltas
let zeroVoltas = obligations("""
proc usa(a: openArray[int]): int {.ensures: result >= 0.} =
  result = -1
  for i in 0 ..< a.len:
    if i > 0:
      result = 1
    else:
      result = 2
""")
check(zeroVoltas.len == 1 and
      not checkWithZ3(zeroVoltas[0], z3).proved,
      "if/else em for: caminho de zero voltas conferido e refuta")

# regressao review PR #5: if/else coberto dentro de for dentro
# de if nao cobre o ramo de fora; zero voltas cai no fim
proc exemploZero(a: openArray[int], flag: int): int =
  result = -1
  if flag > 0:
    for i in 0 ..< a.len:
      if i > 0: return 1
      else: return 2
  else:
    return 3
check(exemploZero([], 1) == -1 and exemploZero([0], 1) == 2 and
      exemploZero([], 0) == 3,
      "oraculo runtime: zero voltas dentro de if devolve -1")
let zeroDentroIf = obligations("""
proc example(a: openArray[int], flag: int): int {.ensures: result >= 0.} =
  result = -1
  if flag > 0:
    for i in 0 ..< a.len:
      if i > 0:
        return 1
      else:
        return 2
  else:
    return 3
""")
var zeroDentroIfProvadas = 0
for ob in zeroDentroIf:
  if checkWithZ3(ob, z3).proved: inc zeroDentroIfProvadas
check(zeroDentroIf.len == 4 and zeroDentroIfProvadas == 3,
      "zero voltas dentro de if: caminho do fim refuta no Z3")
let naoVazioDentroIf = obligations("""
proc example(a: openArray[int], flag: int): int {.requires: a.len > 0, ensures: result >= 0.} =
  result = -1
  if flag > 0:
    for i in 0 ..< a.len:
      if i > 0:
        return 1
      else:
        return 2
  else:
    return 3
""")
var naoVazioProvadas = 0
for ob in naoVazioDentroIf:
  if checkWithZ3(ob, z3).proved: inc naoVazioProvadas
check(naoVazioDentroIf.len == 4 and naoVazioProvadas == 4,
      "nao-vazio dentro de if: zero voltas impossivel, 4/4 provadas")
let zeroDentroElse = obligations("""
proc example(a: openArray[int], flag: int): int {.ensures: result >= 0.} =
  result = -1
  if flag > 0:
    return 3
  else:
    for i in 0 ..< a.len:
      if i > 0:
        return 1
      else:
        return 2
""")
var zeroElseProvadas = 0
for ob in zeroDentroElse:
  if checkWithZ3(ob, z3).proved: inc zeroElseProvadas
check(zeroDentroElse.len == 4 and zeroElseProvadas == 3,
      "zero voltas dentro de else: caminho do fim refuta no Z3")
let naoVazioDentroElse = obligations("""
proc example(a: openArray[int], flag: int): int {.requires: a.len > 0, ensures: result >= 0.} =
  result = -1
  if flag > 0:
    return 3
  else:
    for i in 0 ..< a.len:
      if i > 0:
        return 1
      else:
        return 2
""")
var naoVazioElseProvadas = 0
for ob in naoVazioDentroElse:
  if checkWithZ3(ob, z3).proved: inc naoVazioElseProvadas
check(naoVazioDentroElse.len == 4 and naoVazioElseProvadas == 4,
      "nao-vazio dentro de else: zero voltas impossivel, 4/4 provadas")

echo "OK total ", checks, " checks"
