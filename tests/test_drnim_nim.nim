## Testes das fatias 1-15 do drnim-nim.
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
  for x in b:
    echo x
""", "fora do formato conferido"),
      "for x in b (nao-parametro) avisado")
# fatia 10: if dentro de if entrou no subset (contexto em pilha);
# fatia 12: if/for/while dentro de while tambem entrou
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
check(not warnsAbout("""
proc usa(n: int): int =
  while n > 0:
    if n > 1:
      result = 2
  result = n
""", "dentro de `while`"),
      "if dentro de while sem aviso (fatia 12)")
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
  break
  result = n
""", "`break`"),
      "break fora de loop avisado (fatia 14)")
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

# 14) Fatia 11: terceiro trecho real (arquivo de celulas da
# montadora PoE2, arquivo[idxCelula(gi, pi, fi)]). Sem
# contrato nada prova; com o contrato implicito escrito
# (arquivo com grupos*3*4 posicoes, gi/pi dentro da faixa,
# fi vindo do ensures do faixaDe) prova inteiro, inclusive
# o segundo chamador com loops enumerados. Buracos fechados:
# `for i, v in a:` enumerado sobre parametro entra na prova
# (i indice garantido, v == a[i]) e o requires de quem tem
# requires+ensures passou a ser cobrado de quem chama.
let montOrig = obligations(
  readFile("examples/fatia11_montadora_original.nim"))
check(montOrig.len == 9,
      "fatia11 montadora original gera 9 obrigacoes")
var montOrigProvadas = 0
for ob in montOrig:
  if checkWithZ3(ob, z3).proved: inc montOrigProvadas
check(montOrigProvadas == 0,
      "fatia11 montadora original: 0/9 provadas")
check(uncheckedParts(
        readFile("examples/fatia11_montadora_original.nim")).len == 0,
      "montadora original: sem nao-conferido")

let montContrato = obligations(
  readFile("examples/fatia11_montadora_contrato.nim"))
check(montContrato.len == 13,
      "fatia11 montadora com contrato gera 13 obrigacoes")
var montContratoProvadas = 0
for ob in montContrato:
  if checkWithZ3(ob, z3).proved: inc montContratoProvadas
check(montContratoProvadas == 13,
      "fatia11 montadora com contrato: 13/13 provadas")
check(uncheckedParts(
        readFile("examples/fatia11_montadora_contrato.nim")).len == 0,
      "montadora com contrato: sem nao-conferido")

# enumerado: indice garantido e elemento igual a a[i]
checkFor("""
proc le(a: openArray[int]): int =
  for i, v in a:
    if v == a[i]:
      result = 1
    else:
      result = 0
""", [true], "enumerado: v == a[i] com indice garantido")

# enumerado sombreando parametro: requires do parametro nao
# vale pro indice do loop, e volta a valer depois dele
checkFor("""
proc parametro(i: int, a: openArray[int]) {.requires: i > 0.} =
  for i, v in a:
    discard 10 div i
  discard 10 div i
""", [false, true], "enumerado sombreia parametro e restaura")

# atribuir ao indice enumerado apaga o limite, como no for
# de intervalo
checkFor("""
proc le(a: openArray[int]): int {.requires: a.len <= 1000.} =
  for i, v in a:
    i = 9999
    result = a[i]
""", [false], "atribuir ao indice enumerado apaga o limite")

# requires de quem tem requires+ensures e cobrado de quem
# chama (antes a substituicao do ensures escondia a chamada
# e o contrato nunca era conferido)
let contratoEnsures = obligations("""
proc faixa(limiares: openArray[int]): int {.requires: limiares.len == 4, ensures: result >= 0.} =
  result = 0
proc usa(limiares: openArray[int]): int =
  let fi = faixa(limiares)
  result = fi
""")
check(contratoEnsures.len == 2,
      "contrato com ensures gera obrigacao de contrato")
var contratoRefutou = false
for ob in contratoEnsures:
  if "contrato de faixa" in ob.desc and
     not checkWithZ3(ob, z3).proved:
    contratoRefutou = true
check(contratoRefutou,
      "quem chama sem garantir o requires refuta")

# enumerado fora do subset continua avisado: sobre nome que
# nao e parametro do proc e com desestruturacao de tupla
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for i, v in b:
    result = v
""").len == 1, "enumerado sobre nao-parametro avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for i, (lo, hi) in a:
    result = i
""").len >= 1, "enumerado com tupla avisado")

# 15) Fatia 12: contexto dentro de while. While dentro de
# while, if dentro de while e for dentro de while conferem
# enxergando condicao/invariante do loop de fora, limite do
# for e condicao do if. Fato sobre variavel atribuida dentro
# do loop nao vale na volta seguinte nem depois do loop,
# salvo o que o invariante restabelece; manutencao do
# invariante e por caminho (if gera caminho por ramo, loop
# interno vira havoc + invariante dele).
let f12 = obligations(readFile("examples/fatia12_while_aninhado.nim"))
check(f12.len == 22, "fatia12 exemplo gera 22 obrigacoes")
var f12Provadas = 0
for ob in f12:
  if checkWithZ3(ob, z3).proved: inc f12Provadas
check(f12Provadas == 22, "fatia12: 22/22 provadas (while aninhado)")
check(uncheckedParts(
        readFile("examples/fatia12_while_aninhado.nim")).len == 0,
      "fatia12: sem nao-conferido")

# while dentro de while: indice de fora usa condicao e
# invariante do while externo, indice de dentro usa os dele
checkFor("""
proc somaMatrizWhile(a, b: openArray[int]) {.requires: a.len <= 10000 and b.len <= 10000 and a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    var j = 0
    while j < b.len:
      {.invariant: j >= 0 and j <= b.len.}
      echo a[i] + b[j]
      inc j
    inc i
""", [true, true, true, true, true, true, true, true, true],
  "while dentro de while com invariante dos dois")

# if dentro de while: condicao do if + invariante do while;
# manutencao gera um caminho por ramo (2 obrigacoes)
checkFor("""
proc proximo(a: openArray[int]) {.requires: a.len <= 10000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    if i + 1 < a.len:
      echo a[i + 1]
    inc i
""", [true, true, true, true, true, true, true],
  "if dentro de while usa condicao do while e do if")

# for dentro de while: limite do for + invariante do while
checkFor("""
proc somaLinhas(a, b: openArray[int]) {.requires: a.len <= 10000 and b.len <= 10000 and a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    for j in 0 ..< b.len:
      echo a[i] + b[j]
    inc i
""", [true, true, true, true, true, true],
  "for dentro de while usa limite do for e invariante")

# errado dentro de while aninhado refuta com contraexemplo:
# j anda em b, mas o acesso e em a (sem garantia de mesmo
# tamanho, a[j] pode passar do fim)
checkFor("""
proc errado(a, b: openArray[int]) {.requires: a.len <= 10000 and b.len <= 10000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    var j = 0
    while j < b.len:
      {.invariant: j >= 0 and j <= b.len.}
      echo a[j]
      inc j
    inc i
""", [true, true, true, true, false, true, true],
  "a[j] dentro de while aninhado refuta")

# variavel do contexto de fora atribuida dentro do loop: a
# guarda do if nao vale na volta seguinte nem depois do loop
checkFor("""
proc vazamento(a: openArray[int], i: int): int {.requires: a.len <= 1000.} =
  if i >= 0 and i < a.len:
    var j = 0
    while j < 2:
      {.invariant: j >= 0 and j <= 2.}
      result = a[i]
      i = 9999
      inc j
    result = a[i]
""", [true, true, false, true, false],
  "guarda sobre i nao vaza pra volta seguinte nem pra depois")

# idem com fato vindo do requires: pedaco sobre i cai quando
# i e atribuido dentro do loop (faixa de elemento fica)
checkFor("""
proc vazamentoReq(a: openArray[int], i: int): int {.requires: i >= 0 and i < a.len and a.len <= 1000.} =
  var j = 0
  while j < 2:
    {.invariant: j >= 0 and j <= 2.}
    result = a[i]
    i = 9999
    inc j
  result = a[i]
""", [true, true, false, true, false],
  "requires sobre i nao vaza pra volta seguinte nem pra depois")

# invariante restabelece: i e atribuido no loop, mas o
# invariante provado (i < a.len) vale depois dele
checkFor("""
proc restabelece(a: openArray[int]): int {.requires: a.len >= 1 and a.len <= 1000.} =
  var i = 0
  while i + 1 < a.len:
    {.invariant: i >= 0 and i < a.len.}
    result = a[i]
    inc i
  result = a[i]
""", [true, true, true, true, true, true],
  "invariante restabelece i < a.len depois do loop")

# manutencao por caminho: atribuicao condicional misturada
# com incondicional nao prova invariante falso (composto em
# bloco plano, x = 1 e y = 1 provaria x == y; no caminho sem
# o if, x = 0 e y = 1 quebra)
checkFor("""
proc condicional(n: int) {.requires: n >= 0 and n <= 1000.} =
  var x = 0
  var y = 0
  var i = 0
  while i < n:
    {.invariant: x == y and i >= 0 and i <= n.}
    if i > 0:
      x = 1
    y = 1
    inc i
""", [true, true, false, true],
  "manutencao por caminho refuta invariante que o if quebra")

# loop interno nao e uma volta so: invariante de fora
# dizendo j <= 1 refuta na manutencao, porque o while de
# dentro pode incrementar j ate a.len (havoc + invariante
# dele, nao j = 0 + 1 composto)
checkFor("""
proc interno(a: openArray[int]) {.requires: a.len <= 1000.} =
  var i = 0
  var j = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len and j <= 1.}
    j = 0
    while j < a.len:
      {.invariant: j >= 0 and j <= a.len.}
      inc j
    inc i
""", [true, false, true, true, true, true],
  "while interno nao conta como uma volta na manutencao")

# guarda com return dentro do while vale no resto da volta
# (a[i + 1] prova), mas nao depois do loop (a[i] refuta)
checkFor("""
proc guarda(a: openArray[int]): int {.requires: a.len <= 1000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    if i + 1 >= a.len:
      return 0
    result = a[i + 1]
    inc i
  result = a[i]
""", [true, true, true, true, true, true, false],
  "guarda dentro do while vale na volta, nao depois")

# result atribuido dentro do while vira caminho de ensures
# e o valor de antes cobre o caminho de zero voltas
checkFor("""
proc ultimo(a: openArray[int]): int {.requires: a.len >= 1 and a.len <= 1000 and a[i] >= 0 and a[i] <= 1000, ensures: result >= 0 and result <= 1000.} =
  result = 0
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    result = a[i]
    inc i
""", [true, true, true, true, true, true],
  "ensures com result atribuido no while e zero voltas")

# result em if/else dentro do while: cada ramo vira caminho
# de ensures com o contexto da volta, zero voltas usa o
# valor de antes
checkFor("""
proc sinal(a: openArray[int]): int {.requires: a.len <= 1000, ensures: result >= -1 and result <= 1.} =
  result = 0
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    if a[i] >= 0:
      result = 1
    else:
      result = -1
    inc i
""", [true, true, true, true, true, true, true, true],
  "ensures com result em if/else dentro do while")

# inc result dentro do while nao e caminho registrado: o
# ensures nao prova com o valor de antes (e o overflow do
# inc tambem nao prova sem faixa de result)
checkFor("""
proc conta(n: int): int {.requires: n >= 0 and n <= 1000, ensures: result == 0.} =
  result = 0
  var i = 0
  while i < n:
    {.invariant: i >= 0 and i <= n.}
    inc result
    inc i
""", [true, true, false, true, false],
  "inc result no while invalida o ensures do valor antigo")

# avisos: aninhamento em while sem aviso; invariante fora do
# corpo direto de um while continua avisado
check(not warnsAbout("""
proc usa(n: int): int =
  var i = 0
  while i < n:
    {.invariant: i >= 0.}
    var j = 0
    while j < n:
      {.invariant: j >= 0.}
      inc j
    inc i
  result = i
""", "dentro de `while`"),
      "while dentro de while sem aviso (fatia 12)")
check(not warnsAbout("""
proc usa(a: openArray[int]): int =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0.}
    for j in 0 ..< a.len:
      result = j
    inc i
""", "dentro de `while`"),
      "for dentro de while sem aviso (fatia 12)")
check(warnsAbout("""
proc usa(n: int): int =
  if n > 0:
    {.invariant: n >= 0.}
    result = n
""", "fora do corpo direto"),
      "invariant dentro de if avisado")


# 16) Fatia 13: `for v in a:` so elemento, com `a` parametro
# do proc, entra na prova. A faixa esquematica do
# requires/assume (`a[i] >= 0 and a[i] <= 1000`) vale para o
# elemento corrente `v`; sem faixa, a obrigacao de overflow
# refuta com contraexemplo, como no enumerado (nao e aviso:
# checkFor exige lista de nao-conferidos vazia). Escopo igual
# ao for de intervalo/enumerado, e combinacao com
# if/for/while na mesma pilha das fatias 10/12.
let f13 = obligations(readFile("examples/fatia13_for_elemento.nim"))
check(f13.len == 9, "fatia13 exemplo gera 9 obrigacoes")
var f13Provadas = 0
for ob in f13:
  if checkWithZ3(ob, z3).proved: inc f13Provadas
check(f13Provadas == 9, "fatia13: 9/9 provadas (for elemento)")
check(uncheckedParts(
        readFile("examples/fatia13_for_elemento.nim")).len == 0,
      "fatia13: sem nao-conferido")

# faixa no requires vale para v
checkFor("""
proc comFaixa(a: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000.} =
  for v in a:
    echo v + 1
""", [true], "for elemento: faixa do requires prova v + 1")

# sem faixa escrita refuta (como no enumerado), sem aviso
checkFor("""
proc semFaixa(a: openArray[int]) =
  for v in a:
    echo v + 1
""", [false], "for elemento sem faixa: v + 1 refuta")

# faixa no assume dentro do loop e antes dele tambem vale
checkFor("""
proc comAssume(a: openArray[int]) =
  for v in a:
    {.assume: a[k] >= 0 and a[k] <= 1000.}
    echo v + 1
""", [true], "for elemento: faixa do assume dentro prova")
checkFor("""
proc assumeAntes(a: openArray[int]) =
  {.assume: a[k] >= 0 and a[k] <= 1000.}
  for v in a:
    echo v + 1
""", [true], "for elemento: faixa do assume antes prova")

# pela mesma leitura, assume esquematico vale para o v do
# enumerado quando o nome nao e o indice do loop
checkFor("""
proc assumeEnum(a: openArray[int]) =
  for i, v in a:
    {.assume: a[k] >= 0 and a[k] <= 1000.}
    echo v + 1
""", [true], "enumerado: faixa do assume esquematico prova")

# atribuir a v apaga a faixa dele
checkFor("""
proc atribui(a: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000.} =
  for v in a:
    echo v + 1
    v = 9223372036854775807
    echo v + 1
""", [true, false], "atribuir a v apaga a faixa do elemento")

# assume depois de atribuir a v nao restabelece a faixa
# (v nao e mais o elemento de a)
checkFor("""
proc assumeDepois(a: openArray[int]) =
  for v in a:
    v = 9223372036854775807
    {.assume: a[k] >= 0 and a[k] <= 1000.}
    echo v + 1
""", [false], "assume apos atribuir a v nao prova")

# sombreamento: requires do parametro v nao vale para o
# elemento, e volta a valer depois do loop
checkFor("""
proc sombra(v: int, a: openArray[int]) {.requires: v > 0 and a[i] >= 0 and a[i] <= 1000.} =
  for v in a:
    discard 10 div v
  discard 10 div v
""", [false, true], "for elemento sombreia parametro e restaura")

# fato de dentro nao vaza: d = 1 dentro do loop nao vale
# depois (pode ter rodado zero vezes)
checkFor("""
proc vazamento(a: openArray[int]) =
  var d = 0
  for v in a:
    d = 1
  discard 10 div d
""", [false], "fato de dentro do for elemento nao vaza")

# zero voltas conferido: ensures nao usa fato do corpo
checkFor("""
proc zeroVoltas(a: openArray[int]): int {.requires: a[i] >= 0 and a[i] <= 1000, ensures: result >= 0.} =
  result = -1
  for v in a:
    result = v
""", [false], "ensures com zero voltas do for elemento refuta")

# elemento especifico nao e faixa de todos: a[0] e a[j] com
# j parametro nao transferem para v
checkFor("""
proc especifico(a: openArray[int], j: int) {.requires: a[0] <= 1000 and a[j] <= 1000.} =
  for v in a:
    echo v + 1
""", [false], "a[0]/a[j] especifico nao vira faixa de v")

# guarda de if sobre a[i] especifico tambem nao transfere
checkFor("""
proc guarda(a: openArray[int], i: int) {.requires: i >= 0 and i < a.len.} =
  if a[i] > 1000:
    return
  for v in a:
    echo v + 1
""", [true, false], "guarda sobre a[i] nao vira faixa de v")

# combinacoes: elemento dentro de if (contexto do if junto
# da faixa) e if dentro do elemento (condicao sobre v)
checkFor("""
proc dentroIf(a: openArray[int], n: int) {.requires: n <= 1000 and a[i] >= 0 and a[i] <= 1000.} =
  if n > 0:
    for v in a:
      echo v + n
""", [true], "for elemento dentro de if enxerga contexto")
checkFor("""
proc ifDentro(a: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000.} =
  for v in a:
    if v > 0:
      discard 10 div v
""", [true], "if dentro de for elemento usa condicao sobre v")

# combinacoes com for de intervalo e enumerado, nos dois
# sentidos, e elemento dentro de elemento
checkFor("""
proc dentroFor(a, b: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  for j in 0 ..< b.len:
    for v in a:
      echo v + b[j]
""", [true, true], "for elemento dentro de for de intervalo")
checkFor("""
proc forDentro(a: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000 and a[j] >= 0 and a[j] <= 1000.} =
  for v in a:
    for j in 0 ..< a.len:
      echo v + a[j]
""", [true, true], "for de intervalo dentro de for elemento")
checkFor("""
proc elemElem(a, b: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  for v in a:
    for w in b:
      echo v + w
""", [true], "for elemento dentro de for elemento")
checkFor("""
proc enumDentro(a, b: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  for v in a:
    for j, w in b:
      echo v + w
""", [true], "enumerado dentro de for elemento")
checkFor("""
proc dentroEnum(a, b: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  for i, v in a:
    for w in b:
      echo v + w
""", [true], "for elemento dentro de enumerado")

# combinacoes com while: elemento dentro de while (invariante
# e faixa juntos) e while dentro do elemento
checkFor("""
proc dentroWhile(a: openArray[int], n: int) {.requires: n >= 0 and n <= 1000 and a[i] >= 0 and a[i] <= 1000.} =
  var i = 0
  while i < n:
    {.invariant: i >= 0 and i <= n.}
    for v in a:
      echo v + 1
    inc i
""", [true, true, true, true],
  "for elemento dentro de while enxerga invariante")
checkFor("""
proc whileDentro(a: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000 and a[j] >= 0 and a[j] <= 1000.} =
  for v in a:
    var j = 0
    while j < a.len:
      {.invariant: j >= 0 and j <= a.len.}
      echo v + a[j]
      inc j
""", [true, true, true, true, true],
  "while dentro de for elemento enxerga faixa de v")

# acumulacao com invariante: invariante limita total, faixa
# limita v, e a soma dentro do for elemento prova
checkFor("""
proc acumulaInvariante(a: openArray[int]) {.requires: a.len <= 10000 and a[i] >= 0 and a[i] <= 1000.} =
  var total = 0
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len and total >= 0 and total <= i * 1000.}
    for v in a:
      echo total + v
    total += a[i]
    inc i
""", [true, true, true, true, true, true],
  "acumulacao com invariante e for elemento dentro")

# manutencao do invariante com for elemento dentro continua
# por havoc: total += v no loop interno nao mantem teto
# nenhum provavel, e o invariante sobre total nao vale
# dentro do loop que muda total (overflow tambem refuta)
checkFor("""
proc maintRefuta(a: openArray[int], n: int) {.requires: n >= 0 and n <= 1000 and a[i] >= 0 and a[i] <= 1000.} =
  var total = 0
  var i = 0
  while i < n:
    {.invariant: i >= 0 and i <= n and total >= 0 and total <= 10000.}
    for v in a:
      total += v
    inc i
""", [true, false, false, true],
  "manutencao com for elemento dentro refuta por havoc")

# acumulacao no for elemento sem invariante nao prova: o
# total de antes do loop nao descreve as voltas seguintes
checkFor("""
proc acumulaSem(a: openArray[int]) {.requires: a.len <= 10000 and a[i] >= 0 and a[i] <= 1000.} =
  var total = 0
  for v in a:
    total += v
""", [false], "total += v sem invariante refuta")

# fato de fora sobre variavel mudada no corpo segue a regra
# da fatia 12: faixa citando n (ou o proprio vetor) atribuido
# no corpo nao vale nem na primeira linha do corpo, porque
# nao vale na volta seguinte
checkFor("""
proc mudaN(a: openArray[int], n: int) {.requires: a[i] >= 0 and a[i] <= n and n <= 1000.} =
  for v in a:
    echo v + 1
    n = 9223372036854775807
    echo v + 1
""", [false, false], "faixa citando n mudado no corpo nao vale")
checkFor("""
proc mudaVetor(a, b: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000.} =
  for v in a:
    echo v + 1
    a = b
    echo v + 1
""", [false, false], "vetor mudado no corpo apaga a faixa")

# fora do subset continua avisado: nao-parametro (local,
# nome desconhecido, expressao), desestruturacao de tupla e
# local sombreando o parametro
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  var b = a
  for v in b:
    result = v
""").len == 1, "for elemento sobre local avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for v in b:
    result = v
""").len == 1, "for elemento sobre nao-parametro avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for v in a[0 .. 1]:
    result = v
""").len == 1, "for elemento sobre expressao avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (lo, hi) in a:
    result = lo
""").len >= 1, "for elemento com tupla avisado")
let sombraLocal = """
proc le(a: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000.} =
  var a = 1
  for v in a:
    echo v + 1
"""
check(uncheckedParts(sombraLocal).len == 1 and
      not checkWithZ3(obligations(sombraLocal)[0], z3).proved,
      "local sombreando parametro: avisado e nao prova")

# PR #6 regressao: caminhos dentro de loop possivelmente vazio
# nao garantem retorno/atribuicao em if externo. checkFor exige
# cobertura completa e modelo real de Z3 no caminho refutado.
checkFor("""
proc f(a: openArray[int], t: int): int {.ensures: result > 0.} =
  result = -1
  if t == 0:
    for j in 0 ..< a.len:
      return 1
  else:
    return 1
""", [true, true, false], "retorno em for possivelmente vazio nao cobre if externo")

checkFor("""
proc f(a, b: openArray[int], i: int): int {.requires: i < b.len.} =
  if i < 0:
    for j in 0 ..< a.len:
      return 1
  result = b[i]
""", [false], "retorno em for possivelmente vazio nao vaza guarda externa")

checkFor("""
proc f(a: openArray[int], t: int): int {.ensures: result > 0.} =
  result = -1
  if t == 0:
    var j = 0
    while j < a.len:
      {.invariant: j >= 0 and j <= a.len.}
      return 1
  else:
    return 1
""", [true, true, true, false], "retorno em while possivelmente vazio nao cobre if externo")

checkFor("""
proc f(a, b: openArray[int], i: int): int {.requires: i < b.len.} =
  if i < 0:
    var j = 0
    while j < a.len:
      {.invariant: j >= 0 and j <= a.len.}
      return 1
  result = b[i]
""", [true, false], "retorno em while possivelmente vazio nao vaza guarda externa")

checkFor("""
proc f(a: openArray[int], t: int): int {.ensures: result > 0.} =
  result = -1
  if t == 0:
    var j = 0
    while j < a.len:
      {.invariant: j >= 0 and j <= a.len.}
      result = 1
      inc j
  else:
    result = 1
""", [true, true, true, true, true, false], "atribuicao em while possivelmente vazio nao cobre if externo")

checkFor("""
proc f(a: openArray[int], i: int): int {.requires: i < a.len.} =
  for j in 0 ..< 1:
    if i < 0:
      return 1
    result = a[i]
""", [true], "if dentro de for mantem guarda apos retorno direto")

# Oraculos de execucao Nim: mesmos corpos, sem pragmas do verificador.
proc runtimeForReturnZero(a: openArray[int], t: int): int =
  result = -1
  if t == 0:
    for j in 0 ..< a.len:
      return 1
  else:
    return 1

proc runtimeWhileReturnZero(a: openArray[int], t: int): int =
  result = -1
  if t == 0:
    var j = 0
    while j < a.len:
      return 1
  else:
    return 1

proc runtimeWhileAssignZero(a: openArray[int], t: int): int =
  result = -1
  if t == 0:
    var j = 0
    while j < a.len:
      result = 1
      inc j
  else:
    result = 1

proc runtimeForReturnGuard(a, b: openArray[int], i: int): int =
  if i < 0:
    for j in 0 ..< a.len:
      return 1
  result = b[i]

proc runtimeWhileReturnGuard(a, b: openArray[int], i: int): int =
  if i < 0:
    var j = 0
    while j < a.len:
      return 1
  result = b[i]

proc runtimeNestedIfLoopGuard(a: openArray[int], i: int): int =
  for j in 0 ..< 1:
    if i < 0:
      return 1
    result = a[i]

let emptyLoopFixture: seq[int] = @[]
check(runtimeForReturnZero(emptyLoopFixture, 0) == -1,
      "oraculo runtime: for vazio devolve -1")
check(runtimeWhileReturnZero(emptyLoopFixture, 0) == -1,
      "oraculo runtime: while vazio devolve -1")
check(runtimeWhileAssignZero(emptyLoopFixture, 0) == -1,
      "oraculo runtime: atribuicao em while vazio nao executa")
var forGuardDefect = false
try:
  discard runtimeForReturnGuard(emptyLoopFixture, [0], -1)
except IndexDefect:
  forGuardDefect = true
check(forGuardDefect, "oraculo runtime: indice negativo apos for vazio falha")
var whileGuardDefect = false
try:
  discard runtimeWhileReturnGuard(emptyLoopFixture, [0], -1)
except IndexDefect:
  whileGuardDefect = true
check(whileGuardDefect, "oraculo runtime: indice negativo apos while vazio falha")
check(runtimeNestedIfLoopGuard(emptyLoopFixture, -1) == 1 and
      runtimeNestedIfLoopGuard([9], 0) == 9,
      "oraculo runtime: guarda direta em if dentro de loop continua valida")

# Requires de chamadas irmas nao pode usar ensures da propria
# chamada nem de uma irma: ambas podem violar o contrato.
checkFor("""
proc f(n: int): int {.requires: n > 0, ensures: n > 0 and result == 1.} =
  result = 1
proc g(n: int): int {.requires: n < 0, ensures: n < 0 and result == -1.} =
  result = -1
proc uses() =
  let n = 0
  let x = f(n) + g(n)
  echo x
""", [true, true, true, false, false], "chamadas irmas invalidas refutam com modelo")
checkFor("""
proc f(n: int): int {.requires: n > 0, ensures: n > 0 and result == 1.} =
  result = 1
proc g(n: int): int {.requires: n < 0, ensures: n < 0 and result == -1.} =
  result = -1
proc uses() =
  let x = f(1) + g(-1)
  echo x
""", [true, true, true, true, true], "chamadas irmas validas continuam provadas")
block:
  let candidate = """
proc f(n: int): int {.requires: n > 0, ensures: n > 0.} =
  result = 1
proc g(n: int): int {.requires: n < 0, ensures: n < 0.} =
  result = -1
proc uses() =
  let x = f(0) + g(0)
  echo x
"""
  let obs = obligations(candidate)
  check(uncheckedParts(candidate).len == 0, "sem aviso espurio: f(0) + g(0)")
  var rejected = 0
  for ob in obs:
    if "contrato de " in ob.desc and not checkWithZ3(ob, z3).proved:
      inc rejected
  check(rejected == 2, "requires constantes refutados: f(0) + g(0)")
block:
  let candidate = """
proc f(n: int): int {.requires: n > 0, ensures: n > 0.} =
  result = 1
proc g(n: int): int {.requires: n < 0, ensures: n < 0.} =
  result = -1
proc uses() =
  let x = g(0) + f(0)
  echo x
"""
  let obs = obligations(candidate)
  check(uncheckedParts(candidate).len == 0, "sem aviso espurio: g(0) + f(0)")
  var rejected = 0
  for ob in obs:
    if "contrato de " in ob.desc and not checkWithZ3(ob, z3).proved:
      inc rejected
  check(rejected == 2, "requires constantes refutados: g(0) + f(0)")
proc runtimeCallerF(n: int): int =
  doAssert n > 0
  result = 1
proc runtimeCallerG(n: int): int =
  doAssert n < 0
  result = -1
var runtimeBadCalls = 0
try:
  discard runtimeCallerF(0)
except AssertionDefect:
  inc runtimeBadCalls
try:
  discard runtimeCallerG(0)
except AssertionDefect:
  inc runtimeBadCalls
check(runtimeBadCalls == 2 and runtimeCallerF(1) + runtimeCallerG(-1) == 0,
      "oraculo runtime: duas precondicoes falsas e duas validas")
checkFor("""
proc inner(n: int): int {.requires: n > 0, ensures: result > 0.} =
  result = 1
proc outer(n: int): int {.requires: n > 0, ensures: result > 0.} =
  result = 1
proc uses() =
  let x = outer(inner(2))
  echo x
""", [true, true, true, true], "chamada aninhada valida nao quebra substituicao")
block:
  let candidate = """
proc inner(n: int): int {.requires: n > 0, ensures: n > 0 and result > 0.} =
  result = 1
proc outer(n: int): int {.requires: n > 0, ensures: result > 0.} =
  result = 1
proc uses() =
  let x = outer(inner(0))
  echo x
"""
  let obs = obligations(candidate)
  var rejectedInner = false
  for ob in obs:
    if "contrato de inner" in ob.desc and not checkWithZ3(ob, z3).proved:
      rejectedInner = true
  check(uncheckedParts(candidate).len == 0 and obs.len == 4 and rejectedInner, "chamada aninhada nao usa ensures externo para requires interno")
block:
  let candidate = """
proc f(x: int): int {.ensures: result > 0.} =
  result = 1
proc g(a: openArray[int]): int =
  result = f(a[a.len])
"""
  let avisos = uncheckedParts(candidate)
  check(avisos.join(" ").contains("argumento com acesso/conta"), "argumento com indice em chamada com ensures fica nao conferido")
block:
  let candidate = """
proc f(x: int): int {.ensures: result > 0.} =
  result = 1
proc g(n: int): int =
  result = f(n + 1)
"""
  let avisos = uncheckedParts(candidate)
  check(avisos.join(" ").contains("argumento com acesso/conta"), "argumento com conta em chamada com ensures fica nao conferido")
proc runtimeArgumentF(x: int): int =
  result = 1
proc runtimeArgumentIndex(a: openArray[int]): int =
  result = runtimeArgumentF(a[a.len])
proc runtimeArgumentArith(n: int): int =
  result = runtimeArgumentF(n + 1)
var hiddenIndexDefect = false
try:
  discard runtimeArgumentIndex([0])
except IndexDefect:
  hiddenIndexDefect = true
check(hiddenIndexDefect, "oraculo runtime: argumento indexado fora da faixa")
var hiddenOverflowDefect = false
try:
  discard runtimeArgumentArith(high(int))
except OverflowDefect:
  hiddenOverflowDefect = true
check(hiddenOverflowDefect, "oraculo runtime: argumento aritmetico estoura")
block:
  let candidate = """
proc f(x: int): int {.ensures: result > 0.} =
  result = 1
proc g(n: int): int {.ensures: result == n.} =
  result = n
proc h(n: int): int =
  result = f(g(n) + 1)
"""
  check(uncheckedParts(candidate).join(" ").contains("argumento com acesso/conta"), "conta escondida depois de chamada aninhada fica nao conferida")
proc runtimeNestedArgumentIdentity(n: int): int = n
proc runtimeNestedArgument(n: int): int =
  result = runtimeArgumentF(runtimeNestedArgumentIdentity(n) + 1)
var nestedHiddenOverflow = false
try:
  discard runtimeNestedArgument(high(int))
except OverflowDefect:
  nestedHiddenOverflow = true
check(nestedHiddenOverflow, "oraculo runtime: conta aninhada em argumento estoura")

# Fatia 14: break/continue com contexto. Guarda que sai por
# break/continue vale depois do if na mesma volta; caminho de
# zero voltas continua separado; codigo depois de break nao
# executa; invariante vale no ponto do break/continue.
checkFor(readFile("examples/fatia14_break_continue.nim"),
  [true, true, true, true, true, true, true, true, true, true,
   true, true, true, true, true, true, true, true, true, true,
   true],
  "fatia14 exemplo inteiro (busca/soma/guarda)")
checkFor(readFile("examples/fatia14_break_continue_errado.nim"),
  [true, true, true, true, true, false, true, true, false, true,
   true, true, true, true, true, true, true, false],
  "fatia14 errado: ensures do break, invariante no continue e zero voltas refutam")
checkFor("""
proc f(a: openArray[int], i: int): int {.requires: i < a.len.} =
  var j = 0
  while j < a.len:
    {.invariant: j >= 0 and j <= a.len.}
    inc j
    if i < 0:
      continue
    result = a[i]
""", [true, true, true, true, true],
  "guarda com continue prova indice depois do if")
checkFor("""
proc f(a: openArray[int], i: int): int {.requires: i < a.len.} =
  var j = 0
  while j < a.len:
    {.invariant: j >= 0 and j <= a.len.}
    if i >= 0:
      result = a[i]
    else:
      break
    inc j
""", [true, true, true, true, true],
  "break no else mantem invariante depois do if")
checkFor("""
proc f(a: openArray[int]): int {.ensures: result > 0.} =
  result = 1
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    break
    result = -999
    inc i
""", [true, true, true],
  "codigo depois de break nao executa nem muda ensures")
checkFor("""
proc f(a: openArray[int], c: int): int {.ensures: result > 0.} =
  result = -1
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    if c == 0:
      result = -2
      break
      return 1
    inc i
""", [true, true, true, true, false, false],
  "return depois de break nao cobre ramo nem ensures")
checkFor("""
proc f(a: openArray[int], i: int): int {.requires: i < a.len.} =
  if i < 0:
    for j in 0 ..< a.len:
      break
  result = a[i]
""", [false],
  "break de for interno nao vaza guarda externa")
checkFor("""
proc f(a: openArray[int]): int {.ensures: result > 0.} =
  var x = -1
  var j = 0
  while j < a.len:
    {.invariant: j >= 0 and j <= a.len.}
    if a[j] == 0:
      x = 1
      inc j
      continue
    inc j
  result = x
""", [true, true, true, true, true, true, false],
  "fato de antes do continue nao vaza pra depois do loop")
checkFor("""
proc f(a: openArray[int], i: int): int {.requires: i >= 0 and i < a.len, ensures: result >= 0 and result < a.len.} =
  result = i
  var j = 0
  while j < a.len:
    {.invariant: j >= 0 and j <= a.len.}
    if a[j] == 0:
      break
    inc j
""", [true, true, true, true, true, true, true],
  "caminho de saida por break no ensures com contexto do break")
checkFor("""
proc busca(a: openArray[int]): int {.ensures: result >= -1 and result < a.len.} =
  result = -1
  for i in 0 ..< a.len:
    if a[i] == 0:
      result = i
      break
""", [true, false],
  "result em for com break segue conservador no ensures")
checkFor("""
proc f(a: openArray[int]): int {.ensures: result == 0.} =
  result = 0
  for i in 0 ..< a.len:
    for j in 0 ..< a.len:
      if a[j] == 0:
        break
      discard a[i]
""", [true, true, true, true],
  "break aninhado sai so do loop interno")
check(not warnsAbout("""
proc f(n: int): int =
  while n > 0:
    break
  result = n
""", "`break`"), "break em while sem aviso (fatia 14)")
check(not warnsAbout("""
proc f(a: openArray[int]) =
  for i in 0 ..< a.len:
    continue
""", "`continue`"), "continue em for sem aviso (fatia 14)")
check(warnsAbout("""
proc f(a: openArray[int]) =
  for i in 0 ..< a.len:
    break externo
""", "com rótulo"), "break com rotulo avisado")
check(warnsAbout("""
proc f(n: int): int =
  continue
  result = n
""", "fora de loop"), "continue fora de loop avisado")
check(warnsAbout("""
proc f(a: openArray[int]) =
  for i in 0 ..< a.len:
    block:
      break
""", "não modelada"), "break dentro de block avisado")

# Oraculos runtime da fatia 14: mesmos corpos, sem pragmas.
proc runtimeBusca(a: openArray[int]): int =
  result = -1
  var i = 0
  while i < a.len:
    if a[i] == 0:
      result = i
      break
    inc i
proc runtimeSoma(a: openArray[int]): int =
  var total = 0
  var i = 0
  while i < a.len:
    if a[i] == 0:
      inc i
      continue
    total += a[i]
    inc i
  result = total
proc runtimeZeroVoltas(a: openArray[int]): int =
  result = -1
  var j = 0
  while j < a.len:
    result = 1
    break
check(runtimeBusca([3, 0, 5]) == 1 and runtimeBusca([3, 5]) == -1 and
      runtimeBusca(emptyLoopFixture) == -1,
      "oraculo runtime: busca com break e zero voltas")
check(runtimeSoma([1, 0, 2, 0, 3]) == 6,
      "oraculo runtime: soma com continue pulando zero")
check(runtimeZeroVoltas(emptyLoopFixture) == -1 and
      runtimeZeroVoltas([9]) == 1,
      "oraculo runtime: break nao cobre zero voltas")
# Regressao PR8: break pode sair de while interno com a condicao
# ainda verdadeira. Assumir a negacao criava contexto impossivel
# e provava falsamente a manutencao de um invariante externo.
checkFor("""
proc f(a: openArray[int]): int {.requires: a.len > 0, ensures: result == 0.} =
  var i = 0
  var j = 0
  while i < a.len:
    {.invariant: i == 0.}
    while j < 1:
      {.invariant: j == 0.}
      break
    inc i
  result = i
""", [true, false, true, true, true, true], "break interno nao assume condicao falsa e refuta invariante externo")
checkFor("""
proc f(a: openArray[int]): int {.requires: a.len > 0, ensures: result == 0.} =
  var i = 0
  var j = 0
  while i < a.len:
    {.invariant: i == 0.}
    while j < 1:
      {.invariant: j == 0.}
      if j == 0:
        break
      inc j
    inc i
  result = i
""", [true, false, false, true, true, true, true, true], "break interno condicional tambem refuta manutencao externa")
checkFor("""
proc f(a: openArray[int]): int {.requires: a.len <= 1.} =
  var i = 0
  var j = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len and j >= i and j >= 0 and j <= 1.}
    while j < 1:
      {.invariant: j >= 0 and j <= 1.}
      inc j
    inc i
  result = j
""", [true, true, true, true, true, true], "while interno sem break preserva condicao falsa na saida normal")
checkFor("""
proc f(a: openArray[int]): int =
  var i = 0
  var j = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    while j < 1:
      {.invariant: j == 0.}
      break
    inc i
  result = i
""", [true, true, true, true, true], "break interno com invariante externo valido continua prova")
# Oraculos runtime, mesmos corpos sem pragmas:
proc runtimeNestedBreakInvalidInvariant(a: openArray[int]): int =
  var i = 0
  var j = 0
  while i < a.len:
    while j < 1:
      break
    inc i
  result = i
proc runtimeNestedNormalExit(a: openArray[int]): int =
  var i = 0
  var j = 0
  while i < a.len:
    while j < 1:
      inc j
    inc i
  result = j
check(runtimeNestedBreakInvalidInvariant([0]) == 1,
      "oraculo runtime: break interno deixa condicao verdadeira e i=1")
check(runtimeNestedNormalExit([0]) == 1 and
      runtimeNestedNormalExit(emptyLoopFixture) == 0,
      "oraculo runtime: while interno sem break termina normalmente")
# Fatia 15 (1a parte): tupla/pairs sobre parametro.
# `for (i, v) in pairs(a):` e `for i, v in pairs(a):` com
# `a` parametro sao o enumerado da fatia 11. `for` sobre
# local continua NAO CONFERIDO; pairs sobre local/tabela/
# expressao, mpairs, items com tupla, tupla de 3 e
# desestruturacao aninhada seguem avisados.
let f15 = obligations(readFile("examples/fatia15_pairs.nim"))
check(f15.len == 8, "fatia15 exemplo gera 8 obrigacoes")
var f15Provadas = 0
for ob in f15:
  if checkWithZ3(ob, z3).proved: inc f15Provadas
check(f15Provadas == 8, "fatia15: 8/8 provadas (pairs)")
check(uncheckedParts(
        readFile("examples/fatia15_pairs.nim")).len == 0,
      "fatia15: sem nao-conferido")
let f15e = obligations(
  readFile("examples/fatia15_pairs_errado.nim"))
check(f15e.len == 3, "fatia15 errado gera 3 obrigacoes")
var f15eProvadas = 0
for ob in f15e:
  if checkWithZ3(ob, z3).proved: inc f15eProvadas
check(f15eProvadas == 0, "fatia15 errado: 0/3 provadas")
check(uncheckedParts(
        readFile("examples/fatia15_pairs_errado.nim")).len == 0,
      "fatia15 errado: sem nao-conferido")

checkFor("""
proc le(a: openArray[int]) {.requires: a[k] >= 0 and a[k] <= 1000.} =
  for (i, v) in pairs(a):
    echo v + 1
    discard a[i]
""", [true, true], "pairs com faixa prova elemento e indice")
checkFor("""
proc le(a: openArray[int]) =
  for (i, v) in pairs(a):
    echo v + 1
""", [false], "pairs sem faixa refuta overflow")
checkFor("""
proc le(a: openArray[int]): int =
  for (i, v) in pairs(a):
    if v == a[i]:
      result = 1
    else:
      result = 0
""", [true], "pairs: v == a[i] com indice garantido")
checkFor("""
proc le(a: openArray[int]) {.requires: a[0] <= 1000.} =
  for (i, v) in pairs(a):
    echo v + 1
""", [false], "pairs: elemento especifico nao transfere faixa")
checkFor("""
proc le(a: openArray[int]) =
  for (i, v) in pairs(a):
    {.assume: a[k] >= 0 and a[k] <= 1000.}
    echo v * 2
""", [true], "pairs: faixa no assume dentro do loop")
# sombra: requires do parametro i/v nao vale dentro, volta depois
checkFor("""
proc parametro(i: int, a: openArray[int]) {.requires: i > 0.} =
  for (i, v) in pairs(a):
    discard 10 div i
  discard 10 div i
""", [false, true], "pairs sombreia parametro i e restaura")
checkFor("""
proc parametro(v: int, a: openArray[int]) {.requires: v > 0.} =
  for (i, v) in pairs(a):
    discard 10 div v
  discard 10 div v
""", [false, true], "pairs sombreia parametro v e restaura")
# zero voltas: corpo/break nao cobre o caminho vazio
checkFor("""
proc f(a: openArray[int]): int {.ensures: result > 0.} =
  result = -1
  for (i, v) in pairs(a):
    result = 1
    break
""", [false], "pairs: break nao cobre zero voltas")
checkFor("""
proc f(a: openArray[int], t: int): int {.ensures: result > 0.} =
  result = -1
  if t == 0:
    for (i, v) in pairs(a):
      return 1
  else:
    return 1
""", [true, true, false],
  "pairs: retorno em loop vazio nao cobre if externo")
# break/continue dentro de pairs com contexto da fatia 14
checkFor("""
proc busca(a: openArray[int]): int {.ensures: result >= -1.} =
  result = -1
  for (i, v) in pairs(a):
    if v == 0:
      break
    discard a[i]
""", [true, true, true], "pairs: break com caminho de ensures")
checkFor("""
proc guarda(a: openArray[int], n: int) =
  for (i, v) in pairs(a):
    if n == 0:
      continue
    discard 10 div n
""", [true], "pairs: guarda que sai por continue")
checkFor("""
proc guarda(a: openArray[int], n: int) =
  for (i, v) in pairs(a):
    if n == 0:
      break
    discard 10 div n
""", [true], "pairs: guarda que sai por break")
# atribuir a i/v apaga limite/faixa
checkFor("""
proc le(a: openArray[int]) {.requires: a.len <= 1000 and a[k] >= 0 and a[k] <= 1000.} =
  for (i, v) in pairs(a):
    i = 9999
    discard a[i]
    v = 9223372036854775807
    echo v + 1
""", [false, false], "pairs: atribuir a i/v apaga limite e faixa")
# aninhado e dentro de while com invariante
checkFor("""
proc matriz(a, b: openArray[int]) {.requires: a[k] >= 0 and a[k] <= 1000 and b[m] >= 0 and b[m] <= 1000.} =
  for (i, v) in pairs(a):
    for (j, w) in pairs(b):
      echo v + w
""", [true], "pairs dentro de pairs")
checkFor("""
proc acumula(a: openArray[int]) {.requires: a.len <= 10000 and a[i] >= 0 and a[i] <= 1000.} =
  var total = 0
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len and total >= 0 and total <= i * 1000.}
    for (j, v) in pairs(a):
      echo total + v
    total += a[i]
    inc i
""", [true, true, true, true, true, true],
  "pairs dentro de while enxerga invariante")
# fora do escopo: avisado, um aviso so, sem prova declarada
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  var b = a
  for (i, v) in pairs(b):
    result = v
""").len == 1, "pairs sobre local avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  var b = a
  for v in b:
    result = v
""").len == 1, "for elemento sobre local segue avisado")
let sombraLocalPairs = """
proc le(a: openArray[int]) {.requires: a[k] >= 0 and a[k] <= 1000.} =
  var a = 1
  for (i, v) in pairs(a):
    echo v + 1
"""
check(uncheckedParts(sombraLocalPairs).len == 1 and
      not checkWithZ3(obligations(sombraLocalPairs)[0], z3).proved,
      "pairs com local sombreando parametro: avisado e nao prova")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (i, v, w) in pairs(a):
    result = v
""").len == 1, "tupla de 3 em pairs avisada")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (i, v) in mpairs(a):
    result = v
""").len == 1, "mpairs avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (i, v) in items(a):
    result = v
""").len == 1, "items com tupla avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (i, v) in pairs(a[0 .. 1]):
    result = v
""").len == 1, "pairs sobre expressao avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (i, (lo, hi)) in pairs(a):
    result = i
""").len >= 1, "desestruturacao aninhada em pairs avisada")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (i, v) in pairs(b):
    result = v
""").len == 1, "pairs sobre nao-parametro avisado")
check(uncheckedParts("""
proc le(a: openArray[int]): int =
  for (i, i) in pairs(a):
    result = i
""").len == 1, "pairs com nome repetido avisado")
# Oraculos runtime da fatia 15: mesmos corpos, sem pragmas.
proc runtimePairsSoma(a: openArray[int]): int =
  for (i, v) in pairs(a):
    result += v + i
proc runtimePairsZero(a: openArray[int]): int =
  result = -1
  for (i, v) in pairs(a):
    result = 1
    break
proc runtimePairsBusca(a: openArray[int]): int =
  result = -1
  for (i, v) in pairs(a):
    if v == 0:
      result = i
      break
proc runtimePairsContinue(a: openArray[int]): int =
  for (i, v) in pairs(a):
    if v == 0:
      continue
    result += v
check(runtimePairsSoma([10, 20, 30]) == 63 and
      runtimePairsSoma(emptyLoopFixture) == 0,
      "oraculo runtime: pairs soma indice e elemento")
check(runtimePairsZero(emptyLoopFixture) == -1 and
      runtimePairsZero([9]) == 1,
      "oraculo runtime: pairs break nao cobre zero voltas")
check(runtimePairsBusca([3, 0, 5]) == 1 and
      runtimePairsBusca([3, 5]) == -1 and
      runtimePairsBusca(emptyLoopFixture) == -1,
      "oraculo runtime: pairs busca com break")
check(runtimePairsContinue([1, 0, 2, 0, 3]) == 6,
      "oraculo runtime: pairs continue pulando zero")

# Independent conservative pairs-scope regressions: nonzero ordinal arrays
# produce nonzero/negative indexes; imported overload may yield anything.
for typ in ["array[1..3, int]", "array[-1..1, int]", "array[3, int]", "var seq[int]"]:
  let src = "proc f(a: " & typ & ", b: openArray[int]) {.requires: b.len >= a.len.} =\n" &
            "  for (i, v) in pairs(a):\n    discard b[i]\n"
  check(uncheckedParts(src).len > 0, "pairs refuses unsupported parameter " & typ)
  let obs = obligations(src)
  check(obs.len == 1 and not checkWithZ3(obs[0], z3).proved,
        "pairs does not invent index bounds for " & typ)
let overloadedPairs = """
import custom_iterator
proc f(a: openArray[int]) =
  for (i, v) in pairs(a):
    discard a[i]
"""
check(uncheckedParts(overloadedPairs).len > 0, "imported pairs not resolved by textual checker")
let importedObs = obligations(overloadedPairs)
check(importedObs.len == 1 and not checkWithZ3(importedObs[0], z3).proved,
      "no assumed index for imported pairs")
let declaredPairs = """
iterator pairs(a: openArray[int]): tuple[key,value:int] =
  yield (-1, 3)
proc f(a: openArray[int]) =
  for (i, v) in pairs(a):
    discard a[i]
"""
check(uncheckedParts(declaredPairs).len > 0, "declared pairs not resolved by textual checker")
let declaredObs = obligations(declaredPairs)
check(declaredObs.len == 1 and not checkWithZ3(declaredObs[0], z3).proved,
      "no assumed index for declared pairs")
let shadowPairsArray = """
proc f(a, b: openArray[int]) =
  for (i, a) in pairs(b):
    for (j, v) in pairs(a):
      discard b[j]
"""
check(uncheckedParts(shadowPairsArray).len > 0, "loop variable shadows pairs parameter")
# Invalid nested use above is lexical coverage only; not a runtime oracle.
checkFor("""
proc f(a, b: seq[int]) {.requires: b.len >= a.len.} =
  for (i, v) in pairs(a):
    discard b[i]
""", [true], "builtin pairs immutable seq still proves index")
proc nativePairsNonzero(a: array[1..3, int], b: openArray[int]) =
  for (i, v) in pairs(a):
    discard b[i]
proc nativePairsNegative(a: array[-1..1, int], b: openArray[int]) =
  for (i, v) in pairs(a):
    discard b[i]
var nonzero: array[1..3, int]
var negative: array[-1..1, int]
var caughtNonzero, caughtNegative: bool
try: nativePairsNonzero(nonzero, [0,1,2])
except IndexDefect: caughtNonzero = true
try: nativePairsNegative(negative, [0,1,2])
except IndexDefect: caughtNegative = true
check(caughtNonzero and caughtNegative, "runtime: ordinal arrays can index a zero-based vector unsafely")

# Pre-existing implicit two-binding enumeration invokes pairs too.
for typ in ["array[1..3, int]", "array[-1..1, int]", "array[3, int]", "var seq[int]"]:
  let src = "proc f(a: " & typ & ", b: openArray[int]) {.requires: b.len >= a.len.} =\n" &
            "  for i, v in a:\n    discard b[i]\n"
  check(uncheckedParts(src).len > 0, "implicit pairs refuses unsupported parameter " & typ)
  let obs = obligations(src)
  check(obs.len == 1 and not checkWithZ3(obs[0], z3).proved,
        "implicit pairs does not invent index bounds for " & typ)
let implicitOverloaded = overloadedPairs.replace("for (i, v) in pairs(a):",
                                                 "for i, v in a:")
check(uncheckedParts(implicitOverloaded).len > 0, "implicit pairs refuses imported overload")
let implicitObs = obligations(implicitOverloaded)
check(implicitObs.len == 1 and not checkWithZ3(implicitObs[0], z3).proved,
      "implicit pairs no assumed index for imported overload")
checkFor("""
proc f(a, b: seq[int]) {.requires: b.len >= a.len.} =
  for i, v in a:
    discard b[i]
""", [true], "builtin implicit pairs immutable seq still proves index")
proc runtimeImplicitNonzero(a: array[1..3, int], b: openArray[int]) =
  for i, v in a:
    discard b[i]
var implicitCaught = false
try: runtimeImplicitNonzero(nonzero, [0,1,2])
except IndexDefect: implicitCaught = true
check(implicitCaught, "runtime: implicit pairs ordinal array is not zero-based")


# Fatia 15 (2a parte, estreita): let local seq[int] de literal.
let f15b = obligations(readFile("examples/fatia15b_local_literal.nim"))
check(f15b.len == 8, "fatia15b exemplo gera 8 obrigacoes")
var f15bProvadas = 0
for ob in f15b:
  if checkWithZ3(ob, z3).proved: inc f15bProvadas
check(f15bProvadas == 8, "fatia15b: 8/8 provadas (local literal)")
check(uncheckedParts(
        readFile("examples/fatia15b_local_literal.nim")).len == 0,
      "fatia15b: sem nao-conferido")
let f15be = obligations(
  readFile("examples/fatia15b_local_literal_errado.nim"))
check(f15be.len == 4, "fatia15b errado gera 4 obrigacoes")
var f15beProvadas = 0
for ob in f15be:
  if checkWithZ3(ob, z3).proved: inc f15beProvadas
check(f15beProvadas == 1, "fatia15b errado: 1/4 provadas")
check(uncheckedParts(
        readFile("examples/fatia15b_local_literal_errado.nim")).len == 0,
      "fatia15b errado: sem nao-conferido")

checkFor("""
proc f(): int =
  let b: seq[int] = @[10, 20, 30]
  for v in b:
    echo v + 1
""", [true], "local literal: elemento com faixa real")
checkFor("""
proc f(): int =
  let b = @[-5, 7]
  for i, v in b:
    discard b[i] + v
""", [true, true], "local literal: enumerado indice e elemento")
checkFor("""
proc f(): int =
  let b = @[5, 6]
  for i, v in pairs(b):
    discard b[i]
""", [true], "local literal: pairs sem parenteses")
checkFor("""
proc f(n: int): int =
  let b = @[1, 2]
  for (i, v) in pairs(b):
    if n == 0:
      break
    discard 10 div n
""", [true], "local literal: guarda que sai por break")
checkFor("""
proc f(n: int): int =
  let b = @[1, 2]
  for v in b:
    if n == 0:
      continue
    discard 10 div n
""", [true], "local literal: guarda que sai por continue")
checkFor("""
proc f(i: int): int {.requires: i > 0.} =
  let b = @[1, 2]
  for i, v in b:
    discard 10 div i
  discard 10 div i
""", [false, true], "local literal: sombra de parametro restaura")
checkFor("""
proc f(): int =
  let b = @[1, 2]
  for i, v in b:
    i = 9999
    discard b[i]
    v = 9223372036854775807
    echo v + 1
""", [false, false], "local literal: atribuir a i/v apaga limite e faixa")
checkFor("""
proc f(): int {.ensures: result == 20.} =
  let b = @[10, 20, 30]
  result = b[1]
""", [true, true], "local literal: valor exato por indice literal")
checkFor("""
proc f(): int {.ensures: result == 3.} =
  let b: seq[int] = @[7, 8, 9]
  result = b.len
""", [true], "local literal: comprimento exato")
checkFor("""
proc f(): int =
  let b = @[4, 5, 6]
  for i in 0 ..< b.len:
    discard b[i]
""", [true], "local literal: intervalo ate b.len")
checkFor("""
proc f(a: openArray[int]) {.requires: a[k] >= 0 and a[k] <= 1000.} =
  let b = @[1, 2]
  for (i, v) in pairs(b):
    for (j, w) in pairs(a):
      echo v + w
""", [true], "local literal: pairs dentro de pairs de parametro")
# tres contraexemplos obrigatorios, com oraculo runtime abaixo
checkFor("""
proc f(): int {.ensures: result == 1.} =
  let b: seq[int] = @[]
  result = 0
  for v in b:
    result = 1
""", [false], "local literal vazio: zero voltas nao cobre ensures")
checkFor("""
proc f(): int {.ensures: result <= 1000.} =
  let b = @[2000]
  result = b[0]
""", [true, false], "local literal: elemento fora da faixa refuta")
checkFor("""
proc f(a: openArray[int]): int =
  let b = @[1, 2, 3]
  for i, v in b:
    discard a[i]
""", [false], "local literal: indice nao garante outro vetor")

# rejeicoes: cada forma fora do subset estreito avisa
for (nome, src) in [
  ("var literal", """
proc f(): int =
  var b = @[1, 2]
  for i, v in b:
    discard b[i]
"""),
  ("array ordinal", """
proc f(): int =
  let b: array[1..3, int] = [1, 2, 3]
  for i, v in b:
    discard b[i]
"""),
  ("newSeq", """
proc f(): int =
  let b = newSeq[int](3)
  for v in b:
    result = v
"""),
  ("copia de parametro", """
proc f(a: seq[int]): int =
  let b = a
  for v in b:
    result = v
"""),
  ("openArray local", """
proc f(a: openArray[int]): int =
  let b: openArray[int] = a
  for v in b:
    result = v
"""),
  ("mutacao add", """
proc f(): int =
  let b = @[1, 2]
  b.add(3)
  for v in b:
    result = v
"""),
  ("mutacao setLen", """
proc f(): int =
  let b = @[1, 2]
  b.setLen(0)
  for v in b:
    result = v
"""),
  ("mutacao del", """
proc f(): int =
  let b = @[1, 2]
  b.del(0)
  for v in b:
    result = v
"""),
  ("escrita em elemento", """
proc f(): int =
  let b = @[1, 2]
  b[0] = 9
  for v in b:
    result = v
"""),
  ("reatribuicao", """
proc f(): int =
  let b = @[1, 2]
  b = @[3]
  for v in b:
    result = v
"""),
  ("alias", """
proc f(): int =
  let b = @[1, 2]
  let c = b
  for v in c:
    result = v
"""),
  ("escape return", """
proc f(): seq[int] =
  let b = @[1, 2]
  return b
"""),
  ("chamada com local", """
proc g(a: seq[int]): int {.ensures: result >= 0.} =
  result = 0
proc f(): int =
  let b = @[1, 2]
  result = g(b)
"""),
  ("chamada com b.len", """
proc g(n: int): int {.ensures: result >= 0.} =
  result = 0
proc f(): int =
  let b = @[1, 2]
  result = g(b.len)
"""),
  ("elemento expressao", """
proc f(x: int): int =
  let b = @[1, x]
  for v in b:
    result = v
"""),
  ("elemento chamada", """
proc g(): int {.ensures: result >= 0.} =
  result = 0
proc f(): int =
  let b = @[1, g()]
  for v in b:
    result = v
"""),
  ("sombra de parametro", """
proc f(b: int): int =
  let b = @[1, 2]
  for v in b:
    result = v
"""),
  ("redeclaracao", """
proc f(): int =
  let b = @[1, 2]
  let b = @[3]
  for v in b:
    result = v
"""),
  ("variavel do loop com mesmo nome", """
proc f(): int =
  let b = @[1, 2]
  for b in b:
    result = b
"""),
  ("declaracao aninhada", """
proc f(n: int): int =
  if n == 0:
    let b = @[1, 2]
    for v in b:
      result = v
"""),
  ("vazio sem tipo", """
proc f(): int =
  let b = @[]
  for v in b:
    result = v
"""),
  ("tipo errado", """
proc f(): int =
  let b: seq[string] = @[1, 2]
  for v in b:
    result = v
"""),
  ("mpairs local", """
proc f(): int =
  let b = @[1, 2]
  for (i, v) in mpairs(b):
    result = v
"""),
  ("items tupla local", """
proc f(): int =
  let b = @[1, 2]
  for (i, v) in items(b):
    result = v
"""),
  ("pairs expressao local", """
proc f(): int =
  let b = @[1, 2, 3]
  for (i, v) in pairs(b[0 .. 1]):
    result = v
"""),
  ("assume sobre local", """
proc f(): int =
  let b = @[1, 2]
  {.assume: b.len == 99.}
  for v in b:
    result = v
"""),
  ("uso antes da declaracao", """
proc f(): int =
  for v in b:
    result = v
  let b = @[1, 2]
"""),
  ("import pairs local", """
import custom_iterator
proc f(): int =
  let b = @[1, 2]
  for (i, v) in pairs(b):
    discard b[i]
"""),
]:
  check(uncheckedParts(src).len > 0,
        "local literal fora do subset avisado: " & nome)
# var literal nao ganha fato de indice
let varLit = """
proc f(): int =
  var b = @[1, 2]
  for i, v in b:
    discard b[i]
"""
check(not checkWithZ3(obligations(varLit)[0], z3).proved,
      "var literal: indice nao prova")

# Oraculos runtime da fatia 15b: corpos reais compilados.
proc runtimeLitVazio(): int =
  let b: seq[int] = @[]
  result = 0
  for v in b:
    result = 1
proc runtimeLitFaixa(): int =
  let b = @[2000]
  result = b[0]
proc runtimeLitOutro(a: openArray[int]): int =
  let b = @[1, 2, 3]
  for i, v in b:
    discard a[i]
    result = i
proc runtimeLitSoma(): int =
  let b: seq[int] = @[10, 20, 30]
  for v in b:
    result += v
check(runtimeLitVazio() == 0,
      "oraculo runtime: literal vazio devolve 0, nao 1")
check(runtimeLitFaixa() == 2000 and runtimeLitFaixa() > 1000,
      "oraculo runtime: elemento literal 2000 fora da faixa")
var litOutroDefect = false
try:
  discard runtimeLitOutro([0, 0])
except IndexDefect:
  litOutroDefect = true
check(litOutroDefect,
      "oraculo runtime: indice do local estoura outro vetor")
check(runtimeLitSoma() == 60,
      "oraculo runtime: soma do literal confere")


# A local literal can only use the built-in length and indexing.
let localOverload = """
proc len(a: seq[int]): int =
  7
proc f(): int {.ensures: result == 3.} =
  let a: seq[int] = @[1, 2, 3]
  result = a.len
"""
check(uncheckedParts(localOverload).len > 0,
      "local literal with custom len is explicitly unchecked")
let localOverloadObs = obligations(localOverload)
check(localOverloadObs.len == 1 and
      not checkWithZ3(localOverloadObs[0], z3).proved,
      "custom len does not prove builtin length")
proc runtimeLocalLength(): int =
  proc len(a: seq[int]): int = 7
  let a: seq[int] = @[1, 2, 3]
  result = a.len
check(runtimeLocalLength() == 7, "runtime local len overload is seven")

let localImported = """
import std/sequtils
proc f(): int {.ensures: result == 3.} =
  let a: seq[int] = @[1, 2, 3]
  result = a.len
"""
check(uncheckedParts(localImported).len > 0,
      "local literal in module with import stays unchecked")
check(not checkWithZ3(obligations(localImported)[0], z3).proved,
      "imported module does not make literal length a fact")

# Fatia 16: diagnostico opt-in, sem semantica nova. uncheckedParts,
# obrigacoes e resultados identicos; codigo so classifica o aviso.
proc diagCodes(src: string): seq[string] =
  for d in uncheckedDiagnostics(src): result.add d.code

let diagImport = uncheckedDiagnostics(localImported)
check(diagImport.len == uncheckedParts(localImported).len and
      diagImport.len > 0 and
      diagImport[0].unchecked == uncheckedParts(localImported)[0],
      "diagnostico preserva uncheckedParts intacto e na ordem")
check("origem-ambigua" in diagCodes(localImported),
      "diagnostico: literal com import e origem-ambigua")
check("origem-ambigua" in diagCodes(localOverload),
      "diagnostico: len sobrecarregado e origem-ambigua")
let diagEscape = """
proc f(): int =
  let b: seq[int] = @[1, 2, 3]
  result = b.len
  echo b
"""
check(uncheckedParts(diagEscape).len > 0 and
      "origem-uso-ambiguo" in diagCodes(diagEscape),
      "diagnostico: causa nao distinguida e origem-uso-ambiguo")
check("tipo-fora-do-subset" in diagCodes(
  "proc f(x: float): int =\n  result = 1\n"),
  "diagnostico: tipo float")
check("mutacao-nao-modelada" in diagCodes(
  "proc f(a: openArray[int]): int =\n  a[0] = 1\n  result = a[0]\n"),
  "diagnostico: escrita em vetor")
check("chamada-sem-contrato" in diagCodes(
  "proc f(): int =\n  result = externa()\n"),
  "diagnostico: chamada sem contrato")
check("sem-faixa-de-elemento" in diagCodes("""
proc f(a: openArray[int]): int {.requires: a.len > 0.} =
  result = a[0] + 1
"""),
  "diagnostico: overflow sem faixa de elemento")
check("formato-de-for-nao-modelado" in diagCodes("""
proc f(): int =
  var b = @[1, 2, 3]
  for v in b:
    result += v
"""),
  "diagnostico: for sobre var local nao modelado")
check("construcao-fora-do-subset" in diagCodes("""
proc f(x: int): int =
  case x
  of 1: result = 1
  else: result = 0
"""),
  "diagnostico: case fora do subset")
check("rotulo-nao-modelado" in diagCodes("""
proc f(a: openArray[int]): int =
  for v in a:
    break rotulo
  result = 0
"""),
  "diagnostico: break com rotulo")
# paridade: diagnostico nao muda obrigacoes nem resultados Z3
for exemplo in ["examples/fatia7_ravel_original.nim",
                "examples/fatia7_ravel_contrato.nim",
                "examples/fatia9_fjliteral_original.nim",
                "examples/fatia9_fjliteral_contrato.nim",
                "examples/fatia11_montadora_original.nim",
                "examples/fatia11_montadora_contrato.nim",
                "examples/fatia6_fora_do_subset.nim"]:
  let srcEx = readFile(exemplo)
  let obsAntes = obligations(srcEx)
  let diagEx = uncheckedDiagnostics(srcEx)
  let obsDepois = obligations(srcEx)
  check(obsAntes.len == obsDepois.len and
        diagEx.len == uncheckedParts(srcEx).len,
        "paridade diagnostico contagens: " & exemplo)
  var mesmos = obsAntes.len == obsDepois.len
  for i in 0..<obsAntes.len:
    if obsAntes[i].desc != obsDepois[i].desc or
       checkWithZ3(obsAntes[i], z3).proved !=
         checkWithZ3(obsDepois[i], z3).proved:
      mesmos = false
  check(mesmos, "paridade diagnostico obrigacoes/resultados: " & exemplo)
  var textos = diagEx.len == uncheckedParts(srcEx).len
  for i in 0..<diagEx.len:
    if diagEx[i].unchecked != uncheckedParts(srcEx)[i] or
       diagEx[i].code.len == 0 or diagEx[i].explanation.len == 0:
      textos = false
    if "remova" in diagEx[i].explanation.toLowerAscii or
       "remover" in diagEx[i].explanation.toLowerAscii:
      textos = false
  check(textos, "paridade diagnostico textos/sem recomendacao: " & exemplo)
let grupos = diagnosticGroups(readFile("examples/fatia6_fora_do_subset.nim"))
var somaGrupos = 0
for g in grupos: somaGrupos += g.count
check(grupos.len > 0 and somaGrupos ==
      uncheckedParts(readFile("examples/fatia6_fora_do_subset.nim")).len,
      "diagnostico: agrupamento soma todos os avisos")
check(uncheckedDiagnostics(
        readFile("examples/fatia15b_local_literal.nim")).len == 0,
      "diagnostico: exemplo provado inteiro sem aviso novo")

# Diagnostic classification must not infer causes from the excerpt.
let diagSnippet = """
proc f(): int =
  var floatCount = @[1, 2]
  result = floatCount.len
"""
let snippetItems = uncheckedDiagnostics(diagSnippet)
check(snippetItems.len == 1 and snippetItems[0].code == "operador-fora-do-subset",
      "float in identifier excerpt does not become float diagnostic")
check(snippetItems[0].unchecked == uncheckedParts(diagSnippet)[0],
      "diagnostic correction preserves original warning")
check("float-fora-do-subset" in diagCodes("""
proc f(): int =
  discard 1.5
"""), "actual float literal still receives float diagnostic")
echo "OK total ", checks, " checks"
