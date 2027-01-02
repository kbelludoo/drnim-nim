# Fatia 13: `for v in a:` so com o elemento (sem indice), com
# `a` parametro do proc, entra na prova. Era avisado como nao
# conferido. No corpo, `v` e o elemento corrente: a faixa
# esquematica escrita no requires/assume (`a[i] >= 0 and
# a[i] <= 1000`, com `i` nome esquematico) vale para `v`,
# como no enumerado da fatia 11 vale via `v == a[i]`. Sem
# faixa escrita, a obrigacao de overflow de `v + 1` e gerada
# e refuta com contraexemplo, igual ao enumerado.
# - somaElementos: faixa no requires prova `v + 1`.
# - matrizElementos: for elemento dentro de for elemento,
#   cada um com a faixa do seu vetor.
# - comAssume: faixa esquematica no assume dentro do loop.
# - acumulaComInvariante: for elemento dentro de while
#   enxerga o invariante (total limitado por volta) junto da
#   faixa de `v`; a acumulacao `total += a[i]` segue o
#   desenho da fatia 5 (invariante carrega o acumulador).
# Esperado: 9 obrigacoes, 9 provadas, 0 nao conferidos,
# exit 0.
proc somaElementos(a: openArray[int]) {.requires: a.len <= 10000 and a[i] >= 0 and a[i] <= 1000.} =
  for v in a:
    echo v + 1

proc matrizElementos(a, b: openArray[int]) {.requires: a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  for v in a:
    for w in b:
      echo v + w

proc comAssume(a: openArray[int]) =
  for v in a:
    {.assume: a[k] >= 0 and a[k] <= 1000.}
    echo v * 2

proc acumulaComInvariante(a: openArray[int]) {.requires: a.len <= 10000 and a[i] >= 0 and a[i] <= 1000.} =
  var total = 0
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len and total >= 0 and total <= i * 1000.}
    for v in a:
      echo total + v
    total += a[i]
    inc i
