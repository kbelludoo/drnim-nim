# Fatia 15 errado: sem faixa o overflow refuta, zero
# voltas nao e coberto pelo corpo e atribuir ao indice
# apaga o limite. Esperado: refutadas com contraexemplo,
# exit 1.
proc semFaixa(a: openArray[int]) =
  for (i, v) in pairs(a):
    echo v + 1

proc zeroVoltas(a: openArray[int]): int {.ensures: result > 0.} =
  result = -1
  for (i, v) in pairs(a):
    result = 1
    break

proc atribuiIndice(a: openArray[int]) {.requires: a.len <= 1000.} =
  for (i, v) in pairs(a):
    i = 9999
    discard a[i]
