# Fatia 4, casos errados: faixa de elemento sem teto não impede
# overflow em a[i] + b[i], e dividir por -1 sem limitar o dividendo
# pode ser low(int) div -1. Sem faixa nenhuma (somaSemFaixa) o
# overflow de vetor nem gera obrigação — limite documentado.
# Esperado: 6 obrigações, 4 provadas (índices), 2 refutadas.
proc somaFraca(a, b: openArray[int]) {.requires: a.len == b.len and a[i] >= 0 and b[i] >= 1.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]

proc divideMenosUm(a, b: int) {.requires: b == -1.} =
  result = a div b

proc somaSemFaixa(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]
