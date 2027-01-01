# Fatia 5: kernel de soma ponderada provado inteiro — índice,
# multiplicação, acumulação e inc — para poder desligar as
# checagens de índice/overflow só neste trecho, com prova completa.
# As faixas: peso[i] em 0..1000, base[i] em 0..100000 (termo até
# 100_000_000), no máximo 10000 elementos (total até 10^12, longe
# do teto do int). O invariante carrega o acumulador volta a volta:
# depois de i voltas, total <= i * 100_000_000.
# Esperado: 8 obrigações, 8 provadas.
proc somaPonderada(peso, base: openArray[int]) {.requires: peso.len == base.len and peso.len <= 10000 and peso[i] >= 0 and peso[i] <= 1000 and base[i] >= 0 and base[i] <= 100000, ensures: result >= 0 and result <= 1000000000000.} =
  var total = 0
  var i = 0
  while i < peso.len:
    {.invariant: i >= 0 and i <= peso.len and total >= 0 and total <= i * 100000000.}
    total += peso[i] * base[i]
    inc i
  result = total
