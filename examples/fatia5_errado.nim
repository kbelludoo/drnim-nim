# Fatia 5, caso errado: o mesmo kernel sem teto de tamanho.
# Índice, multiplicação, invariante e inc continuam provando, mas
# sem limite de elementos o acumulador pode passar do int e o
# ensures de teto não se sustenta — é exatamente o buraco que a
# prova de índice sozinha (2026-12-30) não fechava.
# Esperado: 8 obrigações, 6 provadas, 2 refutadas (acumulação e
# ensures), com contraexemplo.
proc somaPonderada(peso, base: openArray[int]) {.requires: peso.len == base.len and peso[i] >= 0 and peso[i] <= 1000 and base[i] >= 0 and base[i] <= 100000, ensures: result >= 0 and result <= 1000000000000.} =
  var total = 0
  var i = 0
  while i < peso.len:
    {.invariant: i >= 0 and i <= peso.len and total >= 0 and total <= i * 100000000.}
    total += peso[i] * base[i]
    inc i
  result = total
