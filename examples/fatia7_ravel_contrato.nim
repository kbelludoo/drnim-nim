# Fatia 7: o mesmo ravel real do torchnim com o contrato que
# falta nele: idx e shape com o mesmo tamanho, no maximo 6
# dimensoes, cada dimensao 1..1000 e cada indice 0..999 (faixas
# realistas de tensor; o teto do total e 1000^6 - 1). O
# invariante diz o teto do total apos cada numero de voltas.
# Esperado: 8 obrigacoes, 8 provadas, 0 nao conferidos.
# No torchnim, o conserto minimo equivalente e um
# doAssert idx.len == shape.len na entrada do ravel.
proc ravelTorchnim(idx, shape: openArray[int]): int {.requires: idx.len == shape.len and shape.len <= 6 and shape[i] >= 1 and shape[i] <= 1000 and idx[i] >= 0 and idx[i] <= 999, ensures: result >= 0 and result <= 999999999999999999.} =
  var total = 0
  var i = 0
  while i < shape.len:
    {.invariant: i >= 0 and i <= shape.len and total >= 0 and ((i == 0 and total <= 0) or (i == 1 and total <= 999) or (i == 2 and total <= 999999) or (i == 3 and total <= 999999999) or (i == 4 and total <= 999999999999) or (i == 5 and total <= 999999999999999) or (i == 6 and total <= 999999999999999999)).}
    total = total * shape[i] + idx[i]
    inc i
  result = total
