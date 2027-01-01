# Fatia 7: trecho real do torchnim (src/torchnim/tensor.nim,
# proc ravel) como ele esta hoje, sem contrato. O corpo anda
# pelo tamanho de shape e le idx[i] sem conferir se idx tem o
# mesmo tamanho: se idx for mais curto, quebra em runtime.
# (Parametros agrupados idx, shape: mesmo significado, formato
# do subset.) Esperado: 2 obrigacoes, 1 provada (shape[i]),
# 1 refutada (idx[i], contraexemplo idx vazio e shape com 1),
# overflow avisado como nao conferido (sem faixa escrita).
proc ravel(idx, shape: openArray[int]): int =
  for i in 0 ..< shape.len:
    result = result * shape[i] + idx[i]
