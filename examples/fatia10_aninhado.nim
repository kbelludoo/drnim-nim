# Fatia 10: contexto aninhado. O bloco de dentro enxerga as
# condicoes e limites do bloco de fora:
# - busca: o if de fora garante i >= 0 e a guarda com return do
#   if de dentro garante i < a.len nas linhas seguintes do ramo;
#   juntos provam o indice a[i]. Antes da fatia 10 o contexto
#   de fora se perdia e o indice refutava.
# - somaMatriz: o for de dentro enxerga o limite do for de fora
#   (i < a.len) e o proprio limite (j < colunas <= a.len ==
#   b.len); juntos provam a[i] e b[j] e o overflow da soma com
#   as faixas dos elementos escritas no requires.
# Esperado: 8 obrigacoes, 8 provadas, 0 nao conferidos, exit 0.
proc busca(a: openArray[int], i: int): int {.requires: a.len <= 1000 and a[i] >= 0 and a[i] <= 1000, ensures: result >= 0 and result <= 1000.} =
  result = 0
  if i >= 0:
    if i >= a.len:
      return 0
    result = a[i]

proc somaMatriz(a, b: openArray[int], colunas: int): int {.requires: a.len == b.len and colunas >= 1 and colunas <= a.len and a.len <= 10000 and a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000, ensures: result >= 0.} =
  result = 0
  for i in 0 ..< a.len:
    for j in 0 ..< colunas:
      echo a[i] + b[j]
