# Fatia 15 (1a parte): tupla/pairs sobre parametro.
# `for (i, v) in pairs(a):` e `for i, v in pairs(a):` com
# `a` parametro do proc sao o enumerado da fatia 11:
# 0 <= i < a.len, v == a[i], faixa esquematica do requires
# vale para v, zero voltas e break/continue (fatia 14) com
# o mesmo contexto. `for` sobre local continua NAO
# CONFERIDO (sem modelo seguro de estado/aliasing).
proc somaPairs(a: openArray[int]) {.requires: a.len <= 10000 and a[k] >= 0 and a[k] <= 1000.} =
  for (i, v) in pairs(a):
    echo v + 1
    echo a[i]

proc somaPairsSemParenteses(a: openArray[int]) {.requires: a[k] >= 0 and a[k] <= 1000.} =
  for i, v in pairs(a):
    echo v + 1

proc buscaPairs(a: openArray[int]): int {.ensures: result >= -1.} =
  result = -1
  for (i, v) in pairs(a):
    if v == 0:
      break
    discard a[i]

proc guardaContinue(a: openArray[int], n: int) =
  for (i, v) in pairs(a):
    if n == 0:
      continue
    discard 10 div n

proc matrizPairs(a, b: openArray[int]) {.requires: a[k] >= 0 and a[k] <= 1000 and b[m] >= 0 and b[m] <= 1000.} =
  for (i, v) in pairs(a):
    for (j, w) in pairs(b):
      echo v + w
