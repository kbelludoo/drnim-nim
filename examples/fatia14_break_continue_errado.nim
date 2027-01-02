## Fatia 14, casos que tem que REFUTAR:
## quebraEnsures: o caminho do break devolve -2.
## continueQuebra: continue depois de total += 1 sem avancar
## i quebra o invariante total == i no ponto da volta.
## zeroVoltas: break com result = 1 nao cobre o caminho de
## zero voltas, que devolve -1.

proc quebraEnsures(a: openArray[int]): int {.ensures: result >= -1.} =
  result = -1
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    if a[i] == 0:
      result = -2
      break
    inc i

proc continueQuebra(a: openArray[int]): int {.requires: a.len <= 1000.} =
  var total = 0
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len and total == i.}
    if a[i] == 0:
      total += 1
      continue
    total += 1
    inc i
  result = total

proc zeroVoltas(a: openArray[int]): int {.ensures: result > 0.} =
  result = -1
  var j = 0
  while j < a.len:
    {.invariant: j >= 0 and j <= a.len.}
    result = 1
    break
