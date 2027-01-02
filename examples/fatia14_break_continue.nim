## Fatia 14: break/continue com contexto.
## busca: break dentro de if sai com result = i (caminho do
## if provado com condicao + invariante); zero voltas devolve
## -1 (caminho do fim, separado). soma: continue pula o zero
## depois de avancar i, e o invariante vale no ponto do
## continue. guarda: depois do if que da break, i >= 0 vale
## na mesma volta.

proc busca(a: openArray[int]): int {.ensures: result >= -1 and result < a.len.} =
  result = -1
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    if a[i] == 0:
      result = i
      break
    inc i

proc soma(a: openArray[int]): int {.requires: a.len <= 1000 and a[i] >= 0 and a[i] <= 1000, ensures: result >= 0 and result <= 1000000.} =
  var total = 0
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len and total >= 0 and total <= i * 1000.}
    if a[i] == 0:
      inc i
      continue
    total += a[i]
    inc i
  result = total

proc guarda(a: openArray[int], i: int): int {.requires: i < a.len.} =
  var j = 0
  while j < a.len:
    {.invariant: j >= 0 and j <= a.len.}
    if i < 0:
      break
    result = a[i]
    inc j
