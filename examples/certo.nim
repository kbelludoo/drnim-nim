# Caso certo: o requires vale dentro do corpo.
# O DrNim oficial NAO provou o b[i] daqui no teste de 2026-12-30.
proc soma(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]

proc positivo(n: int) {.requires: n > 0.} =
  discard

proc usa(a, b: openArray[int]) =
  if a.len == b.len:
    soma(a, b)
  positivo(3)
