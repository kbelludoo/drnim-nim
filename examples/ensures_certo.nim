# Fatia 2: ensures compõe entre funções.
# g promete devolver positivo; quem chama pode usar essa promessa:
# fac(g()) prova, e let x = g() seguido de fac(x) também.
proc g(): int {.ensures: result > 0.} =
  result = 10

proc fac(n: int) {.requires: n > 0.} =
  discard

proc usa() =
  fac(g())
  let x = g()
  fac(x)
