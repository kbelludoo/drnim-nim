# Fatia 3: divisão segura, overflow provado com faixa no requires
# (o DrNim oficial não prova overflow) e ensures por caminho if/else.
proc media(a, b: int) {.requires: a >= 0 and b > 0, ensures: result >= 0.} =
  result = a div b

proc somaSegura(a, b: int) {.requires: a >= -1000000 and a <= 1000000 and b >= -1000000 and b <= 1000000, ensures: result <= 2000000.} =
  result = a + b

proc positivoDe(n: int) {.requires: n >= -1000000 and n <= 1000000 and n != 0, ensures: result > 0.} =
  if n > 0:
    return n
  else:
    return -n
