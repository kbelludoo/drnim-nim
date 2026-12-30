# Fatia 3, casos errados: divisão sem garantir divisor, soma sem
# faixa (overflow possível) e ensures que quebra no caminho else.
# Esperado: 1 provada (caminho if), 3 refutadas com contraexemplo.
proc divide(a, b: int): int =
  result = a div b

proc soma(a, b: int): int =
  result = a + b

proc positivoDe(n: int) {.requires: n >= -1000000 and n <= 1000000 and n != 0, ensures: result > 0.} =
  if n > 0:
    return n
  else:
    return n
