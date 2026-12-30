# Caso errado: sem garantia de tamanhos, negativo onde nao pode,
# e acesso um passo depois do fim. Tudo tem que ser refutado.
proc soma(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]

proc positivo(n: int) {.requires: n > 0.} =
  discard

proc usa(a, b: openArray[int]) =
  soma(a, b)
  positivo(-3)
  echo a[a.len]
