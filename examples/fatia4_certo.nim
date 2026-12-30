# Fatia 4: código realista estilo montadora/torchnim — somar vetor de
# atributos, termo de dano peso*base, média com divisão. A faixa dos
# elementos no requires/assume é o que permite provar que a[i] + b[i]
# e peso[i] * base[i] não estouram o int.
# Esperado: 12 obrigações, 12 provadas.
proc somaAtributos(a, b: openArray[int]) {.requires: a.len == b.len and a[i] >= -100000 and a[i] <= 100000 and b[i] >= -100000 and b[i] <= 100000.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]

proc termoDano(peso, base: openArray[int]) {.requires: peso.len == base.len and peso[i] >= 0 and peso[i] <= 1000 and base[i] >= 0 and base[i] <= 100000.} =
  for i in 0 ..< peso.len:
    let termo = peso[i] * base[i]
    echo termo

proc somaComAssume(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    {.assume: a[i] >= -1000 and a[i] <= 1000 and b[i] >= -1000 and b[i] <= 1000.}
    echo a[i] + b[i]

proc mediaDano(total, n: int) {.requires: total >= 0 and n > 0, ensures: result >= 0.} =
  result = total div n

proc usa(a, b: openArray[int]) {.requires: a.len == b.len and a[i] >= -100000 and a[i] <= 100000 and b[i] >= -100000 and b[i] <= 100000.} =
  somaAtributos(a, b)
