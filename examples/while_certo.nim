# Fatia 2: while com invariant prova índice seguro dentro do loop.
# O invariante (i >= 0) vale na entrada, se mantém a cada volta,
# e junto da condição (i < a.len) garante que a[i] é seguro.
proc percorre(a: openArray[int]) =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0.}
    echo a[i]
    inc i
