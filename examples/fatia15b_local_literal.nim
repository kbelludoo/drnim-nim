# Fatia 15 (2a parte, estreita): let local seq[int] de
# literal inteiro. Comprimento e faixa de valores vem do
# literal; zero voltas e caminho separado. Todo o resto
# (var, array, newSeq, copia, openArray local, mutacao,
# alias, escape, chamada com o local, sombra ambigua)
# continua NAO CONFERIDO.
proc elemento(): int =
  let b: seq[int] = @[10, 20, 30]
  for v in b:
    echo v + 1

proc enumerado(): int =
  let b = @[10, 20, 30]
  for i, v in b:
    discard b[i] + v

proc pares(): int =
  let b = @[5, 0, 6]
  for (i, v) in pairs(b):
    if v == 0:
      break
    discard b[i]

proc guarda(n: int): int =
  let b = @[1, 2]
  for v in b:
    if n == 0:
      continue
    discard 10 div n

proc direto(): int {.ensures: result == 20.} =
  let b = @[10, 20, 30]
  result = b[1]

proc comprimento(): int {.ensures: result == 3.} =
  let b: seq[int] = @[7, 8, 9]
  result = b.len
