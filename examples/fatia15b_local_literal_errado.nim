# Fatia 15b errado: vazio nao cobre ensures de iteracao,
# elemento literal fora da faixa declarada refuta pelo valor
# exato e indice do local nao garante outro vetor.
# Esperado: refutadas com contraexemplo, exit 1.
proc vazio(): int {.ensures: result == 1.} =
  let b: seq[int] = @[]
  result = 0
  for v in b:
    result = 1

proc foraDaFaixa(): int {.ensures: result <= 1000.} =
  let b = @[2000]
  result = b[0]

proc outroVetor(a: openArray[int]): int =
  let b = @[1, 2, 3]
  for i, v in b:
    discard a[i]
