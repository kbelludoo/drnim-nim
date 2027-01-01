# Fatia 6: código fora do subset não passa mais em silêncio.
# As obrigações geradas até provam (índices), mas sobra parte não
# conferida — a CLI lista cada uma como NÃO CONFERIDO e sai com
# código 3, em vez de fingir sucesso inteiro.
# Esperado: obrigações provadas + avisos de não conferido, exit 3.

proc somaSemFaixa(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]

proc classifica(n: int): int =
  case n
  of 1:
    result = 1
  else:
    result = 0

proc metade(x: float): float =
  result = x / 2.0

echo "topo"
