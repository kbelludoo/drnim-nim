# Fatia 12: contexto dentro de while. Antes, while dentro de
# while e if/for dentro de while eram avisados como nao
# conferidos e o corpo do while era lido em bloco plano, sem o
# contexto de fora. Agora as tres combinacoes conferem de
# verdade, enxergando condicao/invariante do loop de fora,
# limite do for e condicao do if:
# - somaMatrizWhile: o while de dentro usa a condicao e o
#   invariante do de fora (i < a.len, i >= 0) pra provar a[i],
#   e o proprio invariante pra provar b[j]. A manutencao do
#   invariante de fora passa pelo loop interno como valor
#   desconhecido + invariante dele, nao como uma volta so.
# - proximo: o if dentro do while usa a condicao dele
#   (i + 1 < a.len) junto do invariante (i >= 0) pra provar
#   a[i + 1]; a manutencao do invariante gera um caminho por
#   ramo do if.
# - somaLinhas: o for dentro do while usa a condicao e o
#   invariante do while pra provar a[i] e o proprio limite
#   pra provar b[j].
# Esperado: 22 obrigacoes, 22 provadas, 0 nao conferidos, exit 0.
proc somaMatrizWhile(a, b: openArray[int]) {.requires: a.len <= 10000 and b.len <= 10000 and a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    var j = 0
    while j < b.len:
      {.invariant: j >= 0 and j <= b.len.}
      echo a[i] + b[j]
      inc j
    inc i

proc proximo(a: openArray[int]) {.requires: a.len <= 10000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    if i + 1 < a.len:
      echo a[i + 1]
    inc i

proc somaLinhas(a, b: openArray[int]) {.requires: a.len <= 10000 and b.len <= 10000 and a[i] >= 0 and a[i] <= 1000 and b[j] >= 0 and b[j] <= 1000.} =
  var i = 0
  while i < a.len:
    {.invariant: i >= 0 and i <= a.len.}
    for j in 0 ..< b.len:
      echo a[i] + b[j]
    inc i
