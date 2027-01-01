## Benchmark da fatia 5: o kernel de soma ponderada de
## examples/fatia5_certo.nim (provado 8/8 pelo drnim-nim: índice,
## multiplicação, acumulação e inc) rodando com as checagens de
## índice/overflow ligadas e desligadas SÓ dentro do kernel.
##
## Os dados respeitam exatamente as faixas da prova: 10000
## elementos (o teto provado), peso em 0..1000, base em 0..100000.
## Rodadas intercaladas (ligada, desligada, ligada, ...) e mediana,
## para não medir só o aquecimento da máquina. Os dois lados têm
## que dar o mesmo total em toda rodada, senão o bench falha.
##
## Rodar: nim c -d:release -r benchmarks/bench_soma_ponderada.nim

import std/[monotimes, times, algorithm, strformat]

const N = 10_000          # teto de tamanho da prova
const Reps = 30_000       # voltas do kernel por rodada
const Rounds = 11

{.push boundChecks: on, overflowChecks: on.}
proc somaComChecagem(peso, base: openArray[int]): int =
  var total = 0
  var i = 0
  while i < peso.len:
    total += peso[i] * base[i]
    inc i
  total
{.pop.}

{.push boundChecks: off, overflowChecks: off.}
proc somaSemChecagem(peso, base: openArray[int]): int =
  var total = 0
  var i = 0
  while i < peso.len:
    total += peso[i] * base[i]
    inc i
  total
{.pop.}

proc mediana(xs: seq[float]): float =
  var s = xs.sorted()
  s[s.len div 2]

when isMainModule:
  var peso = newSeq[int](N)
  var base = newSeq[int](N)
  var estado = 0x2545F491'u32
  proc rnd(): uint32 =
    estado = estado * 1664525'u32 + 1013904223'u32
    estado shr 16
  for i in 0 ..< N:
    peso[i] = int(rnd() mod 1001)        # 0..1000, faixa da prova
    base[i] = int(rnd() mod 100_001)     # 0..100000, faixa da prova

  let esperado = somaComChecagem(peso, base)
  doAssert somaSemChecagem(peso, base) == esperado

  var temposCom: seq[float] = @[]
  var temposSem: seq[float] = @[]
  var razoes: seq[float] = @[]
  # ordem alternada por rodada e razão pareada (com/sem na mesma
  # rodada): em máquina compartilhada o relógio absoluto oscila
  # muito entre rodadas, a razão dentro da rodada oscila bem menos
  for rodada in 1 .. Rounds:
    proc mede(comChecagem: bool): float =
      var soma = 0
      let t0 = getMonoTime()
      if comChecagem:
        for _ in 1 .. Reps: soma += somaComChecagem(peso, base)
      else:
        for _ in 1 .. Reps: soma += somaSemChecagem(peso, base)
      result = (getMonoTime() - t0).inNanoseconds.float /
               float(N * Reps)
      doAssert soma == esperado * Reps
    var tCom, tSem: float
    if rodada mod 2 == 1:
      tCom = mede(true); tSem = mede(false)
    else:
      tSem = mede(false); tCom = mede(true)
    temposCom.add tCom
    temposSem.add tSem
    razoes.add tCom / tSem
    echo fmt"rodada {rodada}: com checagem {tCom:.2f} ns/elem, " &
         fmt"sem {tSem:.2f} ns/elem, razão {tCom / tSem:.2f}x"

  echo fmt"total do kernel: {esperado} (igual nos dois lados)"
  echo fmt"melhor com checagem: {temposCom.min:.2f} ns/elem"
  echo fmt"melhor sem checagem: {temposSem.min:.2f} ns/elem"
  echo fmt"mediana com checagem: {mediana(temposCom):.2f} ns/elem"
  echo fmt"mediana sem checagem: {mediana(temposSem):.2f} ns/elem"
  echo fmt"ganho medido (mediana da razão pareada): {mediana(razoes):.2f}x"
