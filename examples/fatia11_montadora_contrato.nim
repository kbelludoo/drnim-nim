# Fatia 11: o mesmo trecho real da montadora com o contrato
# que hoje esta implicito em quem chama, escrito:
# - arquivo tem grupos.len * 3 * 4 posicoes (a alocacao real);
# - gi dentro de grupos e pi dentro dos 3 perfis;
# - fi nao e assumido: sai do faixaDe, cujo ensures
#   (0 <= result < 4, as 4 faixas de EHP) e provado no corpo
#   dele e usado por quem chama. No codigo real o faixaDe
#   varre os pares (lo, hi) de faixasEhp; aqui os limiares de
#   cima viram o parametro limiares (7000/10000/14000/Inf —
#   so a faixa do retorno importa pra prova do indice).
# - varreArquivo e o segundo chamador real (o relatorio das
#   campeas), com os loops enumerados como estao la:
#   `for gi, g in grupos:` e `for pi, perfil in perfis:`.
#   Era esse enumerado que o verificador nao conferia (fatia
#   11 fechou: i vira indice garantido e v == a[i]).
# Esperado: 13 obrigacoes, 13 provadas, 0 nao conferidos,
# exit 0. Na montadora, o equivalente explicito seria um
# doAssert gi in 0 ..< grupos.len and pi in 0 ..< perfis.len
# and fi in 0 ..< faixasEhp.len na entrada do idxCelula.
proc faixaDe(ehp: int, limiares: openArray[int]): int {.requires: limiares.len == 4, ensures: result >= 0 and result < 4.} =
  for i, limiar in limiares:
    if ehp < limiar:
      return i
  result = 3

proc celula(arquivo, grupos, limiares: openArray[int], gi, pi, ehp: int): int {.requires: gi >= 0 and gi < grupos.len and grupos.len <= 1000000 and pi >= 0 and pi < 3 and arquivo.len == grupos.len * 12 and limiares.len == 4.} =
  let fi = faixaDe(ehp, limiares)
  result = arquivo[(gi * 3 + pi) * 4 + fi]

proc varreArquivo(arquivo, grupos, perfis: openArray[int]): int {.requires: grupos.len <= 1000000 and perfis.len == 3 and arquivo.len == grupos.len * 12.} =
  for gi, grupo in grupos:
    for pi, perfil in perfis:
      for fi in 0 ..< 4:
        result = arquivo[(gi * 3 + pi) * 4 + fi]
