# Fatia 11: terceiro trecho real de projeto — o arquivo de
# celulas da montadora PoE2 (montadora/examples/
# montadora_etapa16.nim), que guarda a melhor build de cada
# combinacao grupo x perfil x faixa de EHP:
#
#   let perfis = ["dps", "tank", "facil"]              # 3
#   let faixasEhp = [(0.0, 7000.0), (7000.0, 10000.0),
#                    (10000.0, 14000.0), (14000.0, Inf)]  # 4
#   var arquivo = newSeq[Celula](
#     grupos.len * perfis.len * faixasEhp.len)
#   proc idxCelula(gi, pi, fi: int): int =
#     (gi * perfis.len + pi) * faixasEhp.len + fi
#   ... arquivo[idxCelula(gi, pi, fi)] ...
#
# Modelado no subset: perfis.len vira 3 e faixasEhp.len vira 4
# (sao os tamanhos reais), a celula vira int e o acesso entra
# com a formula do idxCelula escrita (chamada sem ensures nao
# daria faixa nenhuma pro indice). Como ele esta hoje, SEM
# contrato: nada no idxCelula garante gi/pi/fi dentro da
# faixa nem que arquivo tem grupos*3*4 posicoes — quem chama
# mantem isso (gi sai do loop sobre grupos, pi do enumerado
# sobre perfis, fi do faixaDe), mas o contrato esta implicito
# e espalhado em tres lugares.
# Esperado: 9 obrigacoes, 0 provadas, 9 refutadas (overflow
# da formula nos dois procs e o indice do arquivo, ex.: fi
# negativo), 0 nao conferidos, exit 1.
proc idxCelula(gi, pi, fi: int): int =
  result = (gi * 3 + pi) * 4 + fi

proc celula(arquivo: openArray[int], gi, pi, fi: int): int =
  result = arquivo[(gi * 3 + pi) * 4 + fi]
