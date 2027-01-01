# Fatia 9: segundo trecho real de projeto — o fjLiteral do
# fastjson (src/fastjson.nim), que confere se o texto na posicao
# i e o literal esperado ("true", "false" ou "null"):
#
#   proc fjLiteral(s: string, i: var int, lit: string): bool =
#     if i + lit.len > s.len: return false
#     for k in 0 ..< lit.len:
#       if s[i + k] != lit[k]: return false
#     i += lit.len
#     true
#
# Modelado no subset: string vira openArray[int] (so os indices
# importam aqui), o bool + avanco de i viram um retorno so
# (0 = nao casou, i + lit.len = casou e avancou). Como ele esta
# hoje, SEM contrato sobre i: a guarda protege o loop (o indice
# s[i + k] so refuta pelo lado de baixo), mas nada garante
# i >= 0 nem que i + lit.len nao estoura antes da guarda.
# Quem chama hoje mantem i entre 0 e s.len, entao nao quebra
# no uso atual — o contrato e que esta implicito.
# Esperado: 5 obrigacoes, 1 provada (lit[k]), 4 refutadas
# (overflow da guarda, overflow de i + k pelo lado de baixo,
# indice s[i + k] com i negativo, overflow do avanco), exit 1.
proc fjLiteral(s, lit: openArray[int], i: int): int =
  if i + lit.len > s.len:
    return 0
  for k in 0 ..< lit.len:
    if s[i + k] != lit[k]:
      return 0
  result = i + lit.len
