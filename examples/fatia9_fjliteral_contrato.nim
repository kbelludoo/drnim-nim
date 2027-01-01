# Fatia 9: o mesmo fjLiteral real do fastjson com o contrato
# que hoje esta implicito em quem chama: i entre 0 e s.len,
# texto ate 1 bilhao de bytes e literal de ate 5 ("false" e o
# maior que o fastjson passa). Com isso a guarda
# `if i + lit.len > s.len: return` protege o loop de verdade:
# a negacao dela vale nas linhas seguintes e prova o indice
# s[i + k] dentro da condicao do if interno.
# Esperado: 8 obrigacoes, 8 provadas, 0 nao conferidos, exit 0.
# No fastjson, o equivalente explicito seria um
# doAssert i >= 0 and i <= s.len na entrada do fjLiteral.
proc fjLiteralFastjson(s, lit: openArray[int], i: int): int {.requires: i >= 0 and i <= s.len and s.len <= 1000000000 and lit.len <= 5, ensures: result == 0 or result == i + lit.len.} =
  if i + lit.len > s.len:
    return 0
  for k in 0 ..< lit.len:
    if s[i + k] != lit[k]:
      return 0
  result = i + lit.len
