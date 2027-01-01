# Fatia 8: overflow de conta com valor vindo de chamada.
# Quem é chamado promete a faixa do retorno no `ensures`
# (0..1000); quem chama usa essa promessa como faixa e a conta
# prova inteira — sem aviso de não conferido, exit 0.
# Se o ensures fosse fraco (só `result > 0`), a mesma conta
# REFUTARIA com contraexemplo em vez de avisar: a faixa escrita
# é o preço da prova, igual à faixa de elemento do vetor.

proc leitura(): int {.ensures: result >= 0 and result <= 1000.} =
  result = 42

proc usaDireto(): int =
  result = leitura() * leitura() + leitura()

proc usaViaVariavel(): int =
  let x = leitura()
  result = x * x

proc usaNegado(): int =
  result = -leitura()
