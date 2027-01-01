# drnim-nim — prova antes de rodar, em Nim puro

Fatias 1-9 (2026-12-30 a 2027-01-01), no estilo do torchnim: repo
próprio, fatias pequenas testadas.

## A ideia em português claro

Você escreve a regra junto da função (o **contrato**):

```nim
proc soma(a, b: openArray[int]) {.requires: a.len == b.len.} =
  for i in 0 ..< a.len:
    echo a[i] + b[i]
```

O verificador pergunta ao motor de prova **Z3**: "com essa regra valendo,
algum acesso sai do vetor?" Se a resposta é "impossível", está **provado**.
Se existe um jeito de quebrar, ele mostra o **contraexemplo** (os valores
que quebram).

Isso importa porque IA escrevendo código erra; prova conferida por máquina
não depende de confiar na IA.

## O que a fatia 1 já faz (testado)

- **Prova o caso que o DrNim oficial não provou** no teste de 2026-12-30:
  dentro de `soma`, com `requires a.len == b.len`, o acesso `b[i]` é seguro.
  Aqui o contrato vale **dentro** do corpo da função, não só pra quem chama.
- **Refuta com contraexemplo** os três erros clássicos:
  chamar `soma` sem garantir tamanhos iguais, `positivo(-3)` onde a regra
  exige número positivo, e `a[a.len]` (um passo depois do fim da lista).
- Sem o contrato, o mesmo `b[i]` **não** prova — a prova vem da regra
  escrita, não de chute.

Resultado medido: exemplo certo **4/4 obrigações provadas**; exemplo
errado **3 refutadas** com contraexemplo.

## O que a fatia 2 adicionou (testado)

- **`ensures` é promessa conferida**: `proc g(): int {.ensures: result > 0.}`
  gera obrigação no retorno — se o corpo devolve `-5`, refuta com
  contraexemplo.
- **Contratos compõem entre funções**: quem chama usa a promessa de quem
  foi chamado. `fac(g())` prova porque `g` promete positivo e `fac` exige
  positivo; `let x = g()` seguido de `fac(x)` também. Sem o `ensures` em
  `g`, o mesmo `fac(g())` **não** prova.
- **`while` com `invariant`**: a regra do loop é conferida na entrada e
  a cada volta; junto da condição, prova o índice dentro do loop
  (`a[i]` com `i >= 0` de invariante e `i < a.len` de condição).
  Invariante fraco (não diz `i >= 0`) deixa o índice refutar; invariante
  que o corpo quebra (`i < 3` com `inc i`) refuta na manutenção.

Resultado medido: `examples/ensures_certo.nim` **3/3 provadas**;
`examples/while_certo.nim` **3/3 provadas**; suíte então com **26 checks**
verdes (13 da fatia 1 + 13 novos, Nim 2.4.4).

## O que a fatia 3 adicionou (testado)

- **Divisão por zero**: todo `a div b` e `a mod b` gera a obrigação
  "divisor != 0". Com `requires: b > 0` prova; sem garantia nenhuma,
  refuta com contraexemplo (`b = 0`).
- **Overflow de inteiro** — o que o DrNim oficial **não** prova: todo
  `a + b`, `a - b`, `a * b` e `-n` entre valores nomeados gera a
  obrigação de caber no `int` de 64 bits. Com faixa no `requires`
  (ex.: entre -1000000 e 1000000) prova; sem faixa, refuta com
  contraexemplo (ex.: `a = 9223372036854775808` estourando a soma).
- **`ensures` por caminho em if/else**: função que devolve um valor no
  `if` e outro no `else` (com `return` ou `result =` nos dois ramos)
  gera uma obrigação por caminho, e o `else` vale com a condição
  **negada** — é isso que prova devolver `-n` quando `n` não é
  positivo. Caminho errado no `else` refuta só naquele caminho.
  `elif` também entra (nega as condições anteriores); só um nível de
  if/else, sem aninhar.

Resultado medido: `examples/fatia3_certo.nim` **7/7 provadas** (divisão,
overflow de soma, overflow de `-n`, ensures dos dois caminhos);
`examples/fatia3_errado.nim` **3 refutadas** com contraexemplo (divisão
sem garantia, soma sem faixa, else devolvendo valor errado) e 1 provada
(o caminho `if` certo). Suíte com **44 checks** verdes (26 das fatias
1-2 + 18 novos, Nim 2.4.4).

## O que a fatia 4 adicionou (testado)

Rodou num código realista estilo montadora/torchnim (somar vetor de
atributos, termo de dano `peso[i] * base[i]`, média com divisão) e
fechou os buracos baratos que apareceram:

- **Overflow com operando de vetor**: escrevendo a faixa dos elementos
  no contrato (`a[i] >= -100000 and a[i] <= 100000`, idem `b[i]`), o
  `a[i] + b[i]` e o `peso[i] * base[i]` geram obrigação de overflow e
  **provam**. Faixa sem teto refuta com contraexemplo. Sem faixa
  nenhuma, continua sem gerar obrigação (limite abaixo) — por isso o
  exemplo certo da fatia 1 segue 4/4.
- **`{.assume: ...}`** dentro do loop vale como fato pras linhas
  seguintes, alternativa à faixa no `requires`. Quem escreve `assume`
  assume o risco: a prova vale se o fato for verdade.
- **`low(int) div -1`**: o caso especial que estoura mesmo com divisor
  diferente de zero entrou na obrigação de divisão segura (vale pra
  `mod` também). Dividir por -1 sem limitar o dividendo refuta com
  contraexemplo `a = low(int), b = -1`; com dividendo limitado, prova.

Resultado medido: `examples/fatia4_certo.nim` **12/12 provadas**;
`examples/fatia4_errado.nim` **2 refutadas** com contraexemplo e 4
provadas (índices). Suíte com **57 checks** verdes (44 das fatias 1-3
+ 13 novos, Nim 2.4.4), contagens das fatias anteriores intactas.

## O que a fatia 5 adicionou (testado, 2026-12-31)

O kernel de soma ponderada (`total += peso[i] * base[i]`) provado
**inteiro**, para poder desligar as checagens de índice/overflow só
nele com prova completa — era o buraco do teste de 2026-12-30, que
provava o índice mas não o overflow do acumulador:

- **`+=`/`-=`/`inc`/`dec` geram obrigação de overflow** (antes o
  acumulador, justo o que mais cresce, ficava fora da prova).
  `x.len <= high(int)` entra no contexto — é o que prova `inc i`
  com `i < x.len`. Com isso `while_certo` passa de 3 para **4/4**.
- **Invariante de acumulador**: `total <= i * 100000000` com faixa
  dos elementos (`peso[i]` 0..1000, `base[i]` 0..100000) e teto de
  tamanho (`peso.len <= 10000`) prova índice, multiplicação,
  acumulação, `inc` e o `ensures` de teto do total. A manutenção
  do invariante usa substituição composta: o `inc i` não reescreve
  mais o `i` dentro do `peso[i]` já inserido (bug que fazia a
  manutenção refutar à toa).
- **Sem teto de tamanho, refuta onde deve**: o mesmo kernel sem
  `peso.len <= 10000` prova 6/8 e refuta a acumulação e o `ensures`
  com contraexemplo — índice provado sozinho não libera desligar
  checagem de overflow.
- A consulta ao Z3 usa a tática `qflia` primeiro (o `check-sat`
  puro travava >2 min na manutenção do invariante; a tática prova
  em milissegundos e refuta a variante falsa), com timeout de 30 s
  e contraexemplo pelo modo puro quando refuta.

Resultado medido: `examples/fatia5_certo.nim` **8/8 provadas**;
`examples/fatia5_errado.nim` **6 provadas, 2 refutadas** com
contraexemplo. Suíte com **67 checks** verdes (57 das fatias 1-4
+ 10 novos, Nim 2.4.4). Benchmark do mesmo kernel
(`benchmarks/bench_soma_ponderada.nim`, dados dentro das faixas da
prova, rodadas intercaladas, totais iguais nos dois lados):
**~2,1-2,2x** mais rápido sem as checagens nesta máquina
compartilhada (mediana da razão pareada em duas execuções: 2,13x
e 2,20x; melhor tempo 2,37 -> 1,05 ns/elem na segunda).

## O que a fatia 6 adicionou (testado, 2027-01-01)

Código fora do subset **não passa mais em silêncio**. Antes, um
`case`, um float ou um overflow de vetor sem faixa escrita eram
ignorados e a saída podia dizer "tudo provado" sem ter conferido
aquilo. Agora a CLI lista cada parte não conferida como
**NÃO CONFERIDO** (linha + motivo) e sai com código **3** quando
sobra qualquer uma — sucesso inteiro (código 0) é obrigações
provadas **e** lista de não-conferidos vazia. Refutado continua 1.

Avisa, entre outros: construção fora do subset (`case`, `try`,
`break`, `for x in a`, `if`/`while` aninhado, genérico, objeto),
chamada sem contrato conhecido, conta com valor vindo de chamada
(o overflow desse resultado ainda não é conferido), float e `/`,
campo de objeto (`p.dano`), escrita em vetor/campo (`a[i] = x`),
índice aninhado (`a[b[i]]`), código de topo fora de `proc`, tipo
fora do subset e — o caso clássico — **overflow de `a[i] + b[i]`
sem faixa do elemento escrita**: o índice prova, o overflow é
avisado. É por isso que `examples/certo.nim` agora sai com código
3 (4 provadas, 2 não conferidos) em vez de 0: ele nunca esteve
provado inteiro, só parecia.

Resultado medido: `examples/fatia6_fora_do_subset.nim` **2
obrigações provadas, 10 não conferidos, exit 3**;
`examples/fatia5_certo.nim` segue **8/8, 0 não conferidos, exit
0**; os exemplos inteiros no subset têm lista vazia (conferido em
teste, um por um). Suíte com **89 checks** verdes (67 das fatias
1-5 + 22 novos, Nim 2.4.4), contagens de obrigações intactas.

## O que a fatia 7 adicionou (testado, 2027-01-01)

Primeira aplicação num **trecho real de projeto**: o `ravel` do
torchnim (`src/torchnim/tensor.nim`), que transforma índice por
dimensão em posição plana andando pelo tamanho de `shape` e lendo
`idx[i]` — **sem conferir se `idx` tem o mesmo tamanho**. Como ele
está hoje, o verificador refuta o acesso com contraexemplo
(`idx` vazio, `shape` com 1 elemento) e avisa o overflow sem faixa
como não conferido: se alguém chamar com `idx` mais curto, quebra
em runtime. Com o contrato que falta (mesmo tamanho, até 6
dimensões de 1..1000, índices 0..999, invariante com o teto do
total após cada volta), o mesmo corpo prova **inteiro**: índice,
multiplicação, soma e teto do resultado (`1000^6 - 1`).

Resultado medido: `examples/fatia7_ravel_original.nim` **1/2
provadas, `idx[i]` refutado, 2 não conferidos, exit 1**;
`examples/fatia7_ravel_contrato.nim` **8/8 provadas, 0 não
conferidos, exit 0**. Suíte com **96 checks** verdes (89 das
fatias 1-6 + 7 novos, Nim 2.4.4). O torchnim **não foi alterado**
nesta fatia; o conserto mínimo sugerido lá é um
`doAssert idx.len == shape.len` na entrada do `ravel`.

## O que a fatia 8 adicionou (testado, 2027-01-01)

**Overflow de conta com valor vindo de chamada usa o `ensures`
como faixa.** Quem é chamado promete a faixa do retorno
(`ensures: result >= 0 and result <= 1000`); quem chama faz
`leitura() * leitura() + leitura()` e a conta prova inteira,
direto, via variável (`let x = leitura()`) e negada
(`-leitura()`). A substituição da fatia 2 já gerava essa
obrigação; o que faltava era o aviso da fatia 6 parar de marcar
o caso como não conferido. Agora o aviso só resta quando a
chamada **não tem `ensures`**, é **recursiva** ou tem **número
de argumentos errado** — nesses casos o retorno não vira faixa.
E `ensures` fraco (só `result > 0`) não avisa: **refuta** com
contraexemplo, que é o aviso mais honesto.

Resultado medido: `examples/fatia8_chamada_com_faixa.nim`
**5/5 provadas, 0 não conferidos, exit 0**. Suíte com
**104 checks** verdes (96 das fatias 1-7 + 8 novos, Nim 2.4.4).

## O que a fatia 9 adicionou (testado, 2027-01-01)

Segundo trecho real de projeto: o `fjLiteral` do **fastjson**
(`src/fastjson.nim`), que confere se o texto na posição `i` é
`"true"`/`"false"`/`"null"` lendo `s[i + k]` dentro da condição
de um `if`, protegido pela guarda inicial
`if i + lit.len > s.len: return false`. Aplicar nele expôs três
buracos do verificador, fechados nesta fatia:

- **Acesso na condição gera obrigação**: `if s[i + k] != lit[k]:`
  agora confere os dois índices (e contrato de chamada na
  condição), não só a aritmética — antes esse acesso passava
  sem obrigação nenhuma.
- **Guarda com `return` vale depois**: a negação da guarda no
  topo do proc (`not (i + lit.len > s.len)`) vira fato pras
  linhas seguintes — é ela que prova o índice no loop. Só o
  que vale em todos os caminhos que sobrevivem ao `if/else`
  propaga; `if` que só atribui, sem `return`, não deixa fato.
- **Parâmetro agrupado com vírgula**: `s, lit: openArray[int],
  i: int` é lido inteiro (antes o `i` sumia e o tipo era
  avisado como fora do subset).

Como o `fjLiteral` está hoje, sem contrato sobre `i`, só
`lit[k]` prova: `i` negativo refuta o índice e `i` gigante
refuta o overflow da guarda — quem chama mantém `i` entre `0`
e `s.len`, mas o contrato está implícito. Com o contrato
escrito (`0 <= i <= s.len`, texto até 1 bilhão de bytes,
literal até 5), prova inteiro. O fastjson **não foi alterado**;
o equivalente explícito lá seria um
`doAssert i >= 0 and i <= s.len` na entrada.

Resultado medido: `examples/fatia9_fjliteral_original.nim`
**1/5 provadas, 4 refutadas, exit 1**;
`examples/fatia9_fjliteral_contrato.nim` **8/8 provadas, 0
não conferidos, exit 0**. Suíte com **115 checks** verdes
(104 das fatias 1-8 + 11 novos, Nim 2.4.4).

## O que a fatia 10 adicionou (testado, 2027-01-01)

**Contexto aninhado.** Antes, `if` dentro de `if` perdia a
condição do bloco de fora (e era avisado como não conferido) —
código válido refutava. Agora os contextos abertos ficam numa
pilha por indentação e a linha corrente enxerga todos os
blocos que a contêm: `if`/`for` aninhados em qualquer
combinação e `while` dentro de `if`/`for` provam com o
contexto de fora junto. O escopo de `for` que entrou pelo
PR #4 (iterador sombreado renomeado, fato de dentro do loop
não vaza, caminho de zero voltas conferido) continua valendo.

Junto vieram as proteções que o contexto mais fundo exige:

- **Atribuir apaga o fato**: condição de `if` e limite de `for`
  descrevem o valor de antes; depois de `i = 9999` dentro da
  guarda, o `a[i]` seguinte refuta como deve. Fato com `and`
  perde só o pedaço que fala da variável mudada.
- **Cobertura honesta**: `if/else` de dentro cobrindo os dois
  ramos não dispensa o caminho do fim do `if` de fora, e
  `if/else` dentro de `for` não dispensa o caminho de zero
  voltas. Guarda com `return` aninhada dentro de outro `if`
  deixa a negação valendo no resto do ramo de fora.
- **Zero voltas dentro de ramo**: `if/else` coberto dentro de
  `for` dentro de `if`/`else` não cobre o ramo de fora; o
  caminho de zero voltas entra como obrigação própria com a
  condição exata do `for` (`a.len <= 0` em `0 ..< a.len`), o
  `result` de antes do loop e o contexto do ramo. Com
  `requires: a.len > 0` esse caminho é impossível e prova.

Resultado medido: `examples/fatia10_aninhado.nim` **8/8
provadas, 0 não conferidos, exit 0** (busca com guarda
aninhada + matriz com `for` dentro de `for`). Suíte com
**180 checks** verdes (168 até o PR #4 + 12 novos, Nim 2.4.4).

## Como rodar

```sh
export PATH="$HOME/.nimble/bin:$PATH"
nim c -d:release -o:drnim_nim src/drnim_nim.nim
./drnim_nim examples/certo.nim          # 4 provadas, 2 não conferidos, exit 3
./drnim_nim examples/errado.nim         # 3 refutadas, exit 1
./drnim_nim examples/ensures_certo.nim  # 3 provadas, exit 0
./drnim_nim examples/while_certo.nim    # 4 provadas, exit 0
./drnim_nim examples/fatia3_certo.nim   # 7 provadas, exit 0
./drnim_nim examples/fatia3_errado.nim  # 3 refutadas, exit 1
./drnim_nim examples/fatia4_certo.nim   # 12 provadas, exit 0
./drnim_nim examples/fatia4_errado.nim  # 2 refutadas, exit 1
./drnim_nim examples/fatia5_certo.nim   # 8 provadas, exit 0
./drnim_nim examples/fatia5_errado.nim  # 2 refutadas, exit 1
./drnim_nim examples/fatia6_fora_do_subset.nim  # 10 não conferidos, exit 3
./drnim_nim examples/fatia7_ravel_original.nim  # idx[i] refutado, exit 1
./drnim_nim examples/fatia7_ravel_contrato.nim  # 8 provadas, exit 0
./drnim_nim examples/fatia8_chamada_com_faixa.nim  # 5 provadas, exit 0
./drnim_nim examples/fatia9_fjliteral_original.nim  # 4 refutadas, exit 1
./drnim_nim examples/fatia9_fjliteral_contrato.nim  # 8 provadas, exit 0
./drnim_nim examples/fatia10_aninhado.nim      # 8 provadas, exit 0
nim c -r --path:src tests/test_drnim_nim.nim
nim c -d:release -r benchmarks/bench_soma_ponderada.nim
```

O Z3 é chamado como processo externo (SMT-LIB gerado). Caminho padrão:
o `z3` do PATH; troque com
`--z3=caminho` ou variável `DRNIM_Z3`.

## Formato aceito (subset das fatias 1-10)

- `proc nome(params) {.requires: expressão, ensures: expressão.}` —
  `requires` vale dentro do corpo e é cobrado de quem chama; `ensures`
  é conferido no retorno (`result = expr` ou `return expr`) e vale pra
  quem chama, inclusive aninhado (`fac(g())`) e via variável
  (`let x = g()`).
- Corpo com `for i in 0 ..< x.len:` (ou `..`), `while cond:` com
  `{.invariant: expressão.}` na primeira linha do bloco, `if/elif/else`
  aninhável com `for` em qualquer combinação (else com a condição
  negada; `ensures` conferido por caminho; guarda com `return` no
  topo do proc ou dentro de outro `if` deixa a negação valendo
  depois; acesso na condição também gera obrigação),
  acessos `x[expr]`, atribuições simples (`let/var x = expr`,
  `inc/dec x`, `x += expr`, `x -= expr` — acumulação e incremento
  geram obrigação de overflow) e chamadas a procs com contrato.
  Pragma de contrato na mesma linha do `proc`. Parâmetro agrupado
  com vírgula e tipos diferentes entra
  (`s, lit: openArray[int], i: int`).
- Expressões inteiras: `+ - * div mod`, comparações, `and/or/not`,
  `x.len`, números e nomes. Tudo vira variável inteira no Z3;
  tamanhos são assumidos entre `0` e `high(int)`.
- Faixa de elemento no `requires` (`a[i] >= ... and a[i] <= ...`) e
  `{.assume: expressão.}` em linha própria dentro do corpo: valem
  como fato e ligam a prova de overflow dos acessos mencionados.

## Limites honestos

- **Não é um compilador Nim**: lê um subset simples por texto, sem tipos
  de verdade, sem macros, sem genéricos, sem objetos. Desde a fatia 6,
  código fora do subset é **avisado** como NÃO CONFERIDO (exit 3), não
  ignorado em silêncio — mas a varredura de avisos também é por texto:
  construção exótica que ela não reconheça pode escapar do aviso.
  Confira a lista de não-conferidos antes de confiar no "provado".
- Prova **índice, contrato de chamada, `ensures` (inclusive por
  caminho if/else), invariante de `while` (inclusive de acumulador),
  divisão por zero e overflow de `+ - *`/`-x`/`+=`/`-=`/`inc`/`dec`
  (inclusive operando de vetor com faixa de elemento escrita) e
  `low(int) div -1`**; não prova término do loop nem
  float. Overflow de vetor **sem faixa escrita** não gera obrigação
  (o valor do elemento é desconhecido demais pra provar qualquer
  coisa — escrever a faixa é o preço da prova) e é **avisado** como
  não conferido desde a fatia 6. Operando vindo de chamada prova
  desde a fatia 8 quando quem é chamado tem `ensures` (a promessa
  vira a faixa); sem `ensures`, recursiva ou com argumentos errados,
  a conta é avisada. A faixa vale pro acesso exato escrito (`a[i]`
  não cobre `a[j]`). Divisão é só `div`/`mod` de inteiro (o `/` de
  float fica fora).
- `while` dentro de `while`, `if`/`for` dentro de `while` e
  `break/continue` ainda não entram (avisados). No máximo um `elif`
  com atribuição a `result` por `if`. Atribuição dentro do `while`
  não vira fato pras voltas seguintes — só o invariante carrega
  informação de uma volta pra outra, que é o desenho certo, mas exige
  escrever o invariante completo. Escrita em `result` dentro de
  `for` invalida o valor de antes e o `ensures` refuta em vez de
  provar errado (conservador).
- Contrato fraco prova pouco: se a regra escrita estiver errada, a prova
  garante a regra errada. Quem revisa a regra continua sendo gente.
- Depende do binário do Z3 instalado fora do projeto.

## Próximas fatias (na ordem)

1. Aplicar num trecho real da montadora (PoE2), no molde das
   fatias 7 e 9.
2. `while` dentro de `while` e `if`/`for` dentro de `while` com
   contexto do bloco de fora — hoje avisados como não conferidos.
