# drnim-nim — prova antes de rodar, em Nim puro

Fatias 1-15 (2026-12-30 a 2027-01-02), no estilo do torchnim: repo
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

Resultado medido: `examples/fatia10_aninhado.nim` **8/8
provadas, 0 não conferidos, exit 0** (busca com guarda
aninhada + matriz com `for` dentro de `for`). Suíte com
**175 checks** verdes (168 até o PR #4 + 7 novos, Nim 2.4.4).

## O que a fatia 11 adicionou (testado, 2027-01-01)

Terceiro trecho real de projeto: o arquivo de células da
**montadora PoE2** (`montadora/examples/montadora_etapa16.nim`),
que guarda a melhor build de cada combinação grupo × perfil ×
faixa de EHP em `arquivo[idxCelula(gi, pi, fi)]`, com o
arquivo dimensionado `grupos.len * perfis.len * faixasEhp.len`
(3 perfis, 4 faixas). Como está hoje, sem contrato, nada
prova: o `idxCelula` sozinho não garante `gi`/`pi`/`fi` na
faixa — quem chama mantém isso, mas o contrato está implícito
e espalhado em três lugares (`gi` do loop sobre grupos, `pi`
do enumerado sobre perfis, `fi` do `faixaDe`). Com o contrato
escrito — arquivo com `grupos.len * 12` posições, `gi`/`pi`
dentro da faixa e `fi` vindo do `ensures` provado do
`faixaDe` (`0 <= result < 4`) — prova inteiro, inclusive o
segundo chamador real, que varre o arquivo com loops
enumerados. A montadora **não foi alterada**; o equivalente
explícito lá seria um `doAssert gi in 0 ..< grupos.len and
pi in 0 ..< perfis.len and fi in 0 ..< faixasEhp.len` na
entrada do `idxCelula`.

Aplicar no trecho expôs dois buracos do verificador, fechados
nesta fatia:

- **`for i, v in a:` enumerado entra na prova**: era avisado
  como não conferido e o índice refutava, mesmo sendo a forma
  dos dois chamadores reais. Agora, com `a` parâmetro do proc,
  `0 <= i < a.len` e `v == a[i]` valem no corpo, com o mesmo
  escopo e sombreamento do `for` de intervalo (atribuir ao
  índice apaga o limite). Enumerado sobre tabela/local ou com
  desestruturação (`for i, (lo, hi) in faixas:`) continua
  avisado — lá a primeira variável não é índice garantido.
- **Contrato de quem tem `requires` + `ensures` é cobrado**:
  a chamada com `ensures` era substituída pela variável de
  retorno antes de gerar a obrigação de contrato, então dava
  pra usar a promessa violando o `requires` e sair com exit
  0. Agora a obrigação vem da chamada original (e o `ensures`
  da própria chamada não prova o contrato dela).

Resultado medido: `examples/fatia11_montadora_original.nim`
**0/9 provadas, 9 refutadas, exit 1**;
`examples/fatia11_montadora_contrato.nim` **13/13 provadas,
0 não conferidos, exit 0**. Suíte com **192 checks** verdes
(175 das fatias 1-10 + 17 novos, Nim 2.4.4).

## O que a fatia 12 adicionou (testado, 2027-01-01)

**Contexto dentro de `while`.** Era o limite que sobrava da
fatia 10: `while` dentro de `while` e `if`/`for` dentro de
`while` eram avisados como não conferidos e o corpo do
`while` era lido em bloco plano, sem o contexto de fora.
Agora o `while` entra na mesma pilha de contexto do `if`/`for`:
o bloco de dentro enxerga condição e invariante do loop de
fora, limite do `for` e condição do `if` — matriz com dois
`while`, `if` dentro de `while` usando a condição dele e
`for` dentro de `while` provam inteiros.

Junto vieram as proteções que o aninhamento exige, porque
contexto que vaza prova coisa falsa:

- **Fato sobre variável atribuída no loop não vaza**: guarda
  de `if`, limite de `for`, condição/invariante de `while` de
  fora e pedaço do `requires` que falam de variável mudada
  dentro do loop são apagados na entrada (não valem na volta
  seguinte) e não voltam na saída (não valem depois do loop).
  O que restabelece fato depois do loop é o invariante
  provado — ele vira fato na saída. Faixa de elemento no
  `requires` (`a[i] >= 0`) é esquemática e continua valendo
  pro elemento corrente enquanto o vetor não muda.
- **Manutenção do invariante por caminho**: antes os efeitos
  do corpo eram compostos em bloco plano, uma vez só — com
  `if` dentro isso provaria invariante falso (atribuição
  condicional composta como se sempre executasse) e com loop
  interno contaria o incremento uma vez só. Agora cada ramo
  do `if` gera um caminho de manutenção e loop aninhado vira
  valor desconhecido mais o invariante dele e a condição
  negada na saída. Invariante que o ramo sem `if` quebra
  refuta, como deve; invariante de fora dizendo `j <= 1` com
  `while` interno incrementando `j` até o fim também refuta.
- **Guarda com `return` dentro do `while`** deixa a negação
  valendo no resto da volta (não depois do loop), e
  `result` atribuído dentro do `while` (direto ou em
  if/else) vira caminho de `ensures`, com o valor de antes
  cobrindo o caminho de zero voltas. `inc result` dentro do
  loop não é caminho registrado e invalida o valor antigo —
  o `ensures` refuta em vez de provar com valor velho.

Resultado medido: `examples/fatia12_while_aninhado.nim`
**22/22 provadas, 0 não conferidos, exit 0** (matriz com
`while` dentro de `while`, `if` dentro de `while` e `for`
dentro de `while`). Suíte com **292 checks** verdes
(192 das fatias 1-11 + 100 novos, Nim 2.4.4).

## O que a fatia 13 adicionou (testado, 2027-01-02)

**`for v in a:` só com o elemento** (sem índice), com `a`
parâmetro do proc, entra na prova — era avisado como não
conferido. No corpo, `v` é o elemento corrente: a faixa
esquemática escrita no `requires`/`assume`
(`a[i] >= 0 and a[i] <= 1000`, com `i` nome esquemático)
vale para `v`, do mesmo jeito que no enumerado da fatia 11
ela vale via `v == a[i]` — inclusive `assume` dentro do
loop e a faixa esquemática valendo para o `v` do enumerado
quando o nome escrito não é o índice dele. **Sem faixa
escrita, a obrigação de overflow de `v + 1` é gerada e
refuta com contraexemplo**, igual ao enumerado: não é aviso.
Elemento específico não é faixa de todos: `a[0] <= 1000`,
`a[j] <= 1000` com `j` parâmetro e guarda de `if` sobre
`a[i]` não transferem para `v`.

O escopo é o mesmo do `for` de intervalo/enumerado:
sombreamento renomeado (`requires` do parâmetro `v` não vale
para o elemento e volta a valer depois), fato de dentro não
vaza e o caminho de zero voltas é conferido no `ensures`.
Atribuir a `v` apaga a faixa dele — e `assume` depois de
atribuir não a restabelece, porque `v` não é mais o elemento
de `a`; faixa citando variável (ou o próprio vetor)
atribuída no corpo segue a regra da fatia 12 e não vale nem
na primeira linha, porque não valeria na volta seguinte.
Combina com `if`/`for`/`while` em qualquer sentido na mesma
pilha das fatias 10/12, e a manutenção de invariante de
`while` que contém o `for` elemento continua por
caminho/havoc: `total += v` dentro dele não mantém teto
nenhum provável e refuta, como deve — acumulação provada
continua sendo a do invariante por volta (fatia 5), com o
`for` elemento enxergando o invariante junto da faixa.

Continua avisado (NÃO CONFERIDO, exit 3): `for` elemento
sobre não-parâmetro (local — inclusive local sombreando o
parâmetro —, tabela ou expressão como `a[0 .. 1]`) e
desestruturação de tupla (`for (lo, hi) in faixas:` e
`for i, (lo, hi) in faixas:`).

Resultado medido: `examples/fatia13_for_elemento.nim`
**9/9 provadas, 0 não conferidos, exit 0** (faixa no
`requires`, elemento dentro de elemento, faixa no `assume`
e elemento dentro de `while` com invariante de acumulador).
Suíte com **374 checks** verdes (292 das fatias 1-12 + 82
novos, Nim 2.4.4), contagens dos exemplos anteriores
intactas.

## Revisão independente das fatias 10–13 (2027-01-02)

A revisão com Nim 2.4.4 e Z3 4.13.3 reproduziu os 374 checks originais e
identificou falsos sucessos em retornos/atribuições dentro de laços que podem
executar zero vezes. A correção mantém o caminho da rama externa que não
executa o laço. Também separa o contexto de contratos de chamadas irmãs,
ordena substituições aninhadas sem sobreposição, e evita sucesso integral
quando argumentos com índices ou contas não são conferidos integralmente.

A suíte corrigida tem **432 checks**, aprovados em debug e release, incluindo
oráculos reais de execução Nim. Os cinco casos adversariais de zero voltas e
as chamadas com precondições falsas são refutados. Avaliações de argumentos
que ainda não são modeladas integralmente retornam NÃO CONFERIDO (exit 3
quando não há refutação). Duas situações seguras de laço não vazio na revisão
anterior continuam conservadoramente refutadas. Isto é um verificador de um
subset: não é uma prova geral da segurança de qualquer programa Nim; não
desative checagens com base em casos não conferidos ou fora desse subset.

## O que a fatia 14 adicionou (testado, 2027-01-02)

**`break`/`continue` sem rótulo dentro de `while`/`for`** (só
`if` entre eles e o loop) entram na prova — eram avisados
como não conferidos. O que passa a valer:

- **Guarda que sai**: `if i < 0: break` (ou `continue`) deixa
  `i >= 0` valendo nas linhas depois do `if`, na mesma volta,
  igual à guarda com `return`. Break dentro de loop interno
  só sai daquele loop e não vaza guarda do ramo de fora.
- **Invariante no ponto da saída/volta**: a manutenção por
  caminho já encerrava o caminho no `break`/`continue` com
  obrigação de o invariante valer ali — `continue` que quebra
  o invariante (ex.: `total += 1` sem avançar `i` com
  invariante `total == i`) refuta com contraexemplo. O
  invariante provado também é o fato que vale depois do loop
  na saída por `break`.
- **Caminho de saída por break no `ensures`**, com o contexto
  do ponto do break (condição do `if`, invariante), separado
  do caminho de zero voltas e do de saída normal: `break` com
  `result = 1` dentro do loop **não** cobre o zero voltas que
  devolve `-1` — esse caminho continua refutando.
- **Código depois de `break`/`continue` no mesmo bloco não
  executa**: não emite obrigação, não muda fato nem caminho
  de `ensures` (`return` depois de `break` não cobre ramo).
- Atribuição num ramo que sai não apaga o contexto de fora
  (invariante, limite, `requires`) pras linhas depois do
  `if`: no caminho que chega ali ela não executou. Mudança
  em ramo sobrevivente continua apagando, como antes.

Continua avisado (NÃO CONFERIDO, exit 3): `break`/`continue`
fora de loop, com rótulo (`break externo`) ou dentro de
construção não modelada (`block:`, `case`, `try` — lá o
`break` sai daquela construção, não necessariamente do
loop). Limites que ficam: **término do loop não é provado**
(`continue` sem avançar nada prova o invariante e pode
rodar pra sempre); fato específico do ponto do `break` não
vira fato conjuntivo depois do loop (saída normal, saída
por break e zero voltas são caminhos diferentes — o que
vale depois é o invariante e os fatos de antes sobre
variável não mudada; o resto entra pelo caminho de
`ensures` do break e pela guarda dentro do loop);
`result = expr` dentro de `for` com `break` segue
conservador no `ensures`, como já era sem break.

Resultado medido: `examples/fatia14_break_continue.nim`
**21/21 provadas, 0 não conferidos, exit 0** (busca com
break, soma com continue pulando zero, guarda com break);
`examples/fatia14_break_continue_errado.nim` **15/18, 3
refutadas com contraexemplo, exit 1** (ensures do caminho
do break, invariante quebrado no continue, zero voltas).
Suíte com **530 checks** verdes em debug e release (432 da
revisão das fatias 10–13 + 98 novos, Nim 2.4.4, Z3 4.13.4
local), incluindo oráculos runtime de busca/soma/zero
voltas. Sem release.

## Revisão independente da fatia 14 (2027-01-02)

A revisão reproduziu os 530 checks e encontrou um falso sucesso em `while`
aninhado: assumir a condição negada após `break` interno criava um contexto
impossível, ocultando a violação do invariante externo. O contraexemplo foi
confirmado com execução Nim real. A versão revisada só usa a condição
negada na saída normal quando o corpo não pode conter `break`; na dúvida,
conserva apenas o invariante já conferido. O `while` interno sem `break`
continua provando a saída normal; os casos válido e inválido com `break`
foram testados separadamente.

**561 checks** passaram em debug e release (530 originais + 31 novos,
Nim 2.4.4, Z3 4.13.3), incluindo oráculos runtime. A revisão também
repetiu os contraexemplos das fatias 10–13. Isto não prova término nem a
segurança de construções não conferidas; preserva as limitações do subset.

## O que a fatia 15 adicionou (1ª parte, testado, 2027-01-02)

**Tupla/`pairs` sobre parâmetro**: `for (i, v) in pairs(a):`
e `for i, v in pairs(a):`, com `a` parâmetro imutável de tipo
exato `openArray[int]` ou `seq[int]`, entram na prova apenas
quando o `pairs` builtin não tem importações ou declarações
que o verificador textual não consiga resolver. São a mesma semântica do enumerado da fatia 11
(`0 <= i < a.len`, `v == a[i]`, faixa esquemática do
`requires`/`assume` vale para `v`, sombreamento renomeado,
zero voltas como caminho separado, `break`/`continue` da
fatia 14 com o mesmo contexto). Sem faixa escrita, o
overflow de `v + 1` refuta com contraexemplo; elemento
específico (`a[0]`) não transfere faixa; atribuir a `i`/`v`
apaga limite/faixa.

Continua avisado (NÃO CONFERIDO, exit 3): **`for` sobre
local** (inclusive `pairs(b)` com `b` local e local
sombreando o parâmetro — sem modelo seguro de estado e
aliasing, fica para a 2ª parte), `pairs` sobre tabela/
expressão, `mpairs`, `items` com tupla, tupla de 3,
desestruturação aninhada (`for (i, (lo, hi)) in pairs(a):`)
e nome repetido. A revisão independente também exclui arrays
(inclusive os de limite ordinal diferente de zero), parâmetros
mutáveis, importações e iteradores potencialmente sobrecarregados;
esses casos não recebem limites artificiais do índice. Semântica
não coberta não vira prova. Se houver também refutação, exit 1
prevalece sobre exit 3.
Limites de antes seguem: término do loop não é provado e
nenhuma checagem é desligada sem prova.

Resultado medido: `examples/fatia15_pairs.nim` **8/8
provadas, 0 não conferidos, exit 0**;
`examples/fatia15_pairs_errado.nim` **0/3, 3 refutadas com
contraexemplo, exit 1** (sem faixa, zero voltas, atribuir
ao índice, este último é um fixture textual do verificador,
não um programa Nim válido: índices de `pairs` são imutáveis).
Suíte original com **624 checks** verdes em debug e
release (561 da revisão da fatia 14 + 63 novos, Nim 2.4.4,
Z3 4.13.4 local), incluindo oráculos runtime de
soma/busca/continue/zero voltas. Sem release.

Revisão independente conservadora: **640 checks** em debug e release
(Nim 2.4.4, Z3 4.13.3 real). Dois arrays ordinais e uma sobrecarga
importada causam `IndexDefect` no Nim real, embora a versão
original os declarasse provados. Agora as três formas são
não conferidas, sem hipótese artificial de índice. Isso não
certifica a resolução geral de overloads de Nim.
Uma segunda correção independente aplica a mesma restrição ao
enumerado implícito de duas variáveis (`for i, v in a:`), que
também usa `pairs` no Nim e reproduzia os mesmos contraexemplos
com arrays ordinais e sobrecarga importada. A suíte combinada
revisada tem **653 checks** em debug e release (Nim 2.4.4,
Z3 4.13.3 real), incluindo oráculos runtime de `IndexDefect`
e casos válidos dos dois formatos. Os laços de elemento único
e os intervalos não mudaram nesta correção; a resolução geral
de iteradores, tipos e overloads permanece fora do escopo.


## O que a fatia 15 adicionou (2ª parte estreita, testado, 2027-01-02)

**Só `let` local `seq[int]` de literal inteiro**: `let b: seq[int] = @[1, 2, 3]`,
`let b = @[1, 2, 3]` e vazio só com tipo explícito
(`let b: seq[int] = @[]`), declarado na indentação direta do
proc, origem única, sem alias, escape, escrita, chamada
envolvendo o local ou sombreamento ambíguo. Comprimento e
faixa/valores exatos vêm do literal; `for v in b:`,
`for i, v in b:`, `for (i, v) in pairs(b):` e
`for i, v in pairs(b):` têm a mesma disciplina do parâmetro
(zero voltas separado, sombra renomeada, fato não vaza,
break/continue com contexto, atribuir a `i`/`v` apaga).
Leitura direta `b[i]`/`b.len` também entra.

Continua NÃO CONFERIDO (exit 3): `var` mesmo com literal,
array ordinal, `newSeq`, cópia de parâmetro, `openArray`
local, mutação (`add`/`setLen`/`del`/escrita em elemento/
reatribuição), alias, escape (`return b`), chamada
envolvendo o local (inclusive `f(b.len)`), elemento não
literal, sombreamento/redeclaração, declaração aninhada,
vazio sem tipo, `assume`/`invariant` falando do local,
`mpairs`/`items` com tupla e `pairs` com
importação/overload não resolvido. Semântica não coberta não
vira prova; nenhuma checagem é desligada sem prova e término
segue não provado.

Resultado medido: `examples/fatia15b_local_literal.nim`
**8/8 provadas, 0 não conferidos, exit 0**;
`examples/fatia15b_local_literal_errado.nim` **1/4 provada,
3 refutadas com contraexemplo, exit 1** (vazio não cobre
ensures, elemento 2000 fora da faixa, índice do local não
garante outro vetor), com oráculos runtime Nim dos três
casos (vazio devolve 0, valor 2000, IndexDefect no outro
vetor). Suíte com **725 checks** verdes em debug e release
(653 preservados + 72 novos, Nim 2.4.4, Z3 4.13.4 local
declarado). Sem release.

## O que a fatia 16 adicionou (diagnóstico opt-in, 2027-01-02)

Só documentação/saída de diagnóstico estável, **sem alterar
semântica**: API `uncheckedParts`, textos e exit codes da saída
padrão, número/identidade das obrigações e resultados Z3 são os
mesmos da base. O modo novo é opt-in:

```sh
./drnim_nim --diagnostico examples/fatia7_ravel_original.nim
```

Ele imprime a saída padrão intacta e, depois dela, uma seção
`diagnóstico (opt-in):` com agrupamento por código de motivo e
um item por aviso já existente (`[codigo] linha N: motivo |
explicação`). Na API: `uncheckedDiagnostics(src)` devolve
`code`/`explanation`/`unchecked` (texto original intacto) e
`diagnosticGroups(src)` agrupa por código. Sem a flag, nada muda:
a paridade da saída padrão nos 27 exemplos foi conferida byte a
byte contra a base.

Códigos estáveis: `origem-ambigua` (gate de literal disparou por
import/declaração de topo/nome que pode sombrear tipo ou
operador), `origem-uso-ambiguo` (causa exata não distinguida —
nunca inventada), `tipo-fora-do-subset`,
`mutacao-nao-modelada`, `chamada-sem-contrato`,
`chamada-sem-ensures-utilizavel`, `argumento-nao-conferido`,
`sem-faixa-de-elemento`, `float-fora-do-subset`,
`operador-fora-do-subset`, `campo-fora-do-subset`,
`indice-aninhado`, `codigo-de-topo`, `generico-fora-do-subset`,
`pragma-ignorado`, `valor-padrao-nao-conferido`,
`assinatura-nao-modelada`, `rotulo-nao-modelado`,
`fluxo-nao-modelado`, `invariante-fora-de-posicao`,
`formato-de-for-nao-modelado`, `desestruturacao-nao-modelada`,
`expressao-multilinha`, `elif-nao-conferido`, `alvo-nao-simples`,
`proc-sem-corpo`, `construcao-fora-do-subset`.

Motivo específico só quando o aviso/gate realmente sabe a
causa. O diagnóstico **não recomenda remover imports nem alterar
código só para obter prova**, não transforma limitação geral em
aviso novo de cada arquivo e não gera obrigação, fato ou prova
nova. Nos trechos reais já usados (só leitura): `ravel` original
agrupa 2× `sem-faixa-de-elemento`; `fjLiteral` e células da
montadora originais não têm não-conferidos (refutam por
obrigação), então a seção opt-in sai vazia — o diagnóstico não
inventa motivo onde não há aviso.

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
./drnim_nim examples/fatia11_montadora_original.nim  # 9 refutadas, exit 1
./drnim_nim examples/fatia11_montadora_contrato.nim  # 13 provadas, exit 0
./drnim_nim examples/fatia12_while_aninhado.nim      # 22 provadas, exit 0
./drnim_nim examples/fatia13_for_elemento.nim        # 9 provadas, exit 0
./drnim_nim examples/fatia14_break_continue.nim      # 21 provadas, exit 0
./drnim_nim examples/fatia14_break_continue_errado.nim  # 3 refutadas, exit 1
./drnim_nim examples/fatia15_pairs.nim        # 8 provadas, exit 0
./drnim_nim examples/fatia15_pairs_errado.nim  # 3 refutadas, exit 1
./drnim_nim examples/fatia15b_local_literal.nim        # 8 provadas, exit 0
./drnim_nim examples/fatia15b_local_literal_errado.nim # 3 refutadas, exit 1
nim c -r --path:src tests/test_drnim_nim.nim
nim c -d:release -r benchmarks/bench_soma_ponderada.nim
```

O Z3 é chamado como processo externo (SMT-LIB gerado). Caminho padrão:
o `z3` do PATH; troque com
`--z3=caminho` ou variável `DRNIM_Z3`.

## Formato aceito (subset das fatias 1-15)

- `proc nome(params) {.requires: expressão, ensures: expressão.}` —
  `requires` vale dentro do corpo e é cobrado de quem chama; `ensures`
  é conferido no retorno (`result = expr` ou `return expr`) e vale pra
  quem chama, inclusive aninhado (`fac(g())`) e via variável
  (`let x = g()`).
- Corpo com `for i in 0 ..< x.len:` (ou `..`), `for i, v in x:`
  enumerado com `x` parâmetro imutável de tipo exato
  `openArray[int]` ou `seq[int]` e sem possíveis sobrecargas de
  `pairs` (`0 <= i < x.len` e
  `v == x[i]` no corpo), `for (i, v) in pairs(x):` e
  `for i, v in pairs(x):` com `x` parâmetro imutável de tipo
  exato `openArray[int]` ou `seq[int]` e sem importações ou
  possíveis sobrecargas do iterador (mesma semântica
  do enumerado; `for` sobre local continua não conferido),
  `for v in x:` só elemento com `x`
  parâmetro do proc (a faixa esquemática de elemento do
  `requires`/`assume` vale para `v` no corpo; sem faixa, o
  overflow de `v + 1` refuta como no enumerado), `while cond:` com
  `{.invariant: expressão.}` na primeira linha do bloco (ou na
  linha do `while`), `if/elif/else` aninhável com `for` e
  `while` em qualquer combinação — `while` dentro de `while`,
  `if`/`for` dentro de `while` enxergam condição/invariante do
  loop de fora (else com a condição negada; `ensures` conferido
  por caminho; guarda com `return` deixa a negação valendo no
  resto do ramo/volta; acesso na condição também gera
  obrigação; manutenção do invariante por caminho, um por ramo
  do corpo), `break`/`continue` sem rótulo dentro de
  `while`/`for` (guarda que sai, invariante no ponto da
  saída/volta, código depois deles no bloco não executa),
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
  como fato e ligam a prova de overflow dos acessos mencionados;
  com `i` nome esquemático (não parâmetro nem variável ligada),
  a faixa também vale para o elemento corrente `v` do
  `for v in a:`/`for i, v in a:`.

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
- `break/continue` com rótulo, fora de loop ou dentro de
  construção não modelada (`block:`/`case`/`try`) continuam
  avisados (exit 3); término do loop não é provado e fato
  específico do ponto do `break` não vira fato conjuntivo
  depois do loop (ver fatia 14). No máximo
  um `elif` com atribuição a `result` por `if`. Atribuição dentro
  do `while` não vira fato pras voltas seguintes — só o
  invariante carrega informação de uma volta pra outra, que é o
  desenho certo, mas exige escrever o invariante completo; fato
  de fora sobre variável atribuída no loop também não volta
  depois dele, salvo o que o invariante restabelece. Invariante
  só é lido no corpo direto do `while` (dentro de `if`/`for` é
  avisado). Corpo de `while` com muitos ramos (mais de 32
  caminhos de manutenção) colapsa num caminho com valor
  desconhecido pra tudo que o corpo muda: pode refutar
  manutenção verdadeira, nunca prova falsa. Escrita em `result`
  dentro de `for`, e `inc result`/`result += ...` dentro de
  `while`, invalidam o valor de antes e o `ensures` refuta em
  vez de provar errado (conservador).
- Contrato fraco prova pouco: se a regra escrita estiver errada, a prova
  garante a regra errada. Quem revisa a regra continua sendo gente.
- Depende do binário do Z3 instalado fora do projeto.

## Próximas fatias (na ordem)

1. `for` sobre local além do literal estreito da fatia 15b
   (`var`, cópia, mutação, alias) — hoje avisado como não
   conferido, até haver modelo seguro de estado e aliasing.
   Desestruturação de tupla fora de `pairs(a)`
   (`for (lo, hi) in faixas:`) também segue avisada.

A revisão da fatia 15b só modela o literal quando a origem dos tipos e dos operadores de comprimento, construção, indexação e iteração não é ambígua no subconjunto textual. Módulos com imports, outras declarações de topo ou nomes potencialmente sobrecarregados ficam explicitamente NÃO CONFERIDO para o literal. Exemplo reproduzido em Nim 2.4.4: uma sobrecarga de len(seq[int]) pode retornar 7 para um literal de três elementos; o verificador não deve assumir 3 nesse caso. A limitação é conservadora; o verificador não faz resolução semântica de nomes do compilador.

A revisão dos diagnósticos classifica apenas o motivo original, não o trecho de código mostrado junto ao aviso. Por exemplo, um identificador floatCount não é por si só um uso de ponto flutuante. No CLI opt-in, a classificação e o agrupamento reutilizam a mesma lista de avisos, sem nova varredura do verificador.
