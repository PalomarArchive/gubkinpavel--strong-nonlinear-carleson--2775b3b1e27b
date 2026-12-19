# Задание: алгоритм группировки разрезов (раздел 11.2), комбинаторная часть

Рукопись: `strong Carleson/strong Carleson.tex`, раздел 11.2 (строки 1759–1803) и 11.3 (1805–1822). Здесь —
только комбинаторика; высоты `ht : Arc → ℕ → ℝ` (в применении `ht Q b = dH (fwd α b Q.center)`)
— произвольная функция. Зависимости: `StrongCarleson/ArcDefs.lean`, `DyadicArcs.lean`
(порядок дуг: `J ≤ K` — «`K` равно `J` или предок `J`», `Arc.parent`, `Arc.root`, `Arc.anc`,
API в `blueprint/api/Dyadic.md`). Файлы: `StrongCarleson/Grouping*.lean` (несколько файлов,
каждый ≤ ~400 строк; доказательства ≤ ~80 строк).

## Алгоритм

Параметры: `N : ℕ`, `ht : Arc → ℕ → ℝ`, `σ L θ : ℝ`. Разрезы — числа `0..N`. `Λ_Q = 2 ^ Q.gen`.

Состояние: `rep : ℕ → Option ℕ` (представитель покрытого разреза; `none` — не покрыт) и
`par : ℕ → Option ℕ` (для представителя-«ребёнка» — его родитель). Инварианты: если
`rep i = some j`, то `rep j = some j`, `i, j ≤ N`; слои `{i | rep i = some j}` — промежутки
(выпуклы) и содержат `j`.

Срабатывание непокрытого разреза `b ≤ N` на дуге `Q` (`D = θ * 2 ^ Q.gen`):

- (R1) если нет представителя `j` (то есть `rep j = some j`) с `|b − j| ≤ D`: `rep b := some b`
  (корневой представитель, `par b = none`);
- иначе `j` — ближайший к `b` представитель среди тех, у кого `|b − j| ≤ D`
  (при равенстве расстояний — меньший);
- (R2) если `ht Q j ≤ L`: всем непокрытым `r` между `b` и `j` (включая `b`) присвоить
  `rep r := some j`;
- (R3) если `L < ht Q j`: всем непокрытым `r` между `b` и `j` (включая `b`) присвоить
  `rep r := some b`, `par b := some j` (`b` — ребёнок `j`).

Обработка дуги `Q`: для `b = 0, 1, …, N` по возрастанию: если `σ ≤ ht Q b` и `b` сейчас не
покрыт — срабатывание. Вдоль ветви: состояние на входе в корень пустое; состояние на входе в
`Q ≠ root` — состояние после обработки `Q.parent`. (Рекурсия по поколению вдоль предков.)

Ключевое наблюдение рукописи: между `b` и промежутком ближайшего представителя `j` нет чужих
промежутков (их представитель был бы ближе), поэтому все разрезы между `b` и промежутком `j`
не покрыты; промежутки растут, не сливаются и не пересекаются.

## Что определить и доказать

```lean
def grpPrev (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ  -- rep на входе в Q
def grpRep  (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ  -- rep после обработки Q
def grpPar  (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ  -- par после обработки Q
/-- Representatives born at `Q`. -/
def grpBirth (…) (Q : Arc) : Finset ℕ :=
  {b ∈ Finset.range (N + 1) | grpRep … Q b = some b ∧ grpPrev … Q b = none}
```

Ниже `rep Q := grpRep N ht σ L θ Q` и т. д.; всюду `0 ≤ θ`.

- (G0) `prev Arc.root = fun _ => none`; `prev Q = rep Q.parent` при `1 ≤ Q.gen`.
- (G1) покрытие: `b ≤ N → σ ≤ ht Q b → (rep Q b).isSome`. Следствие:
  `1 ≤ Q.gen → r ≤ N → prev Q r = none → ht Q.parent r < σ`.
- (G2) структура и постоянство: `rep Q i = some j → rep Q j = some j ∧ i ≤ N ∧ j ≤ N`;
  `Q ≤ W → rep W i = some j → rep Q i = some j`; `prev Q i = some j → rep Q i = some j`;
  `Q ≤ W → rep W b = some b → par Q b = par W b`; `par Q b = some j → rep Q b = some b`.
- (G3) рождения: `j ∈ birth I → σ ≤ ht I j`; `rep Q i = some j → ∃ I, Q ≤ I ∧ j ∈ birth I`;
  единственность на ветви: `j ∈ birth I → j ∈ birth I' → I ≤ I' → I = I'`.
- (G4) корневые рождения разделены: `Q ≤ Q' → b ∈ birth Q → par Q b = none → b' ∈ birth Q' →
  par Q' b' = none → (Q ≠ Q' ∨ b ≠ b') → θ * 2 ^ Q.gen < |(b : ℝ) - b'|`.
- (G5) дети: `b ∈ birth Q → par Q b = some j → j ≠ b ∧ rep Q j = some j ∧ L < ht Q j ∧
  |(b : ℝ) - j| ≤ θ * 2 ^ Q.gen`;
  не более одного ребёнка с каждой стороны на ветви:
  `Q ≤ Q' → b ∈ birth Q → b' ∈ birth Q' → par Q b = some j → par Q' b' = some j →
  (j < b ↔ j < b') → Q = Q' ∧ b = b'`.
- (G6) принцип индукции по обновлениям. Пусть `P : ℕ → ℕ → Arc → Prop` такова, что
  1. `∀ i j W W', W' ≤ W → P i j W → P i j W'`;
  2. `∀ j W, P j j W`;
  3. `∀ W i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ θ * 2 ^ W.gen →
     (∀ r, min i j ≤ r → r ≤ max i j → prev W r = none ∨ P r j W) →
     (prev W j = none ∨ ht W j ≤ L) → P i j W`.

  Тогда `∀ Q i j, rep Q i = some j → P i j Q`.
  (Доказательство — индукция по поколению и по шагам свёртки на дуге; инвариант: для
  текущего состояния на дуге `W` все пары `(i, j)` с `rep i = some j` удовлетворяют `P i j W`.
  В (R2) разрезы между `i` и `j` либо не покрыты на входе в `W`, либо уже отнесены к `j`;
  в (R1), (R3) новый представитель `b` и все разрезы нового промежутка не покрыты на входе.)

Сделай всё без `sorry`. В конце запиши `blueprint/api/Grouping.md` (точные сигнатуры) и дай
отчёт по правилам `blueprint/AGENT-BRIEF.md`. Если какое-то из свойств (G1)–(G6) для
описанного алгоритма неверно — не меняй формулировку молча: опиши контрпример в отчёте и
предложи исправление.
