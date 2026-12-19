# API: алгоритм группировки разрезов (раздел 11.2, комбинаторная часть)

Модули `StrongCarleson/GroupingDefs.lean` (определения и спецификация срабатывания),
`GroupingStep.lean` (одно срабатывание: инвариант), `GroupingArc.lean` (обработка одной дуги),
`Grouping.lean` (свойства (G0)–(G6) вдоль ветви). Пространство имён `StrongCarleson`.
Импортировать `StrongCarleson.Grouping`.

Параметры: `N : ℕ` (разрезы — числа `0..N`), `ht : Arc → ℕ → ℝ` (высоты, произвольная функция),
`σ L θ : ℝ`. Во всех теоремах ниже `N ht σ L θ` и дуги, разрезы — неявные аргументы.
Гипотеза `0 ≤ θ` нигде не понадобилась и в формулировках отсутствует. Алгоритм обрабатывает
все дуги (не только дуги дерева); состояние на дуге зависит только от её предков.

## Интерфейс (`GroupingDefs.lean`)

```lean
structure GState where
  rep : ℕ → Option ℕ
  par : ℕ → Option ℕ
```
Состояние: `rep i` — представитель разреза `i` (`none` — не покрыт), `par b` — родитель ребёнка `b`.

```lean
def grpPrev (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ :=
  (grpPrevState N ht σ L θ Q).rep
```
Представители на входе в `Q`.

```lean
def grpRep (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ :=
  (grpState N ht σ L θ Q).rep
```
Представители после обработки `Q`.

```lean
def grpPar (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : ℕ → Option ℕ :=
  (grpState N ht σ L θ Q).par
```
Родители представителей-детей после обработки `Q`.

```lean
def grpBirth (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : Finset ℕ :=
  {b ∈ Finset.range (N + 1) | grpRep N ht σ L θ Q b = some b ∧ grpPrev N ht σ L θ Q b = none}
```
Представители, рождённые на `Q`.

## Свойства (`Grouping.lean`)

```lean
theorem grpPrev_root : grpPrev N ht σ L θ Arc.root = fun _ => none
theorem grpPrev_of_pos (h : 1 ≤ Q.gen) :
    grpPrev N ht σ L θ Q = grpRep N ht σ L θ Q.parent
```
(G0) Состояние на входе: пустое в корне, иначе состояние после родителя.

```lean
theorem grpRep_isSome (hb : b ≤ N) (hσ : σ ≤ ht Q b) : (grpRep N ht σ L θ Q b).isSome
theorem ht_parent_lt_of_grpPrev_eq_none (hQ : 1 ≤ Q.gen) (hr : r ≤ N)
    (h : grpPrev N ht σ L θ Q r = none) : ht Q.parent r < σ
```
(G1) После обработки `Q` все разрезы высоты `≥ σ` покрыты; непокрытый на входе разрез имел
высоту `< σ` на родителе.

```lean
theorem grpRep_self (h : grpRep N ht σ L θ Q i = some j) :
    grpRep N ht σ L θ Q j = some j ∧ i ≤ N ∧ j ≤ N
theorem grpRep_convex (h : grpRep N ht σ L θ Q i = some j) (h1 : min i j ≤ r)
    (h2 : r ≤ max i j) : grpRep N ht σ L θ Q r = some j
theorem grpRep_of_grpPrev (h : grpPrev N ht σ L θ Q i = some j) :
    grpRep N ht σ L θ Q i = some j
theorem grpRep_mono (hQW : Q ≤ W) (h : grpRep N ht σ L θ W i = some j) :
    grpRep N ht σ L θ Q i = some j
theorem grpPar_eq_of_le (hQW : Q ≤ W) (h : grpRep N ht σ L θ W b = some b) :
    grpPar N ht σ L θ Q b = grpPar N ht σ L θ W b
theorem grpRep_of_grpPar (h : grpPar N ht σ L θ Q b = some j) :
    grpRep N ht σ L θ Q b = some b
```
(G2) Структура и постоянство: представитель представляет себя; слой представителя — промежуток,
содержащий его (`grpRep_convex`, сверх брифа); присваивания и родители не меняются вниз по ветви;
родитель есть только у представителя.

```lean
theorem mem_grpBirth : b ∈ grpBirth N ht σ L θ Q ↔
    b ≤ N ∧ grpRep N ht σ L θ Q b = some b ∧ grpPrev N ht σ L θ Q b = none
theorem le_ht_of_mem_grpBirth (h : j ∈ grpBirth N ht σ L θ I) : σ ≤ ht I j
theorem exists_grpBirth (h : grpRep N ht σ L θ Q i = some j) :
    ∃ I, Q ≤ I ∧ j ∈ grpBirth N ht σ L θ I
theorem grpBirth_unique (h : j ∈ grpBirth N ht σ L θ I) (h' : j ∈ grpBirth N ht σ L θ I')
    (hle : I ≤ I') : I = I'
```
(G3) Рождения: высота `≥ σ` на дуге рождения; у каждого представителя есть дуга рождения на
ветви; она единственна на ветви.

```lean
theorem grpBirth_root_far (hb : b ∈ grpBirth N ht σ L θ Q) (hpar : grpPar N ht σ L θ Q b = none)
    (hx : grpRep N ht σ L θ Q x = some x) (hx' : grpPrev N ht σ L θ Q x = some x ∨ x < b) :
    θ * 2 ^ Q.gen < |(b : ℝ) - x|
theorem grpBirth_root_sep (hQ : Q ≤ Q') (hb : b ∈ grpBirth N ht σ L θ Q)
    (hpar : grpPar N ht σ L θ Q b = none) (hb' : b' ∈ grpBirth N ht σ L θ Q')
    (hpar' : grpPar N ht σ L θ Q' b' = none) (hne : Q ≠ Q' ∨ b ≠ b') :
    θ * 2 ^ Q.gen < |(b : ℝ) - b'|
```
(G4) Корневые рождения на ветви разделены (условие (10.2)). `grpBirth_root_far` — более сильная
форма: корневое рождение дальше `θΛ_Q` от всех представителей, существовавших в момент рождения.

```lean
theorem grpBirth_child (hb : b ∈ grpBirth N ht σ L θ Q)
    (hpar : grpPar N ht σ L θ Q b = some j) :
    j ≠ b ∧ grpRep N ht σ L θ Q j = some j ∧ L < ht Q j ∧
      |(b : ℝ) - j| ≤ θ * 2 ^ Q.gen
theorem grpBirth_child_unique (hQ : Q ≤ Q') (hb : b ∈ grpBirth N ht σ L θ Q)
    (hb' : b' ∈ grpBirth N ht σ L θ Q') (hpar : grpPar N ht σ L θ Q b = some j)
    (hpar' : grpPar N ht σ L θ Q' b' = some j) (hside : j < b ↔ j < b') :
    Q = Q' ∧ b = b'
```
(G5) Ребёнок рождается в пределах `θΛ_Q` от родителя высоты `> L`; на ветви не более одного
ребёнка с каждой стороны.

```lean
theorem grpRep_induction {P : ℕ → ℕ → Arc → Prop}
    (hmono : ∀ i j W W', W' ≤ W → P i j W → P i j W')
    (hrefl : ∀ j W, P j j W)
    (hstep : ∀ W i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ θ * 2 ^ W.gen →
      (∀ r, min i j ≤ r → r ≤ max i j → grpPrev N ht σ L θ W r = none ∨ P r j W) →
      (grpPrev N ht σ L θ W j = none ∨ ht W j ≤ L) → P i j W) :
    ∀ Q i j, grpRep N ht σ L θ Q i = some j → P i j Q
```
(G6) Индукция по обновлениям вдоль ветви (для леммы 11.3).

Вспомогательное о состояниях целиком:

```lean
theorem grpPrevState_root : grpPrevState N ht σ L θ Arc.root = grpEmpty
theorem grpPrevState_of_pos (h : 1 ≤ Q.gen) :
    grpPrevState N ht σ L θ Q = grpState N ht σ L θ Q.parent
theorem grpState_eq (Q : Arc) : grpState N ht σ L θ Q =
    grpProcess N (ht Q) σ L (θ * 2 ^ Q.gen) (grpPrevState N ht σ L θ Q)
theorem grpChain_inv : ∀ (n : ℕ) (Q : Arc), GInv N (grpChain N ht σ L θ n Q)
theorem grpState_inv (Q : Arc) : GInv N (grpState N ht σ L θ Q)
theorem grpPrevState_inv (Q : Arc) : GInv N (grpPrevState N ht σ L θ Q)
theorem grpState_trace (Q : Arc) : GTrace N (ht Q) σ L (θ * 2 ^ Q.gen)
    (grpPrevState N ht σ L θ Q) (grpState N ht σ L θ Q) (N + 1)
```
Состояние после `Q` — обработка `Q` из состояния на входе; инвариант `GInv` и соотношение
`GTrace` между состоянием на входе и после обработки.

Индукция по дугам (в пространстве имён `StrongCarleson.Arc`; общие леммы о порядке дуг, которых
нет в `DyadicArcs.lean`):

```lean
theorem Arc.eq_or_parent_le_of_le {Q W : Arc} (h : Q ≤ W) : Q = W ∨ (1 ≤ Q.gen ∧ Q.parent ≤ W)
theorem Arc.induction_parent {motive : Arc → Prop} (root : motive Arc.root)
    (step : ∀ Q : Arc, 1 ≤ Q.gen → motive Q.parent → motive Q) (Q : Arc) : motive Q
theorem Arc.le_induction_parent {W : Arc} {motive : Arc → Prop} (base : motive W)
    (step : ∀ Q : Arc, 1 ≤ Q.gen → Q.parent ≤ W → motive Q.parent → motive Q) {Q : Arc}
    (h : Q ≤ W) : motive Q
```
Дуга под `W` — это `W` или некорневая дуга с родителем под `W`; индукция от корня вниз и от `W` вниз.

## Определение алгоритма (`GroupingDefs.lean`)

```lean
def grpEmpty : GState := ⟨fun _ => none, fun _ => none⟩
```
Пустое состояние.

```lean
def grpFill (rep : ℕ → Option ℕ) (b j t : ℕ) : ℕ → Option ℕ :=
  fun r => if rep r = none ∧ min b j ≤ r ∧ r ≤ max b j then some t else rep r
```
Всем непокрытым разрезам между `b` и `j` (включительно) присвоить представителя `t`.

```lean
def grpNear (N : ℕ) (D : ℝ) (s : GState) (b : ℕ) : Finset ℕ :=
  {j ∈ Finset.range (N + 1) | s.rep j = some j ∧ |(b : ℝ) - j| ≤ D}
```
Представители на расстоянии `≤ D` от `b`.

```lean
def grpKey (b j : ℕ) : ℕ := 2 * ((b - j) + (j - b)) + if b < j then 1 else 0
def grpNearest (C : Finset ℕ) (b : ℕ) (hC : C.Nonempty) : ℕ :=
  Classical.choose (C.exists_min_image (grpKey b) hC)
```
Ближайший к `b` элемент `C`, при равенстве расстояний — меньший (минимум ключа `grpKey b`).

```lean
def grpFire (N : ℕ) (h : ℕ → ℝ) (L D : ℝ) (s : GState) (b : ℕ) : GState :=
  if hC : (grpNear N D s b).Nonempty then
    if h (grpNearest (grpNear N D s b) b hC) ≤ L then
      ⟨grpFill s.rep b (grpNearest (grpNear N D s b) b hC) (grpNearest (grpNear N D s b) b hC),
        s.par⟩
    else
      ⟨grpFill s.rep b (grpNearest (grpNear N D s b) b hC) b,
        Function.update s.par b (some (grpNearest (grpNear N D s b) b hC))⟩
  else ⟨Function.update s.rep b (some b), Function.update s.par b none⟩
```
Срабатывание разреза `b`: (R2), (R3), (R1) в порядке веток.

```lean
def grpStep (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s : GState) (b : ℕ) : GState :=
  if σ ≤ h b ∧ s.rep b = none then grpFire N h L D s b else s
def grpIter (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s₀ : GState) : ℕ → GState
  | 0 => s₀
  | k + 1 => grpStep N h σ L D (grpIter N h σ L D s₀ k) k
def grpProcess (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s₀ : GState) : GState :=
  grpIter N h σ L D s₀ (N + 1)
```
Шаг (разрез срабатывает, если `σ ≤ h b` и он не покрыт), состояние после разрезов `0..k-1`,
обработка дуги (разрезы `0..N` по возрастанию).

```lean
def grpChain (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) : ℕ → Arc → GState
  | 0, Q => grpProcess N (ht Q) σ L (θ * 2 ^ Q.gen) grpEmpty
  | n + 1, Q => grpProcess N (ht Q) σ L (θ * 2 ^ Q.gen) (grpChain N ht σ L θ n Q.parent)
def grpState (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : GState :=
  grpChain N ht σ L θ Q.gen Q
def grpPrevState (N : ℕ) (ht : Arc → ℕ → ℝ) (σ L θ : ℝ) (Q : Arc) : GState :=
  if Q.gen = 0 then grpEmpty else grpState N ht σ L θ Q.parent
```
Рекурсия по поколению вдоль предков; состояние после `Q` и на входе в `Q`.

Леммы файла:

```lean
theorem grpFill_of_some (hi : rep i = some x) : grpFill rep b j t i = some x
theorem grpFill_of_none (hi : rep i = none) (h1 : min b j ≤ i) (h2 : i ≤ max b j) :
    grpFill rep b j t i = some t
theorem grpFill_eq_some (hi : grpFill rep b j t i = some x) :
    rep i = some x ∨ (rep i = none ∧ min b j ≤ i ∧ i ≤ max b j ∧ x = t)
theorem grpFill_ne_none (hi : rep i ≠ none) : grpFill rep b j t i ≠ none
theorem update_eq_grpFill (hb : rep b = none) :
    Function.update rep b (some b) = grpFill rep b b b
```
Свойства заполнения; (R1) — заполнение с `j = t = b`.

```lean
theorem abs_sub_le_of_between (h1 : min b j ≤ r) (h2 : r ≤ max b j) :
    |(b : ℝ) - r| ≤ |(b : ℝ) - j| ∧ |(r : ℝ) - j| ≤ |(b : ℝ) - j|
```
Разрез между `b` и `j` не дальше от каждого из них, чем они друг от друга.

```lean
theorem grpNearest_mem (C : Finset ℕ) (b : ℕ) (hC : C.Nonempty) : grpNearest C b hC ∈ C
theorem grpNearest_le (C : Finset ℕ) (b : ℕ) (hC : C.Nonempty) (hx : x ∈ C) :
    grpKey b (grpNearest C b hC) ≤ grpKey b x
theorem mem_grpNear : j ∈ grpNear N D s b ↔ j ≤ N ∧ s.rep j = some j ∧ |(b : ℝ) - j| ≤ D
theorem grpNearest_key_le (hC : (grpNear N D s b).Nonempty) (hxN : x ≤ N)
    (hx : s.rep x = some x) (hd : |(b : ℝ) - x| ≤ D) :
    grpKey b (grpNearest (grpNear N D s b) b hC) ≤ grpKey b x
```
Ближайший представитель лежит в множестве и минимизирует ключ.

```lean
structure GNear (N : ℕ) (D : ℝ) (s : GState) (b j : ℕ) : Prop where
  le : j ≤ N
  rep : s.rep j = some j
  dist : |(b : ℝ) - j| ≤ D
  nob : ∀ x, s.rep x = some x → ¬(min b j < x ∧ x < max b j)
theorem grpNearest_near (hbN : b ≤ N) (hC : (grpNear N D s b).Nonempty) :
    GNear N D s b (grpNearest (grpNear N D s b) b hC)
```
`j` — представитель в пределах `D` от `b`, строго между ними нет представителей; ближайший
представитель таков.

```lean
inductive GTrans (N : ℕ) (h : ℕ → ℝ) (L D : ℝ) (s : GState) (b : ℕ) : GState → Prop
  | r1 (hfar : ∀ x ≤ N, s.rep x = some x → D < |(b : ℝ) - x|) :
      GTrans N h L D s b ⟨grpFill s.rep b b b, Function.update s.par b none⟩
  | r2 (j : ℕ) (hn : GNear N D s b j) (hL : h j ≤ L) :
      GTrans N h L D s b ⟨grpFill s.rep b j j, s.par⟩
  | r3 (j : ℕ) (hn : GNear N D s b j) (hL : L < h j) :
      GTrans N h L D s b ⟨grpFill s.rep b j b, Function.update s.par b (some j)⟩
theorem grpFire_trans (hbN : b ≤ N) (hb : s.rep b = none) :
    GTrans N h L D s b (grpFire N h L D s b)
```
Спецификация срабатывания (правила (R1)–(R3)); `grpFire` ей удовлетворяет.

## Одно срабатывание (`GroupingStep.lean`)

```lean
structure GInv (N : ℕ) (s : GState) : Prop where
  rep_self : ∀ i j, s.rep i = some j → s.rep j = some j
  le : ∀ i j, s.rep i = some j → i ≤ N ∧ j ≤ N
  convex : ∀ i j r, s.rep i = some j → min i j ≤ r → r ≤ max i j → s.rep r = some j
  par_rep : ∀ b j, s.par b = some j → s.rep b = some b ∧ s.rep j = some j ∧ j ≠ b
  par_cov : ∀ b j r, s.par b = some j → min b j ≤ r → r ≤ max b j → s.rep r ≠ none
  par_inj : ∀ b b' j, s.par b = some j → s.par b' = some j → (j < b ↔ j < b') → b = b'
theorem grpEmpty_inv (N : ℕ) : GInv N grpEmpty
```
Инвариант состояний: слои — промежутки с представителем; между ребёнком и родителем всё покрыто;
не более одного ребёнка с каждой стороны.

```lean
theorem GNear.ne (hn : GNear N D s b j) (hb : s.rep b = none) : j ≠ b
theorem GNear.rep_between (hn : GNear N D s b j) (hI : GInv N s) (hb : s.rep b = none)
    (h1 : min b j ≤ r) (h2 : r ≤ max b j) : s.rep r = none ∨ s.rep r = some j
theorem GNear.none_between (hn : GNear N D s b j) (hI : GInv N s) (hb : s.rep b = none)
    (h1 : min b j ≤ r) (h2 : r ≤ max b j) (hr : s.rep r = none)
    (h3 : min r b ≤ r') (h4 : r' ≤ max r b) : s.rep r' = none
theorem GNear.no_child (hn : GNear N D s b j) (hI : GInv N s) (hb : s.rep b = none)
    (hc : s.par c = some j) (hside : j < b ↔ j < c) : False
```
Ключевое наблюдение рукописи: между `b` и ближайшим представителем `j` нет чужих промежутков;
непокрытые разрезы между ними — промежуток, содержащий `b`; у `j` нет ребёнка со стороны `b`.

```lean
structure GFillOK (N : ℕ) (s : GState) (b j t : ℕ) : Prop where
  hbN : b ≤ N
  hjN : j ≤ N
  hb : s.rep b = none
  ht : t = b ∨ (t = j ∧ s.rep j = some j)
  hfill : ∀ i r, s.rep i = none → min b j ≤ i → i ≤ max b j → min i t ≤ r → r ≤ max i t →
    (s.rep r = none ∧ min b j ≤ r ∧ r ≤ max b j) ∨ s.rep r = some t
theorem GFillOK.target (hf : GFillOK N s b j t) :
    grpFill s.rep b j t t = some t ∧ t ≤ N
theorem GFillOK.self_cases (hf : GFillOK N s b j t) (hx : grpFill s.rep b j t x = some x) :
    s.rep x = some x ∨ (s.rep x = none ∧ x = b ∧ t = b)
theorem GFillOK.rep_self (hf : GFillOK N s b j t) (hI : GInv N s)
    (hi : grpFill s.rep b j t i = some x) : grpFill s.rep b j t x = some x
theorem GFillOK.le (hf : GFillOK N s b j t) (hI : GInv N s)
    (hi : grpFill s.rep b j t i = some x) : i ≤ N ∧ x ≤ N
theorem GFillOK.convex (hf : GFillOK N s b j t) (hI : GInv N s)
    (hi : grpFill s.rep b j t i = some x) (h1 : min i x ≤ r) (h2 : r ≤ max i x) :
    grpFill s.rep b j t r = some x
```
Условия, при которых заполнение сохраняет структуру слоёв (общие для трёх правил), и следствия.

```lean
theorem GTrans.fillOK (htr : GTrans N h L D s b s') (hI : GInv N s) (hbN : b ≤ N)
    (hb : s.rep b = none) : ∃ j t, GFillOK N s b j t ∧ s'.rep = grpFill s.rep b j t
theorem GTrans.rep_mono (htr : GTrans N h L D s b s') (hi : s.rep i = some x) :
    s'.rep i = some x
theorem GTrans.rep_ne_none (htr : GTrans N h L D s b s') (hi : s.rep i ≠ none) :
    s'.rep i ≠ none
theorem GTrans.rep_fired (htr : GTrans N h L D s b s') (hb : s.rep b = none) :
    s'.rep b ≠ none
theorem GTrans.self_cases (htr : GTrans N h L D s b s') (hI : GInv N s) (hbN : b ≤ N)
    (hb : s.rep b = none) (hx : s'.rep x = some x) : s.rep x = some x ∨ x = b
theorem GTrans.par_of_ne (htr : GTrans N h L D s b s') (hc : c ≠ b) : s'.par c = s.par c
theorem GTrans.par_of_covered (htr : GTrans N h L D s b s') (hb : s.rep b = none)
    (hc : s.rep c ≠ none) : s'.par c = s.par c
theorem GTrans.par_fired (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hx : s'.par b = some x) : GNear N D s b x ∧ L < h x ∧ s'.rep = grpFill s.rep b x b
theorem GTrans.far (htr : GTrans N h L D s b s') (hb : s.rep b = none)
    (hbb : s'.rep b = some b) (hpar : s'.par b = none) :
    ∀ x ≤ N, s.rep x = some x → D < |(b : ℝ) - x|
```
Срабатывание: присваивания сохраняются, сработавший разрез покрыт, новый представитель — только
сработавший разрез, родитель меняется только у него; если он получил родителя — сработало (R3),
если стал корневым представителем — (R1).

```lean
theorem GTrans.par_rep (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hc : s'.par c = some x) : s'.rep c = some c ∧ s'.rep x = some x ∧ x ≠ c
theorem GTrans.par_cov (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hc : s'.par c = some x) (h1 : min c x ≤ r) (h2 : r ≤ max c x) : s'.rep r ≠ none
theorem GTrans.par_inj (htr : GTrans N h L D s b s') (hI : GInv N s) (hb : s.rep b = none)
    (hc : s'.par c = some x) (hc' : s'.par c' = some x) (hside : x < c ↔ x < c') : c = c'
theorem GTrans.inv (htr : GTrans N h L D s b s') (hI : GInv N s) (hbN : b ≤ N)
    (hb : s.rep b = none) : GInv N s'
```
Срабатывание сохраняет инвариант.

```lean
theorem GTrans.ind {P : ℕ → ℕ → Prop} {s₀ : GState} (htr : GTrans N h L D s b s')
    (hI : GInv N s) (hbN : b ≤ N) (hb : s.rep b = none)
    (h0 : ∀ r, s.rep r = none → s₀.rep r = none) (hrefl : ∀ j, P j j)
    (hstep : ∀ i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ D →
      (∀ r, min i j ≤ r → r ≤ max i j → s₀.rep r = none ∨ P r j) →
      (s₀.rep j = none ∨ h j ≤ L) → P i j)
    (hP : ∀ i x, s.rep i = some x → P i x) : ∀ i x, s'.rep i = some x → P i x
```
Шаг индукции по обновлениям для одного срабатывания (`s₀` — состояние на входе в дугу).

## Обработка одной дуги (`GroupingArc.lean`)

```lean
structure GTrace (N : ℕ) (h : ℕ → ℝ) (σ L D : ℝ) (s₀ s : GState) (k : ℕ) : Prop where
  inv : GInv N s
  rep_mono : ∀ i x, s₀.rep i = some x → s.rep i = some x
  par_mono : ∀ c, s₀.rep c ≠ none → s.par c = s₀.par c
  cover : ∀ b, b < k → σ ≤ h b → s.rep b ≠ none
  birth : ∀ b, s.rep b = some b → s₀.rep b = none → b < k ∧ σ ≤ h b
  root_sep : ∀ b x, s.rep b = some b → s₀.rep b = none → s.par b = none → s.rep x = some x →
    (s₀.rep x = some x ∨ x < b) → D < |(b : ℝ) - x|
  child : ∀ b x, s.rep b = some b → s₀.rep b = none → s.par b = some x →
    L < h x ∧ |(b : ℝ) - x| ≤ D
```
Соотношение между состоянием `s₀` на входе в дугу и состоянием `s` после разрезов `0..k-1`.

```lean
theorem GTrace.refl (hI : GInv N s₀) : GTrace N h σ L D s₀ s₀ 0
theorem GTrace.none_of_none (ht : GTrace N h σ L D s₀ s k) (hr : s.rep r = none) :
    s₀.rep r = none
theorem GTrace.ne_none (ht : GTrace N h σ L D s₀ s k) (hr : s₀.rep r ≠ none) :
    s.rep r ≠ none
theorem GTrace.skip (ht : GTrace N h σ L D s₀ s k) (hk : ¬(σ ≤ h k ∧ s.rep k = none)) :
    GTrace N h σ L D s₀ s (k + 1)
theorem GTrace.fire_birth (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N) (hσ : σ ≤ h k)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') (h1 : s'.rep b = some b)
    (h2 : s₀.rep b = none) : b < k + 1 ∧ σ ≤ h b
theorem GTrace.fire_root_sep (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') (h1 : s'.rep b = some b)
    (h2 : s₀.rep b = none) (hpar : s'.par b = none) (hxx : s'.rep x = some x)
    (hx : s₀.rep x = some x ∨ x < b) : D < |(b : ℝ) - x|
theorem GTrace.fire_child (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') (h1 : s'.rep b = some b)
    (h2 : s₀.rep b = none) (hpar : s'.par b = some x) : L < h x ∧ |(b : ℝ) - x| ≤ D
theorem GTrace.fire (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N) (hσ : σ ≤ h k)
    (hb : s.rep k = none) (htr : GTrans N h L D s k s') :
    GTrace N h σ L D s₀ s' (k + 1)
```
Начало, шаг без срабатывания и шаг со срабатыванием.

```lean
theorem grpStep_trace (ht : GTrace N h σ L D s₀ s k) (hk : k ≤ N) :
    GTrace N h σ L D s₀ (grpStep N h σ L D s k) (k + 1)
theorem grpIter_trace (hI : GInv N s₀) :
    ∀ k, k ≤ N + 1 → GTrace N h σ L D s₀ (grpIter N h σ L D s₀ k) k
theorem grpProcess_trace (hI : GInv N s₀) :
    GTrace N h σ L D s₀ (grpProcess N h σ L D s₀) (N + 1)
```
`GTrace` для шага, для итерации и для обработки дуги целиком.

```lean
theorem grpIter_ind {P : ℕ → ℕ → Prop} (hI : GInv N s₀) (hrefl : ∀ j, P j j)
    (hstep : ∀ i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ D →
      (∀ r, min i j ≤ r → r ≤ max i j → s₀.rep r = none ∨ P r j) →
      (s₀.rep j = none ∨ h j ≤ L) → P i j)
    (h0 : ∀ i x, s₀.rep i = some x → P i x) :
    ∀ k, k ≤ N + 1 → ∀ i x, (grpIter N h σ L D s₀ k).rep i = some x → P i x
theorem grpProcess_ind {P : ℕ → ℕ → Prop} (hI : GInv N s₀) (hrefl : ∀ j, P j j)
    (hstep : ∀ i j, i ≤ N → j ≤ N → |(i : ℝ) - j| ≤ D →
      (∀ r, min i j ≤ r → r ≤ max i j → s₀.rep r = none ∨ P r j) →
      (s₀.rep j = none ∨ h j ≤ L) → P i j)
    (h0 : ∀ i x, s₀.rep i = some x → P i x) :
    ∀ i x, (grpProcess N h σ L D s₀).rep i = some x → P i x
```
Индукция по обновлениям на одной дуге.

## Замечания о соответствии брифу

- (R1) в `grpFire` записано как в брифе (`rep b := some b`, `par b := none`); множество
  кандидатов `grpNear` ограничено разрезами `≤ N` — на достижимых состояниях все представители
  `≤ N` (`GInv.le`), так что это то же условие.
- «Ближайший, при равенстве — меньший» реализовано минимумом ключа `grpKey b j = 2|b − j| + [b < j]`.
  Свойства (G0)–(G6) используют только то, что строго между `b` и выбранным `j` нет представителей.
- Гипотеза `0 ≤ θ` не используется: при `θ < 0` всегда срабатывает (R1).
