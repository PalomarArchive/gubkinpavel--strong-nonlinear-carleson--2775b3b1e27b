# API: жадное правило принятия вдоль дерева и интегрирование счётчиков (раздел 9.1)

Модули `StrongCarleson/TreeGreedy.lean` (правило (9.5), свойства (A1), (A2); 281 строка) и
`StrongCarleson/TreeCount.lean` (счётчики на ветвях и их интегралы; 355 строк).
Пространство имён `StrongCarleson`. Импорты: `TreeGreedy ← DyadicArcs`, `TreeCount ← TreeGreedy`;
для обоих достаточно `public import StrongCarleson.TreeCount`.
Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

Обозначения: `offer : Arc → Finset ℕ` — произвольное семейство предложений, `Θ : ℝ`,
`Λ_J = 2 ^ J.gen`, порядок `J ≤ K` — «`K` есть `J` или предок `J`». В `TreeGreedy.lean` действует
`variable {offer : Arc → Finset ℕ} {Θ : ℝ} {J K : Arc} {b b' : ℕ} {x : UnitAddCircle}`,
в `TreeCount.lean` — `variable {c : Arc → ℕ} {n₁ : ℕ} {x y : UnitAddCircle}` и (в конце файла)
`variable {offer : Arc → Finset ℕ} {Θ : ℝ} {N : ℕ}`.

Фильтры по условию `x ∈ p.2.set` сформулированы с произвольным экземпляром разрешимости
(аргумент `[∀ x, DecidablePred …]` или `[DecidablePred …]`); при `open Classical` или внутри
`classical` он подставляется сам.

## `StrongCarleson/TreeGreedy.lean`

### Жадный отбор внутри одной дуги

```lean
def greedyUpTo (D : ℝ) (prior S : Finset ℕ) : ℕ → Finset ℕ
```
Вспомогательное: элементы `< n`, оставленные просмотром `S` по возрастанию (рекурсия по `n`).

```lean
theorem mem_greedyUpTo_succ :
    b ∈ greedyUpTo D prior S (n + 1) ↔
      (b = n ∧ n ∈ S ∧ ∀ b' ∈ prior ∪ greedyUpTo D prior S n, D < |(n : ℝ) - b'|) ∨
        b ∈ greedyUpTo D prior S n
theorem lt_of_mem_greedyUpTo (h : b ∈ greedyUpTo D prior S n) : b < n
theorem greedyUpTo_mono (h : m ≤ n) : greedyUpTo D prior S m ⊆ greedyUpTo D prior S n
theorem mem_greedyUpTo_iff :
    b ∈ greedyUpTo D prior S n ↔
      b < n ∧ b ∈ S ∧ (∀ b' ∈ prior, D < |(b : ℝ) - b'|) ∧
        ∀ b' ∈ greedyUpTo D prior S b, D < |(b : ℝ) - b'|
```
Вспомогательные леммы о просмотре (`{D : ℝ} {prior S : Finset ℕ} {b m n : ℕ}` неявные).

```lean
def greedySep (D : ℝ) (prior S : Finset ℕ) : Finset ℕ := greedyUpTo D prior S (S.sup id + 1)
```
Жадный `D`-разделённый отбор из `S` после `prior`.

```lean
theorem mem_greedySep_iff :
    b ∈ greedySep D prior S ↔
      b ∈ S ∧ (∀ b' ∈ prior, D < |(b : ℝ) - b'|) ∧
        ∀ b' ∈ greedySep D prior S, b' < b → D < |(b : ℝ) - b'|
theorem greedySep_subset : greedySep D prior S ⊆ S
```
Определяющее свойство отбора: `b` оставлен ⇔ `b ∈ S` и `b` отделён от `prior` и от оставленных
раньше.

### Правило принятия

```lean
def accAt (offer : Arc → Finset ℕ) (Θ : ℝ) (J : Arc) : Finset ℕ
```
Разрезы, принятые на дуге `J` (правило (9.5)). Определение — корректная рекурсия по `J.gen`
(`termination_by J.gen`); разворачивать через `accAt_eq`, а не `unfold`.

```lean
def accPrior (offer : Arc → Finset ℕ) (Θ : ℝ) (J : Arc) : Finset ℕ :=
  (Finset.range J.gen).biUnion fun k => accAt offer Θ (J.anc (k + 1))
```
Разрезы, принятые на строгих предках `J`.

```lean
theorem accAt_eq (offer : Arc → Finset ℕ) (Θ : ℝ) (J : Arc) :
    accAt offer Θ J = greedySep (Θ * 2 ^ J.gen) (accPrior offer Θ J) (offer J)
```
Развёртка определения.

```lean
theorem mem_accPrior_iff :
    b ∈ accPrior offer Θ J ↔ ∃ K, J ≤ K ∧ K ≠ J ∧ b ∈ accAt offer Θ K
```
Принадлежность множеству принятых на строгих предках.

```lean
theorem accAt_subset : accAt offer Θ J ⊆ offer J
```
Пункт 1: принятые разрезы — предложения.

```lean
theorem mem_accAt_iff :
    b ∈ accAt offer Θ J ↔
      b ∈ offer J ∧
        (∀ K, J ≤ K → K ≠ J → ∀ b' ∈ accAt offer Θ K, Θ * 2 ^ J.gen < |(b : ℝ) - b'|) ∧
          ∀ b' ∈ accAt offer Θ J, b' < b → Θ * 2 ^ J.gen < |(b : ℝ) - b'|
```
Пункт 2: характеризация, в точности правило (9.5).

```lean
theorem accAt_sep_of_le (hle : J ≤ K) (hb : b ∈ accAt offer Θ J) (hb' : b' ∈ accAt offer Θ K)
    (hne : J ≠ K ∨ b ≠ b') : Θ * 2 ^ J.gen < |(b : ℝ) - b'|
```
Пункт 3, (A1) для вложенных дуг (`J` глубже, `2 ^ J.gen = max (Λ_J, Λ_K)`).

```lean
theorem accAt_sep_of_mem (hJ : x ∈ J.set) (hK : x ∈ K.set) (hb : b ∈ accAt offer Θ J)
    (hb' : b' ∈ accAt offer Θ K) (hne : J ≠ K ∨ b ≠ b') :
    Θ * max (2 ^ J.gen) (2 ^ K.gen) < |(b : ℝ) - b'|
```
Пункт 3, (A1) в симметричной форме: две дуги с общей точкой.

```lean
theorem eq_of_mem_accAt_of_le (hΘ : 0 ≤ Θ) (hle : J ≤ K) (hb : b ∈ accAt offer Θ J)
    (hb' : b ∈ accAt offer Θ K) : J = K
theorem eq_of_mem_accAt_of_mem (hΘ : 0 ≤ Θ) (hJ : x ∈ J.set) (hK : x ∈ K.set)
    (hb : b ∈ accAt offer Θ J) (hb' : b ∈ accAt offer Θ K) : J = K
```
Следствие (A1) при `Θ ≥ 0`: на одной ветви разрез принимается не более одного раза.

```lean
theorem exists_accAt_near (hΘ : 0 ≤ Θ) (hb : b ∈ offer J) :
    ∃ K, J ≤ K ∧ ∃ b' ∈ accAt offer Θ K, |(b : ℝ) - b'| ≤ Θ * 2 ^ J.gen
```
Пункт 4, (A2).

```lean
theorem accAt_congr {offer offer' : Arc → Finset ℕ} (h : ∀ K, J ≤ K → offer K = offer' K) :
    accAt offer Θ J = accAt offer' Θ J
```
Пункт 5, локальность: решение на `J` зависит только от предложений на `J` и предках.

```lean
theorem disjoint_accAt_arcOf (hΘ : 0 ≤ Θ) (x : UnitAddCircle) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (accAt offer Θ (arcOf m x)) (accAt offer Θ (arcOf n x))
```
Множества принятых разрезов на разных дугах одной ветви не пересекаются.

```lean
theorem sum_card_accAt_arcOf_le {N : ℕ} (hΘ : 0 ≤ Θ)
    (hoffer : ∀ J, offer J ⊆ Finset.range (N + 1)) (x : UnitAddCircle) (n₁ : ℕ) :
    ∑ n ∈ Finset.range (n₁ + 1), (accAt offer Θ (arcOf n x)).card ≤ N + 1
```
Пункт 6: на ветви принято не более `N + 1` пар (`𝒩_ℓ ≤ N + 1`).

## `StrongCarleson/TreeCount.lean`

### Функции, постоянные на дугах одного поколения

```lean
theorem arcOf_midPt (J : Arc) : arcOf J.gen J.midPt = J
theorem arcOf_eq_of_le {m n : ℕ} (h : m ≤ n) {x y : UnitAddCircle}
    (hxy : arcOf n x = arcOf n y) : arcOf m x = arcOf m y
theorem eq_comp_dyadicIndex {α : Type*} {n : ℕ} {F : UnitAddCircle → α}
    (h : ∀ x y, arcOf n x = arcOf n y → F x = F y) (x : UnitAddCircle) :
    F x = F (Arc.mk n (dyadicIndex n x)).midPt
```
Середина дуги лежит в дуге; точки одной дуги поколения `n` лежат в одной дуге поколения `m ≤ n`;
функция, постоянная на дугах поколения `n`, есть функция номера дуги.

```lean
theorem measurable_of_arcOf_const {α : Type*} [MeasurableSpace α] {n : ℕ}
    {F : UnitAddCircle → α} (h : ∀ x y, arcOf n x = arcOf n y → F x = F y) : Measurable F
theorem lintegral_of_arcOf_const {n : ℕ} {F : UnitAddCircle → ℝ≥0∞}
    (h : ∀ x y, arcOf n x = arcOf n y → F x = F y) :
    ∫⁻ x, F x ∂mT =
      ∑ i : Fin (2 ^ n), F (Arc.mk n i).midPt * ENNReal.ofReal (Arc.mk n i).len
theorem integrable_of_arcOf_const {n : ℕ} {F : UnitAddCircle → ℝ}
    (h : ∀ x y, arcOf n x = arcOf n y → F x = F y) : Integrable F mT
theorem lintegral_arcOf (f : Arc → ℝ≥0∞) (n : ℕ) :
    ∫⁻ x, f (arcOf n x) ∂mT =
      ∑ i : Fin (2 ^ n), f (Arc.mk n i) * ENNReal.ofReal (Arc.mk n i).len
```
Измеримость (в любое измеримое пространство), интеграл и интегрируемость таких функций.

```lean
theorem sum_arcsUpTo {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Arc → M) :
    ∑ J ∈ arcsUpTo n, f J = ∑ k ∈ Finset.range (n + 1), ∑ i : Fin (2 ^ k), f ⟨k, i⟩
```
Сумма по `arcsUpTo n` по поколениям.

### Счётчик на ветви

```lean
def branchCount (c : Arc → ℕ) (n₁ : ℕ) (x : UnitAddCircle) : ℕ :=
  ∑ n ∈ Finset.range (n₁ + 1), c (arcOf n x)
```
Сумма `c` по дугам поколения `≤ n₁`, содержащим `x`.

```lean
theorem branchCount_congr (c : Arc → ℕ) (h : arcOf n₁ x = arcOf n₁ y) :
    branchCount c n₁ x = branchCount c n₁ y
theorem measurable_branchCount (c : Arc → ℕ) (n₁ : ℕ) : Measurable (branchCount c n₁)
theorem measurable_branchCount_ennreal (c : Arc → ℕ) (n₁ : ℕ) :
    Measurable fun x => (branchCount c n₁ x : ℝ≥0∞)
theorem measurable_branchCount_real (c : Arc → ℕ) (n₁ : ℕ) :
    Measurable fun x => (branchCount c n₁ x : ℝ)
theorem integrable_branchCount (c : Arc → ℕ) (n₁ : ℕ) :
    Integrable (fun x => (branchCount c n₁ x : ℝ)) mT
```
Постоянство на дугах поколения `n₁`, измеримость (в `ℕ`, `ℝ≥0∞`, `ℝ`), интегрируемость.

```lean
theorem lintegral_branchCount (c : Arc → ℕ) (n₁ : ℕ) :
    ∫⁻ x, (branchCount c n₁ x : ℝ≥0∞) ∂mT =
      ∑ J ∈ arcsUpTo n₁, (c J : ℝ≥0∞) * ENNReal.ofReal J.len
theorem integral_branchCount (c : Arc → ℕ) (n₁ : ℕ) :
    ∫ x, (branchCount c n₁ x : ℝ) ∂mT = ∑ J ∈ arcsUpTo n₁, (c J : ℝ) * J.len
```
`∫ ∑_{J ∋ x} c(J) dm = ∑_J c(J)|J|`.

### Число множеств конечного семейства, содержащих точку

Здесь `{Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}`.

```lean
theorem card_filter_mem_eq_sum_indicator (P : Finset ι) (S : ι → Set Ω) (x : Ω)
    [DecidablePred fun i => x ∈ S i] :
    (((P.filter fun i => x ∈ S i).card : ℕ) : ℝ≥0∞) = ∑ i ∈ P, (S i).indicator 1 x
theorem measurable_card_filter_mem (P : Finset ι) (S : ι → Set Ω)
    [∀ x, DecidablePred fun i => x ∈ S i] (hS : ∀ i ∈ P, MeasurableSet (S i)) :
    Measurable fun x => (((P.filter fun i => x ∈ S i).card : ℕ) : ℝ≥0∞)
theorem lintegral_card_filter_mem (P : Finset ι) (S : ι → Set Ω)
    [∀ x, DecidablePred fun i => x ∈ S i] (hS : ∀ i ∈ P, MeasurableSet (S i)) :
    ∫⁻ x, (((P.filter fun i => x ∈ S i).card : ℕ) : ℝ≥0∞) ∂μ = ∑ i ∈ P, μ (S i)
```
Интеграл числа множеств, содержащих точку, равен сумме мер (для любой меры `μ`, в частности `mT`).

```lean
theorem lintegral_card_filter_arcs {ι : Type*} (P : Finset ι) (A : ι → Arc)
    [∀ x : UnitAddCircle, DecidablePred fun i => x ∈ (A i).set] :
    ∫⁻ x, (((P.filter fun i => x ∈ (A i).set).card : ℕ) : ℝ≥0∞) ∂mT =
      ∑ i ∈ P, ENNReal.ofReal (A i).len
theorem lintegral_card_filter_arc (P : Finset (ℕ × Arc))
    [∀ x : UnitAddCircle, DecidablePred fun p : ℕ × Arc => x ∈ p.2.set] :
    ∫⁻ x, (((P.filter fun p => x ∈ p.2.set).card : ℕ) : ℝ≥0∞) ∂mT =
      ∑ p ∈ P, ENNReal.ofReal p.2.len
```
То же для дуг: `∫ #{(b,J) ∈ P : x ∈ J} dm = ∑_{(b,J) ∈ P} |J|`.

### Семейства пар, привязанные к точкам

```lean
theorem measurable_card_of_arcOf_const {α : Type*} {𝓛 : UnitAddCircle → Finset α}
    (hconst : ∀ x y, arcOf n₁ x = arcOf n₁ y → 𝓛 x = 𝓛 y) :
    Measurable fun x => ((𝓛 x).card : ℝ≥0∞)
theorem lintegral_card_of_arcOf_const {α : Type*} {𝓛 : UnitAddCircle → Finset α}
    (hconst : ∀ x y, arcOf n₁ x = arcOf n₁ y → 𝓛 x = 𝓛 y) :
    ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT =
      ∑ i : Fin (2 ^ n₁), ((𝓛 (Arc.mk n₁ i).midPt).card : ℝ≥0∞) *
        ENNReal.ofReal (Arc.mk n₁ i).len
```
Только при постоянстве `𝓛` на дугах поколения `n₁`: измеримость и сумма по дугам поколения
**ровно** `n₁`.

```lean
theorem lintegral_card_mono {α β : Type*} {𝓛 : UnitAddCircle → Finset α}
    {𝓛' : UnitAddCircle → Finset β} (h : ∀ x, (𝓛 x).card ≤ (𝓛' x).card) :
    ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤ ∫⁻ x, ((𝓛' x).card : ℝ≥0∞) ∂mT
```
Сравнение интегралов счётчиков (измеримость не нужна).

Далее `{𝓛 : UnitAddCircle → Finset (ℕ × Arc)}`.

```lean
theorem exists_eq_filter_of_coherent [∀ x : UnitAddCircle, DecidablePred fun p : ℕ × Arc =>
    x ∈ p.2.set] (hmem : ∀ x, ∀ p ∈ 𝓛 x, x ∈ p.2.set ∧ p.2.gen ≤ n₁)
    (hcoh : ∀ x y, ∀ p ∈ 𝓛 x, y ∈ p.2.set → p ∈ 𝓛 y) :
    ∃ P : Finset (ℕ × Arc), (∀ p ∈ P, p.2.gen ≤ n₁) ∧
      ∀ x, 𝓛 x = P.filter fun p => x ∈ p.2.set
theorem lintegral_card_of_coherent (hmem : ∀ x, ∀ p ∈ 𝓛 x, x ∈ p.2.set ∧ p.2.gen ≤ n₁)
    (hcoh : ∀ x y, ∀ p ∈ 𝓛 x, y ∈ p.2.set → p ∈ 𝓛 y) :
    ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT =
      ∑ J ∈ arcsUpTo n₁, (((𝓛 J.midPt).filter fun p => p.2 = J).card : ℝ≥0∞) *
        ENNReal.ofReal J.len
```
Общая лемма о списках пар. **Гипотеза отличается от задания**: вместо «`𝓛` постоянна на дугах
поколения `n₁`» требуется согласованность `hcoh` (пара `(b, J)` привязана либо ко всем точкам
`J`, либо ни к одной). При одной лишь постоянности на дугах поколения `n₁` формула с
`count J = #{b : (b, J) ∈ 𝓛 (J.midPt)}` неверна: `n₁ = 1`, `𝓛 x = {(0, root)}` на левой половине
окружности и `∅` на правой — интеграл равен `1/2`, а правая часть равна `0` (середина корня лежит
в правой половине). Из `hmem` и `hcoh` постоянство на дугах поколения `n₁` следует
(`exists_eq_filter_of_coherent`).

### Пары на дугах и счётчик принятых пар

```lean
def pairsUpTo (A : Arc → Finset ℕ) (n₁ : ℕ) : Finset (ℕ × Arc) :=
  (arcsUpTo n₁).biUnion fun J => (A J).image fun b => (b, J)
theorem mem_pairsUpTo {A : Arc → Finset ℕ} {p : ℕ × Arc} :
    p ∈ pairsUpTo A n₁ ↔ p.2.gen ≤ n₁ ∧ p.1 ∈ A p.2
theorem branchCount_card_eq (A : Arc → Finset ℕ) (n₁ : ℕ) (x : UnitAddCircle)
    [DecidablePred fun p : ℕ × Arc => x ∈ p.2.set] :
    branchCount (fun J => (A J).card) n₁ x =
      ((pairsUpTo A n₁).filter fun p => x ∈ p.2.set).card
```
Пары `(b, J)`, `b ∈ A J`, `J.gen ≤ n₁`; счётчик мощностей на ветви равен числу таких пар на дугах,
содержащих `x`.

```lean
def accCount (offer : Arc → Finset ℕ) (Θ : ℝ) (n₁ : ℕ) (x : UnitAddCircle) : ℕ :=
  branchCount (fun J => (accAt offer Θ J).card) n₁ x
```
`𝒩_ℓ(x)`: число принятых пар на дугах поколения `≤ n₁`, содержащих `x`.

```lean
theorem accCount_le (hΘ : 0 ≤ Θ) (hoffer : ∀ J, offer J ⊆ Finset.range (N + 1)) (n₁ : ℕ)
    (x : UnitAddCircle) : accCount offer Θ n₁ x ≤ N + 1
theorem accCount_eq_card (offer : Arc → Finset ℕ) (Θ : ℝ) (n₁ : ℕ) (x : UnitAddCircle)
    [DecidablePred fun p : ℕ × Arc => x ∈ p.2.set] :
    accCount offer Θ n₁ x =
      ((pairsUpTo (accAt offer Θ) n₁).filter fun p => x ∈ p.2.set).card
theorem sum_card_accAt_mul_len_le (hΘ : 0 ≤ Θ) (hoffer : ∀ J, offer J ⊆ Finset.range (N + 1))
    (n₁ : ℕ) : ∑ J ∈ arcsUpTo n₁, ((accAt offer Θ J).card : ℝ) * J.len ≤ N + 1
theorem sum_card_accAt_mul_ofReal_len_le (hΘ : 0 ≤ Θ)
    (hoffer : ∀ J, offer J ⊆ Finset.range (N + 1)) (n₁ : ℕ) :
    ∑ J ∈ arcsUpTo n₁, ((accAt offer Θ J).card : ℝ≥0∞) * ENNReal.ofReal J.len ≤ N + 1
```
`𝒩_ℓ ≤ N + 1`; `𝒩_ℓ(x)` как число принятых пар с `x ∈ J`; `L_ℓ = ∑ |J| ≤ N + 1` (в `ℝ` и в `ℝ≥0∞`).
Измеримость, интегрируемость и интеграл `accCount` — это `measurable_branchCount*`,
`integrable_branchCount`, `lintegral_branchCount`, `integral_branchCount` при
`c = fun J => (accAt offer Θ J).card` (`accCount` разворачивается по `rfl`).
