# API: цепь Пуассона (лемма 5.1)

Раздел 5.3 рукописи, лемма 5.1, формулы (5.8)–(5.10). Пространство имён `StrongCarleson`.
Семь модулей (все без `sorry`, аксиомы только `propext`, `Classical.choice`, `Quot.sound`):

| Файл | Содержание | Импорт |
|---|---|---|
| `StrongCarleson/ChainDefs.lean` | определения, нормы, измеримость, адаптированность | `ArcDefs`, `PoissonDefs`, `WeakCarleson.TransitionKernel` |
| `StrongCarleson/ChainLaw.lean` | (ii): законы `X` и направлений `Z_k` | `ChainDefs` |
| `StrongCarleson/ChainMartingale.lean` | марковское тождество, `stepAvg`, векторные равенства | `ChainLaw` |
| `StrongCarleson/ChainSubmartingale.lean` | (i): неравенства (5.8) для `SubMean`/`SuperMean`, шаг к границе | `ChainMartingale` |
| `StrongCarleson/ChainBoundary.lean` | `E[φ(X) | 𝓕_k] = P[φ](Z_k)` | `ChainMartingale` |
| `StrongCarleson/ChainReverse.lean` | (iii): совместный закон `(Y_k, X)`, обращение (5.10) | `ChainLaw` |
| `StrongCarleson/ChainArc.lean` | (5.9) | `ChainReverse`, `DyadicGeometry` |

Чтобы получить всё сразу: `public import StrongCarleson.ChainArc`,
`public import StrongCarleson.ChainBoundary`, `public import StrongCarleson.ChainSubmartingale`.

## Соглашения и отличия от задания

- Вероятностное пространство — `ℕ → ℝ` (последовательности углов), мера `chainMeasure n`.
  Координата `k - 1` — угол точки `Z_k`. Обозначения: `Z_k = chainPt n k θ`, `X = chainEnd n θ`,
  `Y_k = chainDir k θ` (направление `Z_k` как точка `UnitAddCircle`), `r_k = 1 - 2^{-k}` пишется
  явно как `(1 - ((2 : ℝ) ^ k)⁻¹ : ℝ)`.
- Фильтрация: `chainFiltration : Filtration ℕ _`, `chainFiltration k = 𝓕_k = σ(Z_1, …, Z_k)`;
  `chainFiltration 0 = ⊥`, `chainFiltration (k + 1) = Filtration.piLE k` (обе леммы — `rfl`,
  `@[simp]`). Фильтрация не зависит от `n`. Благодаря `𝓕_0 = ⊥` все утверждения единообразны по
  `0 ≤ k`, отдельный случай `k = 0` не нужен (`E[· | 𝓕_0]` — константа, `𝓕_0`-измеримые
  множества — `∅` и `univ`).
- `chainRadius n i` при `i > n` равен `1 + ((i : ℝ) - n)` (неиспользуемые координаты).
- Добавлено определение `chainDir` (в задании оно называлось `dir k`); `chainEnd n = chainDir (n+1)`
  (`rfl`). `chainDir 0 = chainDir 1` — мусорное значение.
- `stepAvg` определено для функций со значениями в любом нормированном пространстве `E`
  (для `h : ℂ → ℝ` получается ровно определение из дополнения к заданию).
- Векторные утверждения с условным ожиданием требуют `[CompleteSpace E]`; сепарабельность не
  нужна.
- Условные вероятности «при `X = x`» всюду даны в интегральной форме по множествам (как в
  блупринте).
- (5.9) доказано с константой рукописи `chainConst = ((1 + 2π)²)⁻¹` и для всех `0 ≤ k ≤ n`
  (включая корень).
- `ChainArc` использует чужой модуль `DyadicGeometry` (`Arc.len_pos`, `Arc.len_le_one`,
  `Arc.len_le_half`, `Arc.len_eq_one_iff`, `Arc.set_nonempty`, `Arc.measurableSet_set`,
  `Arc.measure_set`, `Arc.norm_circ_sub_circ_le`).

## `ChainDefs`

```lean
def chainRadius (n i : ℕ) : ℝ := if i < n then 1 - ((2 : ℝ) ^ (i + 1))⁻¹ else 1 + ((i : ℝ) - n)
def chainMeasure (n : ℕ) : Measure (ℕ → ℝ) :=
  poissonPathMeasure (chainRadius n) (chainRadius_lt n)
instance (n : ℕ) : IsProbabilityMeasure (chainMeasure n)
def chainDir (k : ℕ) (θ : ℕ → ℝ) : UnitAddCircle := ((θ (k - 1) / (2 * Real.pi) : ℝ) : UnitAddCircle)
def chainPt (n k : ℕ) (θ : ℕ → ℝ) : ℂ :=
  if k = 0 then 0 else circleMap 0 (chainRadius n (k - 1)) (θ (k - 1))
def chainEnd (n : ℕ) (θ : ℕ → ℝ) : UnitAddCircle := ((θ n / (2 * Real.pi) : ℝ) : UnitAddCircle)
def chainFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ))
@[simp] theorem chainFiltration_zero : chainFiltration 0 = ⊥
@[simp] theorem chainFiltration_succ (k : ℕ) :
    chainFiltration (k + 1) = Filtration.piLE (X := fun _ : ℕ => ℝ) k
```

Радиусы:

```lean
theorem chainRadius_of_lt {n i : ℕ} (h : i < n) : chainRadius n i = 1 - ((2 : ℝ) ^ (i + 1))⁻¹
theorem chainRadius_of_le {n i : ℕ} (h : n ≤ i) : chainRadius n i = 1 + ((i : ℝ) - n)
@[simp] theorem chainRadius_self (n : ℕ) : chainRadius n n = 1
theorem chainRadius_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    chainRadius n (k - 1) = 1 - ((2 : ℝ) ^ k)⁻¹
theorem chainRadius_pos (n i : ℕ) : 0 < chainRadius n i
theorem chainRadius_nonneg (n i : ℕ) : 0 ≤ chainRadius n i
theorem chainRadius_lt_one {n i : ℕ} (h : i < n) : chainRadius n i < 1
theorem chainRadius_lt_succ (n i : ℕ) : chainRadius n i < chainRadius n (i + 1)
theorem chainRadius_strictMono (n : ℕ) : StrictMono (chainRadius n)
theorem chainRadius_lt (n i : ℕ) : |chainRadius n i| < chainRadius n (i + 1)
```

Точки цепи (`‖Z_k‖ = 1 - 2^{-k}`, `Z_{n+1} = circ X`):

```lean
theorem circ_angle (t : ℝ) : circ ((t / (2 * Real.pi) : ℝ) : UnitAddCircle) = circleMap 0 1 t
theorem circleMap_eq_mul_circ (r t : ℝ) :
    circleMap 0 r t = (r : ℂ) * circ ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)
@[simp] theorem chainPt_zero (n : ℕ) (θ : ℕ → ℝ) : chainPt n 0 θ = 0
theorem chainPt_succ (n k : ℕ) (θ : ℕ → ℝ) :
    chainPt n (k + 1) θ = circleMap 0 (chainRadius n k) (θ k)
theorem chainEnd_eq_chainDir (n : ℕ) : chainEnd n = chainDir (n + 1)
theorem chainPt_succ_eq_mul_circ (n k : ℕ) (θ : ℕ → ℝ) :
    chainPt n (k + 1) θ = (chainRadius n k : ℂ) * circ (chainDir (k + 1) θ)
theorem chainPt_eq_mul_circ {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (θ : ℕ → ℝ) :
    chainPt n k θ = ((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ (chainDir k θ)
theorem chainPt_succ_self (n : ℕ) (θ : ℕ → ℝ) : chainPt n (n + 1) θ = circ (chainEnd n θ)
theorem norm_chainPt_succ (n k : ℕ) (θ : ℕ → ℝ) : ‖chainPt n (k + 1) θ‖ = chainRadius n k
theorem norm_chainPt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (θ : ℕ → ℝ) :
    ‖chainPt n k θ‖ = 1 - ((2 : ℝ) ^ k)⁻¹
theorem norm_chainPt_succ_self (n : ℕ) (θ : ℕ → ℝ) : ‖chainPt n (n + 1) θ‖ = 1
theorem norm_chainPt_lt (n k : ℕ) (θ : ℕ → ℝ) : ‖chainPt n k θ‖ < chainRadius n k
theorem norm_chainPt_lt_one {n k : ℕ} (hkn : k ≤ n) (θ : ℕ → ℝ) : ‖chainPt n k θ‖ < 1
```

Измеримость и адаптированность:

```lean
theorem measurable_chainDir (k : ℕ) : Measurable (chainDir k)
theorem measurable_chainEnd (n : ℕ) : Measurable (chainEnd n)
theorem measurable_chainPt (n k : ℕ) : Measurable (chainPt n k)
theorem measurable_eval_chainFiltration {j k : ℕ} (h : j < k) :
    Measurable[chainFiltration k] (fun θ : ℕ → ℝ => θ j)
theorem measurable_chainDir_chainFiltration {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    Measurable[chainFiltration k] (chainDir j)
theorem measurable_chainPt_chainFiltration (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[chainFiltration k] (chainPt n j)
```

`chainFiltration.mono`, `chainFiltration.le k` — из структуры `Filtration`.

## `ChainLaw` — лемма 5.1 (ii)

```lean
def angleT (t : ℝ) : UnitAddCircle := ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)
theorem measurable_angleT : Measurable angleT
theorem circ_angleT (t : ℝ) : circ (angleT t) = circleMap 0 1 t
theorem circleMap_eq_mul_circ_angleT (r t : ℝ) : circleMap 0 r t = (r : ℂ) * circ (angleT t)
theorem map_uniformAngleLaw_angleT : uniformAngleLaw.map angleT = mT
theorem map_eval_chainMeasure (n i : ℕ) :
    (chainMeasure n).map (fun θ => θ i) = uniformAngleLaw
```

Закон направления `Z_k` (верно при всех `k`) и закон `X`:

```lean
theorem map_chainDir (n k : ℕ) : (chainMeasure n).map (chainDir k) = mT
theorem map_chainEnd (n : ℕ) : (chainMeasure n).map (chainEnd n) = mT
theorem chainMeasure_chainEnd_mem (n : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    chainMeasure n {θ | chainEnd n θ ∈ A} = mT A
```

Следствия для интегралов (`∫ φ(X) = ∫ φ dm` — это `integral_chainEnd`):

```lean
theorem lintegral_chainDir (n k : ℕ) {f : UnitAddCircle → ℝ≥0∞} (hf : AEMeasurable f mT) :
    ∫⁻ θ, f (chainDir k θ) ∂chainMeasure n = ∫⁻ x, f x ∂mT
theorem integral_chainDir (n k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f mT) :
    ∫ θ, f (chainDir k θ) ∂chainMeasure n = ∫ x, f x ∂mT
theorem integrable_comp_chainDir (n k : ℕ) {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Integrable f mT) :
    Integrable (fun θ => f (chainDir k θ)) (chainMeasure n)
theorem ae_eq_comp_chainDir (n k : ℕ) {β : Type*} {f g : UnitAddCircle → β} (h : f =ᵐ[mT] g) :
    (fun θ => f (chainDir k θ)) =ᵐ[chainMeasure n] fun θ => g (chainDir k θ)
theorem lintegral_chainEnd (n : ℕ) {f : UnitAddCircle → ℝ≥0∞} (hf : AEMeasurable f mT) :
    ∫⁻ θ, f (chainEnd n θ) ∂chainMeasure n = ∫⁻ x, f x ∂mT
theorem integral_chainEnd (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f mT) :
    ∫ θ, f (chainEnd n θ) ∂chainMeasure n = ∫ x, f x ∂mT
theorem integrable_comp_chainEnd (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Integrable f mT) :
    Integrable (fun θ => f (chainEnd n θ)) (chainMeasure n)
theorem lintegral_chainPt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {f : ℂ → ℝ≥0∞}
    (hf : AEMeasurable (fun x => f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x)) mT) :
    ∫⁻ θ, f (chainPt n k θ) ∂chainMeasure n =
      ∫⁻ x, f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) ∂mT
theorem integral_chainPt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E}
    (hf : AEStronglyMeasurable (fun x => f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x)) mT) :
    ∫ θ, f (chainPt n k θ) ∂chainMeasure n =
      ∫ x, f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) ∂mT
theorem integral_chainPt_succ_eq_circleAverage (n k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E}
    (hf : AEStronglyMeasurable (fun t => f (circleMap 0 (chainRadius n k) t)) uniformAngleLaw) :
    ∫ θ, f (chainPt n (k + 1) θ) ∂chainMeasure n = Real.circleAverage f 0 (chainRadius n k)
```

## `ChainMartingale` — марковское тождество

Контекст: `{E : Type*} [NormedAddCommGroup E]`, далее `[NormedSpace ℝ E]`, для условных
ожиданий и `integral_chainPt_of_mean` — `[CompleteSpace E]`.

Интегрируемость (пункт (в) дополнения):

```lean
theorem stronglyMeasurable_comp_circleMap {f : ℂ → E} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Metric.sphere 0 r)) :
    StronglyMeasurable fun t => f (circleMap 0 r t)
theorem integrable_comp_chainPt_succ (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.sphere 0 (chainRadius n k))) :
    Integrable (fun θ => f (chainPt n (k + 1) θ)) (chainMeasure n)
theorem sphere_chainRadius_subset (n k : ℕ) :
    Metric.sphere (0 : ℂ) (chainRadius n k) ⊆ Metric.closedBall 0 (chainRadius n (k + 1))
theorem closedBall_chainRadius_subset {n k : ℕ} (hk : k < n) :
    Metric.closedBall (0 : ℂ) (chainRadius n k) ⊆ Metric.ball 0 1
theorem integrable_comp_chainPt_of_closedBall (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.closedBall 0 (chainRadius n k))) :
    Integrable (fun θ => f (chainPt n k θ)) (chainMeasure n)
theorem integrable_comp_chainPt {n k : ℕ} (hk : k ≤ n) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.ball 0 1)) :
    Integrable (fun θ => f (chainPt n k θ)) (chainMeasure n)
theorem integral_chainPt_of_mean {n k : ℕ} (hk : k ≤ n) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.ball 0 1))
    (hmean : ∀ r : ℝ, 0 < r → r < 1 → Real.circleAverage f 0 r = f 0) :
    ∫ θ, f (chainPt n k θ) ∂chainMeasure n = f 0
```

Среднее по следующей окружности:

```lean
def stepAvg (k : ℕ) (h : ℂ → E) (z : ℂ) : E :=
  Real.circleAverage (poissonKernel 0 z • h) 0 (1 - ((2 : ℝ) ^ (k + 1))⁻¹)
theorem stepAvg_eq {n k : ℕ} (hk : k < n) (h : ℂ → E) (z : ℂ) :
    stepAvg k h z = Real.circleAverage (poissonKernel 0 z • h) 0 (chainRadius n k)
theorem circleAverage_poissonKernel_zero_smul (f : ℂ → E) {r : ℝ} (hr : r ≠ 0) :
    Real.circleAverage (poissonKernel 0 0 • f) 0 r = Real.circleAverage f 0 r
theorem stepAvg_zero (k : ℕ) (h : ℂ → E) :
    stepAvg k h 0 = Real.circleAverage h 0 (1 - ((2 : ℝ) ^ (k + 1))⁻¹)
```

Марковское свойство в общем виде (любое `k`, в том числе шаг к границе `k = n`):

```lean
theorem condExp_chainPt_succ_of_integrable (n k : ℕ) (f : ℂ → E)
    (hf : StronglyMeasurable fun t => f (circleMap 0 (chainRadius n k) t))
    (hi : Integrable (fun θ => f (chainPt n (k + 1) θ)) (chainMeasure n)) :
    (chainMeasure n)[fun θ => f (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => Real.circleAverage (poissonKernel 0 (chainPt n k θ) • f) 0 (chainRadius n k)
theorem condExp_chainPt_succ_eq_circleAverage (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.sphere 0 (chainRadius n k))) :
    (chainMeasure n)[fun θ => f (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => Real.circleAverage (poissonKernel 0 (chainPt n k θ) • f) 0 (chainRadius n k)
theorem setIntegral_chainPt_succ_eq_circleAverage (n k : ℕ) {f : ℂ → E}
    (hf : ContinuousOn f (Metric.sphere 0 (chainRadius n k))) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, f (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ in S, Real.circleAverage (poissonKernel 0 (chainPt n k θ) • f) 0 (chainRadius n k)
        ∂chainMeasure n
```

Точное марковское тождество (пункты (а), (б) дополнения; `0 ≤ k < n`, включая `k = 0`):

```lean
theorem condExp_chainPt_succ {n k : ℕ} (hk : k < n) {h : ℂ → E}
    (hh : ContinuousOn h (Metric.ball 0 1)) :
    (chainMeasure n)[fun θ => h (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => stepAvg k h (chainPt n k θ)
theorem setIntegral_chainPt_succ {n k : ℕ} (hk : k < n) {h : ℂ → E}
    (hh : ContinuousOn h (Metric.ball 0 1)) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, h (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ in S, stepAvg k h (chainPt n k θ) ∂chainMeasure n
theorem integral_chainPt_succ {n k : ℕ} (hk : k < n) {h : ℂ → E}
    (hh : ContinuousOn h (Metric.ball 0 1)) :
    ∫ θ, h (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ, stepAvg k h (chainPt n k θ) ∂chainMeasure n
```

Мартингалы: функции с формулой Пуассона (векторный вариант равенства в (i)):

```lean
theorem condExp_chainPt_succ_of_poisson_at (n k : ℕ) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.sphere 0 (chainRadius n k)))
    (hP : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      Real.circleAverage (poissonKernel 0 w • U) 0 (chainRadius n k) = U w) :
    (chainMeasure n)[fun θ => U (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => U (chainPt n k θ)
theorem condExp_chainPt_succ_of_poisson {n k : ℕ} (hk : k < n) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.ball 0 1))
    (hP : ∀ (r : ℝ) (w : ℂ), r < 1 → ‖w‖ < r →
      Real.circleAverage (poissonKernel 0 w • U) 0 r = U w) :
    (chainMeasure n)[fun θ => U (chainPt n (k + 1) θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => U (chainPt n k θ)
theorem setIntegral_chainPt_succ_of_poisson {n k : ℕ} (hk : k < n) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.ball 0 1))
    (hP : ∀ (r : ℝ) (w : ℂ), r < 1 → ‖w‖ < r →
      Real.circleAverage (poissonKernel 0 w • U) 0 r = U w)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, U (chainPt n (k + 1) θ) ∂chainMeasure n =
      ∫ θ in S, U (chainPt n k θ) ∂chainMeasure n
theorem condExp_chainEnd_of_poisson (n : ℕ) {U : ℂ → E}
    (hU : ContinuousOn U (Metric.sphere 0 1))
    (hP : ∀ w : ℂ, ‖w‖ < 1 → Real.circleAverage (poissonKernel 0 w • U) 0 1 = U w) :
    (chainMeasure n)[fun θ => U (circ (chainEnd n θ)) | chainFiltration n] =ᵐ[chainMeasure n]
      fun θ => U (chainPt n n θ)
```

## `ChainSubmartingale` — лемма 5.1 (i), неравенство (5.8)

Один шаг с гипотезой на одной окружности (`k` любое; `k = n` — шаг к границе, тогда
`chainRadius n n = 1`):

```lean
theorem le_condExp_chainPt_succ_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.sphere 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k)) :
    ∀ᵐ θ ∂chainMeasure n, V (chainPt n k θ) ≤
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ
theorem condExp_chainPt_succ_le_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.sphere 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k) ≤ V w) :
    ∀ᵐ θ ∂chainMeasure n,
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ ≤
        V (chainPt n k θ)
theorem setIntegral_chainPt_le_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.closedBall 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k))
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n
theorem setIntegral_chainPt_succ_le_of_mean_at (n k : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.closedBall 0 (chainRadius n k)))
    (hmean : ∀ w : ℂ, ‖w‖ < chainRadius n k →
      Real.circleAverage (poissonKernel 0 w • V) 0 (chainRadius n k) ≤ V w)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n
```

Внутренние шаги `0 ≤ k < n` для `SubMean V` (точечная запись `hV.le_condExp_chainPt_succ …`):

```lean
theorem SubMean.le_condExp_chainPt_succ {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) :
    ∀ᵐ θ ∂chainMeasure n, V (chainPt n k θ) ≤
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ
theorem SubMean.setIntegral_chainPt_le {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n
theorem SubMean.integral_chainPt_le_succ {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) :
    ∫ θ, V (chainPt n k θ) ∂chainMeasure n ≤ ∫ θ, V (chainPt n (k + 1) θ) ∂chainMeasure n
theorem SubMean.integral_chainPt_mono {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    ∫ θ, V (chainPt n j θ) ∂chainMeasure n ≤ ∫ θ, V (chainPt n k θ) ∂chainMeasure n
theorem SubMean.le_integral_chainPt {V : ℂ → ℝ} (hV : SubMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k ≤ n) :
    V 0 ≤ ∫ θ, V (chainPt n k θ) ∂chainMeasure n
```

`SubMean.le_integral_chainPt` при `k = 1` — это `V 0 ≤ ∫ V(Z_1)` (случай `k = 0` задания).

Для `SuperMean V`:

```lean
theorem SuperMean.circleAverage_le {V : ℂ → ℝ} (hV : SuperMean V) {r : ℝ} {w : ℂ} (hr : r < 1)
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • V) 0 r ≤ V w
theorem SuperMean.condExp_chainPt_succ_le {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) :
    ∀ᵐ θ ∂chainMeasure n,
      (chainMeasure n)[fun θ => V (chainPt n (k + 1) θ) | chainFiltration k] θ ≤
        V (chainPt n k θ)
theorem SuperMean.setIntegral_chainPt_succ_le {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k < n) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, V (chainPt n (k + 1) θ) ∂chainMeasure n ≤
      ∫ θ in S, V (chainPt n k θ) ∂chainMeasure n
theorem SuperMean.integral_chainPt_anti {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n) :
    ∫ θ, V (chainPt n k θ) ∂chainMeasure n ≤ ∫ θ, V (chainPt n j θ) ∂chainMeasure n
theorem SuperMean.integral_chainPt_le {V : ℂ → ℝ} (hV : SuperMean V)
    (hc : ContinuousOn V (Metric.ball 0 1)) {n k : ℕ} (hk : k ≤ n) :
    ∫ θ, V (chainPt n k θ) ∂chainMeasure n ≤ V 0
```

Шаг к границе (`k = n`), гипотеза о среднем при `r = 1` явная:

```lean
theorem le_condExp_chainEnd_of_mean (n : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.sphere 0 1))
    (hmean : ∀ w : ℂ, ‖w‖ < 1 → V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 1) :
    ∀ᵐ θ ∂chainMeasure n, V (chainPt n n θ) ≤
      (chainMeasure n)[fun θ => V (circ (chainEnd n θ)) | chainFiltration n] θ
theorem setIntegral_chainPt_le_chainEnd_of_mean (n : ℕ) {V : ℂ → ℝ}
    (hV : ContinuousOn V (Metric.closedBall 0 1))
    (hmean : ∀ w : ℂ, ‖w‖ < 1 → V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 1)
    {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration n] S) :
    ∫ θ in S, V (chainPt n n θ) ∂chainMeasure n ≤
      ∫ θ in S, V (circ (chainEnd n θ)) ∂chainMeasure n
```

(`circ (chainEnd n θ) = chainPt n (n + 1) θ` по `chainPt_succ_self`. Обратные неравенства на
границе — `condExp_chainPt_succ_le_of_mean_at n n`, `setIntegral_chainPt_succ_le_of_mean_at n n`.)

## `ChainBoundary` — условный закон `X` при данной истории

Контекст: `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]`, для условных ожиданий
`[CompleteSpace E]`.

Главное (`0 ≤ k ≤ n`): условное распределение `X` при данном `𝓕_k` — гармоническая мера
`ω_{Z_k}`.

```lean
theorem condExp_chainEnd {n k : ℕ} (hk : k ≤ n) {φ : UnitAddCircle → E} (hφ : Integrable φ mT) :
    (chainMeasure n)[fun θ => φ (chainEnd n θ) | chainFiltration k] =ᵐ[chainMeasure n]
      fun θ => poissonInt φ (chainPt n k θ)
theorem setIntegral_chainEnd {n k : ℕ} (hk : k ≤ n) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) {S : Set (ℕ → ℝ)} (hS : MeasurableSet[chainFiltration k] S) :
    ∫ θ in S, φ (chainEnd n θ) ∂chainMeasure n =
      ∫ θ in S, poissonInt φ (chainPt n k θ) ∂chainMeasure n
theorem condExp_poissonInt_chainPt_succ {n k : ℕ} (hk : k < n) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) :
    (chainMeasure n)[fun θ => poissonInt φ (chainPt n (k + 1) θ) | chainFiltration k]
      =ᵐ[chainMeasure n] fun θ => poissonInt φ (chainPt n k θ)
theorem chainMeasure_inter_chainEnd {n k : ℕ} (hk : k ≤ n) {S : Set (ℕ → ℝ)}
    (hS : MeasurableSet[chainFiltration k] S) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    (chainMeasure n).real (S ∩ chainEnd n ⁻¹' A) =
      ∫ θ in S, poissonInt (A.indicator fun _ => (1 : ℝ)) (chainPt n k θ) ∂chainMeasure n
theorem poissonInt_origin {φ : UnitAddCircle → E} : poissonInt φ 0 = ∫ x, φ x ∂mT
```

(`poissonInt_origin` дублирует `poissonInt_zero_center` из `PoissonCircleBasic`; оставлена,
чтобы модуль не зависел от `PoissonCircle*`.)

Вспомогательное об угловом ядре `WeakCarleson.poissonAngleKernel`:

```lean
theorem poissonKernel_circleMap_nonneg {r R : ℝ} (hr : |r| < R) (θ t : ℝ) :
    0 ≤ poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t)
theorem poissonKernel_circleMap_le {r R : ℝ} (hr : |r| < R) (θ t : ℝ) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) ≤ (R + |r|) / (R - |r|)
theorem measurable_poissonKernel (w : ℂ) : Measurable (poissonKernel 0 w)
theorem measurable_angularPoissonDensity_right (r R θ : ℝ) :
    Measurable (angularPoissonDensity r R θ)
theorem toReal_angularPoissonDensity {r R : ℝ} (hr : |r| < R) (θ t : ℝ) :
    (angularPoissonDensity r R θ t).toReal =
      poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t)
theorem integrable_poissonKernel_circleMap_smul {r R : ℝ} (hr : |r| < R) (θ : ℝ) {f : ℝ → E}
    (hf : Integrable f uniformAngleLaw) :
    Integrable (fun t => poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) • f t)
      uniformAngleLaw
theorem integrable_poissonAngleKernel {r R : ℝ} (hr : |r| < R) (θ : ℝ) {f : ℝ → E}
    (hf : Integrable f uniformAngleLaw) : Integrable f (poissonAngleKernel r R θ)
theorem integral_poissonAngleKernel_eq {r R : ℝ} (hr : |r| < R) (θ : ℝ) (f : ℝ → E) :
    ∫ t, f t ∂poissonAngleKernel r R θ =
      ∫ t, poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R t) • f t ∂uniformAngleLaw
theorem norm_integral_poissonAngleKernel_le {r R : ℝ} (hr : |r| < R) (θ : ℝ) {f : ℝ → E}
    (hf : Integrable f uniformAngleLaw) :
    ‖∫ t, f t ∂poissonAngleKernel r R θ‖ ≤
      (R + |r|) / (R - |r|) * ∫ t, ‖f t‖ ∂uniformAngleLaw
theorem integral_poissonAngleKernel_angleT {r : ℝ} (hr : |r| < 1) (θ : ℝ)
    {φ : UnitAddCircle → E} (hφ : AEStronglyMeasurable φ mT) :
    ∫ t, φ (angleT t) ∂poissonAngleKernel r 1 θ = poissonInt φ (circleMap 0 r θ)
```

Марковское свойство `poissonPathMeasure` на несколько шагов для интегрируемой функции позднего
угла (обобщение `WeakCarleson.condExp_poissonAngle`, где функция ограничена):

```lean
theorem condExp_poissonPath_angle {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i, |r i| < r (i + 1))
    {i j : ℕ} (hij : i < j) {f : ℝ → E} (hf : StronglyMeasurable f)
    (hfi : Integrable f uniformAngleLaw) :
    (poissonPathMeasure r h)[fun x => f (x j) | Filtration.piLE i] =ᵐ[poissonPathMeasure r h]
      fun x => ∫ φ, f φ ∂poissonAngleKernel (r i) (r j) (x i)
```

## `ChainReverse` — лемма 5.1 (iii), обращение (5.10)

Совместный закон `(Y_k, X)` при `1 ≤ k ≤ n`: плотность `(y, x) ↦ P(r_k e(x), e(y))`
относительно `m × m`.

```lean
theorem map_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (chainMeasure n).map (fun θ => (chainDir k θ, chainEnd n θ)) =
      (mT.prod mT).withDensity fun p => ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ p.2) (circ p.1))
theorem lintegral_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {F : UnitAddCircle × UnitAddCircle → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ θ, F (chainDir k θ, chainEnd n θ) ∂chainMeasure n =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) (circ y)) * F (y, x)
          ∂mT ∂mT
theorem chainMeasure_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {S A : Set UnitAddCircle} (hS : MeasurableSet S) (hA : MeasurableSet A) :
    chainMeasure n {θ | chainDir k θ ∈ S ∧ chainEnd n θ ∈ A} =
      ∫⁻ x in A, ∫⁻ y in S, ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) (circ y)) ∂mT ∂mT
theorem setLIntegral_chainDir_chainEnd {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {S A : Set UnitAddCircle} (hS : MeasurableSet S) (hA : MeasurableSet A)
    {f : UnitAddCircle → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ in {θ | chainDir k θ ∈ S ∧ chainEnd n θ ∈ A}, f (chainEnd n θ) ∂chainMeasure n =
      ∫⁻ x in A, (∫⁻ y in S, ENNReal.ofReal
        (poissonKernel 0 (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) (circ y)) ∂mT) * f x
          ∂mT
```

`chainMeasure_chainDir_chainEnd` — это `P(Y_k ∈ S, X ∈ A) = ∫_A ω_{r_k x}(S) dm(x)`.

Вспомогательное:

```lean
theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) {f : α → β} (hf : Measurable f) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity (g ∘ f)).map f = (ν.map f).withDensity g
theorem angleT_surjective : Function.Surjective angleT
theorem poissonKernel_mul_circ_symm {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (x y : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * circ x) (circ y) = poissonKernel 0 ((r : ℂ) * circ y) (circ x)
theorem measurable_poissonKernel_circ (c : ℂ) :
    Measurable fun p : UnitAddCircle × UnitAddCircle =>
      ENNReal.ofReal (poissonKernel 0 (c * circ p.2) (circ p.1))
```

## `ChainArc` — неравенство (5.9)

```lean
def chainConst : ℝ := ((1 + 2 * Real.pi) ^ 2)⁻¹
theorem chainConst_pos : 0 < chainConst
theorem chainConst_le_one : chainConst ≤ 1
theorem Arc.le_poissonKernel {J : Arc} {x y : UnitAddCircle} (hx : x ∈ J.set) (hy : y ∈ J.set) :
    chainConst / J.len ≤ poissonKernel 0 (((1 - J.len : ℝ) : ℂ) * circ x) (circ y)
theorem Arc.chainConst_le_harmonicMeasure {J : Arc} {x : UnitAddCircle} (hx : x ∈ J.set) :
    ENNReal.ofReal chainConst ≤ ∫⁻ y in J.set, ENNReal.ofReal
      (poissonKernel 0 (((1 - J.len : ℝ) : ℂ) * circ x) (circ y)) ∂mT
theorem chainPt_mem_cone_iff {n : ℕ} {J : Arc} (hJ : 1 ≤ J.gen) (hJn : J.gen ≤ n) (θ : ℕ → ℝ) :
    chainPt n J.gen θ ∈ J.cone ↔ chainDir J.gen θ ∈ J.set
theorem measurableSet_chainPt_mem_cone {n : ℕ} {J : Arc} (hJ : 1 ≤ J.gen) (hJn : J.gen ≤ n) :
    MeasurableSet[chainFiltration J.gen] {θ | chainPt n J.gen θ ∈ J.cone}
theorem chainPt_mem_cone_of_gen_eq_zero {J : Arc} (hJ : J.gen = 0) (n : ℕ) (θ : ℕ → ℝ) :
    chainPt n J.gen θ ∈ J.cone
theorem chainConst_mul_le_chainMeasure_of_pos {n : ℕ} {J : Arc} (hJ : 1 ≤ J.gen)
    (hJn : J.gen ≤ n) {A : Set UnitAddCircle} (hA : MeasurableSet A) (hAJ : A ⊆ J.set) :
    ENNReal.ofReal chainConst * mT A ≤
      chainMeasure n {θ | chainPt n J.gen θ ∈ J.cone ∧ chainEnd n θ ∈ A}
theorem chainConst_mul_le_chainMeasure {n : ℕ} {J : Arc} (hJn : J.gen ≤ n)
    {A : Set UnitAddCircle} (hA : MeasurableSet A) (hAJ : A ⊆ J.set) :
    ENNReal.ofReal chainConst * mT A ≤
      chainMeasure n {θ | chainPt n J.gen θ ∈ J.cone ∧ chainEnd n θ ∈ A}
```

`chainConst_mul_le_chainMeasure` — это (5.9) в интегральной форме:
`P(Z_k ∈ Γ_J, X ∈ A) ≥ (1+2π)^{-2} m(A)` для борелевского `A ⊆ J`, `k = J.gen`, `0 ≤ k ≤ n`.
Для дуги с `J.gen = k`, заданной равенством, сначала сделать `subst`.

## Как пользоваться дальше (леммы 6.4, 6.6, 10.2)

- Цепь глубины `n_* + 1` из раздела 6.2: `chainMeasure (n_* + 1)`; шаги `0 ≤ k ≤ n_*` —
  внутренние (`k < n`), для них работают `SubMean.setIntegral_chainPt_le`,
  `condExp_chainPt_succ`, `setIntegral_chainPt_succ`; `Δ_k h = stepAvg k h (Z_k) - h (Z_k)`.
- Событие «выбрано на шаге `k`» должно быть `MeasurableSet[chainFiltration k]`; базовые
  кирпичи — `measurable_chainPt_chainFiltration`, `measurable_chainDir_chainFiltration`,
  `measurableSet_chainPt_mem_cone`; переход к более поздним шагам — `chainFiltration.mono`.
- Оценка сверху `E Φ ≤ 𝗀(0)` для гармонической `𝗀`: `integral_chainPt_of_mean` или
  `SuperMean.integral_chainPt_le`.
- «Вероятность при `X = x` не меньше `η`» в интегральной форме: `chainConst_mul_le_chainMeasure`
  (для события `Z_k ∈ Γ_J`), в общем случае `chainMeasure_inter_chainEnd`,
  `setIntegral_chainEnd` и `lintegral_chainDir_chainEnd`.
