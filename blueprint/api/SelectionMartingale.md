# API: лемма отбора 6.4, вероятностная часть

Раздел 6.2 рукописи, лемма 6.4 (абзацы «Expected number of selections» и «Counting the list»,
конец доказательства). Пространство имён `StrongCarleson`. Все теоремы без `sorry`, аксиомы
только `propext`, `Classical.choice`, `Quot.sound`.

| файл | содержание | строк | импорт |
|---|---|---|---|
| `SelectionMartingaleStep.lean` | одношаговое неравенство в точке (детерминированное) | 239 | `PackingDefs`, `ChainSubmartingale`, `SelectionIncidence` |
| `SelectionMartingaleMeas.lean` | измеримость процесса отбора, суммы по случайному конечному множеству | 189 | `ChainMartingale`, `SelectionInvariants` |
| `SelectionMartingaleExp.lean` | `κ·E ∑ M_n ≤ g(0)` | 179 | два предыдущих |
| `SelectionMartingale.lean` | подсчёт на траектории, наблюдение, `selection_caseI`, `selection_caseII` | 274 | `SelectionMartingaleExp`, `SelectionCount`, `SelectionCountII` |

Для всего интерфейса достаточно `public import StrongCarleson.SelectionMartingale`.

Соглашения: цепь глубины `nstar + 1`, `μ = chainMeasure (nstar + 1)`, `Z_n = chainPt (nstar + 1) n θ`
(`n ≤ nstar + 1`), `X = chainEnd (nstar + 1) θ`. Множества кандидатов на траектории `θ` —
`fun i => cand i θ`; `II : Bool` (`false` — случай (I), `true` — случай (II)).

## Отличия от задания

Формулировки `selection_caseI`, `selection_caseII` совпадают с брифом дословно; гипотеза `hobs`
не менялась. Гипотеза `hη : 0 < η` в доказательствах не используется (при `η ≤ 0` левая часть
равна нулю); она оставлена в сигнатуре, предупреждение линтера отключено
`set_option linter.unusedVariables false in`.

Отступление от плана доказательства (формулировок не касается): в шаге 2 вместо разбиения по
значениям `S_{n+1}(θ) = S` сумма по случайному множеству записана как сумма индикаторов по
`range (N+1) ×ˢ range (N+1)` (`sum_mem_eq_sum_indicator`); нужна только измеримость множеств
`{θ | p ∈ S_{n+1}(θ)}` относительно `chainFiltration n`. Она доказана индукцией по шагу через
списочное представление (`selStateL_succ`), а не через `selState_congr`.

## Главные теоремы (`SelectionMartingale.lean`)

```lean
theorem selection_caseI {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hT : PackingTriple N f t g)
    {k : ℕ} (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hI : ∀ n ≤ nstar, ∀ θ, ∀ j ∈ cand n θ,
      κ ≤ t j (chainPt (nstar + 1) n θ) - f j (chainPt (nstar + 1) n θ) -
        Real.exp (-(k : ℝ)) * g (chainPt (nstar + 1) n θ))
    (d : ℕ) {η : ℝ} (hη : 0 < η) (𝓛 : UnitAddCircle → Finset (ℕ × ℕ))
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar)
    (hobs : ∀ p : ℕ × ℕ, ENNReal.ofReal η * mT {x | p ∈ 𝓛 x} ≤
      chainMeasure (nstar + 1)
        {θ | p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ})
    (hsep : ∀ x, ∀ p ∈ 𝓛 x, ∀ p' ∈ 𝓛 x, p ≠ p' →
      12 * k * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤ ENNReal.ofReal (g 0 / κ)
```
Лемма 6.4, случай (I), оценка (6.4).

```lean
theorem selection_caseII {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hT : PackingTriple N f t g)
    {k : ℕ} (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hII : ∀ n ≤ nstar, ∀ θ, ∀ j ∈ cand n θ,
      Real.exp (-(k : ℝ)) * g (chainPt (nstar + 1) n θ) ≤ κ ∧
      2 * κ ≤ f j (chainPt (nstar + 1) n θ) - stepAvg n (f j) (chainPt (nstar + 1) n θ) ∧
      2 * κ ≤ stepAvg n (t j) (chainPt (nstar + 1) n θ) - t j (chainPt (nstar + 1) n θ))
    (d : ℕ) {η : ℝ} (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam)
    (𝓛 : UnitAddCircle → Finset (ℕ × ℕ))
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar)
    (hobs : ∀ p : ℕ × ℕ, ENNReal.ofReal η * mT {x | p ∈ 𝓛 x} ≤
      chainMeasure (nstar + 1)
        {θ | p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ})
    (hsep : ∀ x, ∀ p ∈ 𝓛 x, ∀ p' ∈ 𝓛 x, p ≠ p' →
      lam * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (2 * (1 + 12 * k / lam) * (g 0 / κ))
```
Лемма 6.4, случай (II), оценка (6.4).

## `SelectionMartingaleStep.lean` — одношаговое неравенство в точке

Действует `variable {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {k n : ℕ} {z : ℂ}`, далее
`{c : ℕ → Finset ℕ} {II : Bool}`. Точка окружности `Z_n` задаётся гипотезой
`hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹`.

```lean
def selTerm (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (p : ℕ × ℕ) (w : ℂ) : ℝ :=
  t p.2 w - f p.1 w - Real.exp (-(k : ℝ)) * g w
```
Функция отрезка `p = [s, τ]`: `t_τ − f_s − e^{−k} g`.

```lean
def selPot (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (S : Finset (ℕ × ℕ)) (z : ℂ) : ℝ :=
  selPhi (fun s => f s z) (fun τ => t τ z) (Real.exp (-(k : ℝ)) * g z) S
```
Компенсированная сумма семейства `S` в точке `z`.

```lean
theorem selPot_eq_sum (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (S : Finset (ℕ × ℕ)) (z : ℂ) :
    selPot f t g k S z = ∑ p ∈ S, selTerm f t g k p z
@[simp] theorem selPot_empty (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (z : ℂ) :
    selPot f t g k ∅ z = 0
theorem continuousOn_selTerm (hT : PackingTriple N f t g) (k : ℕ) {p : ℕ × ℕ} (hp1 : p.1 ≤ N)
    (hp2 : p.2 ≤ N) : ContinuousOn (selTerm f t g k p) (ball 0 1)
theorem PackingTriple.g_nonneg (hT : PackingTriple N f t g) (hz : ‖z‖ < 1) : 0 ≤ g z
```
Определение через сумму (`rfl`), пустая сумма, непрерывность `selTerm`, `g ≥ 0` в круге.

```lean
theorem norm_lt_one_of_eq (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) : ‖z‖ < 1
theorem norm_lt_next_of_eq (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) :
    ‖z‖ < 1 - ((2 : ℝ) ^ (n + 1))⁻¹
theorem next_radius_lt_one (n : ℕ) : (1 : ℝ) - ((2 : ℝ) ^ (n + 1))⁻¹ < 1
```
Радиусы: точка окружности `Z_n` лежит внутри следующей окружности.

```lean
theorem PackingTriple.merge_le (hT : PackingTriple N f t g) (k : ℕ)
    (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) (τ s' : ℕ) (hs' : s' ≤ N) (h : τ + k * 2 ^ n ≤ s') :
    t τ z - f s' z ≤ Real.exp (-(k : ℝ)) * g z
```
Свойство (c) на окружности `Z_n`: гипотеза `H` пунктов 3 и 6 комбинаторной части.

```lean
theorem circleIntegrable_poissonKernel_smul_of_ball {h : ℂ → ℝ}
    (hh : ContinuousOn h (ball 0 1)) {r : ℝ} (hr : r < 1) (hz : ‖z‖ < r) :
    CircleIntegrable (poissonKernel 0 z • h) 0 r
theorem stepAvg_sub_sub_mul {h₁ h₂ h₃ : ℂ → ℝ} (hh₁ : ContinuousOn h₁ (ball 0 1))
    (hh₂ : ContinuousOn h₂ (ball 0 1)) (hh₃ : ContinuousOn h₃ (ball 0 1)) (c : ℝ)
    (hz : ‖z‖ < 1 - ((2 : ℝ) ^ (n + 1))⁻¹) :
    stepAvg n (fun w => h₁ w - h₂ w - c * h₃ w) z =
      stepAvg n h₁ z - stepAvg n h₂ z - c * stepAvg n h₃ z
theorem stepAvg_selTerm (hT : PackingTriple N f t g) (k : ℕ) {p : ℕ × ℕ} (hp1 : p.1 ≤ N)
    (hp2 : p.2 ≤ N) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) :
    stepAvg n (selTerm f t g k p) z =
      stepAvg n (t p.2) z - stepAvg n (f p.1) z - Real.exp (-(k : ℝ)) * g z
theorem PackingTriple.le_stepAvg_t (hT : PackingTriple N f t g) {j : ℕ} (hj : j ≤ N)
    (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) : 0 ≤ stepAvg n (t j) z - t j z
theorem PackingTriple.stepAvg_f_le (hT : PackingTriple N f t g) {j : ℕ} (hj : j ≤ N)
    (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) : 0 ≤ f j z - stepAvg n (f j) z
```
Круговая интегрируемость, линейность `stepAvg` на непрерывных в круге функциях, `stepAvg n g z = g z`
внутри `stepAvg_selTerm`, знаки приращений `Δ_n t_j ≥ 0`, `Δ_n(−f_j) ≥ 0` (свойство (a)).

```lean
theorem sum_stepAvg_selTerm (hT : PackingTriple N f t g) (k : ℕ)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) (m : ℕ) :
    ∑ p ∈ selState k II c m, stepAvg n (selTerm f t g k p) z =
      selPot f t g k (selState k II c m) z +
        ∑ p ∈ selState k II c m,
          ((stepAvg n (t p.2) z - t p.2 z) + (f p.1 z - stepAvg n (f p.1) z))
theorem selPot_add_le_sum_stepAvg_caseI (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) {κ : ℝ}
    (hI : ∀ j ∈ c n, κ ≤ t j z - f j z - Real.exp (-(k : ℝ)) * g z) :
    selPot f t g k (selState k false c n) z + κ * (selSel k false c n).card ≤
      ∑ p ∈ selState k false c (n + 1), stepAvg n (selTerm f t g k p) z
theorem selPot_add_le_sum_stepAvg_caseII (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hII : ∀ j ∈ c n, Real.exp (-(k : ℝ)) * g z ≤ κ ∧ 2 * κ ≤ f j z - stepAvg n (f j) z ∧
      2 * κ ≤ stepAvg n (t j) z - t j z) :
    selPot f t g k (selState k true c n) z + κ * (selSel k true c n).card ≤
      ∑ p ∈ selState k true c (n + 1), stepAvg n (selTerm f t g k p) z
theorem selPot_selState_le (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) :
    selPot f t g k (selState k II c n) z ≤ g z
```
Шаг 1 плана в обоих случаях (в случае (I) знак `κ` не нужен) и оценка сверху `Φ⁻_n ≤ g(Z_n)`.

## `SelectionMartingaleMeas.lean` — измеримость и суммы по случайному множеству

```lean
def DiscreteMeas (m : MeasurableSpace Ω) (F : Ω → β) : Prop :=
  ∀ B : Set β, MeasurableSet[m] (F ⁻¹' B)
```
Измеримость относительно дискретной σ-алгебры на образе (все прообразы `m`-измеримы).

```lean
theorem DiscreteMeas.of_singleton [Countable β]
    (h : ∀ b, MeasurableSet[m] (F ⁻¹' {b})) : DiscreteMeas m F
theorem DiscreteMeas.comp (h : DiscreteMeas m F) (φ : β → γ) :
    DiscreteMeas m fun ω => φ (F ω)
theorem DiscreteMeas.prodMk [Countable β] [Countable γ] (hF : DiscreteMeas m F)
    (hG : DiscreteMeas m G) : DiscreteMeas m fun ω => (F ω, G ω)
theorem DiscreteMeas.mono (h : DiscreteMeas m F) (hm : m ≤ m') : DiscreteMeas m' F
theorem discreteMeas_const (m : MeasurableSpace Ω) (b : β) : DiscreteMeas m fun _ : Ω => b
theorem discreteMeas_finset_of_mem {C : Ω → Finset ℕ}
    (h : ∀ j, MeasurableSet[m] {ω | j ∈ C ω}) : DiscreteMeas m C
```
Элементарные свойства; последняя — из измеримости принадлежности каждого элемента.

Процесс отбора вдоль произвольной фильтрации (`{Ω : Type*} {m0 m : MeasurableSpace Ω}`,
`{cand : ℕ → Ω → Finset ℕ}`, `{n nstar : ℕ}`):

```lean
theorem DiscreteMeas.selStateL_succ
    (hS : DiscreteMeas m fun ω => selStateL k II (fun i => cand i ω) n)
    (hc : DiscreteMeas m (cand n)) :
    DiscreteMeas m fun ω => selStateL k II (fun i => cand i ω) (n + 1)
theorem DiscreteMeas.selSel
    (hS : DiscreteMeas m fun ω => selStateL k II (fun i => cand i ω) n)
    (hc : DiscreteMeas m (cand n)) :
    DiscreteMeas m fun ω => selSel k II (fun i => cand i ω) n
theorem discreteMeas_selStateL (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) :
    ∀ n ≤ nstar, DiscreteMeas (ℱ n) fun ω => selStateL k II (fun i => cand i ω) n
theorem measurableSet_mem_selState_succ (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) (hn : n ≤ nstar)
    (p : ℕ × ℕ) : MeasurableSet[ℱ n] {ω | p ∈ selState k II (fun i => cand i ω) (n + 1)}
theorem measurableSet_mem_selSel (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) (hn : n ≤ nstar)
    (σ : ℕ) : MeasurableSet[ℱ n] {ω | σ ∈ selSel k II (fun i => cand i ω) n}
theorem measurableSet_mem_selState (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) (hn : n ≤ nstar + 1)
    (p : ℕ × ℕ) : MeasurableSet[m0] {ω | p ∈ selState k II (fun i => cand i ω) n}
```
«Отрезки после обновлений известны на шаге `n`»: `S_{n+1}` и `Sel_n` измеримы относительно `ℱ n`.

Суммы по случайному конечному множеству (`[DecidableEq ι]`, `{μ : Measure Ω}`, `{U : Finset ι}`,
`{A : Ω → Finset ι}`, `{F : ι → Ω → ℝ}`):

```lean
theorem sum_mem_eq_sum_indicator (hAU : ∀ ω, A ω ⊆ U) (F : ι → Ω → ℝ) (ω : Ω) :
    ∑ p ∈ A ω, F p ω = ∑ p ∈ U, Set.indicator {ω | p ∈ A ω} (F p) ω
theorem integrable_sum_mem (hAU : ∀ ω, A ω ⊆ U) (hA : ∀ p ∈ U, MeasurableSet {ω | p ∈ A ω})
    (hF : ∀ p ∈ U, Integrable (F p) μ) : Integrable (fun ω => ∑ p ∈ A ω, F p ω) μ
theorem integral_sum_mem (hAU : ∀ ω, A ω ⊆ U) (hA : ∀ p ∈ U, MeasurableSet {ω | p ∈ A ω})
    (hF : ∀ p ∈ U, Integrable (F p) μ) :
    ∫ ω, ∑ p ∈ A ω, F p ω ∂μ = ∑ p ∈ U, ∫ ω in {ω | p ∈ A ω}, F p ω ∂μ
theorem integrable_stepAvg_chainPt {n m : ℕ} (hm : m < n) {h : ℂ → ℝ}
    (hh : ContinuousOn h (Metric.ball 0 1)) :
    Integrable (fun θ => stepAvg m h (chainPt n m θ)) (chainMeasure n)
theorem integral_sum_chainPt_succ {n m : ℕ} (hm : m < n) {A : (ℕ → ℝ) → Finset ι}
    (hAU : ∀ θ, A θ ⊆ U) (hA : ∀ p ∈ U, MeasurableSet[chainFiltration m] {θ | p ∈ A θ})
    {h : ι → ℂ → ℝ} (hh : ∀ p ∈ U, ContinuousOn (h p) (Metric.ball 0 1)) :
    ∫ θ, ∑ p ∈ A θ, h p (chainPt n (m + 1) θ) ∂chainMeasure n =
      ∫ θ, ∑ p ∈ A θ, stepAvg m (h p) (chainPt n m θ) ∂chainMeasure n
```
Последняя — марковское тождество для суммы по множеству, известному на шаге `m` (шаг 2 плана).

## `SelectionMartingaleExp.lean` — ожидаемое число выборов

Действует `variable {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {k nstar n : ℕ} {II : Bool}
{cand : ℕ → (ℕ → ℝ) → Finset ℕ}`.

```lean
def selPotAt (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (II : Bool) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (n : ℕ) (θ : ℕ → ℝ) : ℝ :=
  selPot f t g k (selState k II (fun i => cand i θ) n) (chainPt (nstar + 1) n θ)
def selCount (k : ℕ) (II : Bool) (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (n : ℕ) (θ : ℕ → ℝ) : ℝ :=
  ((selSel k II (fun i => cand i θ) n).card : ℝ)
def SelStep (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (II : Bool) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (κ : ℝ) : Prop :=
  ∀ n ≤ nstar, ∀ θ, selPotAt f t g k II nstar cand n θ + κ * selCount k II cand n θ ≤
    ∑ p ∈ selState k II (fun i => cand i θ) (n + 1),
      stepAvg n (selTerm f t g k p) (chainPt (nstar + 1) n θ)
```
`Φ⁻_n`, `M_n` и одношаговое неравенство на всех траекториях (общая форма гипотез (I) и (II)).

```lean
theorem selCount_nonneg (k : ℕ) (II : Bool) (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (n : ℕ)
    (θ : ℕ → ℝ) : 0 ≤ selCount k II cand n θ
theorem norm_chainPt_eq {n m : ℕ} (hm : m ≤ n) (θ : ℕ → ℝ) :
    ‖chainPt n m θ‖ = 1 - ((2 : ℝ) ^ m)⁻¹
theorem selState_subset_product (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1)) (θ : ℕ → ℝ) :
    selState k II (fun i => cand i θ) n ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1)
theorem continuousOn_selTerm_of_mem (hT : PackingTriple N f t g) (k : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1)) :
    ContinuousOn (selTerm f t g k p) (ball 0 1)
```
Вспомогательное; `norm_chainPt_eq` — `norm_chainPt` вместе с корнем `m = 0`.

```lean
theorem integrable_selPotAt (hT : PackingTriple N f t g)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hn : n ≤ nstar + 1) :
    Integrable (selPotAt f t g k II nstar cand n) (chainMeasure (nstar + 1))
theorem integrable_selCount (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hn : n ≤ nstar) : Integrable (selCount k II cand n) (chainMeasure (nstar + 1))
theorem integrable_sum_selCount (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) :
    Integrable (fun θ => ∑ n ∈ Finset.range (nstar + 1), selCount k II cand n θ)
      (chainMeasure (nstar + 1))
```
Интегрируемость `Φ⁻_n`, `M_n`, `∑ M_n`.

```lean
theorem integral_selPotAt_add_le (hT : PackingTriple N f t g)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {κ : ℝ}
    (hstep : SelStep f t g k II nstar cand κ) (hn : n ≤ nstar) :
    ∫ θ, selPotAt f t g k II nstar cand n θ ∂chainMeasure (nstar + 1) +
        κ * ∫ θ, selCount k II cand n θ ∂chainMeasure (nstar + 1) ≤
      ∫ θ, selPotAt f t g k II nstar cand (n + 1) θ ∂chainMeasure (nstar + 1)
theorem mul_sum_integral_selCount_le (hT : PackingTriple N f t g)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {κ : ℝ}
    (hstep : SelStep f t g k II nstar cand κ) :
    ∀ m ≤ nstar + 1,
      κ * ∑ n ∈ Finset.range m, ∫ θ, selCount k II cand n θ ∂chainMeasure (nstar + 1) ≤
        ∫ θ, selPotAt f t g k II nstar cand m θ ∂chainMeasure (nstar + 1)
theorem integral_selPotAt_le (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) :
    ∫ θ, selPotAt f t g k II nstar cand (nstar + 1) θ ∂chainMeasure (nstar + 1) ≤ g 0
theorem mul_integral_sum_selCount_le (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {κ : ℝ}
    (hstep : SelStep f t g k II nstar cand κ) :
    κ * ∫ θ, ∑ n ∈ Finset.range (nstar + 1), selCount k II cand n θ
      ∂chainMeasure (nstar + 1) ≤ g 0
```
`E Φ⁻_{n+1} ≥ E Φ⁻_n + κ E M_n`, телескопирование, `E Φ⁻_{nstar+1} ≤ g(0)`, итог `κ E M ≤ g(0)`
(шаги 2 и 3 плана).

## `SelectionMartingale.lean` — подсчёт и наблюдение

```lean
theorem selShift_injective (d : ℕ) : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + d)
theorem two_pow_mul_max (d a b : ℕ) :
    (2 : ℝ) ^ d * max ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) =
      max ((2 : ℝ) ^ (a + d)) ((2 : ℝ) ^ (b + d))
theorem card_filter_le_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) (Lx : Finset (ℕ × ℕ))
    (hL : ∀ p ∈ Lx, p.2 + d ≤ nstar)
    (hsep : ∀ p ∈ Lx, ∀ p' ∈ Lx, p ≠ p' →
      12 * k * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    (Lx.filter fun p => p.1 ∈ c (p.2 + d)).card ≤
      ∑ i ∈ Finset.range (nstar + 1), (selSel k false c i).card
theorem card_filter_le_caseII (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {lam : ℝ} (hlam : 0 < lam)
    (Lx : Finset (ℕ × ℕ)) (hL : ∀ p ∈ Lx, p.2 + d ≤ nstar)
    (hsep : ∀ p ∈ Lx, ∀ p' ∈ Lx, p ≠ p' →
      lam * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ((Lx.filter fun p => p.1 ∈ c (p.2 + d)).card : ℝ) ≤
      2 * (1 + 12 * k / lam) *
        ∑ i ∈ Finset.range (nstar + 1), ((selSel k true c i).card : ℝ)
```
Шаг 4 плана: подсчёт на траектории (пункты 8 и 10 комбинаторной части после сдвига шага на `d`).

```lean
theorem natCast_card_eq_sum_indicator (hAU : ∀ x, A x ⊆ U) (x : α) :
    ((A x).card : ℝ≥0∞) = ∑ p ∈ U, Set.indicator {x | p ∈ A x} (1 : α → ℝ≥0∞) x
theorem lintegral_card_eq_sum (hAU : ∀ x, A x ⊆ U) (hA : ∀ p ∈ U, MeasurableSet {x | p ∈ A x}) :
    ∫⁻ x, ((A x).card : ℝ≥0∞) ∂μ = ∑ p ∈ U, μ {x | p ∈ A x}
theorem lintegral_natCast_le_ofReal {W : α → ℕ} {M : α → ℝ} (hM : Integrable M μ) {C B : ℝ}
    (hC : 0 ≤ C) (hW : ∀ x, (W x : ℝ) ≤ C * M x) (hB : ∫ x, M x ∂μ ≤ B) :
    ∫⁻ x, (W x : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (C * B)
```
Общие леммы: интеграл мощности случайного конечного множества; оценка интеграла счётчика через
интегрируемую мажоранту (`{α ι : Type*} [DecidableEq ι] {μ : Measure α} {U : Finset ι}
{A : α → Finset ι}`).

```lean
def selSeen (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (nstar d : ℕ)
    (𝓛 : UnitAddCircle → Finset (ℕ × ℕ)) (θ : ℕ → ℝ) : Finset (ℕ × ℕ) :=
  (𝓛 (chainEnd (nstar + 1) θ)).filter fun p => p.1 ∈ cand (p.2 + d) θ
theorem mem_selSeen {p : ℕ × ℕ} {θ : ℕ → ℝ} :
    p ∈ selSeen cand nstar d 𝓛 θ ↔
      p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ
theorem measurableSet_mem_selSeen
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar) (p : ℕ × ℕ) :
    MeasurableSet {θ | p ∈ selSeen cand nstar d 𝓛 θ}
theorem ofReal_mul_lintegral_card_le
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {η : ℝ}
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar)
    (hobs : ∀ p : ℕ × ℕ, ENNReal.ofReal η * mT {x | p ∈ 𝓛 x} ≤
      chainMeasure (nstar + 1)
        {θ | p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ}) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
      ∫⁻ θ, ((selSeen cand nstar d 𝓛 θ).card : ℝ≥0∞) ∂chainMeasure (nstar + 1)
```
Шаг 5 плана: пары списка в точке `X`, чьи разрезы — кандидаты на своих шагах; ожидаемое их число
не меньше `η ∫ #𝓛 dm`.
