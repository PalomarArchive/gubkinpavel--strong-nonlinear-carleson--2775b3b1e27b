# API: вывод теоремы 1.2 при `M = 0` из интерфейсов (раздел 11.5)

Модули `StrongCarleson.MainTheoremHeights` (свойства высот и `H^*`),
`StrongCarleson.MainTheoremLayer` (формула слоёв, диапазоны `(0,1]` и `(1,A]`, измеримость
`dyadMax`), `StrongCarleson.MainTheoremTail` (диапазон `(A,∞)`), `StrongCarleson.MainTheorem`
(итог). Пространство имён `StrongCarleson`. Импорт: `StrongCarleson.MainTheorem` тянет остальные
три, а также `MaximalDefs` и `Entropy`. Мера `mT = AddCircle.haarAddCircle`.

Предложения 9.1, 11.1 и лемма 5.3 входят только как гипотезы-интерфейсы `SmallHeights`,
`TailBound`, `WeakMaxBound`, `StrongMaxBound` из `MaximalDefs.lean`. Все теоремы ниже доказаны
без `sorry`; аксиомы — `propext`, `Classical.choice`, `Quot.sound`.

**[изменение]** (без изменения формулировок `Challenge.lean`): на диапазоне `T > K₁σ_*` вместо
интегралов `∫ σ^{-p-1} dσ` и `∫ e^{-σ}σ^{-1} dσ` рукописи оба подынтегральных выражения
оцениваются через `const · T^{-2}` (`e^{-σ} ≤ 1/σ`, `T^{-p-1} ≤ T^{-2}` при `T ≥ 1`); замена
`T = K₁σ` не делается, `TailBound` применяется в точке `σ = T/K₁`. Нижняя граница хвоста —
`A = max 1 (K₁σ_*)`, поэтому случай `K₁σ_* ≤ 1` отдельно не разбирается. Меняется только
константа (`momentConst`).

Замечание об именах: в `StrongCarleson/MeshHeight.lean` (пространство имён
`StrongCarleson.Sec13`) есть одноимённые леммы `height_zero`, `continuous_height`,
`height_le_maxHeight`, `maxHeight_nonneg`, `continuous_maxHeight`, `integrable_maxHeight` с
другим порядком и явностью аргументов. Полные имена разные, конфликта нет; внутри
`namespace Sec13` короткое имя разрешается в версию `Sec13`.

## `StrongCarleson/MainTheoremHeights.lean`

Действует `variable {α : ℕ → ℂ} {N n : ℕ}`.

```lean
@[simp] theorem height_zero (α : ℕ → ℂ) (x : UnitAddCircle) : height α 0 x = 0
theorem height_nonneg (hα : ∀ j < n, ‖α j‖ < 1) (x : UnitAddCircle) : 0 ≤ height α n x
theorem continuous_height (hα : ∀ j < n, ‖α j‖ < 1) : Continuous fun x => height α n x
```
Высоты на окружности: `H_0 = 0`, неотрицательность, непрерывность (гипотеза только на `j < n`).

```lean
theorem maxHeight_le_iff {c : ℝ} (x : UnitAddCircle) :
    maxHeight α N x ≤ c ↔ ∀ n ≤ N, height α n x ≤ c
theorem height_le_maxHeight (h : n ≤ N) (x : UnitAddCircle) :
    height α n x ≤ maxHeight α N x
theorem maxHeight_nonneg (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) : 0 ≤ maxHeight α N x
theorem maxHeight_mono {N N' : ℕ} (h : N ≤ N') (x : UnitAddCircle) :
    maxHeight α N x ≤ maxHeight α N' x
@[simp] theorem maxHeight_zero (α : ℕ → ℂ) (x : UnitAddCircle) : maxHeight α 0 x = 0
theorem maxHeight_succ (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) :
    maxHeight α (N + 1) x = max (maxHeight α N x) (height α (N + 1) x)
theorem exists_height_eq_maxHeight (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) :
    ∃ n ≤ N, height α n x = maxHeight α N x
```
Порядковые свойства `H^*`; верны без гипотез на `α` (монотонность по `N` — для любых `N ≤ N'`).

```lean
theorem continuous_maxHeight (hα : ∀ j < N, ‖α j‖ < 1) : Continuous (maxHeight α N)
theorem measurable_maxHeight (hα : ∀ j < N, ‖α j‖ < 1) : Measurable (maxHeight α N)
theorem integrable_maxHeight (hα : ∀ j < N, ‖α j‖ < 1) : Integrable (maxHeight α N) mT
theorem continuous_maxHeight_rpow (hα : ∀ j < N, ‖α j‖ < 1) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun x => maxHeight α N x ^ p
theorem measurable_maxHeight_rpow (hα : ∀ j < N, ‖α j‖ < 1) (p : ℝ) :
    Measurable fun x => maxHeight α N x ^ p
theorem integrable_maxHeight_rpow (hα : ∀ j < N, ‖α j‖ < 1) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => maxHeight α N x ^ p) mT
```
Непрерывность, измеримость, интегрируемость `H^*` и её степеней (`Real.rpow`, `p ≥ 0`).

```lean
theorem integrable_height_rpow (hα : ∀ j < N, ‖α j‖ < 1) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => height α N x ^ p) mT
theorem Ep_nonneg (hα : ∀ j < N, ‖α j‖ < 1) (p : ℝ) : 0 ≤ Ep p α N
theorem Ep_one (hα : ∀ j < N, ‖α j‖ < 1) : Ep 1 α N = entropy α N
```
Терминальный момент: интегрируемость подынтегральной функции, `E_p ≥ 0`, `E_1 = E`.

## `StrongCarleson/MainTheoremLayer.lean`

Действует `variable {X : Type*} [MeasurableSpace X]`; начиная с `setLIntegral_Ioc_meas_lt_le` —
ещё `variable (μ : Measure X) [IsFiniteMeasure μ] {H : X → ℝ}` (`μ` — явный аргумент).

```lean
theorem lintegral_meas_lt_mul_le (μ : Measure X) {M : X → ℝ≥0∞} (hM : Measurable M) {p c : ℝ}
    (hp : 0 < p) (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal (c * t) < M x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (p * c ^ p)⁻¹ * ∫⁻ x, M x ^ p ∂μ
```
Неравенство слоёв с масштабом `c` для функции со значениями в `ℝ≥0∞` (обратное к
`lintegral_rpow_le_lintegral_meas_lt_mul` из `HLMaximalLp`); `μ` произвольная.

```lean
theorem setLIntegral_Ioc_meas_lt_le {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (b ^ p * (μ {x | a < H x}).toReal)
```
Вклад отрезка `(a,b]` в интеграл слоёв.

```lean
theorem lintegral_Ioc_meas_lt_le_small {p B : ℝ} (hp : 1 ≤ p)
    (h : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      ((4 : ℝ)⁻¹ ^ n) ^ p * (μ {x | (4 : ℝ)⁻¹ ^ n < H x}).toReal ≤ B) :
    ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (4 ^ p * B)
```
Диапазон `0 < T ≤ 1`: оценка через диадическую сумму по порогам `4^{-n}` (гипотеза в форме
`SmallHeights`).

```lean
theorem lintegral_Ioc_meas_lt_le_middle {p A B : ℝ} (hp : 1 ≤ p) (hA : 1 ≤ A)
    (h : (μ {x | 1 < H x}).toReal ≤ B) :
    ∫⁻ t in Ioc (1 : ℝ) A, μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (A ^ p * B)
```
Диапазон `1 < T ≤ A`.

```lean
theorem lintegral_Ioi_rpow_neg_two_le {A : ℝ} (hA : 1 ≤ A) :
    ∫⁻ t in Ioi A, ENNReal.ofReal (t ^ (-2 : ℝ)) ≤ 1
```
`∫_A^∞ t^{-2} dt ≤ 1` при `A ≥ 1`.

```lean
theorem measurable_dyadMax (h : ℂ → ℝ) : Measurable (dyadMax h)
```
Диадическая максимальная функция измерима для любой `h`.

## `StrongCarleson/MainTheoremTail.lean`

```lean
theorem tail_weak_term {p K T : ℝ} (hp : 1 ≤ p) (hK : 0 < K) (hT : 1 ≤ T) :
    1 / ((T / K) ^ 2) ^ p * T ^ (p - 1) ≤ (K ^ p) ^ 2 * T ^ (-2 : ℝ)
theorem tail_exp_term {p K T : ℝ} (hK : 0 < K) (hT : 1 ≤ T) :
    Real.exp (-(T / K)) / (T / K) ^ p * T ^ (p - 1) ≤ K ^ p * K * T ^ (-2 : ℝ)
```
Вещественные оценки члена (5.11) с `λ = σ²` и экспоненциального члена при `σ = T/K`.

Далее `variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
{H : X → ℝ} {G g : X → ℝ≥0∞}`.

```lean
theorem tail_pointwise {p δ σs K E C₂ C₃ t : ℝ} (hp : 1 ≤ p) (hK : 0 < K) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ ^ p)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam ^ p)
    (ht1 : 1 ≤ t) (htσ : K * σs ≤ t) :
    μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      μ {x | ENNReal.ofReal (δ / K * t) < G x} * ENNReal.ofReal (t ^ (p - 1)) +
        ENNReal.ofReal ((C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K)) * E) *
          ENNReal.ofReal (t ^ (-2 : ℝ))
```
Поточечная (по `t`) форма оценки хвоста.

```lean
theorem lintegral_Ioi_meas_lt_le_tail (hG : Measurable G) {p δ σs K A E C₂ C₃ C₄ : ℝ}
    (hp : 1 ≤ p) (hδ : 0 < δ) (hK : 0 < K) (hA : 1 ≤ A) (hAσ : K * σs ≤ A) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ ^ p)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam ^ p)
    (hS : ∫⁻ x, G x ^ p ∂μ ≤ ENNReal.ofReal (C₄ * E)) :
    ∫⁻ t in Ioi A, μ {x | t < H x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (((p * (δ / K) ^ p)⁻¹ * C₄ +
        (C₃ * (K ^ p) ^ 2 + C₂ * (K ^ p * K))) * E)
```
Диапазон `T > A ≥ max(1, Kσ_*)`: три гипотезы имеют форму `TailBound`, `WeakMaxBound`,
`StrongMaxBound` для фиксированных `N`, `α`.

## `StrongCarleson/MainTheorem.lean`

```lean
theorem SmallHeights.mono {p C C' : ℝ} (h : SmallHeights p C) (hC : C ≤ C') :
    SmallHeights p C'
theorem TailBound.mono {p δ σs K₁ C C' : ℝ} (hσ : 0 ≤ σs) (h : TailBound p δ σs K₁ C)
    (hC : C ≤ C') : TailBound p δ σs K₁ C'
theorem WeakMaxBound.mono {p C C' : ℝ} (h : WeakMaxBound p C) (hC : C ≤ C') :
    WeakMaxBound p C'
theorem StrongMaxBound.mono {p C C' : ℝ} (h : StrongMaxBound p C) (hC : C ≤ C') :
    StrongMaxBound p C'
```
Интерфейсы монотонны по константе (так как `E_p ≥ 0`); поэтому знак констант в гипотезах
основной теоремы не нужен.

```lean
def momentConst (p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ) : ℝ :=
  p * (4 ^ p * C₁ + max 1 (K₁ * σs) ^ p * C₁ +
    ((p * (δ / K₁) ^ p)⁻¹ * C₄ + (C₃ * (K₁ ^ p) ^ 2 + C₂ * (K₁ ^ p * K₁))))
theorem momentConst_nonneg {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hK : 0 ≤ K₁)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄) :
    0 ≤ momentConst p δ σs K₁ C₁ C₂ C₃ C₄
```
Явная константа оценки (1.7).

```lean
theorem integral_maxHeight_rpow_le {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ)
    (hK : 0 < K₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (h1 : SmallHeights p C₁) (h2 : TailBound p δ σs K₁ C₂) (h3 : WeakMaxBound p C₃)
    (h4 : StrongMaxBound p C₄) {N : ℕ} {α : ℕ → ℂ} (hα : ∀ j < N, ‖α j‖ < 1) :
    ∫ x, maxHeight α N x ^ p ∂mT ≤ momentConst p δ σs K₁ C₁ C₂ C₃ C₄ * Ep p α N
```
Раздел 11.5 с неотрицательными константами и явной константой (гипотеза `1 ≤ σ_*` здесь не
нужна).

```lean
theorem moment_of_interfaces {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (hσ : 1 ≤ σs)
    (hK : 0 < K₁) (h1 : SmallHeights p C₁) (h2 : TailBound p δ σs K₁ C₂)
    (h3 : WeakMaxBound p C₃) (h4 : StrongMaxBound p C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂mT ≤ C * Ep p α N
```
**Теорема 1.2 при `M = 0`, оценка (1.7)** из интерфейсов. Константа:
`momentConst p δ σs K₁ (max C₁ 0) (max C₂ 0) (max C₃ 0) (max C₄ 0) + 1`.

```lean
theorem neg_log_one_sub_sq_nonneg {a : ℂ} (ha : ‖a‖ < 1) : 0 ≤ -Real.log (1 - ‖a‖ ^ 2)
theorem iSup_ofReal_height (α : ℕ → ℂ) (x : UnitAddCircle) :
    ⨆ n : ℕ, ENNReal.ofReal (height α n x) = ⨆ N : ℕ, ENNReal.ofReal (maxHeight α N x)
```
Вспомогательные: неотрицательность слагаемых энтропии; супремум высот как супремум `H^*`
усечений.

```lean
theorem strong_of_moment {C : ℝ} (hC : 0 < C)
    (h : ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ (1 : ℝ) ∂mT ≤ C * Ep 1 α N) :
    (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ∂mT ≤ C * entropy α N) ∧
    ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
      ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x) ∂mT ≤
        ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2))
```
**Теорема 1.2 при `M = 0`, оценка (1.6)** из случая `p = 1` оценки (1.7): конечный случай и бесконечные
последовательности (монотонная сходимость), с той же константой.

```lean
theorem strongEstimate_of_moment {C : ℝ} (hC : 0 < C)
    (h : ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ (1 : ℝ) ∂mT ≤ C * Ep 1 α N) : StrongEstimate C
```
Интерфейс `StrongEstimate C` для раздела 12.

```lean
theorem momentMaximalEstimate_of_interfaces {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 1 ≤ p)
    (hδ : 0 < δ) (hσ : 1 ≤ σs) (hK : 0 < K₁) (h1 : SmallHeights p C₁)
    (h2 : TailBound p δ σs K₁ C₂) (h3 : WeakMaxBound p C₃) (h4 : StrongMaxBound p C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, height α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle)
```
Заключение дословно совпадает с `momentMaximalEstimate` из `Challenge.lean` (при фиксированном
`p`).

```lean
theorem strongMaximalEstimate_of_interfaces {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hσ : 1 ≤ σs) (hK : 0 < K₁) (h1 : SmallHeights 1 C₁) (h2 : TailBound 1 δ σs K₁ C₂)
    (h3 : WeakMaxBound 1 C₃) (h4 : StrongMaxBound 1 C₄) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
        ∫ x, maxHeight α N x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * entropy α N) ∧
      ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2))
```
Заключение дословно совпадает с `strongMaximalEstimate` из `Challenge.lean`; интерфейсы нужны
только при `p = 1`.
