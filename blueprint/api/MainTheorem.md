# API: вывод оценки (11.11) для односторонних последовательностей из интерфейсов (раздел 11.5)

Модули `StrongCarleson.MainTheoremHeights` (свойства высот и `H^*`),
`StrongCarleson.MainTheoremLayer` (формула слоёв, диапазоны `(0,1]` и `(1,A]`, измеримость
`dyadMax`), `StrongCarleson.MainTheoremTail` (диапазон `(A,∞)`), `StrongCarleson.MainTheorem`
(итог). Пространство имён `StrongCarleson`. Импорт: `StrongCarleson.MainTheorem` тянет остальные
три, а также `MaximalDefs` и `Entropy`. Мера `mT = AddCircle.haarAddCircle`.

Предложения 9.1, 11.1 и лемма 5.3 входят только как гипотезы-интерфейсы `SmallHeights`,
`TailBound`, `WeakMaxBound`, `StrongMaxBound` из `MaximalDefs.lean`. Все теоремы ниже доказаны
без `sorry`; аксиомы — `propext`, `Classical.choice`, `Quot.sound`.

Итог — оценка (11.11), `∫ H^* dm ≤ C 𝓔` (рукопись доказывает её только для энергии `𝓔`,
без общего показателя `p`); формула слоёв невзвешенная: `∫ H^* dm = ∫_0^∞ m{H^* > T} dT`.

**[изменение]** (без изменения формулировок `Challenge.lean`): на диапазоне `T > K₁σ_*` вместо
интегралов `∫ σ^{-2} dσ` и `∫ e^{-σ}σ^{-1} dσ` рукописи оба подынтегральных выражения
оцениваются через `const · T^{-2}` (`e^{-σ} ≤ 1/σ`); замена `T = K₁σ` не делается, `TailBound`
применяется в точке `σ = T/K₁`. Нижняя граница хвоста — `A = max 1 (K₁σ_*)`, поэтому случай
`K₁σ_* ≤ 1` отдельно не разбирается. Диапазон `(0,1]` даёт множитель `3` (в рукописи — та же
оценка `3 Σ_{n≥1} 4^{-n} m{H^* > 4^{-n}}`), диапазон `(1,A]` — множитель `A − 1`. Меняется
только константа (`strongConst`).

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
```
Непрерывность, измеримость, интегрируемость `H^*`.

```lean
theorem integrable_height (hα : ∀ j < N, ‖α j‖ < 1) : Integrable (fun x => height α N x) mT
theorem entropy_nonneg (hα : ∀ j < N, ‖α j‖ < 1) : 0 ≤ entropy α N
```
Интегрируемость `H_N` и `𝓔 ≥ 0` (из `∫ H_N dm = 𝓔`, `integral_height_eq_entropy'`).

## `StrongCarleson/MainTheoremLayer.lean`

Действует `variable {X : Type*} [MeasurableSpace X]`; начиная с `setLIntegral_Ioc_meas_lt_le` —
ещё `variable (μ : Measure X) [IsFiniteMeasure μ] {H : X → ℝ}` (`μ` — явный аргумент).

```lean
theorem lintegral_meas_lt_mul_le (μ : Measure X) {M : X → ℝ≥0∞} (hM : Measurable M) {c : ℝ}
    (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal (c * t) < M x} ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ x, M x ∂μ
```
Формула слоёв с масштабом `c` для функции со значениями в `ℝ≥0∞`; `μ` произвольная.

```lean
theorem setLIntegral_Ioc_meas_lt_le {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, μ {x | t < H x} ≤ ENNReal.ofReal ((b - a) * (μ {x | a < H x}).toReal)
```
Вклад отрезка `(a,b]` в интеграл слоёв.

```lean
theorem lintegral_Ioc_meas_lt_le_small {B : ℝ}
    (h : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      (4 : ℝ)⁻¹ ^ n * (μ {x | (4 : ℝ)⁻¹ ^ n < H x}).toReal ≤ B) :
    ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < H x} ≤ ENNReal.ofReal (3 * B)
```
Диапазон `0 < T ≤ 1`: оценка через диадическую сумму по порогам `4^{-n}` (гипотеза в форме
`SmallHeights`); отрезок `(4^{-n-1}, 4^{-n}]` даёт `3·4^{-n-1} m{H > 4^{-n-1}}`.

```lean
theorem lintegral_Ioc_meas_lt_le_middle {A B : ℝ} (hA : 1 ≤ A)
    (h : (μ {x | 1 < H x}).toReal ≤ B) :
    ∫⁻ t in Ioc (1 : ℝ) A, μ {x | t < H x} ≤ ENNReal.ofReal ((A - 1) * B)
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
theorem tail_weak_term {K T : ℝ} (hK : 0 < K) (hT : 1 ≤ T) :
    1 / (T / K) ^ 2 = K ^ 2 * T ^ (-2 : ℝ)
theorem tail_exp_term {K T : ℝ} (hK : 0 < K) (hT : 1 ≤ T) :
    Real.exp (-(T / K)) / (T / K) ≤ K ^ 2 * T ^ (-2 : ℝ)
```
Вещественные оценки члена (5.11) с `λ = σ²` и экспоненциального члена при `σ = T/K`.

Далее `variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
{H : X → ℝ} {G g : X → ℝ≥0∞}`.

```lean
theorem tail_pointwise {δ σs K E C₂ C₃ t : ℝ} (hK : 0 < K) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam)
    (ht1 : 1 ≤ t) (htσ : K * σs ≤ t) :
    μ {x | t < H x} ≤
      μ {x | ENNReal.ofReal (δ / K * t) < G x} +
        ENNReal.ofReal ((C₃ + C₂) * K ^ 2 * E) * ENNReal.ofReal (t ^ (-2 : ℝ))
```
Поточечная (по `t`) форма оценки хвоста.

```lean
theorem lintegral_Ioi_meas_lt_le_tail (hG : Measurable G) {δ σs K A E C₂ C₃ C₄ : ℝ}
    (hδ : 0 < δ) (hK : 0 < K) (hA : 1 ≤ A) (hAσ : K * σs ≤ A) (hE : 0 ≤ E)
    (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄)
    (hT : ∀ σ : ℝ, σs ≤ σ → (μ {x | K * σ < H x}).toReal ≤
      (μ {x | ENNReal.ofReal (δ * σ) < G x}).toReal +
        (μ {x | ENNReal.ofReal (σ ^ 2) < g x}).toReal + C₂ * Real.exp (-σ) * E / σ)
    (hW : ∀ lam : ℝ, 0 < lam → (μ {x | ENNReal.ofReal lam < g x}).toReal ≤ C₃ * E / lam)
    (hS : ∫⁻ x, G x ∂μ ≤ ENNReal.ofReal (C₄ * E)) :
    ∫⁻ t in Ioi A, μ {x | t < H x} ≤
      ENNReal.ofReal (((δ / K)⁻¹ * C₄ + (C₃ + C₂) * K ^ 2) * E)
```
Диапазон `T > A ≥ max(1, Kσ_*)`: три гипотезы имеют форму `TailBound`, `WeakMaxBound`,
`StrongMaxBound` для фиксированных `N`, `α`.

## `StrongCarleson/MainTheorem.lean`

```lean
theorem SmallHeights.mono {C C' : ℝ} (h : SmallHeights C) (hC : C ≤ C') : SmallHeights C'
theorem TailBound.mono {δ σs K₁ C C' : ℝ} (hσ : 0 ≤ σs) (h : TailBound δ σs K₁ C)
    (hC : C ≤ C') : TailBound δ σs K₁ C'
theorem WeakMaxBound.mono {C C' : ℝ} (h : WeakMaxBound C) (hC : C ≤ C') : WeakMaxBound C'
theorem StrongMaxBound.mono {C C' : ℝ} (h : StrongMaxBound C) (hC : C ≤ C') :
    StrongMaxBound C'
```
Интерфейсы монотонны по константе (так как `𝓔 ≥ 0`); поэтому знак констант в гипотезах
основной теоремы не нужен.

```lean
def strongConst (δ σs K₁ C₁ C₂ C₃ C₄ : ℝ) : ℝ :=
  3 * C₁ + (max 1 (K₁ * σs) - 1) * C₁ + ((δ / K₁)⁻¹ * C₄ + (C₃ + C₂) * K₁ ^ 2)
theorem strongConst_nonneg {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K₁)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄) :
    0 ≤ strongConst δ σs K₁ C₁ C₂ C₃ C₄
```
Явная константа оценки (11.11): три диапазона `(0,1]`, `(1,A]`, `(A,∞)`.

```lean
theorem integral_maxHeight_le {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hK : 0 < K₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (h1 : SmallHeights C₁) (h2 : TailBound δ σs K₁ C₂) (h3 : WeakMaxBound C₃)
    (h4 : StrongMaxBound C₄) {N : ℕ} {α : ℕ → ℂ} (hα : ∀ j < N, ‖α j‖ < 1) :
    ∫ x, maxHeight α N x ∂mT ≤ strongConst δ σs K₁ C₁ C₂ C₃ C₄ * entropy α N
```
**Оценка (11.11)**, `∫ H^* dm ≤ C 𝓔`, с неотрицательными константами и явной константой
(гипотеза `1 ≤ σ_*` здесь не нужна).

```lean
theorem strongEstimate_of_interfaces {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ) (hσ : 1 ≤ σs)
    (hK : 0 < K₁) (h1 : SmallHeights C₁) (h2 : TailBound δ σs K₁ C₂)
    (h3 : WeakMaxBound C₃) (h4 : StrongMaxBound C₄) :
    ∃ C : ℝ, 0 < C ∧ StrongEstimate C
```
(11.11) из интерфейсов в форме интерфейса `StrongEstimate C` (раздел 12). Константа:
`strongConst δ σs K₁ (max C₁ 0) (max C₂ 0) (max C₃ 0) (max C₄ 0) + 1`.

```lean
theorem neg_log_one_sub_sq_nonneg {a : ℂ} (ha : ‖a‖ < 1) : 0 ≤ -Real.log (1 - ‖a‖ ^ 2)
theorem iSup_ofReal_height (α : ℕ → ℂ) (x : UnitAddCircle) :
    ⨆ n : ℕ, ENNReal.ofReal (height α n x) = ⨆ N : ℕ, ENNReal.ofReal (maxHeight α N x)
```
Вспомогательные: неотрицательность слагаемых энтропии; супремум высот как супремум `H^*`
усечений.

```lean
theorem strong_of_finite {C : ℝ} (hC : 0 < C) (hfin : StrongEstimate C) :
    (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ∂mT ≤ C * entropy α N) ∧
    ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
      ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x) ∂mT ≤
        ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2))
```
**Оценки (11.11) и (11.12) для односторонних последовательностей** из (11.11): конечный случай и бесконечные
последовательности (монотонная сходимость), с той же константой.

```lean
theorem strongMaximalEstimate_of_interfaces {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hσ : 1 ≤ σs) (hK : 0 < K₁) (h1 : SmallHeights C₁) (h2 : TailBound δ σs K₁ C₂)
    (h3 : WeakMaxBound C₃) (h4 : StrongMaxBound C₄) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
        ∫ x, maxHeight α N x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * entropy α N) ∧
      ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2))
```
Заключение дословно совпадает с `strongMaximalEstimate` из `Challenge.lean`.
