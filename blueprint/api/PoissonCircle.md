# API: `StrongCarleson.PoissonCircle*`

Интеграл Пуассона на окружности: основа разделов 4–6. Четыре модуля, импортируются цепочкой
`PoissonCircleBasic → PoissonCircleSemigroup → PoissonCircleJensen → PoissonCircleHarnack`
(последний импортирует ещё `StrongCarleson.HyperbolicDist`; первый — `StrongCarleson.PoissonDefs`
и `WeakCarleson.Transitions`). Пространство имён `StrongCarleson`.

Обозначения: `m = mT`, `P w x = poissonKernel 0 w (circ x)`,
`poissonInt φ w = ∫ x, P w x • φ x ∂mT` (определение из `PoissonDefs.lean`, не менялось).
Общий контекст всех файлов: `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]`.
Полнота `E` требуется только там, где в сигнатуре явно стоит `[CompleteSpace E]`.

Новое определение одно: `poissonMeasure` (гармоническая мера). Сигнатуры ниже скопированы из кода.

Замечания для пользователей API.

- Леммы о сумме, разности и т.п. сформулированы для `fun x => φ x + ψ x`, а не для `φ + ψ`.
- Степени: `^ 2` — натуральная степень; `^ p`, `^ (3 / 4 : ℝ)`, `^ (4 / 3 : ℝ)` — `Real.rpow`.
- Во многих утверждениях нет гипотезы интегрируемости: для неинтегрируемой `φ`
  `poissonInt φ w = 0` при `‖w‖ < 1` (`poissonInt_of_not_integrable`), и утверждение верно
  тривиально.
- `SubMean`/`SuperMean` для `poissonInt φ` и `‖poissonInt W ·‖ ^ 2` верны без каких-либо гипотез
  на граничную функцию.


## `StrongCarleson/PoissonCircleBasic.lean` — ядро, мост, линейность (пункты A, B, D)

```lean
theorem circ_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) : circ x - w ≠ 0
```
Точка окружности не совпадает с точкой открытого круга.

```lean
theorem poissonKernel_circ (w : ℂ) (x : UnitAddCircle) :
    poissonKernel 0 w (circ x) = (1 - ‖w‖ ^ 2) / ‖circ x - w‖ ^ 2
```
Явная формула ядра в граничной точке.

```lean
theorem poissonKernel_zero_circ (x : UnitAddCircle) : poissonKernel 0 0 (circ x) = 1
```
`P 0 x = 1` (simp).

```lean
theorem one_sub_norm_le_norm_circ_sub (w : ℂ) (x : UnitAddCircle) : 1 - ‖w‖ ≤ ‖circ x - w‖
```
Нижняя оценка расстояния до граничной точки.

```lean
theorem norm_circ_sub_le (w : ℂ) (x : UnitAddCircle) : ‖circ x - w‖ ≤ 1 + ‖w‖
```
Верхняя оценка расстояния до граничной точки.

```lean
theorem poissonKernel_circ_pos {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    0 < poissonKernel 0 w (circ x)
```
Положительность ядра.

```lean
theorem poissonKernel_circ_nonneg {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (circ x)
```
Неотрицательность ядра.

```lean
theorem poissonKernel_circ_le {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    poissonKernel 0 w (circ x) ≤ (1 + ‖w‖) / (1 - ‖w‖)
```
Верхняя оценка ядра.

```lean
theorem le_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    (1 - ‖w‖) / (1 + ‖w‖) ≤ poissonKernel 0 w (circ x)
```
Нижняя оценка ядра.

```lean
theorem abs_poissonKernel_circ_le {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    |poissonKernel 0 w (circ x)| ≤ (1 + ‖w‖) / (1 - ‖w‖)
```
Та же верхняя оценка для модуля (нормы) ядра.

```lean
theorem poissonKernel_circ_le_of_norm_le {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) (hρ : ρ < 1)
    (x : UnitAddCircle) : poissonKernel 0 w (circ x) ≤ (1 + ρ) / (1 - ρ)
```
Оценка, равномерная по `‖w‖ ≤ ρ < 1`.

```lean
theorem continuousOn_poissonKernel_circ :
    ContinuousOn (fun p : ℂ × UnitAddCircle => poissonKernel 0 p.1 (circ p.2))
      (ball (0 : ℂ) 1 ×ˢ Set.univ)
```
Совместная непрерывность по `(w, x)` на `ball 0 1 × UnitAddCircle`.

```lean
theorem continuous_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous fun x : UnitAddCircle => poissonKernel 0 w (circ x)
```
Непрерывность по `x`.

```lean
theorem continuousOn_poissonKernel_circ_left (x : UnitAddCircle) :
    ContinuousOn (fun w : ℂ => poissonKernel 0 w (circ x)) (ball (0 : ℂ) 1)
```
Непрерывность по полюсу `w` в открытом круге.

```lean
theorem integral_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ x, poissonKernel 0 w (circ x) ∂mT = 1
```
Масса ядра равна 1.

```lean
theorem integrable_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun x : UnitAddCircle => poissonKernel 0 w (circ x)) mT
```
Ядро интегрируемо по `m`.

```lean
theorem circleAverage_eq_integral_mul_circ (f : ℂ → E) (r : ℝ) :
    Real.circleAverage f 0 r = ∫ x, f (r * circ x) ∂mT
```
Среднее по окружности `|z| = r` (любое вещественное `r`) как интеграл по `m`.

```lean
theorem poissonKernel_mul_circ {r : ℝ} (hr : 0 < r) (w : ℂ) (x : UnitAddCircle) :
    poissonKernel 0 w (r * circ x) = poissonKernel 0 (w / r) (circ x)
```
Масштабирование ядра.

```lean
theorem circleAverage_poissonKernel_smul_one (V : ℂ → E) (w : ℂ) :
    Real.circleAverage (poissonKernel 0 w • V) 0 1 = poissonInt (fun x => V (circ x)) w
```
Мост B при `r = 1` (без гипотез на `V`, `w`).

```lean
theorem circleAverage_poissonKernel_smul {r : ℝ} (hr : 0 < r) (V : ℂ → E) (w : ℂ) :
    Real.circleAverage (poissonKernel 0 w • V) 0 r =
      poissonInt (fun x => V (r * circ x)) (w / r)
```
Мост B при радиусе `r > 0` (гипотеза `‖w‖ < r` не нужна).

```lean
theorem integrable_poissonKernel_smul {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) : Integrable (fun x => poissonKernel 0 w (circ x) • φ x) mT
```
Интегрируемость `x ↦ P w x • φ x`.

```lean
theorem integrable_poissonKernel_smul_iff {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E} :
    Integrable (fun x => poissonKernel 0 w (circ x) • φ x) mT ↔ Integrable φ mT
```
Критерий: `P w • φ` интегрируема тогда и только тогда, когда `φ` интегрируема.

```lean
theorem poissonInt_of_not_integrable {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : ¬Integrable φ mT) : poissonInt φ w = 0
```
Для неинтегрируемой `φ` интеграл Пуассона равен 0 во всём открытом круге.

```lean
theorem poissonInt_congr_ae {φ ψ : UnitAddCircle → E} (h : φ =ᵐ[mT] ψ) (w : ℂ) :
    poissonInt φ w = poissonInt ψ w
```
Зависимость только от класса п.в.

```lean
theorem poissonInt_zero_center (φ : UnitAddCircle → E) : poissonInt φ 0 = ∫ x, φ x ∂mT
```
Значение в нуле — среднее.

```lean
theorem poissonInt_zero (w : ℂ) : poissonInt (fun _ : UnitAddCircle => (0 : E)) w = 0
```
Интеграл Пуассона нулевой функции (simp).

```lean
theorem poissonInt_add {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → E} (hφ : Integrable φ mT)
    (hψ : Integrable ψ mT) :
    poissonInt (fun x => φ x + ψ x) w = poissonInt φ w + poissonInt ψ w
```
Аддитивность.

```lean
theorem poissonInt_neg (φ : UnitAddCircle → E) (w : ℂ) :
    poissonInt (fun x => -φ x) w = -poissonInt φ w
```
Знак (без гипотез).

```lean
theorem poissonInt_sub {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → E} (hφ : Integrable φ mT)
    (hψ : Integrable ψ mT) :
    poissonInt (fun x => φ x - ψ x) w = poissonInt φ w - poissonInt ψ w
```
Разность.

```lean
theorem poissonInt_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (φ : UnitAddCircle → E) (w : ℂ) :
    poissonInt (fun x => c • φ x) w = c • poissonInt φ w
```
Вынесение скаляра (любое нормированное тело `𝕜`, в частности `ℝ` и `ℂ`; без гипотез).

```lean
theorem poissonInt_const_mul (c : ℝ) (φ : UnitAddCircle → ℝ) (w : ℂ) :
    poissonInt (fun x => c * φ x) w = c * poissonInt φ w
```
Вынесение вещественного множителя для вещественной `φ`.

```lean
theorem poissonInt_finset_sum {ι : Type*} (s : Finset ι) {w : ℂ} (hw : ‖w‖ < 1)
    {φ : ι → UnitAddCircle → E} (hφ : ∀ i ∈ s, Integrable (φ i) mT) :
    poissonInt (fun x => ∑ i ∈ s, φ i x) w = ∑ i ∈ s, poissonInt (φ i) w
```
Конечные суммы.

```lean
theorem poissonInt_const [CompleteSpace E] {w : ℂ} (hw : ‖w‖ < 1) (c : E) :
    poissonInt (fun _ : UnitAddCircle => c) w = c
```
Интеграл Пуассона константы.

```lean
theorem poissonInt_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E]
    [CompleteSpace F] {w : ℂ} (hw : ‖w‖ < 1) (L : E →L[ℝ] F) {φ : UnitAddCircle → E}
    (hφ : Integrable φ mT) : poissonInt (fun x => L (φ x)) w = L (poissonInt φ w)
```
Коммутация с непрерывным линейным отображением.

```lean
theorem poissonInt_nonneg {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} (h : 0 ≤ᵐ[mT] φ) :
    0 ≤ poissonInt φ w
```
Неотрицательность (интегрируемость не требуется).

```lean
theorem poissonInt_mono_ae {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → ℝ}
    (hφ : Integrable φ mT) (hψ : Integrable ψ mT) (h : φ ≤ᵐ[mT] ψ) :
    poissonInt φ w ≤ poissonInt ψ w
```
Монотонность (п.в.).

```lean
theorem poissonInt_mono {w : ℂ} (hw : ‖w‖ < 1) {φ ψ : UnitAddCircle → ℝ}
    (hφ : Integrable φ mT) (hψ : Integrable ψ mT) (h : ∀ x, φ x ≤ ψ x) :
    poissonInt φ w ≤ poissonInt ψ w
```
Монотонность (поточечно).

```lean
theorem poissonInt_le_const {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} {C : ℝ}
    (hφ : Integrable φ mT) (h : ∀ᵐ x ∂mT, φ x ≤ C) : poissonInt φ w ≤ C
```
Оценка сверху константой.

```lean
theorem const_le_poissonInt {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} {C : ℝ}
    (hφ : Integrable φ mT) (h : ∀ᵐ x ∂mT, C ≤ φ x) : C ≤ poissonInt φ w
```
Оценка снизу константой.

```lean
theorem norm_poissonInt_le {w : ℂ} (hw : ‖w‖ < 1) (φ : UnitAddCircle → E) :
    ‖poissonInt φ w‖ ≤ poissonInt (fun x => ‖φ x‖) w
```
Оценка нормы (без гипотез на `φ`).


## `StrongCarleson/PoissonCircleSemigroup.lean` — воспроизведение, непрерывность, полугруппа (пункты C, E, F)

```lean
theorem circleAverage_poissonKernel_smul_of_harmonicOnNhd [CompleteSpace E] {f : ℂ → E}
    {c w : ℂ} {R : ℝ} (hf : HarmonicOnNhd f (closedBall c R)) (hw : w ∈ ball c R) :
    Real.circleAverage (poissonKernel c w • f) c R = f w
```
Формула Пуассона на произвольном круге для векторнозначных гармонических функций (в Mathlib — только для вещественных); доказана через разделяющие функционалы.

```lean
theorem poissonInt_harmonic [CompleteSpace E] {f : ℂ → E}
    (hf : HarmonicOnNhd f (closedBall 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => f (circ x)) w = f w
```
Пункт C: воспроизведение гармонической функции по граничным значениям.

```lean
theorem norm_mul_circ (r : ℝ) (x : UnitAddCircle) : ‖(r : ℂ) * circ x‖ = |r|
```
`‖r · e(x)‖ = |r|`.

```lean
theorem continuousAt_poissonInt (φ : UnitAddCircle → E) {w₀ : ℂ} (hw₀ : ‖w₀‖ < 1) :
    ContinuousAt (poissonInt φ) w₀
```
Непрерывность в точке открытого круга (без гипотез на `φ`).

```lean
theorem continuousOn_poissonInt (φ : UnitAddCircle → E) :
    ContinuousOn (poissonInt φ) (ball (0 : ℂ) 1)
```
Пункт E: непрерывность в открытом круге (без гипотез на `φ`).

```lean
theorem continuous_poissonInt_mul_circ (φ : UnitAddCircle → E) {r : ℝ} (hr : |r| < 1) :
    Continuous fun x : UnitAddCircle => poissonInt φ (r * circ x)
```
Непрерывность следа на окружности `|z| = |r| < 1`.

```lean
theorem integral_poissonKernel_mul_poissonKernel {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {u : ℂ}
    (hu : ‖u‖ < 1) (x : UnitAddCircle) :
    ∫ y, poissonKernel 0 u (circ y) * poissonKernel 0 (r * circ y) (circ x) ∂mT =
      poissonKernel 0 (r * u) (circ x)
```
Полугрупповое свойство ядра (из `WeakCarleson.poissonTransition_comp`).

```lean
theorem continuous_poissonKernel_mul_circ_circ {r : ℝ} (hr : |r| < 1) :
    Continuous fun p : UnitAddCircle × UnitAddCircle =>
      poissonKernel 0 (r * circ p.1) (circ p.2)
```
Непрерывность `(y, x) ↦ P(r e(y), x)`.

```lean
theorem integrable_poissonKernel_poissonKernel_smul {r : ℝ} (hr0 : 0 < r) (hr : r < 1) {u : ℂ}
    (hu : ‖u‖ < 1) {φ : UnitAddCircle → E} (hφ : Integrable φ mT) :
    Integrable (fun p : UnitAddCircle × UnitAddCircle =>
      (poissonKernel 0 u (circ p.1) * poissonKernel 0 (r * circ p.1) (circ p.2)) • φ p.2)
      (mT.prod mT)
```
Интегрируемость на произведении для теоремы Фубини.

```lean
theorem poissonInt_poissonInt_mul_circ [CompleteSpace E] {r : ℝ} (hr0 : 0 < r) (hr : r < 1)
    {u : ℂ} (hu : ‖u‖ < 1) {φ : UnitAddCircle → E} (hφ : Integrable φ mT) :
    poissonInt (fun y => poissonInt φ (r * circ y)) u = poissonInt φ (r * u)
```
Полугрупповое свойство в терминах `poissonInt`.

```lean
theorem circleAverage_poissonKernel_smul_poissonInt (φ : UnitAddCircle → E) {r : ℝ}
    (hr : r < 1) {w : ℂ} (hw : ‖w‖ < r) :
    Real.circleAverage (poissonKernel 0 w • poissonInt φ) 0 r = poissonInt φ w
```
Пункт F: теорема о среднем для интеграла Пуассона. Гипотез на `φ` и на полноту `E` нет (в вырожденных случаях обе части равны 0).

```lean
theorem subMean_poissonInt (φ : UnitAddCircle → ℝ) : SubMean (poissonInt φ)
```
`SubMean` для интеграла Пуассона (равенство).

```lean
theorem superMean_poissonInt (φ : UnitAddCircle → ℝ) : SuperMean (poissonInt φ)
```
`SuperMean` для интеграла Пуассона (равенство).


## `StrongCarleson/PoissonCircleJensen.lean` — гармоническая мера, Йенсен (пункт G)

```lean
def poissonMeasure (w : ℂ) : Measure UnitAddCircle :=
  mT.withDensity fun x => ENNReal.ofReal (poissonKernel 0 w (circ x))
```
Определение гармонической меры `ω_w`.

```lean
theorem measurable_ofReal_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Measurable fun x : UnitAddCircle => ENNReal.ofReal (poissonKernel 0 w (circ x))
```
Измеримость плотности.

```lean
theorem poissonMeasure_absolutelyContinuous (w : ℂ) : poissonMeasure w ≪ mT
```
`ω_w ≪ m`.

```lean
theorem integral_poissonMeasure {w : ℂ} (hw : ‖w‖ < 1) (φ : UnitAddCircle → E) :
    ∫ x, φ x ∂poissonMeasure w = poissonInt φ w
```
`∫ φ dω_w = poissonInt φ w`.

```lean
theorem integrable_poissonMeasure_iff {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E} :
    Integrable φ (poissonMeasure w) ↔ Integrable φ mT
```
Интегрируемость по `ω_w` равносильна интегрируемости по `m`.

```lean
theorem poissonMeasure_apply (w : ℂ) {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    poissonMeasure w S = ∫⁻ x in S, ENNReal.ofReal (poissonKernel 0 w (circ x)) ∂mT
```
`ω_w(S)` как `∫⁻` ядра.

```lean
theorem isProbabilityMeasure_poissonMeasure {w : ℂ} (hw : ‖w‖ < 1) :
    IsProbabilityMeasure (poissonMeasure w)
```
`ω_w` — вероятностная мера.

```lean
theorem poissonMeasure_real_apply {w : ℂ} (hw : ‖w‖ < 1) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) :
    (poissonMeasure w).real S = ∫ x in S, poissonKernel 0 w (circ x) ∂mT
```
`ω_w(S)` как интеграл Бохнера ядра по `S`.

```lean
theorem integrable_of_continuous {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f mT
```
Непрерывная функция на окружности интегрируема по `m`.

```lean
theorem convexOn_map_poissonInt_le [CompleteSpace E] {s : Set E} {g : E → ℝ}
    (hg : ConvexOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s) {w : ℂ} (hw : ‖w‖ < 1)
    {φ : UnitAddCircle → E} (hφs : ∀ᵐ x ∂mT, φ x ∈ s) (hφ : Integrable φ mT)
    (hgφ : Integrable (fun x => g (φ x)) mT) :
    g (poissonInt φ w) ≤ poissonInt (fun x => g (φ x)) w
```
Неравенство Йенсена для выпуклой `g` (общая форма).

```lean
theorem integrable_rpow_of_le {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφt : Integrable (fun x => φ x ^ t) mT) :
    Integrable (fun x => φ x ^ s) mT
```
Из интегрируемости `φ^t` следует интегрируемость `φ^s` при `0 < s ≤ t`.

```lean
theorem rpow_poissonInt_le {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφp : Integrable (fun x => φ x ^ p) mT) :
    poissonInt φ w ^ p ≤ poissonInt (fun x => φ x ^ p) w
```
Пункт G: `P[φ]^p ≤ P[φ^p]`, `p ≥ 1` (интегрируемость `φ` выводится из интегрируемости `φ^p`).

```lean
theorem norm_poissonInt_rpow_le {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p)
    {φ : UnitAddCircle → E} (hφp : Integrable (fun x => ‖φ x‖ ^ p) mT) :
    ‖poissonInt φ w‖ ^ p ≤ poissonInt (fun x => ‖φ x‖ ^ p) w
```
Йенсен для нормы, `p ≥ 1`; `E` — любое вещественное нормированное пространство.

```lean
theorem norm_poissonInt_sq_le_of_integrable {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : Integrable (fun x => ‖φ x‖ ^ 2) mT) :
    ‖poissonInt φ w‖ ^ 2 ≤ poissonInt (fun x => ‖φ x‖ ^ 2) w
```
Йенсен для квадрата нормы при интегрируемой `‖φ‖²`.

```lean
theorem norm_poissonInt_sq_le {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → E}
    (hφ : MemLp φ 2 mT) : ‖poissonInt φ w‖ ^ 2 ≤ poissonInt (fun x => ‖φ x‖ ^ 2) w
```
Пункт G: `‖P[φ]‖² ≤ P[‖φ‖²]` для `φ ∈ L²` (подходит для `lp (fun _ : ℕ => ℂ) 2`, `ℂ`, `ℝ`).

```lean
theorem poissonInt_rpow_inv_le {w : ℂ} (hw : ‖w‖ < 1) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ) (hφt : Integrable (fun x => φ x ^ t) mT) :
    poissonInt (fun x => φ x ^ s) w ^ (1 / s) ≤ poissonInt (fun x => φ x ^ t) w ^ (1 / t)
```
Пункт G: монотонность степенных средних при интегрируемой `φ^t`.

```lean
theorem poissonInt_sqrt_sq_le {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ)
    (hφ : Integrable (fun x => φ x ^ (3 / 4 : ℝ)) mT) :
    poissonInt (fun x => Real.sqrt (φ x)) w ^ 2 ≤
      poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ)
```
Случай `s = 1/2`, `t = 3/4`.

```lean
theorem poissonInt_rpow_three_quarters_le {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφ : Integrable φ mT) :
    poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ) ≤ poissonInt φ w
```
Случай `s = 3/4`, `t = 1`.

```lean
theorem poissonInt_sqrt_sq_le_poissonInt {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) (hφ : Integrable φ mT) :
    poissonInt (fun x => Real.sqrt (φ x)) w ^ 2 ≤ poissonInt φ w
```
Композиция двух предыдущих.

```lean
theorem poissonInt_rpow_inv_le_of_memLp {w : ℂ} (hw : ‖w‖ < 1) {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ)
    (hφ : MemLp φ (ENNReal.ofReal t) mT) :
    poissonInt (fun x => φ x ^ s) w ^ (1 / s) ≤ poissonInt (fun x => φ x ^ t) w ^ (1 / t)
```
Монотонность степенных средних в форме с `MemLp`.

```lean
theorem rpow_poissonInt_le_of_continuous {w : ℂ} (hw : ‖w‖ < 1) {p : ℝ} (hp : 1 ≤ p)
    {φ : UnitAddCircle → ℝ} (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) :
    poissonInt φ w ^ p ≤ poissonInt (fun x => φ x ^ p) w
```
`P[φ]^p ≤ P[φ^p]` для непрерывной `φ ≥ 0`.

```lean
theorem poissonInt_sqrt_sq_le_of_continuous {w : ℂ} (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) :
    poissonInt (fun x => Real.sqrt (φ x)) w ^ 2 ≤
      poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ)
```
Первый конкретный случай для непрерывной `φ ≥ 0`.

```lean
theorem poissonInt_rpow_three_quarters_le_of_continuous {w : ℂ} (hw : ‖w‖ < 1)
    {φ : UnitAddCircle → ℝ} (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x) :
    poissonInt (fun x => φ x ^ (3 / 4 : ℝ)) w ^ (4 / 3 : ℝ) ≤ poissonInt φ w
```
Второй конкретный случай для непрерывной `φ ≥ 0`.

```lean
theorem subMean_norm_poissonInt_rpow (W : UnitAddCircle → E) {p : ℝ} (hp : 1 ≤ p) :
    SubMean fun z => ‖poissonInt W z‖ ^ p
```
`SubMean` для `‖P[W]‖^p`, `p ≥ 1` (вещественная степень; без гипотез на `W`).

```lean
theorem subMean_norm_poissonInt_sq (W : UnitAddCircle → E) :
    SubMean fun z => ‖poissonInt W z‖ ^ 2
```
Пункт G, следствие: `SubMean` для `‖P[W]‖²` (без гипотез на `W`).


## `StrongCarleson/PoissonCircleHarnack.lean` — Гарнак (пункт H, раздел 5.2)

```lean
theorem norm_one_sub_conj_mul_circ (w : ℂ) (x : UnitAddCircle) :
    ‖1 - conj w * circ x‖ = ‖circ x - w‖
```
Тождество на единичной окружности.

```lean
theorem norm_mob_circ {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) : ‖mob (-w) (circ x)‖ = 1
```
`mob (-w)` сохраняет единичную окружность.

```lean
theorem norm_mob_circ_sub_mob {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    ‖mob (-w) (circ x) - mob (-w) z‖ =
      ‖circ x - z‖ * (1 - ‖w‖ ^ 2) / (‖1 - conj w * z‖ * ‖circ x - w‖)
```
Модуль разности образов под `mob (-w)`.

```lean
theorem poissonKernel_circ_le_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    poissonKernel 0 z (circ x) ≤
      (1 + pdist z w) / (1 - pdist z w) * poissonKernel 0 w (circ x)
```
Пункт H: Гарнак для ядер через `pdist`.

```lean
theorem exp_two_mul_hdist {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.exp (2 * hdist z w) = (1 + pdist z w) / (1 - pdist z w)
```
Связь `(1 + pdist)/(1 - pdist)` с `hdist`.

```lean
theorem poissonKernel_circ_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (x : UnitAddCircle) :
    poissonKernel 0 z (circ x) ≤ Real.exp (2 * hdist z w) * poissonKernel 0 w (circ x)
```
Пункт H: Гарнак для ядер через `hdist`.

```lean
theorem poissonInt_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) : poissonInt φ z ≤ Real.exp (2 * hdist z w) * poissonInt φ w
```
(5.2): Гарнак для `poissonInt φ`, `φ ≥ 0` п.в. (интегрируемость не требуется).

```lean
theorem exp_neg_mul_poissonInt_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ) :
    Real.exp (-(2 * hdist z w)) * poissonInt φ w ≤ poissonInt φ z
```
Нижняя оценка Гарнака.

```lean
theorem setIntegral_poissonKernel_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    ∫ x in S, poissonKernel 0 z (circ x) ∂mT ≤
      Real.exp (2 * hdist z w) * ∫ x in S, poissonKernel 0 w (circ x) ∂mT
```
Сравнение интегралов ядер по множеству `S` (измеримость `S` не требуется).

```lean
theorem setLIntegral_poissonKernel_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    ∫⁻ x in S, ENNReal.ofReal (poissonKernel 0 z (circ x)) ∂mT ≤
      ENNReal.ofReal (Real.exp (2 * hdist z w)) *
        ∫⁻ x in S, ENNReal.ofReal (poissonKernel 0 w (circ x)) ∂mT
```
То же для `∫⁻`.

```lean
theorem poissonMeasure_le_exp_smul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    poissonMeasure z ≤ ENNReal.ofReal (Real.exp (2 * hdist z w)) • poissonMeasure w
```
Сравнение мер `ω_z ≤ e^{2β(z,w)} ω_w`.

```lean
theorem poissonMeasure_apply_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    poissonMeasure z S ≤ ENNReal.ofReal (Real.exp (2 * hdist z w)) * poissonMeasure w S
```
Сравнение мер на произвольном множестве.

```lean
theorem poissonMeasure_real_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    (poissonMeasure z).real S ≤ Real.exp (2 * hdist z w) * (poissonMeasure w).real S
```
Сравнение мер на произвольном множестве, вещественные значения.
