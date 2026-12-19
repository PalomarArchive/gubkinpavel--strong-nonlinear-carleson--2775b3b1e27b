# API: (F8c), лемма 5.2, лемма 5.3 (раздел 5.4)

Модули `StrongCarleson.MaximalNontangential` (нетангенциальная оценка (F8c)),
`StrongCarleson.MaximalPositive` (лемма 5.2, интерфейс `ArcWeakType`),
`StrongCarleson.MaximalBounds` (усечение коэффициентов, (5.11), (5.12), интерфейсы
`WeakMaxBound`, `StrongMaxBound`), `StrongCarleson.MaximalSum` ((5.13)). Пространство имён
`StrongCarleson`. Цепочка импортов:
`HLMaximalLp, PoissonCircleJensen, DyadicGeometry ← MaximalNontangential`,
`MaximalNontangential, CountDefs ← MaximalPositive`,
`MaximalPositive, MismatchBounds, MainTheoremLayer ← MaximalBounds ← MaximalSum`.
`MaximalDefs.lean` и `CountDefs.lean` не менялись. Все теоремы зависят только от `propext`,
`Classical.choice`, `Quot.sound`.

Константы (все явные):

- `ntConst A = 8 (1 + A)²` — константа `C_A` в (F8c);
- `arcConst = 24 (1 + π)² · ntConst (1 + π)` — константа `C₅` леммы 5.2 и оценки (5.11);
- `strongMaxConst p = ntConst (1 + π) ^ (4p/3) · HLconst (4p/3)` — константа (5.12);
- `4/3 · strongMaxConst p` — константа (5.13).

Отличия от рукописи и от текста задания (формулировки интерфейсов не менялись).

- **[уточнение]** (F8c) сформулирована с гипотезой `‖z − circ x‖ ≤ A (1 − ‖z‖)`, `0 ≤ A`, как в
  рукописи (в задании — `(1 + A)(1 − ‖z‖)`; это та же оценка с `A + 1` на месте `A`).
  Измеримость `φ` не требуется: окружность разбивается на непересекающиеся кольца
  `disjointed (fun k => ball x (2^k (1 − ‖z‖)))`.
- **[изменение]** В лемме 5.2 вместо `|z_I − z_Q| ≤ A₀|I|`, `A₀ = 2 + 3π`, используется
  `|z_Q − z_I| ≤ (1 + π)|I|` (`Arc.norm_center_sub_center_le`); отношение ядер:
  `p_{z_Q} ≤ 4 p_{z_I} + 4(1 + π)²|I| p_{z_Q} p_{z_I}`. Порог разбора случаев: `λ ≤ 8 𝖯(z_I)`.
  Меняется только константа.
- Лемма 5.2 доказана только для `𝖯 = poissonInt h`, `h ≥ 0` непрерывна (решение 4 плана);
  предельный переход к произвольной неотрицательной гармонической `𝖯` не делался. Утверждение
  доказано сразу для произвольного множества дуг `𝒬 : Set Arc` (конечность не нужна), версия
  для `Finset` (`ArcWeakType`) — частный случай.
- **[изменение]** В (5.13) сумма берётся только по порогам `T = 4^{-n}`, `n ≥ 0` (в рукописи —
  по всем `n ∈ ℤ`; в предложении 9.1 используются только `n ≥ 0`), множитель `1/(1 − 4^{-p})`
  заменён на `4/3`.

## `StrongCarleson/MaximalNontangential.lean` — (F8c)

```lean
def ntConst (A : ℝ) : ℝ := 8 * (1 + A) ^ 2
theorem ntConst_pos {A : ℝ} (hA : 0 ≤ A) : 0 < ntConst A
```
Константа `C_A = 8 (1 + A)²` и её положительность.

```lean
theorem poissonKernel_circ_le_two_div {z : ℂ} (hz : ‖z‖ < 1) (y : UnitAddCircle) :
    poissonKernel 0 z (circ y) ≤ 2 / (1 - ‖z‖)
```
Равномерная оценка ядра.

```lean
theorem poissonKernel_circ_le_of_cone {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : ‖z‖ < 1)
    {x y : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) {ρ : ℝ} (hρ : 0 < ρ)
    (hxy : ρ ≤ ‖x - y‖) :
    poissonKernel 0 z (circ y) ≤ (1 + A) ^ 2 * (1 - ‖z‖) / (8 * ρ ^ 2)
```
Оценка ядра вдали от вершины конуса: `dist x y ≥ ρ`.

```lean
theorem setLIntegral_mul_enorm_le_HLmax (φ : UnitAddCircle → ℝ) {x : UnitAddCircle} {r : ℝ}
    (hr : 0 < r) {S : Set UnitAddCircle} (hS : MeasurableSet S) (hSB : S ⊆ ball x r)
    {K : UnitAddCircle → ℝ} {c : ℝ} (hK : ∀ y ∈ S, K y ≤ c) :
    ∫⁻ y in S, ENNReal.ofReal (K y) * ‖φ y‖ₑ ∂mT ≤ ENNReal.ofReal (c * (2 * r)) * HLmax φ x
```
Интеграл `|φ|` с весом `K ≤ c` по части дуги `ball x r` оценивается через `HLmax φ x`.

```lean
theorem setLIntegral_annulus_le_HLmax {A : ℝ} (hA : 0 ≤ A) (φ : UnitAddCircle → ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) {x : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) (k : ℕ) :
    ∫⁻ y in disjointed (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) k,
        ENNReal.ofReal (poissonKernel 0 z (circ y)) * ‖φ y‖ₑ ∂mT ≤
      ENNReal.ofReal (ntConst A / 2 * (1 / 2) ^ k) * HLmax φ x
```
Вклад `k`-го кольца (вспомогательная).

```lean
theorem lintegral_poissonKernel_mul_le_HLmax {A : ℝ} (hA : 0 ≤ A) (φ : UnitAddCircle → ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) {x : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) :
    ∫⁻ y, ENNReal.ofReal (poissonKernel 0 z (circ y)) * ‖φ y‖ₑ ∂mT ≤
      ENNReal.ofReal (ntConst A) * HLmax φ x
```
**(F8c)** в `lintegral`-форме; `φ` произвольная.

```lean
theorem ofReal_poissonInt_abs_le_HLmax {A : ℝ} (hA : 0 ≤ A) (φ : UnitAddCircle → ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) {x : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) :
    ENNReal.ofReal (poissonInt (fun y => |φ y|) z) ≤ ENNReal.ofReal (ntConst A) * HLmax φ x
```
**(F8c)**: `P[|φ|](z) ≤ C_A 𝖬φ(x)`; `φ` произвольная (для неинтегрируемой левая часть равна 0).

```lean
theorem ofReal_poissonInt_le_HLmax {A : ℝ} (hA : 0 ≤ A) {φ : UnitAddCircle → ℝ}
    (h0 : ∀ y, 0 ≤ φ y) {z : ℂ} (hz : ‖z‖ < 1) {x : UnitAddCircle}
    (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) :
    ENNReal.ofReal (poissonInt φ z) ≤ ENNReal.ofReal (ntConst A) * HLmax φ x
```
(F8c) для `φ ≥ 0`.

## `StrongCarleson/MaximalPositive.lean` — лемма 5.2

```lean
def arcConst : ℝ := 24 * (1 + Real.pi) ^ 2 * ntConst (1 + Real.pi)
theorem arcConst_pos : 0 < arcConst
theorem eight_le_arcConst : 8 ≤ arcConst
```
Константа `C₅`.

```lean
theorem poissonKernel_center_le {Q I : Arc} (h : Q ≤ I) (y : UnitAddCircle) :
    poissonKernel 0 Q.center (circ y) ≤ 4 * poissonKernel 0 I.center (circ y) +
      4 * (1 + Real.pi) ^ 2 * I.len *
        (poissonKernel 0 Q.center (circ y) * poissonKernel 0 I.center (circ y))
```
Отношение ядер в центрах вложенных дуг.

```lean
theorem poissonInt_center_le {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    {Q I : Arc} (h : Q ≤ I) :
    poissonInt φ Q.center ≤ 4 * poissonInt φ I.center + 4 * (1 + Real.pi) ^ 2 * I.len *
      poissonInt (fun y => poissonKernel 0 I.center (circ y) * φ y) Q.center
```
Проинтегрированное отношение ядер.

```lean
theorem arc_set_subset_HLmax {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    {Q I : Arc} (h : Q ≤ I) {lam : ℝ} (hQ : lam ≤ poissonInt φ Q.center)
    (hI : 8 * poissonInt φ I.center < lam) :
    Q.set ⊆ {x | ENNReal.ofReal (lam / (8 * (1 + Real.pi) ^ 2 * I.len * ntConst (1 + Real.pi))) <
      HLmax (fun y => poissonKernel 0 I.center (circ y) * φ y) x}
```
Поточечный шаг: при `𝖯(z_Q) ≥ λ > 8𝖯(z_I)` максимальная функция `h p_{z_I}` велика на `Q`.

```lean
theorem measure_biUnion_arc_le {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (I : Arc) {lam : ℝ} (hlam : 0 < lam) (𝒬 : Set Arc)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ≤ I ∧ lam ≤ poissonInt φ Q.center) :
    mT (⋃ Q ∈ 𝒬, Q.set) ≤ ENNReal.ofReal (arcConst * I.len * poissonInt φ I.center / lam)
```
**Лемма 5.2** для произвольного (в том числе бесконечного) множества дуг `𝒬`.

```lean
theorem measure_biUnion_arc_all_le {φ : UnitAddCircle → ℝ} (hφ : Continuous φ)
    (h0 : ∀ x, 0 ≤ φ x) (I : Arc) {lam : ℝ} (hlam : 0 < lam) :
    mT (⋃ Q ∈ {Q : Arc | Q ≤ I ∧ lam ≤ poissonInt φ Q.center}, Q.set) ≤
      ENNReal.ofReal (arcConst * I.len * poissonInt φ I.center / lam)
```
Лемма 5.2 для объединения всех дуг `Q ≤ I` с `𝖯(z_Q) ≥ λ`.

```lean
theorem arcWeakType_arcConst : ArcWeakType arcConst
theorem arcWeakType : ∃ C₅ : ℝ, 0 < C₅ ∧ ArcWeakType C₅
```
**Лемма 5.2** в форме интерфейса `ArcWeakType` из `CountDefs.lean`.

## `StrongCarleson/MaximalBounds.lean` — усечение, (5.11), (5.12)

Действует `variable {α : ℕ → ℂ} {N : ℕ}`.

```lean
theorem fwd_truncCoeff {n : ℕ} (h : n ≤ N) (z : ℂ) :
    fwd (truncCoeff α N) n z = fwd α n z
theorem Dfwd_truncCoeff {n : ℕ} (h : n ≤ N) (z : ℂ) :
    Dfwd (truncCoeff α N) n z = Dfwd α n z
theorem gfun_truncCoeff (α : ℕ → ℂ) (N : ℕ) : gfun (truncCoeff α N) N = gfun α N
theorem Gfun_truncCoeff (α : ℕ → ℂ) (N : ℕ) : Gfun (truncCoeff α N) N = Gfun α N
theorem Ep_truncCoeff (p : ℝ) (α : ℕ → ℂ) (N : ℕ) : Ep p (truncCoeff α N) N = Ep p α N
```
`u_n`, `D_{[0,n)}` при `n ≤ N`, а также `g`, `𝖦`, `E_p` зависят только от `α_j`, `j < N`
(равенства функций, без гипотез на `α`).

Далее в секции `variable (hα : ∀ j < N, ‖α j‖ < 1)` — явный первый аргумент.

```lean
theorem gfun_circ_eq_height (x : UnitAddCircle) : gfun α N (circ x) = height α N x
theorem gfun_nonneg_of_lt {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ gfun α N z
theorem poissonInt_height {z : ℂ} (hz : ‖z‖ < 1) :
    poissonInt (fun x => height α N x) z = gfun α N z
theorem continuous_height_rpow {p : ℝ} (hp : 0 ≤ p) : Continuous fun x => height α N x ^ p
```
Свойства `g` при гипотезе только на `j < N`: граничные значения, неотрицательность в замкнутом
круге, `g = P[H_N]`, непрерывность `H_N^p`.

```lean
theorem gfun_rpow_le_poissonInt {p : ℝ} (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ < 1) :
    gfun α N z ^ p ≤ poissonInt (fun x => height α N x ^ p) z
```
Йенсен: `g^p ≤ P[H_N^p]`.

```lean
theorem ofReal_Gfun_center_le {J : Arc} {x : UnitAddCircle} (hx : x ∈ J.set) :
    ENNReal.ofReal (Gfun α N J.center) ≤
      (ENNReal.ofReal (ntConst (1 + Real.pi)) *
        HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x) ^ (4 / 3 : ℝ)
theorem dyadMax_Gfun_le (x : UnitAddCircle) :
    dyadMax (Gfun α N) x ≤
      (ENNReal.ofReal (ntConst (1 + Real.pi)) *
        HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x) ^ (4 / 3 : ℝ)
```
`𝖦(z_J) ≤ (C 𝖬[H_N^{3/4}](x))^{4/3}` при `x ∈ J`, и то же для `𝖦^*`.

```lean
theorem weakMaxBound_arcConst {p : ℝ} (hp : 1 ≤ p) : WeakMaxBound p arcConst
theorem weakMaxBound {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ WeakMaxBound p C
```
**(5.11)** — интерфейс `WeakMaxBound` из `MaximalDefs.lean`, константа `arcConst`.

```lean
def strongMaxConst (p : ℝ) : ℝ :=
  ntConst (1 + Real.pi) ^ (4 / 3 * p) * HLconst (4 / 3 * p)
theorem strongMaxConst_pos {p : ℝ} (hp : 1 ≤ p) : 0 < strongMaxConst p
theorem strongMaxBound_strongMaxConst {p : ℝ} (hp : 1 ≤ p) :
    StrongMaxBound p (strongMaxConst p)
theorem strongMaxBound {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ StrongMaxBound p C
```
**(5.12)** — интерфейс `StrongMaxBound` из `MaximalDefs.lean`.

## `StrongCarleson/MaximalSum.lean` — (5.13)

```lean
theorem sum_rpow_ite_le {p c g : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hg : 0 ≤ g) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p * (if c * (4 : ℝ)⁻¹ ^ n < g then 1 else 0) ≤
      4 / 3 * (g / c) ^ p
```
Сумма `T^p` по степеням четырёх `T = 4^{-n}` с `cT < g` (телескопирование `min(g/c, T)^p`).

```lean
theorem sum_ofReal_ite_le {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (G : ℝ≥0∞) (M : ℕ) :
    ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
        (if ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < G then 1 else 0) ≤
      ENNReal.ofReal (4 / 3 * c ^ (-p)) * G ^ p
```
То же для значения `G ∈ [0, ∞]`.

```lean
theorem sum_meas_lt_le_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F : X → ℝ≥0∞} (hF : Measurable F) {p c : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (M : ℕ) :
    ∑ n ∈ Finset.range M, ENNReal.ofReal (((4 : ℝ)⁻¹ ^ n) ^ p) *
        μ {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < F x} ≤
      ENNReal.ofReal (4 / 3 * c ^ (-p)) * ∫⁻ x, F x ^ p ∂μ
```
Сумма слоёв по порогам `c·4^{-n}` оценивается `p`-м моментом (любое пространство с мерой).

```lean
theorem sum_meas_dyadMax_Gfun_le {p : ℝ} (hp : 1 ≤ p) (hα : ∀ j < N, ‖α j‖ < 1) {c : ℝ}
    (hc : 0 < c) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p *
        (mT {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < dyadMax (Gfun α N) x}).toReal ≤
      4 / 3 * strongMaxConst p * c ^ (-p) * Ep p α N
```
**(5.13)** с явной константой (`{α : ℕ → ℂ} {N : ℕ}` неявные).

```lean
theorem smallMaxBound {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) → ∀ c : ℝ, 0 < c → ∀ M : ℕ,
      ∑ n ∈ Finset.range M, ((4 : ℝ)⁻¹ ^ n) ^ p *
          (mT {x | ENNReal.ofReal (c * (4 : ℝ)⁻¹ ^ n) < dyadMax (Gfun α N) x}).toReal ≤
        C * c ^ (-p) * Ep p α N
```
**(5.13)** в форме существования константы.

## Замечания для пользователей модуля

- Имена Mathlib в закреплённой версии: `tsum_le_tsum` (не `ENNReal.tsum_le_tsum`),
  `lintegral_finsetSum`, `Real.eNorm_of_nonneg`, `Real.eNorm_eq_ofReal_abs`, `ite_eq_left` /
  `ite_eq_right` вместо `if_pos` / `if_neg`; `Set.mem_setOf_eq` помечено устаревшим.
- Чтобы получить `ofReal lam < dyadMax h x ↔ ∃ n, …`, сначала разверните `dyadMax` через
  `have : _ < ⨆ n : ℕ, ENNReal.ofReal (h (arcOf n x).center) := hx`, затем `lt_iSup_iff`.
