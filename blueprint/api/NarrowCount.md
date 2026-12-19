# API: лемма 10.2 (узкий подсчёт)

Раздел 10.2 рукописи (строки 1660–1720), лемма 10.2. Пространство имён `StrongCarleson`.
Девять модулей, все без `sorry`; аксиомы — `propext`, `Classical.choice`, `Quot.sound`.

| Модуль | Импорт | Содержание | строк |
|---|---|---|---|
| `NarrowCountMean` | `MismatchMean`, `EntropyHarmonic`, `PoissonCircleHarnack`, `PackingGain` | тождества о среднем для `F_j`, `R_j`; Гарнак для средних по окружности | 239 |
| `NarrowCountGeom` | `NarrowCountMean`, `DyadicHyperbolic`, `ChainMartingale` | Гарнак для полюсов `z/r`, `z_K/r`; одношаговые приращения | 174 |
| `NarrowCountObs` | `NarrowCountGeom`, `Propagation`, `MaximalBounds` | активные разрезы, формула (10.3) | 203 |
| `NarrowCountCut` | `PackingCut`, `MainTheoremHeights` | срезка данных | 141 |
| `NarrowCountChain` | `ChainArc`, `CountDefs`, `TreeCount` | кандидаты на наблюдаемой дуге, гипотеза наблюдения леммы 6.4 | 208 |
| `NarrowCountActive` | `NarrowCountObs`, `NarrowCountCut`, `NarrowCountChain`, `SelectionMartingale`, `PackingTriple` | подсчёт активных пар (лемма 6.4 (II)) | 161 |
| `NarrowCountCoarse` | `NarrowCountObs`, `CountDefs`, `TreeCount` | подсчёт грубых пар (лемма 10.1) | 102 |
| `NarrowCountParams` | `NarrowCountObs`, `ChainArc`, `CountDefs` | константы, (10.4), арифметика | 205 |
| `NarrowCount` | три предыдущих | `narrowCount_of` | 118 |

Для итога достаточно `public import StrongCarleson.NarrowCount`.

Соглашения: `conj = starRingEnd ℂ`, `closedBall = Metric.closedBall`, `HarmonicOnNhd` —
`InnerProductSpace.HarmonicOnNhd`. Теоремы, отмеченные **[hα]**, имеют первый явный аргумент
`(hα : ∀ j, ‖α j‖ < 1)` (переменная секции), `α : ℕ → ℂ` неявный.

## Итог (`NarrowCount.lean`)

```lean
theorem narrowCount_of {p C₆ C' : ℝ} (hp : 1 ≤ p) (hC₆ : 0 < C₆) (hC' : 0 < C')
    (h : CoarseCount p C₆ C') :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ NarrowCount p ((2⁻¹ : ℝ) ^ 10) C₀ C
```
**Лемма 10.2** из леммы 10.1; формулировка совпадает с брифом. Гипотеза `hC₆` не используется.

```lean
theorem narrowCount_narrowC0 {p C₆ C' : ℝ} (hp : 1 ≤ p) (hC' : 0 < C')
    (h : CoarseCount p C₆ C') :
    NarrowCount p ((2⁻¹ : ℝ) ^ 10) (narrowC0 C₆) (narrowConst p C')
```
То же с явными константами `C₀ = max(80, C₆/1024)`, `C = C' + 52 (1+2π)² 838860800^p`.

## Отличия от рукописи и брифа (формулировки интерфейсов не затронуты)

- `l` — не `⌈log₂(1024k/θ)⌉`, а любое натуральное с `1024k/θ ≤ 2^l ≤ 2048k/θ`
  (`exists_two_pow_between`); в формулировку `NarrowCount` число `l` не входит.
- Константы: множитель Гарнака `e^{2β(z/r, z_K/r)} ≤ 400 |K|/|J|`; `c₂ = 1/102400`
  (`a = obsGain l σ = 2^{-l} σ / 102400`); `C_H = e^{2ϱ₀} ≤ 64`.
- Срезка: `V = 𝟙_{H_N ≥ a/4} 𝖴|_𝕋` (в рукописи `g ≥ a/4` на окружности, это то же самое).
- Субсредность `d(𝔭, v)` получена не из `d(𝔭, v) = ‖Υ(𝔭) − Υ(v)‖²`, а из
  `d(𝔭, v) = ‖Υ(v)‖² − (d(v) − d(𝔭, v))` с гармонической скобкой
  (`norm_sq_sub_le_circleAverage_of_coord`).
- `δ = 2^{-10}` подходит: `2 𝔯(δσ) ≤ Ψ(σ)/16` (`two_mul_rr_le`).

## `NarrowCountMean.lean` — тождества о среднем

```lean
theorem exp_neg_mul_circleAverage_le {D : ℂ → ℝ} {r : ℝ} (hr : r ≤ 1)
    (hD0 : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → 0 ≤ D ξ) {z w : ℂ} (hz : ‖z‖ < r) (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) *
        Real.circleAverage (poissonKernel 0 w • D) 0 r ≤
      Real.circleAverage (poissonKernel 0 z • D) 0 r
```
Гарнак для средних Пуассона неотрицательной функции по окружности `|ξ| = r` с двумя полюсами.

```lean
theorem circleAverage_poissonKernel_smul_harmonic_sub {H D Φ : ℂ → ℝ}
    (hH : HarmonicOnNhd H (closedBall 0 1)) (hD : ContinuousOn D (closedBall 0 1))
    (hΦ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → Φ ξ = H ξ - D ξ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Real.circleAverage (poissonKernel 0 z • Φ) 0 r =
      H z - Real.circleAverage (poissonKernel 0 z • D) 0 r
theorem circleAverage_poissonKernel_smul_harmonic_add {H D Φ : ℂ → ℝ}
    (hH : HarmonicOnNhd H (closedBall 0 1)) (hD : ContinuousOn D (closedBall 0 1))
    (hΦ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → Φ ξ = H ξ + D ξ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Real.circleAverage (poissonKernel 0 z • Φ) 0 r =
      H z + Real.circleAverage (poissonKernel 0 z • D) 0 r
```
Среднее Пуассона от `H ∓ D` с гармонической `H`.

```lean
theorem exp_neg_mul_le_circleAverage_of_coord {V : ℂ → L2}
    (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {h : ℂ → ℝ}
    (hharm : HarmonicOnNhd h (closedBall 0 1)) {D : ℂ → ℝ}
    (hD : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → D ξ = ‖V ξ‖ ^ 2 - h ξ) (hD0 : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → 0 ≤ D ξ)
    {r : ℝ} (hr : r ≤ 1) {z w : ℂ} (hz : ‖z‖ < r) (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) * D w ≤
      Real.circleAverage (poissonKernel 0 z • D) 0 r
theorem continuousOn_of_eq_norm_sq_sub {V : ℂ → L2} (hc : ContinuousOn V (closedBall 0 1))
    {h : ℂ → ℝ} (hharm : HarmonicOnNhd h (closedBall 0 1)) {D : ℂ → ℝ}
    (hD : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → D ξ = ‖V ξ‖ ^ 2 - h ξ) : ContinuousOn D (closedBall 0 1)
```
Неотрицательная `D = ‖V‖² − h`: среднее с полюсом `z` не меньше значения в другом полюсе `w` с
множителем Гарнака; непрерывность такой `D`.

Далее **[hα]**.

```lean
theorem harmonicOnNhd_dH_sub_dd_fwd (j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    HarmonicOnNhd (fun ξ => dH (fwd α j ξ) - dd 𝔭 (fwd α j ξ)) (closedBall 0 1)
theorem dd_fwd_eq (j : ℕ) (𝔭 : ℂ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    dd 𝔭 (fwd α j ξ) =
      ‖Ups (fwd α j ξ)‖ ^ 2 - (dH (fwd α j ξ) - dd 𝔭 (fwd α j ξ))
theorem continuousOn_dd_fwd (j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    ContinuousOn (fun ξ => dd 𝔭 (fwd α j ξ)) (closedBall 0 1)
theorem Ffun_sub_circleAverage_eq (j : ℕ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r =
      Real.circleAverage (poissonKernel 0 z • fun ξ => dd (fwd α j z) (fwd α j ξ)) 0 r
theorem exp_neg_mul_dd_le_Ffun_sub (j : ℕ) {r : ℝ} (hr : r ≤ 1) {z w : ℂ} (hz : ‖z‖ < r)
    (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) * dd (fwd α j z) (fwd α j w) ≤
      Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r
```
Прямой отклик: `d(u_j) − d(𝔭, u_j)` гармонична; `F_j(z) − ∫F_j dω_z = ∫ d(u_j(z), u_j) dω_z`;
приращение не меньше `e^{−2β(z/r, w/r)} d(u_j(z), u_j(w))` для любого полюса `w`.

```lean
theorem harmonicOnNhd_dH_sub_dd_bwd (N j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    HarmonicOnNhd (fun ξ => dH (bwd α N j ξ) - dd 𝔭 (bwd α N j ξ)) (closedBall 0 1)
theorem dd_bwd_eq (N j : ℕ) (𝔭 : ℂ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    dd 𝔭 (bwd α N j ξ) =
      ‖Ups (-conj (bwd α N j ξ))‖ ^ 2 - (dH (bwd α N j ξ) - dd 𝔭 (bwd α N j ξ))
theorem continuousOn_dd_bwd (N j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    ContinuousOn (fun ξ => dd 𝔭 (bwd α N j ξ)) (closedBall 0 1)
theorem circleAverage_sub_Rfun_eq (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z =
      Real.circleAverage
        (poissonKernel 0 z • fun ξ => dd (bwd α N j z) (bwd α N j ξ)) 0 r
theorem exp_neg_mul_dd_le_sub_Rfun (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {z w : ℂ} (hz : ‖z‖ < r)
    (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) * dd (bwd α N j z) (bwd α N j w) ≤
      Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z
```
То же для обратного отклика и `R_j`.

## `NarrowCountGeom.lean` — Гарнак для полюсов

```lean
theorem exp_two_mul_le_sinh_sq (x : ℝ) : Real.exp (2 * x) ≤ 4 * Real.sinh x ^ 2 + 2
theorem Arc.next_radius_eq (J : Arc) : (1 : ℝ) - ((2 : ℝ) ^ (J.gen + 1))⁻¹ = 1 - J.len / 2
theorem Arc.norm_sub_center_le_of_le {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone) :
    ‖z - K.center‖ ≤ (1 + Real.pi) * K.len
theorem Arc.exp_two_mul_hdist_div_le {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone)
    {r : ℝ} (hr : r = 1 - J.len / 2) :
    Real.exp (2 * hdist (z / r) (K.center / r)) ≤ 400 * (K.len / J.len)
theorem Arc.le_exp_neg_two_mul_hdist_div {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone)
    {r : ℝ} (hr : r = 1 - J.len / 2) :
    J.len / (400 * K.len) ≤ Real.exp (-(2 * hdist (z / r) (K.center / r)))
```
Следующий радиус цепи; расстояние от точки `Γ_J` до центра дуги над `J`; константа Гарнака
`400 |K|/|J|` для полюсов `z/r`, `z_K/r` (`z ∈ Γ_J`, `J ≤ K`, `r = 1 − |J|/2`).

**[hα]**:

```lean
theorem obs_gain_fwd (j : ℕ) {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone) :
    J.len / (400 * K.len) * dd (fwd α j z) (fwd α j K.center) ≤
      Ffun α j z - stepAvg J.gen (Ffun α j) z
theorem obs_gain_bwd (N j : ℕ) {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone) :
    J.len / (400 * K.len) * dd (bwd α N j z) (bwd α N j K.center) ≤
      stepAvg J.gen (Rfun α N j) z - Rfun α N j z
```
Одно наблюдение для точки `z ∈ Γ_J` и любой дуги `K ≥ J` (в том числе `K = J`).

## `NarrowCountObs.lean` — активные разрезы и (10.3)

```lean
def obsGain (l : ℕ) (σ : ℝ) : ℝ := (2⁻¹ : ℝ) ^ l * σ / 102400
theorem obsGain_pos (l : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < obsGain l σ
def NarrowActive (α : ℕ → ℂ) (σ : ℝ) (l b : ℕ) (J : Arc) : Prop :=
  dH (fwd α b (J.anc l).center) < σ / 4 ∧ σ ≤ dH (fwd α b J.center)
```
Выигрыш `a = c₂ 2^{−l} σ`; разрез `b` активен на `J` (предок — `J.anc l`).

```lean
theorem one_le_gen_of_dH_fwd_pos {α : ℕ → ℂ} {b : ℕ} {J : Arc}
    (h : 0 < dH (fwd α b J.center)) : 1 ≤ J.gen
theorem Arc.anc_len_le (J : Arc) (l : ℕ) : (J.anc l).len ≤ 2 ^ l * J.len
theorem Arc.inv_two_pow_le_len_div (J : Arc) (l : ℕ) :
    (2⁻¹ : ℝ) ^ l / 400 ≤ J.len / (400 * (J.anc l).len)
theorem dd_ge_or_dd_ge {p q₁ q₂ : ℂ} (hp : ‖p‖ < 1) (hq₁ : ‖q₁‖ < 1) (hq₂ : ‖q₂‖ < 1) {σ : ℝ}
    (hσ : 0 ≤ σ) (h : Psi σ / 8 ≤ hdist q₁ q₂) : σ / 256 ≤ dd p q₁ ∨ σ / 256 ≤ dd p q₂
theorem two_mul_rr_le {σ : ℝ} (hσ : 0 ≤ σ) : 2 * rr ((2⁻¹ : ℝ) ^ 10 * σ) ≤ Psi σ / 16
```
Положительная высота в центре — дуга не корень; длина предка; выбор `K ∈ {U, J}` по (2.8);
`2 𝔯(δσ) ≤ Ψ(σ)/16` при `δ = 2^{−10}`.

В `namespace NarrowActive`, неявные `{σ : ℝ} {l b : ℕ} {J : Arc}`; все, кроме `one_le_gen`, —
**[hα]** (вызов `h.gain_fwd hα hσ hz`):

```lean
theorem NarrowActive.one_le_gen (hσ : 0 < σ) (h : NarrowActive α σ l b J) : 1 ≤ J.gen
theorem NarrowActive.hdist_fwd_ge (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J) :
    3 / 16 * Psi σ ≤ hdist (fwd α b (J.anc l).center) (fwd α b J.center)
theorem NarrowActive.hdist_bwd_ge {N : ℕ} (hb : b ≤ N) (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J)
    (hDU : Dmis α N b (J.anc l).center ≤ (2⁻¹ : ℝ) ^ 10 * σ)
    (hDJ : Dmis α N b J.center ≤ (2⁻¹ : ℝ) ^ 10 * σ) :
    Psi σ / 8 ≤ hdist (bwd α N b (J.anc l).center) (bwd α N b J.center)
theorem NarrowActive.gain_fwd (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J) {z : ℂ}
    (hz : z ∈ J.cone) :
    obsGain l σ ≤ Ffun α b z - stepAvg J.gen (Ffun α b) z
theorem NarrowActive.gain_bwd {N : ℕ} (hb : b ≤ N) (hσ : 0 ≤ σ) (h : NarrowActive α σ l b J)
    (hDU : Dmis α N b (J.anc l).center ≤ (2⁻¹ : ℝ) ^ 10 * σ)
    (hDJ : Dmis α N b J.center ≤ (2⁻¹ : ℝ) ^ 10 * σ) {z : ℂ} (hz : z ∈ J.cone) :
    obsGain l σ ≤ stepAvg J.gen (Rfun α N b) z - Rfun α N b z
```
Движение обоих откликов между `z_U` и `z_J`; **формула (10.3)** для `−F_b` и `R_b`.

## `NarrowCountCut.lean` — срезка данных

Неявные `{α : ℕ → ℂ} {N j : ℕ} {r : ℝ} {z : ℂ} {B : Set UnitAddCircle}`; все **[hα]**.

```lean
theorem gainF_Ufull (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α (Ufull α N) j r z =
      Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r
theorem gainT_Ufull (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α (Ufull α N) j r z =
      Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z
```
Приращения тройки полных данных — приращения `F_j`, `R_j` (леммы, которой не было в `Packing.md`).

```lean
theorem gV_Ucut_compl_le (hB : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∉ B, height α N x ≤ c) (hz : ‖z‖ < 1) :
    gV (Ucut α N Bᶜ hB.compl) z ≤ c
theorem gainF_Ucut_ge (hB : MeasurableSet B) {c a : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∉ B, height α N x ≤ c) (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r)
    (hgain : a ≤ Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r) :
    a / 2 - c ≤ gainF α (Ucut α N B hB) j r z
theorem gainT_Ucut_ge (hB : MeasurableSet B) {c a : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∉ B, height α N x ≤ c) (hj : j ≤ N) (hr : r < 1) (hz : ‖z‖ < r)
    (hgain : a ≤ Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z) :
    a / 2 - c ≤ gainT α (Ucut α N B hB) j r z
theorem setIntegral_height_le (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ B, c ≤ height α N x) {p : ℝ} (hp : 1 ≤ p) :
    ∫ x in B, height α N x ∂mT ≤ c ^ (1 - p) * Ep p α N
theorem gV_Ucut_zero_le (hB : MeasurableSet B) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ B, c ≤ height α N x) {p : ℝ} (hp : 1 ≤ p) :
    gV (Ucut α N B hB) 0 ≤ c ^ (1 - p) * Ep p α N
```
`𝗀_W ≤ c`; `Q(V) ≥ Q(𝖴)/2 − Q(W) ≥ a/2 − c`; `𝗀_V(0) = ∫_B H_N ≤ c^{1−p} E_p`.

## `NarrowCountChain.lean` — наблюдение дуг списка вдоль цепи

Общий модуль (не зависит от леммы 10.2): годится для любого применения леммы 6.4 к спискам
пар (разрез, дуга) с `d = 0`. Неявные `{N n₁ : ℕ} {P : ℕ → Arc → Prop}
{𝓐 : UnitAddCircle → Finset (ℕ × Arc)}`.

```lean
def arcCand (N n₁ : ℕ) (P : ℕ → Arc → Prop) (n : ℕ) (θ : ℕ → ℝ) : Finset ℕ :=
  open Classical in
  if 1 ≤ n ∧ n ≤ n₁ then (Finset.range (N + 1)).filter fun b => P b (arcOf n (chainDir n θ))
  else ∅
def narrowGenList (𝓐 : UnitAddCircle → Finset (ℕ × Arc)) (x : UnitAddCircle) : Finset (ℕ × ℕ) :=
  (𝓐 x).image fun p => (p.1, p.2.gen)
```
Кандидаты шага `n`: разрезы `b ≤ N` со свойством `P` на наблюдаемой дуге (при `1 ≤ n ≤ n₁`);
список пар (разрез, поколение).

```lean
theorem mem_arcCand {n b : ℕ} {θ : ℕ → ℝ} :
    b ∈ arcCand N n₁ P n θ ↔ (1 ≤ n ∧ n ≤ n₁) ∧ b ≤ N ∧ P b (arcOf n (chainDir n θ))
theorem arcCand_subset (N n₁ : ℕ) (P : ℕ → Arc → Prop) (n : ℕ) (θ : ℕ → ℝ) :
    arcCand N n₁ P n θ ⊆ Finset.range (N + 1)
theorem measurableSet_mem_arcCand (N n₁ : ℕ) (P : ℕ → Arc → Prop) (n j : ℕ) :
    MeasurableSet[chainFiltration n] {θ | j ∈ arcCand N n₁ P n θ}
theorem mem_narrowGenList {p : ℕ × ℕ} {x : UnitAddCircle} :
    p ∈ narrowGenList 𝓐 x ↔ ∃ J : Arc, (p.1, J) ∈ 𝓐 x ∧ J.gen = p.2
theorem mem_narrowGenList_iff (h𝓐 : BranchLists N n₁ 𝓐) {b ν : ℕ} {x : UnitAddCircle} :
    (b, ν) ∈ narrowGenList 𝓐 x ↔ (b, arcOf ν x) ∈ 𝓐 x
theorem measurableSet_mem_narrowGenList (h𝓐 : BranchLists N n₁ 𝓐) (p : ℕ × ℕ) :
    MeasurableSet {x | p ∈ narrowGenList 𝓐 x}
theorem narrowGenList_bounds (h𝓐 : BranchLists N n₁ 𝓐) (x : UnitAddCircle) :
    ∀ p ∈ narrowGenList 𝓐 x, p.1 ≤ N ∧ p.2 + 0 ≤ n₁
theorem card_narrowGenList (h𝓐 : BranchLists N n₁ 𝓐) (x : UnitAddCircle) :
    (narrowGenList 𝓐 x).card = (𝓐 x).card
theorem narrowGenList_separated {D : ℝ} (hsep : Separated D 𝓐) (x : UnitAddCircle) :
    ∀ p ∈ narrowGenList 𝓐 x, ∀ p' ∈ narrowGenList 𝓐 x, p ≠ p' →
      D * 2 ^ 0 * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|
```
Гипотезы `hcN`, `hcm`, `h𝓛m`, `h𝓛`, `hsep` леммы `selection_caseII` (при `d = 0`).

```lean
theorem chainConst_mul_measure_narrowGenList_le (h𝓐 : BranchLists N n₁ 𝓐)
    (hP : ∀ x, ∀ p ∈ 𝓐 x, P p.1 p.2 ∧ 1 ≤ p.2.gen) (p : ℕ × ℕ) :
    ENNReal.ofReal chainConst * mT {x | p ∈ narrowGenList 𝓐 x} ≤
      chainMeasure (n₁ + 1)
        {θ | p ∈ narrowGenList 𝓐 (chainEnd (n₁ + 1) θ) ∧ p.1 ∈ arcCand N n₁ P (p.2 + 0) θ}
```
Гипотеза наблюдения `hobs` с `η = chainConst`, `d = 0`: (5.9) для каждой дуги поколения пары.

## `NarrowCountActive.lean` — активные пары

```lean
def highSet (α : ℕ → ℂ) (N : ℕ) (a : ℝ) : Set UnitAddCircle := {x | a / 4 ≤ height α N x}
theorem measurableSet_highSet (hα : ∀ j, ‖α j‖ < 1) (N : ℕ) (a : ℝ) :
    MeasurableSet (highSet α N a)
theorem gfun_le_exp_mul_of_mem_cone (hα : ∀ j, ‖α j‖ < 1) (N : ℕ) {J : Arc} {z : ℂ}
    (hz : z ∈ J.cone) : gfun α N z ≤ Real.exp (2 * rho0) * gfun α N J.center
theorem le_ofReal_inv_mul_of_ofReal_mul_le {η B : ℝ} (hη : 0 < η) {X : ℝ≥0∞}
    (h : ENNReal.ofReal η * X ≤ ENNReal.ofReal B) : X ≤ ENNReal.ofReal (η⁻¹ * B)
```
Множество срезки `{H_N ≥ a/4}`; Гарнак (5.3) на `Γ_J`; деление на `η` в `ℝ≥0∞`.

**[hα]**:

```lean
theorem narrow_candidate {σ : ℝ} (hσ : 0 < σ) {𝒯 : Finset Arc}
    (h𝒯 : CappedTree α N ((2⁻¹ : ℝ) ^ 10) σ 𝒯) {l k b : ℕ} {J : Arc} (hb : b ≤ N)
    (hJ : J ∈ 𝒯) (hact : NarrowActive α σ l b J)
    (hsmall : Real.exp (-(k : ℝ)) * (Real.exp (2 * rho0) * σ ^ 2) ≤ obsGain l σ / 8)
    {z : ℂ} (hz : z ∈ J.cone) :
    let V := Ucut α N (highSet α N (obsGain l σ)) (measurableSet_highSet hα N _)
    Real.exp (-(k : ℝ)) * gV V z ≤ obsGain l σ / 8 ∧
      2 * (obsGain l σ / 8) ≤ fV α V b z - stepAvg J.gen (fV α V b) z ∧
      2 * (obsGain l σ / 8) ≤ stepAvg J.gen (tV α V b) z - tV α V b z
```
Гипотезы случая (II) леммы 6.4 у кандидата (`κ = a/8`).

```lean
theorem narrow_active_count {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) {𝒯 : Finset Arc}
    (h𝒯 : CappedTree α N ((2⁻¹ : ℝ) ^ 10) σ 𝒯) {n₁ : ℕ}
    {𝓐 : UnitAddCircle → Finset (ℕ × Arc)} (h𝓐 : BranchLists N n₁ 𝓐) {l k : ℕ} (hk : 1 ≤ k)
    (hact : ∀ x, ∀ q ∈ 𝓐 x, q.2 ∈ 𝒯 ∧ NarrowActive α σ l q.1 q.2)
    (hsep : Separated θ 𝓐)
    (hsmall : Real.exp (-(k : ℝ)) * (Real.exp (2 * rho0) * σ ^ 2) ≤ obsGain l σ / 8)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ((𝓐 x).card : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (chainConst⁻¹ * (2 * (1 + 12 * k / θ) *
        ((obsGain l σ / 4) ^ (1 - p) * Ep p α N / (obsGain l σ / 8))))
```
Подсчёт активных пар при произвольных `l`, `k ≥ 1`, удовлетворяющих (10.4).

## `NarrowCountCoarse.lean` — грубые пары

Неявные `{α : ℕ → ℂ} {N n₁ : ℕ} {𝓐 : UnitAddCircle → Finset (ℕ × Arc)}`.

```lean
def ancList (l : ℕ) (𝓐 : UnitAddCircle → Finset (ℕ × Arc)) (x : UnitAddCircle) :
    Finset (ℕ × Arc) :=
  (𝓐 x).image fun q => (q.1, q.2.anc l)
theorem branchLists_ancList (h𝓐 : BranchLists N n₁ 𝓐) (l : ℕ) :
    BranchLists N n₁ (ancList l 𝓐)
theorem Separated.fst_ne {D : ℝ} (hD : 0 ≤ D) (hsep : Separated D 𝓐) {x : UnitAddCircle}
    {q q' : ℕ × Arc} (hq : q ∈ 𝓐 x) (hq' : q' ∈ 𝓐 x) (hne : q ≠ q') : q.1 ≠ q'.1
theorem card_ancList {D : ℝ} (hD : 0 ≤ D) (hsep : Separated D 𝓐) (l : ℕ)
    (x : UnitAddCircle) : (ancList l 𝓐 x).card = (𝓐 x).card
theorem separated_ancList {θ D : ℝ} (hsep : Separated θ 𝓐) {l : ℕ} (hD : D ≤ θ * 2 ^ l)
    (hgen : ∀ x, ∀ q ∈ 𝓐 x, l ≤ q.2.gen) : Separated D (ancList l 𝓐)
```
Замена дуги предком: списки остаются `BranchLists`, число пар не меняется, разделение растёт в
`2^l` раз.

```lean
theorem narrow_coarse_count {p C₆ C' : ℝ} (h : CoarseCount p C₆ C')
    (hα : ∀ j, ‖α j‖ < 1) {σ θ : ℝ} (hσ : 1 ≤ σ) (hθ : 0 < θ) {𝒯 : Finset Arc}
    (h𝒯 : CappedTree α N ((2⁻¹ : ℝ) ^ 10) σ 𝒯) (h𝓐 : BranchLists N n₁ 𝓐) {l : ℕ}
    (hmem : ∀ x, ∀ q ∈ 𝓐 x, q.2 ∈ 𝒯 ∧ σ / 4 ≤ dH (fwd α q.1 (q.2.anc l).center))
    (hsep : Separated θ 𝓐) (hl : C₆ * (1 + Real.log σ) ≤ θ * 2 ^ l) :
    ∫⁻ x, ((𝓐 x).card : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (C' * σ ^ (-p) * (1 + σ ^ 2) ^ (2 * p + 3) * Ep p α N)
```
Подсчёт грубых пар леммой 10.1.

## `NarrowCountParams.lean` — константы

```lean
def narrowC0 (C₆ : ℝ) : ℝ := max 80 (C₆ / 1024)
def narrowConst (p C' : ℝ) : ℝ := C' + 52 * chainConst⁻¹ * (838860800 : ℝ) ^ p
theorem narrowC0_ge (C₆ : ℝ) : 80 ≤ narrowC0 C₆
theorem narrowC0_pos (C₆ : ℝ) : 0 < narrowC0 C₆
theorem narrowConst_pos {p C' : ℝ} (hC' : 0 < C') : 0 < narrowConst p C'
theorem exp_two_mul_rho0_le : Real.exp (2 * rho0) ≤ 64
theorem exists_two_pow_between {x : ℝ} (hx : 1 ≤ x) : ∃ l : ℕ, x ≤ 2 ^ l ∧ (2 : ℝ) ^ l ≤ 2 * x
```
Константы `C_{0,p}` и `C`; `e^{2ϱ₀} ≤ 64`; выбор `l`.

Неявные `{C₀ σ θ : ℝ}`:

```lean
theorem le_narrowK (C₀ σ θ : ℝ) :
    C₀ * (1 + Real.log σ + Real.log (1 / θ)) ≤ narrowK C₀ σ θ
theorem log_one_div_nonneg (hθ : 0 < θ) (hθ1 : θ ≤ 1) : 0 ≤ Real.log (1 / θ)
theorem narrowK_ge (hC₀ : 0 ≤ C₀) (hσ : 1 ≤ σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    C₀ ≤ narrowK C₀ σ θ
theorem div_le_exp_narrowK (hC₀ : 4 ≤ C₀) (hσ : 1 ≤ σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    σ / θ ≤ Real.exp ((narrowK C₀ σ θ : ℝ) / 4)
theorem narrowK_sep {C₆ : ℝ} (hC₀ : 0 ≤ C₀) (hC₆ : C₆ / 1024 ≤ C₀) (hσ : 1 ≤ σ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {l : ℕ} (hl : 1024 * (narrowK C₀ σ θ : ℝ) / θ ≤ 2 ^ l) :
    C₆ * (1 + Real.log σ) ≤ θ * 2 ^ l
```
`k ≥ C₀`, `σ/θ ≤ e^{k/4}`, разделение грубых пар.

```lean
theorem narrow_small {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) {k l : ℕ} (hk : (80 : ℝ) ≤ k)
    (hkσ : σ / θ ≤ Real.exp ((k : ℝ) / 4)) (hl : (2 : ℝ) ^ l ≤ 2048 * k / θ) :
    Real.exp (-(k : ℝ)) * (Real.exp (2 * rho0) * σ ^ 2) ≤ obsGain l σ / 8
theorem narrow_active_bound {σ θ p : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hp : 1 ≤ p)
    {k l : ℕ} (hk : 1 ≤ k) (hl : (2 : ℝ) ^ l ≤ 2048 * k / θ) {E : ℝ} (hE : 0 ≤ E) :
    chainConst⁻¹ * (2 * (1 + 12 * k / θ) *
        ((obsGain l σ / 4) ^ (1 - p) * E / (obsGain l σ / 8))) ≤
      52 * chainConst⁻¹ * (838860800 : ℝ) ^ p * σ ^ (-p) * ((k : ℝ) / θ) ^ (p + 1) * E
```
**Условие (10.4)** и оценка правой части леммы 6.4 (II) через `σ^{−p} (k/θ)^{p+1} E_p`.

## Замечания для следующих модулей

- `StrongCarleson/Assembly.lean` ожидает ровно заключение `narrowCount_of`.
- `NarrowCountChain` можно использовать в лемме 6.6 и других применениях леммы 6.4 к спискам
  `BranchLists` при `d = 0`: достаточно задать свойство `P b J` и проверить гипотезу `hII` в
  точках `Γ_J` наблюдаемой дуги (`chainPt_mem_cone_iff` + `mem_arcOf_set`).
- Для `d > 0` (кандидаты на шаге `ν + d` по дуге-предку) модуль не обобщён.
