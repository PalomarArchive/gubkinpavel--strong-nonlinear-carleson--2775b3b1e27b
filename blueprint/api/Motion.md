# API: движение откликов (раздел 7)

Модули `StrongCarleson/Propagation.lean` (лемма 7.1 и формула (7.2)) и `StrongCarleson/Motion.lean`
(лемма 7.2). Пространство имён `StrongCarleson`. Импорты: `Propagation ← Entropy, HyperbolicRr`;
`Motion ← EntropyHarmonic, HyperbolicRr, TestDefs, DyadicArcs, HarnackBall`.
В сигнатурах, где встречается `α`, действует `variable {α : ℕ → ℂ}`; у теорем, помеченных
**[hα]**, первый явный аргумент — `(hα : ∀ j, ‖α j‖ < 1)`. `HarmonicOnNhd` —
`InnerProductSpace.HarmonicOnNhd`, `ball` — `Metric.ball`.
Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

Обозначения: `𝘅_i = hdist (fwd α i z) (fwd α i w)`, `𝘆_i = hdist (bwd α N i z) (bwd α N i w)`.

## `StrongCarleson/Propagation.lean`

```lean
theorem exp_neg_le_of_dH_le {q : ℂ} {H : ℝ} (hq : ‖q‖ < 1) (h : dH q ≤ H) :
    Real.exp (-H) ≤ 1 - ‖q‖ ^ 2
```
Оценка высоты `d(q) ≤ H` даёт `e^{-H} ≤ 1 - |q|²`.

```lean
theorem hdist_mul_right_le {z w v : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ < 1) :
    hdist (z * v) (w * v) ≤ ‖z - w‖ * ‖v‖ / (1 - ‖v‖ ^ 2)
```
Цена замены множителя по (2.2): `β(zv,wv) ≤ sinh β(zv,wv) ≤ |z-w||v|/(1-|v|²)`.

```lean
theorem hdist_mul_right_le_cost {z w v : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {A H : ℝ}
    (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖)) (hv2 : ‖v‖ ^ 2 ≤ 2 * H)
    (hv1 : Real.exp (-H) / 2 ≤ 1 - ‖v‖ ^ 2) :
    hdist (z * v) (w * v) ≤ 2 * Real.sqrt 2 * A * (1 - ‖w‖) * Real.sqrt H * Real.exp H
```
Та же цена при `|v|² ≤ 2H`, `1 - |v|² ≥ e^{-H}/2`: не больше `2√2·A·y·√H·e^H`.

```lean
theorem half_le_norm_sq_of_le_exp {w : ℂ} {H : ℝ} (hH : 0 < H)
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) : 1 / 2 ≤ ‖w‖ ^ 2
```
Из гипотезы леммы 7.1 следует `|w|² ≥ 1/2`.

```lean
theorem one_sub_exp_neg_le (H : ℝ) : 1 - Real.exp (-H) ≤ H
```
`1 - e^{-H} ≤ H`.

```lean
theorem vfwd_bounds {i : ℕ} {w : ℂ} (hw : ‖w‖ < 1) {H : ℝ} (hH : 0 < H)
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hu : dH (fwd α (i + 1) w) ≤ H) :
    ‖vfwd α i w‖ ^ 2 ≤ 2 * H ∧ Real.exp (-H) / 2 ≤ 1 - ‖vfwd α i w‖ ^ 2
```
**[hα]** Оценки множителя `v = v_i(w)` из доказательства леммы 7.1.

```lean
theorem bwd_bounds {N i : ℕ} {w : ℂ} (hw : ‖w‖ < 1) {H : ℝ} (hH : 0 < H)
    (hs : dH (bwd α N (i + 1) w) ≤ H) :
    ‖bwd α N (i + 1) w‖ ^ 2 ≤ 2 * H ∧ Real.exp (-H) / 2 ≤ 1 - ‖bwd α N (i + 1) w‖ ^ 2
```
**[hα]** Оценки множителя `v = s_{i+1}(w)` из доказательства леммы 7.1.

```lean
theorem propagation_fwd_step {i : ℕ} {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) {A H : ℝ}
    (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hu : dH (fwd α (i + 1) w) ≤ H) :
    hdist (fwd α (i + 1) z) (fwd α (i + 1) w) ≤ hdist (fwd α i z) (fwd α i w) +
      2 * Real.sqrt 2 * A * (1 - ‖w‖) * Real.sqrt H * Real.exp H
```
**[hα]** Лемма 7.1, один шаг вперёд: `𝘅_{i+1} ≤ 𝘅_i + 2√2·A·y·√H·e^H`.

```lean
theorem propagation_bwd_step {N i : ℕ} (hi : i < N) {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hs : dH (bwd α N (i + 1) w) ≤ H) :
    hdist (bwd α N i z) (bwd α N i w) ≤ hdist (bwd α N (i + 1) z) (bwd α N (i + 1) w) +
      2 * Real.sqrt 2 * A * (1 - ‖w‖) * Real.sqrt H * Real.exp H
```
**[hα]** Лемма 7.1, один шаг назад: `𝘆_i ≤ 𝘆_{i+1} + 2√2·A·y·√H·e^H` (гипотеза `1 - |w|² ≤ e^{-H}/2` не нужна).

```lean
theorem propagation_fwd {a b : ℕ} (hab : a ≤ b) {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2)
    (hu : ∀ i, a ≤ i → i < b → dH (fwd α (i + 1) w) ≤ H) :
    hdist (fwd α b z) (fwd α b w) ≤ hdist (fwd α a z) (fwd α a w) +
      2 * Real.sqrt 2 * A * (b - a) * (1 - ‖w‖) * Real.sqrt H * Real.exp H
```
**[hα]** Лемма 7.1, первая половина (7.1): `𝘅_b ≤ 𝘅_a + ϖ`. Здесь `(b - a)` — `((b : ℝ) - (a : ℝ))`.

```lean
theorem propagation_bwd {N a b : ℕ} (hab : a ≤ b) {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hb : b ≤ N)
    (hs : ∀ i, a ≤ i → i < b → dH (bwd α N (i + 1) w) ≤ H) :
    hdist (bwd α N a z) (bwd α N a w) ≤ hdist (bwd α N b z) (bwd α N b w) +
      2 * Real.sqrt 2 * A * (b - a) * (1 - ‖w‖) * Real.sqrt H * Real.exp H
```
**[hα]** Лемма 7.1, вторая половина (7.1): `𝘆_a ≤ 𝘆_b + ϖ`. Гипотеза `hwH` оставлена для
единообразия с `propagation_fwd`, в доказательстве не используется.

```lean
theorem abs_hdist_fwd_sub_hdist_bwd {N i : ℕ} (hi : i ≤ N) {z w : ℂ} (hz : ‖z‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) :
    |hdist (fwd α i z) (fwd α i w) - hdist (bwd α N i z) (bwd α N i w)| ≤
      rr (Dmis α N i z) + rr (Dmis α N i w)
```
**[hα]** Формула (7.2): `|𝘅_i − 𝘆_i| ≤ 𝔯(𝒟_i(z)) + 𝔯(𝒟_i(w))`.

## `StrongCarleson/Motion.lean`

Леммы о центре дуги названы с суффиксом `'`, чтобы не конфликтовать с будущими леммами
модулей `Dyadic*` (в `DyadicArcs.lean` на момент написания их нет).

```lean
theorem Arc.norm_center' (J : Arc) : ‖J.center‖ = 1 - J.len
```
`|z_J| = 1 − |J|`.

```lean
theorem Arc.norm_center_lt_one' (J : Arc) : ‖J.center‖ < 1
```
Центр дуги лежит в открытом круге.

```lean
theorem Arc.center_mem_testBall' {ϱ : ℝ} (hϱ : 0 ≤ ϱ) (J : Arc) : J.center ∈ testBall ϱ J
```
Центр дуги лежит в шаре `𝔹_J`.

```lean
theorem mem_testBall_of_hdist_le' {ϱ : ℝ} {J : Arc} {z : ℂ} (hz : ‖z‖ < 1)
    (hzJ : hdist z J.center ≤ ϱ) : z ∈ testBall ϱ J
```
Точка на расстоянии `≤ ϱ` от `z_J` лежит в `𝔹_J`.

```lean
theorem hdist_add_hdist_le_of_dd_add_dd_le {p p' v v' : ℂ} (hp : ‖p‖ < 1) (hp' : ‖p'‖ < 1)
    (hv : ‖v‖ < 1) (hv' : ‖v'‖ < 1) {K q : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q)
    (h : dd p p' + dd v v' ≤ K * q) : hdist p p' + hdist v v' ≤ 2 * K * Psi q
```
Переход от `d` к `β`: `β = 𝔯(d)`, `𝔯(Kq) ≤ Ψ(Kq) ≤ K·Ψ(q)` при `K ≥ 1`.

```lean
theorem one_le_harnackConst {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : 1 ≤ harnackConst ϱ
```
`𝖧_ϱ ≥ 1` при `ϱ ≥ 0` (`harnackConst` определена в `HarnackBall.lean`).

```lean
def motionFn (α : ℕ → ℂ) (N j : ℕ) (q : ℝ) (J : Arc) (ξ : ℂ) : ℝ :=
  dd (fwd α j J.center) (fwd α j ξ) + dd (bwd α N j J.center) (bwd α N j ξ) - Dmis α N j ξ + q
```
Функция `𝔟(ξ) = d(𝔭, u_j(ξ)) + d(𝔳, s_j(ξ)) − 𝒟_j(ξ) + q` из доказательства леммы 7.2,
`𝔭 = u_j(z_J)`, `𝔳 = s_j(z_J)`.

```lean
theorem motionFn_center (N j : ℕ) (q : ℝ) (J : Arc) :
    motionFn α N j q J J.center = q - Dmis α N j J.center
```
`𝔟(z_J) = q − 𝒟_j(z_J)` (без гипотез).

```lean
theorem harmonicOnNhd_motionFn {N j : ℕ} (hj : j ≤ N) (q : ℝ) (J : Arc) :
    HarmonicOnNhd (motionFn α N j q J) (ball 0 1)
```
**[hα]** `𝔟` гармонична в открытом единичном круге (по (4.4)).

```lean
theorem motionFn_center_le {N j : ℕ} (hj : j ≤ N) (q : ℝ) (J : Arc) :
    motionFn α N j q J J.center ≤ q
```
**[hα]** `𝔟(z_J) ≤ q`.

```lean
theorem dd_add_dd_le_motionFn {N j : ℕ} {ϱ q : ℝ} {J : Arc} (hpass : Passes α N ϱ q j J)
    {ξ : ℂ} (hξ : ξ ∈ testBall ϱ J) :
    dd (fwd α j J.center) (fwd α j ξ) + dd (bwd α N j J.center) (bwd α N j ξ) ≤
      motionFn α N j q J ξ
```
На `𝔹_J` при пройденном тесте `𝔟 ≥ d(𝔭,u_j) + d(𝔳,s_j)` (без `hα`).

```lean
theorem motionFn_nonneg {N j : ℕ} {ϱ q : ℝ} {J : Arc} (hpass : Passes α N ϱ q j J)
    {ξ : ℂ} (hξ : ξ ∈ testBall ϱ J) : 0 ≤ motionFn α N j q J ξ
```
**[hα]** На `𝔹_J` при пройденном тесте `𝔟 ≥ 0`.

```lean
theorem motion_dd {N j : ℕ} (hj : j ≤ N) {ϱ q : ℝ} (hϱ : 0 ≤ ϱ) {J : Arc}
    (hpass : Passes α N ϱ q j J) {z : ℂ} (hz : ‖z‖ < 1) (hzJ : hdist z J.center ≤ ϱ) :
    dd (fwd α j J.center) (fwd α j z) + dd (bwd α N j J.center) (bwd α N j z) ≤
      harnackConst ϱ * q
```
**[hα]** Лемма 7.2, оценка для `d`: `d(u_j(z_J),u_j(z)) + d(s_j(z_J),s_j(z)) ≤ 𝖧_ϱ·q`
(гипотеза `0 ≤ q` не нужна).

```lean
theorem motion {N j : ℕ} (hj : j ≤ N) {ϱ q : ℝ} (hϱ : 0 ≤ ϱ) (hq : 0 ≤ q) {J : Arc}
    (hpass : Passes α N ϱ q j J) {z : ℂ} (hz : ‖z‖ < 1) (hzJ : hdist z J.center ≤ ϱ) :
    hdist (fwd α j z) (fwd α j J.center) + hdist (bwd α N j z) (bwd α N j J.center) ≤
      2 * harnackConst ϱ * Psi q
```
**[hα]** Лемма 7.2, неравенство (7.3) с `C'_ϱ = 2𝖧_ϱ`.

## Чего здесь нет

Последняя фраза леммы 7.2 («в частности для `z ∈ Γ_J` и `z = z_{J⁻}` при `ϱ ≥ ϱ₀`») не
оформлена отдельно: она получается из `motion` и оценки (5.1) `β(z, z_J) ≤ ϱ₀` для этих точек,
которая относится к модулям `Dyadic*`.
