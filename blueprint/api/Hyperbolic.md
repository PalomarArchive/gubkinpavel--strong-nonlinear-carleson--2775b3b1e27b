# API: гиперболическая геометрия круга (раздел 2)

Модули `StrongCarleson/Hyperbolic.lean`, `HyperbolicDist.lean`, `HyperbolicRr.lean`, `SchwarzPick.lean`.
Пространство имён `StrongCarleson`; в сигнатурах `conj` — `starRingEnd ℂ` (`open ComplexConjugate`),
в `SchwarzPick.lean` `ball` — `Metric.ball`. Определения `dH`, `dd`, `pdist`, `hdist`, `mob`, `rr`, `Psi`
и леммы (2.4), (2.5) — в `StrongCarleson/HypDefs.lean` (не менялся). Новых определений нет.
Цепочка импортов: `HypDefs ← Hyperbolic ← HyperbolicDist ← HyperbolicRr`, `HyperbolicDist ← SchwarzPick`.
Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

## `StrongCarleson/Hyperbolic.lean` — пункты 1–3, 7: тождества для `pdist`, `dd`, `hdist`, `dH`, `mob`

```lean
theorem one_sub_norm_sq_pos {p : ℂ} (hp : ‖p‖ < 1) : 0 < 1 - ‖p‖ ^ 2
```
`1 - ‖p‖² > 0` в открытом круге.

```lean
theorem norm_one_sub_conj_mul_pos {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    0 < ‖1 - conj p * q‖
```
`‖1 - p̄q‖ > 0` в открытом круге.

```lean
theorem norm_one_sub_conj_mul_comm (p q : ℂ) : ‖1 - conj p * q‖ = ‖1 - conj q * p‖
```
Симметрия `‖1 - p̄q‖ = ‖1 - q̄p‖`.

```lean
theorem pdist_nonneg (p q : ℂ) : 0 ≤ pdist p q
```
Неотрицательность `pdist` (без гипотез).

```lean
theorem pdist_comm (p q : ℂ) : pdist p q = pdist q p
```
Симметрия `pdist` (без гипотез).

```lean
theorem pdist_self (p : ℂ) : pdist p p = 0
```
`pdist p p = 0` (simp).

```lean
theorem pdist_zero_left (q : ℂ) : pdist 0 q = ‖q‖
```
`pdist 0 q = ‖q‖`.

```lean
theorem pdist_eq_norm_mob (p q : ℂ) : pdist p q = ‖mob (-p) q‖
```
`pdist p q = |φ_{-p}(q)|`.

```lean
theorem one_sub_pdist_sq {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    1 - pdist p q ^ 2 = (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) / ‖1 - conj p * q‖ ^ 2
```
Consequence of (2.4): `1 - ρ(p,q)² = (1 - |p|²)(1 - |q|²) / |1 - conj p * q|²`.

```lean
theorem one_sub_pdist_sq_pos {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    0 < 1 - pdist p q ^ 2
```
`1 - pdist² > 0` в открытом круге.

```lean
theorem pdist_lt_one {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : pdist p q < 1
```
The pseudo-hyperbolic distance between two points of the open disk is less than `1`.

```lean
theorem pdist_mem_Ioo {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist p q ∈ Set.Ioo (-1 : ℝ) 1
```
`pdist p q ∈ (-1,1)` — форма для лемм `Real.artanh`.

```lean
theorem dH_zero : dH 0 = 0
```
`dH 0 = 0` (simp).

```lean
theorem dH_nonneg {q : ℂ} (hq : ‖q‖ < 1) : 0 ≤ dH q
```
`d(q) ≥ 0`.

```lean
theorem dd_zero_left (q : ℂ) : dd 0 q = dH q
```
`d(0,q) = d(q)`.

```lean
theorem dd_comm (p q : ℂ) : dd p q = dd q p
```
Симметрия `d(p,q)` (без гипотез).

```lean
theorem dd_self (p : ℂ) : dd p p = 0
```
`d(p,p) = 0` (без гипотез, simp).

```lean
theorem dd_eq_neg_log {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd p q = -Real.log (1 - pdist p q ^ 2)
```
`d(p,q) = -log (1 - ρ(p,q)²)`: formula (2.1) agrees with the definition of `d(p,q)`.

```lean
theorem dd_eq_two_log_cosh {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd p q = 2 * Real.log (Real.cosh (hdist p q))
```
`d(p,q) = 2 log cosh β(p,q)`: formula (2.1) agrees with the definition of `d(p,q)`.

```lean
theorem dd_nonneg {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : 0 ≤ dd p q
```
`d(p,q) ≥ 0`.

```lean
theorem hdist_comm (p q : ℂ) : hdist p q = hdist q p
```
Симметрия `β` (без гипотез).

```lean
theorem hdist_self (p : ℂ) : hdist p p = 0
```
`β(p,p) = 0` (simp).

```lean
theorem hdist_nonneg (p q : ℂ) : 0 ≤ hdist p q
```
`β ≥ 0` (без гипотез).

```lean
theorem hdist_zero_left (q : ℂ) : hdist 0 q = Real.artanh ‖q‖
```
`β(0,q) = artanh |q|`.

```lean
theorem sinh_hdist {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    Real.sinh (hdist p q) = ‖p - q‖ / Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2))
```
Formula (2.2): `sinh β(p,q) = |p - q| / √((1 - |p|²)(1 - |q|²))`.

```lean
theorem mob_neg_self (a : ℂ) : mob a (-a) = 0
```
`φ_a(-a) = 0` (simp).

```lean
theorem mob_neg_left_self (a : ℂ) : mob (-a) a = 0
```
`φ_{-a}(a) = 0` (simp).

```lean
theorem mob_zero_left (v : ℂ) : mob 0 v = v
```
`φ_0 = id` (simp).

```lean
theorem mob_zero_right (a : ℂ) : mob a 0 = a
```
`φ_a(0) = a` (simp).

```lean
theorem mob_neg_mob {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) : mob (-a) (mob a v) = v
```
`φ_{-a} ∘ φ_a = id` on the disk.

```lean
theorem mob_mob_neg {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) : mob a (mob (-a) v) = v
```
`φ_a ∘ φ_{-a} = id` on the disk.

```lean
theorem dH_mob {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    dH (mob a v) - dH v = 2 * Real.log ‖1 + conj a * v‖ - Real.log (1 - ‖a‖ ^ 2)
```
Formula (2.3): `d(φ_a(v)) - d(v) = 2 log |1 + conj a * v| - log (1 - |a|²)`.

```lean
theorem dH_mul_le {z v : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ < 1) : dH (z * v) ≤ ‖z‖ ^ 2 * dH v
```
Lemma 2.1 (iii): `d(zv) ≤ |z|² d(v)` for `|z| ≤ 1`, by concavity of the logarithm.

## `StrongCarleson/HyperbolicDist.lean` — пункты 4–6: инвариантность, сжатие, неравенство треугольника

```lean
theorem ofReal_one_sub_norm_sq (a : ℂ) : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - conj a * a
```
`(1 - ‖a‖²)` как комплексное число равно `1 - ā a`.

```lean
theorem one_add_mul_conj_ne_zero {a p : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ ≤ 1) :
    1 + a * conj p ≠ 0
```
`1 + a p̄ ≠ 0`.

```lean
theorem norm_one_add_mul_conj (a p : ℂ) : ‖1 + a * conj p‖ = ‖1 + conj a * p‖
```
`‖1 + a p̄‖ = ‖1 + ā p‖`.

```lean
theorem mob_sub_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    mob a q - mob a p =
      (q - p) * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((1 + conj a * p) * (1 + conj a * q))
```
`φ_a(q) - φ_a(p) = (q - p)(1 - |a|²) / ((1 + conj a * p)(1 + conj a * q))`.

```lean
theorem one_sub_conj_mob_mul_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    1 - conj (mob a p) * mob a q =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - conj p * q) / ((1 + a * conj p) * (1 + conj a * q))
```
`1 - conj (φ_a(p)) * φ_a(q) = (1 - |a|²)(1 - conj p * q) / ((1 + a * conj p)(1 + conj a * q))`.

```lean
theorem pdist_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist (mob a p) (mob a q) = pdist p q
```
Lemma 2.1 (ii): `φ_a` preserves the pseudo-hyperbolic distance.

```lean
theorem hdist_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    hdist (mob a p) (mob a q) = hdist p q
```
Lemma 2.1 (ii): `φ_a` preserves `β`.

```lean
theorem dd_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd (mob a p) (mob a q) = dd p q
```
Lemma 2.1 (ii): `φ_a` preserves `d(·,·)`.

```lean
theorem hdist_eq_artanh_norm_mob (p q : ℂ) : hdist p q = Real.artanh ‖mob (-p) q‖
```
`β(p,q) = β(0, φ_{-p}(q)) = artanh |φ_{-p}(q)|`.

```lean
theorem pdist_neg_conj (p q : ℂ) : pdist (-conj p) (-conj q) = pdist p q
```
Lemma 2.1 (ii): the reflection `v ↦ -conj v` preserves the pseudo-hyperbolic distance.

```lean
theorem hdist_neg_conj (p q : ℂ) : hdist (-conj p) (-conj q) = hdist p q
```
Lemma 2.1 (ii): the reflection `v ↦ -conj v` preserves `β`.

```lean
theorem dH_neg_conj (p : ℂ) : dH (-conj p) = dH p
```
`d(-q̄) = d(q)` (без гипотез).

```lean
theorem dd_neg_conj (p q : ℂ) : dd (-conj p) (-conj q) = dd p q
```
Lemma 2.1 (ii): the reflection `v ↦ -conj v` preserves `d(·,·)`.

```lean
theorem pdist_mul_le {z p q : ℂ} (hz : ‖z‖ ≤ 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist (z * p) (z * q) ≤ pdist p q
```
Lemma 2.1 (ii): multiplication by `z` with `|z| ≤ 1` does not increase the pseudo-hyperbolic distance.

```lean
theorem hdist_mul_le {z p q : ℂ} (hz : ‖z‖ ≤ 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    hdist (z * p) (z * q) ≤ hdist p q
```
Lemma 2.1 (ii): `β(zp,zq) ≤ β(p,q)` for `|z| ≤ 1`.

```lean
theorem dd_le_dd_of_pdist_le {p q p' q' : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hp' : ‖p'‖ < 1)
    (hq' : ‖q'‖ < 1) (h : pdist p q ≤ pdist p' q') : dd p q ≤ dd p' q'
```
`d(·,·)` is an increasing function of the pseudo-hyperbolic distance.

```lean
theorem dd_mul_le {z p q : ℂ} (hz : ‖z‖ ≤ 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd (z * p) (z * q) ≤ dd p q
```
`d(zp,zq) ≤ d(p,q)` for `|z| ≤ 1`.

```lean
theorem artanh_le_artanh_add {x y w : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (hy0 : 0 ≤ y) (hy : y < 1)
    (hw0 : 0 ≤ w) (hw : w < 1) (h : x * (1 + y * w) ≤ y + w) :
    Real.artanh x ≤ Real.artanh y + Real.artanh w
```
Addition formula for `artanh`, as an inequality: if `x ≤ (y + w) / (1 + y w)`, then `artanh x ≤ artanh y + artanh w`.

```lean
theorem artanh_norm_le_add_hdist {v q : ℂ} (hv : ‖v‖ < 1) (hq : ‖q‖ < 1) :
    Real.artanh ‖q‖ ≤ Real.artanh ‖v‖ + hdist v q
```
The triangle inequality for `β` with base point `0`.

```lean
theorem hdist_triangle {p q v : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hv : ‖v‖ < 1) :
    hdist p q ≤ hdist p v + hdist v q
```
The triangle inequality for the hyperbolic distance `β`.

## `StrongCarleson/HyperbolicRr.lean` — функции `rr`, `Psi`, явная форма (2.8)

```lean
theorem Psi_zero : Psi 0 = 0
```
`Ψ(0) = 0` (simp).

```lean
theorem Psi_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Psi t
```
`Ψ(t) ≥ 0` при `t ≥ 0`.

```lean
theorem Psi_monotone : Monotone Psi
```
`Ψ` is increasing.

```lean
theorem Psi_le_Psi {s t : ℝ} (h : s ≤ t) : Psi s ≤ Psi t
```
Монотонность `Ψ` в прикладной форме.

```lean
theorem le_of_Psi_le {s t : ℝ} (h : Psi s ≤ Psi t) : s ≤ t
```
`Ψ` is strictly increasing: `Ψ(s) ≤ Ψ(t)` implies `s ≤ t`.

```lean
theorem Psi_mul_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Psi (c * t) ≤ max c (Real.sqrt c) * Psi t
```
`Ψ(λt) ≤ max(λ, √λ) Ψ(t)`.

```lean
theorem one_le_exp_half {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.exp (t / 2)
```
`1 ≤ e^{t/2}` при `t ≥ 0`.

```lean
theorem rr_zero : rr 0 = 0
```
`𝔯(0) = 0` (simp).

```lean
theorem rr_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rr t
```
`𝔯(t) ≥ 0` при `t ≥ 0`.

```lean
theorem rr_monotone : Monotone rr
```
`𝔯` is increasing.

```lean
theorem rr_le_rr {s t : ℝ} (h : s ≤ t) : rr s ≤ rr t
```
Монотонность `𝔯` в прикладной форме.

```lean
theorem cosh_rr {t : ℝ} (ht : 0 ≤ t) : Real.cosh (rr t) = Real.exp (t / 2)
```
`cosh 𝔯(t) = e^{t/2}` при `t ≥ 0`.

```lean
theorem two_log_cosh_rr {t : ℝ} (ht : 0 ≤ t) : 2 * Real.log (Real.cosh (rr t)) = t
```
`2 log cosh 𝔯(t) = t` for `t ≥ 0`.

```lean
theorem rr_two_log_cosh {x : ℝ} (hx : 0 ≤ x) : rr (2 * Real.log (Real.cosh x)) = x
```
`𝔯(2 log cosh x) = x` for `x ≥ 0`.

```lean
theorem hdist_eq_rr_dd {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : hdist p q = rr (dd p q)
```
`β(p,q) = 𝔯(d(p,q))`.

```lean
theorem hdist_zero_left_eq_rr {q : ℂ} (hq : ‖q‖ < 1) : hdist 0 q = rr (dH q)
```
`β(0,q) = 𝔯(d(q))`.

```lean
theorem two_log_cosh_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * Real.log (Real.cosh x) ≤ 2 * Real.log (Real.cosh y)
```
`x ↦ 2 log cosh x` is increasing on `[0,∞)`.

```lean
theorem rr_eq (t : ℝ) : rr t = t / 2 + Real.log (1 + Real.sqrt (1 - Real.exp (-t)))
```
Formula (2.6): `𝔯(t) = t/2 + log (1 + √(1 - e^{-t}))`.

```lean
theorem sqrt_one_sub_exp_neg_le_one (t : ℝ) : Real.sqrt (1 - Real.exp (-t)) ≤ 1
```
`√(1 - e^{-t}) ≤ 1`.

```lean
theorem rr_le_half_add_log_two (t : ℝ) : rr t ≤ t / 2 + Real.log 2
```
`𝔯(t) ≤ t/2 + log 2`.

```lean
theorem rr_le_half_add_sqrt (t : ℝ) : rr t ≤ t / 2 + Real.sqrt t
```
`𝔯(t) ≤ t/2 + √t`.

```lean
theorem rr_le_Psi {t : ℝ} (ht : 0 ≤ t) : rr t ≤ Psi t
```
`𝔯(t) ≤ Ψ(t)` for `t ≥ 0`.

```lean
theorem cosh_le_cosh_mul_exp (a b : ℝ) : Real.cosh a ≤ Real.cosh b * Real.exp |a - b|
```
`cosh a ≤ cosh b · e^{|a-b|}`.

```lean
theorem two_log_cosh_sub_le (a b : ℝ) :
    2 * Real.log (Real.cosh a) - 2 * Real.log (Real.cosh b) ≤ 2 * |a - b|
```
Односторонняя липшицевость `2 log cosh`.

```lean
theorem abs_two_log_cosh_sub_le (a b : ℝ) :
    |2 * Real.log (Real.cosh a) - 2 * Real.log (Real.cosh b)| ≤ 2 * |a - b|
```
`x ↦ 2 log cosh x` is `2`-Lipschitz.

```lean
theorem two_log_cosh_rr_add_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    2 * Real.log (Real.cosh (rr s + r)) ≤ s + 2 * r
```
`2 log cosh (𝔯(s) + r) ≤ s + 2r` for `s, r ≥ 0`.

```lean
theorem dH_le_of_hdist_le {u u' : ℂ} {s r : ℝ} (hu : ‖u‖ < 1) (hu' : ‖u'‖ < 1)
    (hs : dH u' ≤ s) (hr : hdist u u' ≤ r) :
    dH u ≤ 2 * Real.log (Real.cosh (rr s + r))
```
If `d(u') ≤ s` and `β(u,u') ≤ r`, then `d(u) ≤ 2 log cosh (𝔯(s) + r)`.

```lean
theorem dH_le_add_of_hdist_le {u u' : ℂ} {s r : ℝ} (hu : ‖u‖ < 1) (hu' : ‖u'‖ < 1)
    (hs : dH u' ≤ s) (hr : hdist u u' ≤ r) : dH u ≤ s + 2 * r
```
If `d(u') ≤ s` and `β(u,u') ≤ r`, then `d(u) ≤ s + 2r`.

```lean
theorem hasDerivAt_rr {s : ℝ} (hs : 0 < s) :
    HasDerivAt rr (Real.exp (s / 2) / (2 * Real.sqrt (Real.exp (s / 2) ^ 2 - 1))) s
```
Formula (2.6): `𝔯'(t) = e^{t/2} / (2 √(e^t - 1)) = 1 / (2 √(1 - e^{-t}))` for `t > 0`.

```lean
theorem rr_deriv_lower {s : ℝ} (hs : 0 < s) :
    1 / 4 + 1 / (2 * Real.sqrt s) / 2 ≤
      Real.exp (s / 2) / (2 * Real.sqrt (Real.exp (s / 2) ^ 2 - 1))
```
Inequality (2.7): `𝔯'(t) ≥ (1 + t^{-1/2}) / 4`.

```lean
theorem rr_sub_monotoneOn :
    MonotoneOn (fun s : ℝ => rr s - (s / 4 + Real.sqrt s / 2)) (Set.Ici 0)
```
The function `𝔯(s) - (s/4 + √s/2)` is increasing on `[0,∞)`: integrated form of (2.7).

```lean
theorem quarter_add_half_sqrt_le_rr {t : ℝ} (ht : 0 ≤ t) : t / 4 + Real.sqrt t / 2 ≤ rr t
```
`t/4 + √t/2 ≤ 𝔯(t)` for `t ≥ 0`.

```lean
theorem Psi_div_four_le_rr {t : ℝ} (ht : 0 ≤ t) : Psi t / 4 ≤ rr t
```
`Ψ(t)/4 ≤ 𝔯(t)` for `t ≥ 0`.

```lean
theorem rr_sub_rr_quarter {t : ℝ} (ht : 0 ≤ t) : 3 / 16 * Psi t ≤ rr t - rr (t / 4)
```
`𝔯(t) - 𝔯(t/4) ≥ 3t/16 + √t/4 ≥ (3/16) Ψ(t)` for `t ≥ 0`.

```lean
theorem dd_ge_of_hdist_ge {p q : ℂ} {c t : ℝ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hc : 0 < c)
    (hc1 : c ≤ 1) (ht : 0 ≤ t) (h : c * Psi t ≤ hdist p q) : c ^ 2 * t ≤ dd p q
```
Explicit form of (2.8): if `β(p,q) ≥ c Ψ(t)` with `0 < c ≤ 1`, then `d(p,q) ≥ c² t`.

```lean
theorem dd_le_of_hdist_le {p q : ℂ} {c t : ℝ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hc : 0 < c)
    (ht : 0 ≤ t) (h : hdist p q ≤ c * Psi t) : dd p q ≤ max (4 * c) (16 * c ^ 2) * t
```
Explicit form of (2.8): if `β(p,q) ≤ c Ψ(t)`, then `d(p,q) ≤ max(4c, 16c²) t`.

## `StrongCarleson/SchwarzPick.lean` — пункт 8: лемма Шварца–Пика

```lean
theorem differentiableOn_mob {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mob a) (ball 0 1)
```
`φ_a` is complex differentiable on the open unit disk.

```lean
theorem mapsTo_mob {a : ℂ} (ha : ‖a‖ < 1) : Set.MapsTo (mob a) (ball 0 1) (ball 0 1)
```
`φ_a` maps the open unit disk into itself.

```lean
theorem pdist_map_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : Set.MapsTo f (ball 0 1) (ball 0 1)) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist (f p) (f q) ≤ pdist p q
```
Schwarz–Pick lemma (F5) for the pseudo-hyperbolic distance.

```lean
theorem hdist_map_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : Set.MapsTo f (ball 0 1) (ball 0 1)) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    hdist (f p) (f q) ≤ hdist p q
```
Schwarz–Pick lemma (F5): an analytic self-map of the disk does not increase the hyperbolic distance.

```lean
theorem dd_map_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hm : Set.MapsTo f (ball 0 1) (ball 0 1)) {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd (f p) (f q) ≤ dd p q
```
Schwarz–Pick lemma (F5) for `d(·,·)`.
