module

public import StrongCarleson.Hyperbolic

/-!
# The hyperbolic distance: invariance, contraction and the triangle inequality

Lemma 2.1 (ii) of the manuscript (Section 2.2), proved algebraically.

* `pdist_mob`, `hdist_mob`, `dd_mob`: each `φ_a` preserves `β` and `d(·,·)`;
* `pdist_neg_conj`, `hdist_neg_conj`, `dd_neg_conj`, `dH_neg_conj`: so does the reflection
  `v ↦ -conj v`;
* `pdist_mul_le`, `hdist_mul_le`, `dd_mul_le`: `β(zp,zq) ≤ β(p,q)` for `|z| ≤ 1`;
* `hdist_triangle`: the triangle inequality for `β`.

The manuscript derives the last two statements from the hyperbolic length of paths; here they are
obtained from identity (2.4) and the addition formula for `artanh`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

namespace StrongCarleson

/-! ### Invariance under `φ_a` -/

theorem ofReal_one_sub_norm_sq (a : ℂ) : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - conj a * a := by
  push_cast
  rw [Complex.conj_mul']

theorem one_add_mul_conj_ne_zero {a p : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ ≤ 1) :
    1 + a * conj p ≠ 0 := by
  intro h
  apply one_add_conj_mul_ne_zero ha hp
  have h' := congrArg conj h
  simpa using h'

theorem norm_one_add_mul_conj (a p : ℂ) : ‖1 + a * conj p‖ = ‖1 + conj a * p‖ := by
  have h : 1 + a * conj p = conj (1 + conj a * p) := by
    simp only [map_add, map_one, map_mul, Complex.conj_conj]
  rw [h, RCLike.norm_conj]

/-- `φ_a(q) - φ_a(p) = (q - p)(1 - |a|²) / ((1 + conj a * p)(1 + conj a * q))`. -/
theorem mob_sub_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    mob a q - mob a p =
      (q - p) * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((1 + conj a * p) * (1 + conj a * q)) := by
  have h1 := one_add_conj_mul_ne_zero ha hp
  have h2 := one_add_conj_mul_ne_zero ha hq
  rw [ofReal_one_sub_norm_sq, mob, mob, div_sub_div _ _ h2 h1,
    div_eq_div_iff (mul_ne_zero h2 h1) (mul_ne_zero h1 h2)]
  ring

/-- `1 - conj (φ_a(p)) * φ_a(q)` equals
`(1 - |a|²)(1 - conj p * q) / ((1 + a * conj p)(1 + conj a * q))`. -/
theorem one_sub_conj_mob_mul_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    1 - conj (mob a p) * mob a q =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - conj p * q) / ((1 + a * conj p) * (1 + conj a * q)) := by
  have h1 := one_add_mul_conj_ne_zero ha hp
  have h2 := one_add_conj_mul_ne_zero ha hq
  have h3 : conj (mob a p) = (conj p + conj a) / (1 + a * conj p) := by
    simp only [mob, map_div₀, map_add, map_one, map_mul, Complex.conj_conj]
  rw [ofReal_one_sub_norm_sq, h3, mob, div_mul_div_comm, eq_div_iff (mul_ne_zero h1 h2), sub_mul,
    div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
  ring

/-- Lemma 2.1 (ii): `φ_a` preserves the pseudo-hyperbolic distance. -/
theorem pdist_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist (mob a p) (mob a q) = pdist p q := by
  have h1 : 0 < ‖1 + conj a * p‖ := norm_pos_iff.mpr (one_add_conj_mul_ne_zero ha hp.le)
  have h2 : 0 < ‖1 + conj a * q‖ := norm_pos_iff.mpr (one_add_conj_mul_ne_zero ha hq.le)
  have h3 := one_sub_norm_sq_pos ha
  have h4 := norm_one_sub_conj_mul_pos hp hq
  rw [pdist, pdist, mob_sub_mob ha hp.le hq.le, one_sub_conj_mob_mul_mob ha hp.le hq.le]
  simp only [norm_div, norm_mul, norm_one_add_mul_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h3]
  generalize ‖1 + conj a * p‖ = x at *
  generalize ‖1 + conj a * q‖ = y at *
  generalize ‖1 - conj p * q‖ = n at *
  generalize 1 - ‖a‖ ^ 2 = c at *
  field_simp

/-- Lemma 2.1 (ii): `φ_a` preserves `β`. -/
theorem hdist_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    hdist (mob a p) (mob a q) = hdist p q := by
  rw [hdist, hdist, pdist_mob ha hp hq]

/-- Lemma 2.1 (ii): `φ_a` preserves `d(·,·)`. -/
theorem dd_mob {a p q : ℂ} (ha : ‖a‖ < 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd (mob a p) (mob a q) = dd p q := by
  rw [dd_eq_neg_log (norm_mob_lt_one ha hp) (norm_mob_lt_one ha hq), dd_eq_neg_log hp hq,
    pdist_mob ha hp hq]

/-- `β(p,q) = β(0, φ_{-p}(q)) = artanh |φ_{-p}(q)|`. -/
theorem hdist_eq_artanh_norm_mob (p q : ℂ) : hdist p q = Real.artanh ‖mob (-p) q‖ := by
  rw [hdist, pdist_eq_norm_mob]

/-! ### Invariance under the reflection `v ↦ -conj v` -/

/-- Lemma 2.1 (ii): the reflection `v ↦ -conj v` preserves the pseudo-hyperbolic distance. -/
theorem pdist_neg_conj (p q : ℂ) : pdist (-conj p) (-conj q) = pdist p q := by
  have h : (-conj q - -conj p) / (1 - conj (-conj p) * -conj q) =
      -conj ((q - p) / (1 - conj p * q)) := by
    simp only [map_neg, map_div₀, map_sub, map_mul, map_one, Complex.conj_conj]
    ring
  rw [pdist, pdist, h, norm_neg, RCLike.norm_conj]

/-- Lemma 2.1 (ii): the reflection `v ↦ -conj v` preserves `β`. -/
theorem hdist_neg_conj (p q : ℂ) : hdist (-conj p) (-conj q) = hdist p q := by
  rw [hdist, hdist, pdist_neg_conj]

theorem dH_neg_conj (p : ℂ) : dH (-conj p) = dH p := by
  rw [dH, dH, norm_neg, RCLike.norm_conj]

/-- Lemma 2.1 (ii): the reflection `v ↦ -conj v` preserves `d(·,·)`. -/
theorem dd_neg_conj (p q : ℂ) : dd (-conj p) (-conj q) = dd p q := by
  have h : 1 - conj (-conj p) * -conj q = conj (1 - conj p * q) := by
    simp only [map_neg, map_sub, map_mul, map_one, Complex.conj_conj]
    ring
  rw [dd, dd, dH_neg_conj, dH_neg_conj, h, RCLike.norm_conj]

/-! ### Contraction under multiplication by `z`, `|z| ≤ 1` -/

/-- Lemma 2.1 (ii): multiplication by `z` with `|z| ≤ 1` does not increase the pseudo-hyperbolic
distance. -/
theorem pdist_mul_le {z p q : ℂ} (hz : ‖z‖ ≤ 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist (z * p) (z * q) ≤ pdist p q := by
  have hz0 := norm_nonneg z
  have hp0 := norm_nonneg p
  have hq0 := norm_nonneg q
  have hzp : ‖z * p‖ < 1 := by rw [norm_mul]; nlinarith
  have hzq : ‖z * q‖ < 1 := by rw [norm_mul]; nlinarith
  have hN := norm_one_sub_conj_mul_pos hp hq
  have hN' := norm_one_sub_conj_mul_pos hzp hzq
  have k1 := norm_one_sub_conj_mul_sq (z * p) (z * q)
  have k2 := norm_one_sub_conj_mul_sq p q
  have hd : ‖z * q - z * p‖ = ‖z‖ * ‖q - p‖ := by rw [← mul_sub, norm_mul]
  have hD0 := norm_nonneg (p - q)
  rw [← mul_sub, norm_mul z (p - q), norm_mul z p, norm_mul z q] at k1
  rw [pdist, pdist, norm_div, norm_div, hd, norm_sub_rev q p, div_le_div_iff₀ hN' hN]
  generalize ‖1 - conj (z * p) * (z * q)‖ = N' at *
  generalize ‖1 - conj p * q‖ = N at *
  generalize ‖p - q‖ = D at *
  generalize ‖z‖ = s at *
  generalize ‖p‖ = a at *
  generalize ‖q‖ = b at *
  have hD : 0 ≤ D ^ 2 := sq_nonneg D
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hab0 : 0 ≤ a ^ 2 * b ^ 2 := by positivity
  have hab : a ^ 2 * b ^ 2 ≤ 1 := by
    have h1 : a * b ≤ 1 := by nlinarith
    have h2 : 0 ≤ a * b := mul_nonneg hp0 hq0
    rw [← mul_pow]
    nlinarith
  have hsab : s ^ 2 * (a ^ 2 * b ^ 2) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hs2 hab0]
  have hA : s ^ 2 * ((1 - a ^ 2) * (1 - b ^ 2)) ≤ (1 - (s * a) ^ 2) * (1 - (s * b) ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (sub_nonneg.mpr hsab)]
  have eN : N ^ 2 = D ^ 2 + (1 - a ^ 2) * (1 - b ^ 2) := by linarith
  have eN' : N' ^ 2 = (s * D) ^ 2 + (1 - (s * a) ^ 2) * (1 - (s * b) ^ 2) := by linarith
  rw [← sq_le_sq₀ (mul_nonneg (mul_nonneg hz0 hD0) hN.le) (mul_nonneg hD0 hN'.le), mul_pow,
    mul_pow D N', eN, eN']
  nlinarith [mul_le_mul_of_nonneg_left hA hD]

/-- Lemma 2.1 (ii): `β(zp,zq) ≤ β(p,q)` for `|z| ≤ 1`. -/
theorem hdist_mul_le {z p q : ℂ} (hz : ‖z‖ ≤ 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    hdist (z * p) (z * q) ≤ hdist p q :=
  Real.artanh_le_artanh (by linarith [pdist_nonneg (z * p) (z * q)]) (pdist_lt_one hp hq)
    (pdist_mul_le hz hp hq)

/-- `d(·,·)` is an increasing function of the pseudo-hyperbolic distance. -/
theorem dd_le_dd_of_pdist_le {p q p' q' : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hp' : ‖p'‖ < 1)
    (hq' : ‖q'‖ < 1) (h : pdist p q ≤ pdist p' q') : dd p q ≤ dd p' q' := by
  rw [dd_eq_neg_log hp hq, dd_eq_neg_log hp' hq']
  exact neg_le_neg (Real.log_le_log (one_sub_pdist_sq_pos hp' hq')
    (by nlinarith [pdist_nonneg p q]))

/-- `d(zp,zq) ≤ d(p,q)` for `|z| ≤ 1`. -/
theorem dd_mul_le {z p q : ℂ} (hz : ‖z‖ ≤ 1) (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd (z * p) (z * q) ≤ dd p q := by
  have hzp : ‖z * p‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg p]
  have hzq : ‖z * q‖ < 1 := by rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg q]
  exact dd_le_dd_of_pdist_le hzp hzq hp hq (pdist_mul_le hz hp hq)

/-! ### The triangle inequality -/

/-- Addition formula for `artanh`, as an inequality: if `x ≤ (y + w) / (1 + y w)`, then
`artanh x ≤ artanh y + artanh w`. -/
theorem artanh_le_artanh_add {x y w : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (hy0 : 0 ≤ y) (hy : y < 1)
    (hw0 : 0 ≤ w) (hw : w < 1) (h : x * (1 + y * w) ≤ y + w) :
    Real.artanh x ≤ Real.artanh y + Real.artanh w := by
  have key : (1 + x) / (1 - x) ≤ (1 + y) / (1 - y) * ((1 + w) / (1 - w)) := by
    have h1 : 0 < 1 - x := by linarith
    have h2 : 0 < (1 - y) * (1 - w) := mul_pos (by linarith) (by linarith)
    rw [div_mul_div_comm, div_le_div_iff₀ h1 h2]
    nlinarith
  have hy' : 0 < (1 + y) / (1 - y) := div_pos (by linarith) (by linarith)
  have hw' : 0 < (1 + w) / (1 - w) := div_pos (by linarith) (by linarith)
  have hlog := Real.log_le_log (div_pos (by linarith) (by linarith)) key
  rw [Real.log_mul hy'.ne' hw'.ne'] at hlog
  rw [Real.artanh_eq_half_log ⟨by linarith, hx.le⟩, Real.artanh_eq_half_log ⟨by linarith, hy.le⟩,
    Real.artanh_eq_half_log ⟨by linarith, hw.le⟩]
  linarith

/-- The triangle inequality for `β` with base point `0`. -/
theorem artanh_norm_le_add_hdist {v q : ℂ} (hv : ‖v‖ < 1) (hq : ‖q‖ < 1) :
    Real.artanh ‖q‖ ≤ Real.artanh ‖v‖ + hdist v q := by
  have hv0 := norm_nonneg v
  have hq0 := norm_nonneg q
  have hw0 := pdist_nonneg v q
  have hw1 := pdist_lt_one hv hq
  have h1 := one_sub_pdist_sq hv hq
  have hNpos := norm_one_sub_conj_mul_pos hv hq
  have hN : 1 - ‖v‖ * ‖q‖ ≤ ‖1 - conj v * q‖ := by
    calc 1 - ‖v‖ * ‖q‖ = ‖(1 : ℂ)‖ - ‖conj v * q‖ := by simp
      _ ≤ ‖1 - conj v * q‖ := norm_sub_norm_le _ _
  rw [eq_div_iff (pow_ne_zero 2 hNpos.ne')] at h1
  apply artanh_le_artanh_add hq0 hq hv0 hv hw0 hw1
  generalize ‖1 - conj v * q‖ = N at *
  generalize pdist v q = w at *
  generalize ‖v‖ = y at *
  generalize ‖q‖ = x at *
  have hxy : 0 < 1 - y * x := by nlinarith
  have hN2 : (1 - y * x) ^ 2 ≤ N ^ 2 := by nlinarith
  have hw2 : 0 ≤ 1 - w ^ 2 := by nlinarith
  have hsq : (x - y) ^ 2 ≤ (w * (1 - y * x)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hN2 hw2]
  have hle : x - y ≤ w * (1 - y * x) := by
    by_contra hcon
    rw [not_le] at hcon
    nlinarith [mul_nonneg hw0 hxy.le]
  nlinarith

/-- The triangle inequality for the hyperbolic distance `β`. -/
theorem hdist_triangle {p q v : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hv : ‖v‖ < 1) :
    hdist p q ≤ hdist p v + hdist v q := by
  have hnp : ‖-p‖ < 1 := by rwa [norm_neg]
  have hq' := norm_mob_lt_one hnp hq
  have hv' := norm_mob_lt_one hnp hv
  rw [← hdist_mob hnp hp hq, ← hdist_mob hnp hp hv, ← hdist_mob hnp hv hq, mob_neg_left_self,
    hdist_zero_left, hdist_zero_left]
  exact artanh_norm_le_add_hdist hv' hq'

end StrongCarleson
