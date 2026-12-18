module

public import StrongCarleson.HypDefs

/-!
# Hyperbolic quantities in the unit disk: basic identities

Lemma 2.1 (i), (iii) of the manuscript (Section 2.2).

* `one_sub_pdist_sq`, `pdist_lt_one`: consequences of identity (2.4);
* `dd_eq_neg_log`, `dd_eq_two_log_cosh`: `d(p,q) = -log (1 - ρ²) = 2 log cosh β(p,q)`, so the
  definition of `dd` by formula (2.1) agrees with the definition in the manuscript;
* `sinh_hdist`: formula (2.2);
* `dH_mob`: formula (2.3);
* `mob_neg_mob`, `mob_mob_neg`: `φ_{-a}` is the inverse of `φ_a`;
* `dH_mul_le`: Lemma 2.1 (iii), `d(zv) ≤ |z|² d(v)`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

namespace StrongCarleson

theorem one_sub_norm_sq_pos {p : ℂ} (hp : ‖p‖ < 1) : 0 < 1 - ‖p‖ ^ 2 := by
  nlinarith [norm_nonneg p]

theorem norm_one_sub_conj_mul_pos {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    0 < ‖1 - conj p * q‖ :=
  norm_pos_iff.mpr (one_sub_conj_mul_ne_zero hp hq)

theorem norm_one_sub_conj_mul_comm (p q : ℂ) : ‖1 - conj p * q‖ = ‖1 - conj q * p‖ := by
  have h : 1 - conj p * q = conj (1 - conj q * p) := by
    simp only [map_sub, map_one, map_mul, Complex.conj_conj]
    ring
  rw [h, RCLike.norm_conj]

/-! ### The pseudo-hyperbolic distance -/

theorem pdist_nonneg (p q : ℂ) : 0 ≤ pdist p q := norm_nonneg _

theorem pdist_comm (p q : ℂ) : pdist p q = pdist q p := by
  rw [pdist, pdist, norm_div, norm_div, norm_sub_rev, norm_one_sub_conj_mul_comm]

@[simp]
theorem pdist_self (p : ℂ) : pdist p p = 0 := by simp [pdist]

theorem pdist_zero_left (q : ℂ) : pdist 0 q = ‖q‖ := by simp [pdist]

/-- `pdist p q = |φ_{-p}(q)|`. -/
theorem pdist_eq_norm_mob (p q : ℂ) : pdist p q = ‖mob (-p) q‖ := by
  rw [pdist, mob]
  simp only [map_neg, neg_mul, ← sub_eq_add_neg]

/-- Consequence of (2.4): `1 - ρ(p,q)² = (1 - |p|²)(1 - |q|²) / |1 - conj p * q|²`. -/
theorem one_sub_pdist_sq {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    1 - pdist p q ^ 2 = (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) / ‖1 - conj p * q‖ ^ 2 := by
  have hN := norm_one_sub_conj_mul_pos hp hq
  have key := norm_one_sub_conj_mul_sq p q
  rw [pdist, norm_div, div_pow, ← key, norm_sub_rev q p, sub_div,
    div_self (pow_ne_zero 2 hN.ne')]

theorem one_sub_pdist_sq_pos {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    0 < 1 - pdist p q ^ 2 := by
  rw [one_sub_pdist_sq hp hq]
  have := norm_one_sub_conj_mul_pos hp hq
  have := one_sub_norm_sq_pos hp
  have := one_sub_norm_sq_pos hq
  positivity

/-- The pseudo-hyperbolic distance between two points of the open disk is less than `1`. -/
theorem pdist_lt_one {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : pdist p q < 1 := by
  nlinarith [one_sub_pdist_sq_pos hp hq, pdist_nonneg p q]

theorem pdist_mem_Ioo {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    pdist p q ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [pdist_nonneg p q], pdist_lt_one hp hq⟩

/-! ### The functions `d(q)`, `d(p,q)` and `β(p,q)` -/

@[simp]
theorem dH_zero : dH 0 = 0 := by simp [dH]

theorem dH_nonneg {q : ℂ} (hq : ‖q‖ < 1) : 0 ≤ dH q := by
  have h := one_sub_norm_sq_pos hq
  have := Real.log_nonpos h.le (by nlinarith [norm_nonneg q])
  rw [dH]
  linarith

/-- `d(0,q) = d(q)`. -/
theorem dd_zero_left (q : ℂ) : dd 0 q = dH q := by simp [dd]

theorem dd_comm (p q : ℂ) : dd p q = dd q p := by
  rw [dd, dd, norm_one_sub_conj_mul_comm]
  ring

@[simp]
theorem dd_self (p : ℂ) : dd p p = 0 := by
  have h : ‖1 - conj p * p‖ = |1 - ‖p‖ ^ 2| := by
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  rw [dd, h, Real.log_abs, dH]
  ring

/-- `d(p,q) = -log (1 - ρ(p,q)²)`: formula (2.1) agrees with the definition of `d(p,q)`. -/
theorem dd_eq_neg_log {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd p q = -Real.log (1 - pdist p q ^ 2) := by
  have hN := norm_one_sub_conj_mul_pos hp hq
  have h1 := one_sub_norm_sq_pos hp
  have h2 := one_sub_norm_sq_pos hq
  rw [one_sub_pdist_sq hp hq, Real.log_div (by positivity) (by positivity),
    Real.log_mul h1.ne' h2.ne', Real.log_pow, dd, dH, dH]
  push_cast
  ring

/-- `d(p,q) = 2 log cosh β(p,q)`: formula (2.1) agrees with the definition of `d(p,q)`. -/
theorem dd_eq_two_log_cosh {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    dd p q = 2 * Real.log (Real.cosh (hdist p q)) := by
  have hpos := one_sub_pdist_sq_pos hp hq
  rw [dd_eq_neg_log hp hq, hdist, Real.cosh_artanh (pdist_mem_Ioo hp hq), one_div, Real.log_inv,
    Real.log_sqrt hpos.le]
  ring

theorem dd_nonneg {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : 0 ≤ dd p q := by
  have h := one_sub_pdist_sq_pos hp hq
  have := Real.log_nonpos h.le (by nlinarith [pdist_nonneg p q])
  rw [dd_eq_neg_log hp hq]
  linarith

theorem hdist_comm (p q : ℂ) : hdist p q = hdist q p := by
  rw [hdist, hdist, pdist_comm]

@[simp]
theorem hdist_self (p : ℂ) : hdist p p = 0 := by simp [hdist]

theorem hdist_nonneg (p q : ℂ) : 0 ≤ hdist p q := Real.artanh_nonneg (pdist_nonneg p q)

/-- `β(0,q) = artanh |q|`. -/
theorem hdist_zero_left (q : ℂ) : hdist 0 q = Real.artanh ‖q‖ := by
  rw [hdist, pdist_zero_left]

/-- Formula (2.2): `sinh β(p,q) = |p - q| / √((1 - |p|²)(1 - |q|²))`. -/
theorem sinh_hdist {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    Real.sinh (hdist p q) = ‖p - q‖ / Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2)) := by
  have hN := norm_one_sub_conj_mul_pos hp hq
  have hA : 0 < Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (one_sub_norm_sq_pos hp) (one_sub_norm_sq_pos hq))
  rw [hdist, Real.sinh_artanh (pdist_mem_Ioo hp hq), one_sub_pdist_sq hp hq,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq hN.le, pdist, norm_div, norm_sub_rev,
    div_div_div_cancel_right₀ hN.ne']

/-! ### The automorphisms `φ_a` -/

@[simp]
theorem mob_neg_self (a : ℂ) : mob a (-a) = 0 := by simp [mob]

@[simp]
theorem mob_neg_left_self (a : ℂ) : mob (-a) a = 0 := by simp [mob]

@[simp]
theorem mob_zero_left (v : ℂ) : mob 0 v = v := by simp [mob]

@[simp]
theorem mob_zero_right (a : ℂ) : mob a 0 = a := by simp [mob]

/-- `φ_{-a} ∘ φ_a = id` on the disk. -/
theorem mob_neg_mob {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) : mob (-a) (mob a v) = v := by
  have h1 := one_add_conj_mul_ne_zero ha hv.le
  have h2 : (1 : ℂ) - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha
  have h3 : 1 + conj (-a) * ((v + a) / (1 + conj a * v)) =
      (1 - conj a * a) / (1 + conj a * v) := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    simp only [map_neg]
    ring
  have h4 : (v + a) / (1 + conj a * v) + -a = v * (1 - conj a * a) / (1 + conj a * v) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    ring
  rw [mob, mob, h3, h4, div_div_div_cancel_right₀ h1]
  exact mul_div_cancel_right₀ v h2

/-- `φ_a ∘ φ_{-a} = id` on the disk. -/
theorem mob_mob_neg {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) : mob a (mob (-a) v) = v := by
  have h := mob_neg_mob (a := -a) (by rwa [norm_neg]) hv
  rwa [neg_neg] at h

/-- Formula (2.3): `d(φ_a(v)) - d(v) = 2 log |1 + conj a * v| - log (1 - |a|²)`. -/
theorem dH_mob {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    dH (mob a v) - dH v = 2 * Real.log ‖1 + conj a * v‖ - Real.log (1 - ‖a‖ ^ 2) := by
  have hN : 0 < ‖1 + conj a * v‖ := norm_pos_iff.mpr (one_add_conj_mul_ne_zero ha hv.le)
  have h1 := one_sub_norm_sq_pos ha
  have h2 := one_sub_norm_sq_pos hv
  rw [dH, dH, one_sub_norm_mob_sq ha hv.le, Real.log_div (by positivity) (by positivity),
    Real.log_mul h1.ne' h2.ne', Real.log_pow]
  push_cast
  ring

/-! ### Lemma 2.1 (iii) -/

/-- Lemma 2.1 (iii): `d(zv) ≤ |z|² d(v)` for `|z| ≤ 1`, by concavity of the logarithm. -/
theorem dH_mul_le {z v : ℂ} (hz : ‖z‖ ≤ 1) (hv : ‖v‖ < 1) : dH (z * v) ≤ ‖z‖ ^ 2 * dH v := by
  have h2 := one_sub_norm_sq_pos hv
  have hl0 : 0 ≤ ‖z‖ ^ 2 := by positivity
  have hl1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr h2)
    (Set.mem_Ioi.mpr one_pos) hl0 (sub_nonneg.mpr hl1) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hc
  have e : ‖z‖ ^ 2 * (1 - ‖v‖ ^ 2) + (1 - ‖z‖ ^ 2) = 1 - ‖z * v‖ ^ 2 := by
    rw [norm_mul]
    ring
  rw [e] at hc
  rw [dH, dH]
  linarith

end StrongCarleson
