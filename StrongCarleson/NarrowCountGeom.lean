module

public import StrongCarleson.NarrowCountMean
public import StrongCarleson.DyadicHyperbolic
public import StrongCarleson.ChainMartingale

/-!
# One observation of the Poisson chain: Harnack's inequality for the poles

Section 10.2 of the manuscript, the paragraph "One observation" in the proof of Lemma 10.2.
Let `z ∈ Γ_J`, let `K` be `J` or an ancestor of `J` and let `r = 1 - |J|/2` be the radius of
the next circle of the Poisson chain. The poles `z / r` and `z_K / r` have depths `|J|/(2r)`
and at least `|K|/(2r)`, and they are at distance at most `(1 + π)|K|/r`; by (2.2),

`e^{2β(z/r, z_K/r)} ≤ 400 |K| / |J|` (`Arc.exp_two_mul_hdist_div_le`).

Together with the mean value identities this gives the one-step gains

* `obs_gain_fwd`: `F_j(z) - 𝔼 F_j ≥ (|J| / (400 |K|)) d(u_j(z), u_j(z_K))`;
* `obs_gain_bwd`: `𝔼 R_j - R_j(z) ≥ (|J| / (400 |K|)) d(s_j(z), s_j(z_K))`,

where `𝔼 h = stepAvg J.gen h z` is the mean over the next circle.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric

namespace StrongCarleson

/-- `e^{2x} ≤ 4 sinh² x + 2`. -/
theorem exp_two_mul_le_sinh_sq (x : ℝ) : Real.exp (2 * x) ≤ 4 * Real.sinh x ^ 2 + 2 := by
  have h1 : Real.exp (2 * x) = (Real.cosh x + Real.sinh x) ^ 2 := by
    rw [Real.cosh_add_sinh, ← Real.exp_natCast_mul]
    norm_num
  have h2 := Real.cosh_sq x
  nlinarith [sq_nonneg (Real.cosh x - Real.sinh x)]

/-- The next radius of the chain after the generation of `J` is `1 - |J|/2`. -/
theorem Arc.next_radius_eq (J : Arc) : (1 : ℝ) - ((2 : ℝ) ^ (J.gen + 1))⁻¹ = 1 - J.len / 2 := by
  rw [Arc.len, pow_succ, mul_inv]
  ring

/-- The distance from a point of `Γ_J` to the center of an arc above `J`. -/
theorem Arc.norm_sub_center_le_of_le {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone) :
    ‖z - K.center‖ ≤ (1 + Real.pi) * K.len := by
  have h1 := Arc.norm_sub_center_le_of_mem_cone hz
  have h2 := Arc.norm_center_sub_center_le hJK
  have h3 : ‖z - K.center‖ ≤ ‖z - J.center‖ + ‖J.center - K.center‖ := by
    rw [show z - K.center = (z - J.center) + (J.center - K.center) by ring]
    exact norm_add_le _ _
  nlinarith [J.len_pos, Real.pi_pos]

/-- Harnack's constant for the poles `z / r` and `z_K / r`, `z ∈ Γ_J`, `J ≤ K`,
`r = 1 - |J|/2`. -/
theorem Arc.exp_two_mul_hdist_div_le {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone)
    {r : ℝ} (hr : r = 1 - J.len / 2) :
    Real.exp (2 * hdist (z / r) (K.center / r)) ≤ 400 * (K.len / J.len) := by
  have hJl := J.len_pos
  have hKl := K.len_pos
  have hJ1 := J.len_le_one
  have hJK' : J.len ≤ K.len := Arc.len_le_len_of_le hJK
  have hr0 : 0 < r := by rw [hr]; linarith
  have hnz : ‖z‖ = 1 - J.len := Arc.norm_of_mem_cone hz
  have hnK : ‖K.center‖ = 1 - K.len := K.norm_center
  have hzr : ‖z‖ < r := by rw [hnz, hr]; linarith
  have hKr : ‖K.center‖ < r := by rw [hnK, hr]; linarith
  have hp := norm_div_ofReal_lt_one hzr
  have hq := norm_div_ofReal_lt_one hKr
  have hA : 1 - ‖z / (r : ℂ)‖ = J.len / (2 * r) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, hnz]
    field_simp
    rw [hr]
    ring
  have hB : K.len / (2 * r) ≤ 1 - ‖K.center / (r : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, hnK, div_le_iff₀ (by positivity)]
    have : (1 - (1 - K.len) / r) * (2 * r) = 2 * (r - (1 - K.len)) := by
      field_simp
    rw [this, hr]
    linarith
  have hN : ‖z / (r : ℂ) - K.center / (r : ℂ)‖ ≤ (1 + Real.pi) * K.len / r := by
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact div_le_div_of_nonneg_right (Arc.norm_sub_center_le_of_le hJK hz) hr0.le
  have hAB : 0 < J.len / (2 * r) * (K.len / (2 * r)) := by positivity
  have hAB' : J.len / (2 * r) * (K.len / (2 * r)) ≤
      (1 - ‖z / (r : ℂ)‖) * (1 - ‖K.center / (r : ℂ)‖) := by
    rw [hA]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hS0 : 0 ≤ Real.sinh (hdist (z / r) (K.center / r)) :=
    Real.sinh_nonneg_iff.mpr (hdist_nonneg _ _)
  have hS := sinh_hdist_le hp hq
  have hS2 : Real.sinh (hdist (z / r) (K.center / r)) ^ 2 ≤
      4 * (1 + Real.pi) ^ 2 * (K.len / J.len) := by
    calc Real.sinh (hdist (z / r) (K.center / r)) ^ 2
        ≤ (‖z / (r : ℂ) - K.center / (r : ℂ)‖ /
            Real.sqrt ((1 - ‖z / (r : ℂ)‖) * (1 - ‖K.center / (r : ℂ)‖))) ^ 2 :=
          pow_le_pow_left₀ hS0 hS 2
      _ = ‖z / (r : ℂ) - K.center / (r : ℂ)‖ ^ 2 /
            ((1 - ‖z / (r : ℂ)‖) * (1 - ‖K.center / (r : ℂ)‖)) := by
          rw [div_pow, Real.sq_sqrt (hAB.le.trans hAB')]
      _ ≤ ((1 + Real.pi) * K.len / r) ^ 2 / (J.len / (2 * r) * (K.len / (2 * r))) :=
          div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hN 2) hAB hAB'
      _ = 4 * (1 + Real.pi) ^ 2 * (K.len / J.len) := by
          field_simp
          norm_num
  have hq1 : 1 ≤ K.len / J.len := (one_le_div hJl).mpr hJK'
  have hpi : (1 + Real.pi) ^ 2 ≤ 18 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc Real.exp (2 * hdist (z / r) (K.center / r))
      ≤ 4 * Real.sinh (hdist (z / r) (K.center / r)) ^ 2 + 2 := exp_two_mul_le_sinh_sq _
    _ ≤ 4 * (4 * (1 + Real.pi) ^ 2 * (K.len / J.len)) + 2 := by linarith
    _ ≤ 400 * (K.len / J.len) := by nlinarith

/-- The Harnack factor between the poles `z / r` and `z_K / r` is at least
`|J| / (400 |K|)`. -/
theorem Arc.le_exp_neg_two_mul_hdist_div {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone)
    {r : ℝ} (hr : r = 1 - J.len / 2) :
    J.len / (400 * K.len) ≤ Real.exp (-(2 * hdist (z / r) (K.center / r))) := by
  have h := Arc.exp_two_mul_hdist_div_le hJK hz hr
  have hJl := J.len_pos
  have hKl := K.len_pos
  rw [Real.exp_neg, show J.len / (400 * K.len) = (400 * (K.len / J.len))⁻¹ by
    field_simp]
  exact inv_anti₀ (Real.exp_pos _) h

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- One observation, forward response: for `z ∈ Γ_J` and `J ≤ K` the mean of `F_j` over the
next circle drops by at least `(|J| / (400 |K|)) d(u_j(z), u_j(z_K))`. -/
theorem obs_gain_fwd (j : ℕ) {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone) :
    J.len / (400 * K.len) * dd (fwd α j z) (fwd α j K.center) ≤
      Ffun α j z - stepAvg J.gen (Ffun α j) z := by
  have hJl := J.len_pos
  have hr := J.next_radius_eq
  have hr1 : (1 : ℝ) - ((2 : ℝ) ^ (J.gen + 1))⁻¹ ≤ 1 := by rw [hr]; linarith
  have hzr : ‖z‖ < 1 - ((2 : ℝ) ^ (J.gen + 1))⁻¹ := by
    rw [hr, Arc.norm_of_mem_cone hz]; linarith
  have hKr : ‖K.center‖ < 1 - ((2 : ℝ) ^ (J.gen + 1))⁻¹ := by
    rw [hr, K.norm_center]; linarith [Arc.len_le_len_of_le hJK]
  have h1 := exp_neg_mul_dd_le_Ffun_sub hα j hr1 hzr hKr
  have h2 := Arc.le_exp_neg_two_mul_hdist_div hJK hz hr
  have h3 : 0 ≤ dd (fwd α j z) (fwd α j K.center) :=
    dd_nonneg (norm_fwd_lt_one hα j (hzr.le.trans hr1)) (norm_fwd_lt_one hα j (hKr.le.trans hr1))
  exact (mul_le_mul_of_nonneg_right h2 h3).trans h1

/-- One observation, backward response: for `z ∈ Γ_J` and `J ≤ K` the mean of `R_j` over the
next circle grows by at least `(|J| / (400 |K|)) d(s_j(z), s_j(z_K))`. -/
theorem obs_gain_bwd (N j : ℕ) {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : z ∈ J.cone) :
    J.len / (400 * K.len) * dd (bwd α N j z) (bwd α N j K.center) ≤
      stepAvg J.gen (Rfun α N j) z - Rfun α N j z := by
  have hJl := J.len_pos
  have hr := J.next_radius_eq
  have hr1 : (1 : ℝ) - ((2 : ℝ) ^ (J.gen + 1))⁻¹ ≤ 1 := by rw [hr]; linarith
  have hzr : ‖z‖ < 1 - ((2 : ℝ) ^ (J.gen + 1))⁻¹ := by
    rw [hr, Arc.norm_of_mem_cone hz]; linarith
  have hKr : ‖K.center‖ < 1 - ((2 : ℝ) ^ (J.gen + 1))⁻¹ := by
    rw [hr, K.norm_center]; linarith [Arc.len_le_len_of_le hJK]
  have h1 := exp_neg_mul_dd_le_sub_Rfun hα N j hr1 hzr hKr
  have h2 := Arc.le_exp_neg_two_mul_hdist_div hJK hz hr
  have h3 : 0 ≤ dd (bwd α N j z) (bwd α N j K.center) :=
    dd_nonneg (norm_bwd_lt_one hα N j (hzr.le.trans hr1))
      (norm_bwd_lt_one hα N j (hKr.le.trans hr1))
  exact (mul_le_mul_of_nonneg_right h2 h3).trans h1

end

end StrongCarleson
