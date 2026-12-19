module

public import StrongCarleson.CountDefs
public import StrongCarleson.DyadicHyperbolic

/-!
# Packing of failures: the geometry of the observation

Step 2 of the proof of Lemma 6.6 of the manuscript (Section 6.4), the geometric part. Let `ξ` be
a point of the test ball `𝔹_J`, `d = d_ϱ` the delay of (6.6) and `r = 1 - 2^{-(n(J) + d)}`.

* `two_mul_exp_le_two_pow_dRho`, `one_le_dRho`: `2 e^{2(ϱ+2)} ≤ 2^{d_ϱ}` and `d_ϱ ≥ 1`;
* `norm_lt_obsRadius`: `|ξ| < r`, so that `ξ / r` lies in the disk;
* `hdist_div_mul_circ_le`: the poles `ξ / r` and `r x`, `x ∈ J`, are at hyperbolic distance at
  most `obsDist ϱ`, a constant depending only on `ϱ`;
* `cRho ϱ = e^{-2 obsDist ϱ} / 4` is the constant `c_ϱ` of (6.10).
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The choice of the delay: `2 e^{2(ϱ+2)} ≤ 2^{d_ϱ}`. -/
theorem two_mul_exp_le_two_pow_dRho (ϱ : ℝ) :
    2 * Real.exp (2 * (ϱ + 2)) ≤ (2 : ℝ) ^ dRho ϱ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := Nat.le_ceil (1 + 2 * (ϱ + 2) / Real.log 2)
  have h1 : Real.log 2 + 2 * (ϱ + 2) ≤ Real.log 2 * (dRho ϱ : ℝ) := by
    have := mul_le_mul_of_nonneg_left h hl.le
    rw [mul_add, mul_one, mul_div_cancel₀ _ hl.ne'] at this
    exact this
  calc 2 * Real.exp (2 * (ϱ + 2)) = Real.exp (Real.log 2 + 2 * (ϱ + 2)) := by
        rw [Real.exp_add, Real.exp_log two_pos]
    _ ≤ Real.exp (Real.log 2 * (dRho ϱ : ℝ)) := Real.exp_le_exp.2 h1
    _ = (2 : ℝ) ^ dRho ϱ := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]

theorem one_le_dRho {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : 1 ≤ dRho ϱ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact Nat.one_le_ceil_iff.2 (by positivity)

/-- The bound for the hyperbolic distance between the two poles in Step 2 of Lemma 6.6. -/
def obsDist (ϱ : ℝ) : ℝ :=
  Real.arsinh ((2 + Real.pi + 2 * Real.exp (ϱ + 2) * Real.sinh (ϱ + 2)) *
    Real.sqrt (2 * Real.exp (2 * (ϱ + 2)) * 2 ^ dRho ϱ))

/-- The constant `c_ϱ` of (6.10). -/
def cRho (ϱ : ℝ) : ℝ := Real.exp (-(2 * obsDist ϱ)) / 4

theorem cRho_pos (ϱ : ℝ) : 0 < cRho ϱ := by
  unfold cRho
  positivity

theorem obsRadius_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < 1 - ((2 : ℝ) ^ m)⁻¹ := by
  have : ((2 : ℝ) ^ m)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ two_pos (by simpa using pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hm)
  norm_num at this ⊢
  linarith

theorem obsRadius_lt_one (m : ℕ) : (1 : ℝ) - ((2 : ℝ) ^ m)⁻¹ < 1 := by
  have : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := by positivity
  linarith

variable {ϱ : ℝ} {J : Arc} {ξ : ℂ}

/-- `1 - r = 2^{-d_ϱ} |J|` is at most half the depth of a point of the test ball. -/
theorem inv_two_pow_le_half_depth (hξ : ‖ξ‖ < 1) (hξJ : hdist ξ J.center ≤ ϱ + 2) :
    ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ = J.len / 2 ^ dRho ϱ ∧
      J.len / 2 ^ dRho ϱ ≤ J.len / (2 * Real.exp (2 * (ϱ + 2))) ∧
        J.len / (2 * Real.exp (2 * (ϱ + 2))) ≤ (1 - ‖ξ‖) / 2 := by
  have hL := J.len_pos
  have hE : 0 < Real.exp (2 * (ϱ + 2)) := Real.exp_pos _
  have hD := two_mul_exp_le_two_pow_dRho ϱ
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_add, mul_inv, Arc.len, div_eq_mul_inv]
  · exact div_le_div_of_nonneg_left hL.le (by positivity) hD
  · have h55 := Arc.exp_neg_mul_len_le hξ hξJ
    rw [show -2 * (ϱ + 2) = -(2 * (ϱ + 2)) by ring, Real.exp_neg] at h55
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have : (Real.exp (2 * (ϱ + 2)))⁻¹ * J.len * Real.exp (2 * (ϱ + 2)) = J.len := by
      field_simp
    nlinarith

/-- A point of the test ball lies inside the circle of radius `r = 1 - 2^{-(n(J)+d_ϱ)}`. -/
theorem norm_lt_obsRadius (hξ : ‖ξ‖ < 1) (hξJ : hdist ξ J.center ≤ ϱ + 2) :
    ‖ξ‖ < 1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := inv_two_pow_le_half_depth hξ hξJ
  rw [h1]
  linarith

/-- The poles `ξ / r` and `r x` of Step 2 of Lemma 6.6 are at bounded hyperbolic distance. -/
theorem hdist_div_mul_circ_le (hξ : ‖ξ‖ < 1) (hξJ : hdist ξ J.center ≤ ϱ + 2)
    {x : UnitAddCircle} (hx : x ∈ J.set) :
    hdist (ξ / ((1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ : ℝ) : ℂ))
      (((1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ : ℝ) : ℂ) * circ x) ≤ obsDist ϱ := by
  obtain ⟨h1, h2, h3⟩ := inv_two_pow_le_half_depth hξ hξJ
  have hϱ : 0 ≤ ϱ + 2 := (hdist_nonneg ξ J.center).trans hξJ
  have hL := J.len_pos
  have hE : 1 ≤ Real.exp (2 * (ϱ + 2)) := Real.one_le_exp (by positivity)
  have hD := two_mul_exp_le_two_pow_dRho ϱ
  have hD0 : (0 : ℝ) < 2 ^ dRho ϱ := by positivity
  set r : ℝ := 1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ with hr
  set δ : ℝ := J.len / 2 ^ dRho ϱ with hδ
  have hrδ : 1 - r = δ := by rw [hr, h1]; ring
  have hδ0 : 0 < δ := by positivity
  have hδL : 2 * δ ≤ J.len := by
    have : J.len / (2 * Real.exp (2 * (ϱ + 2))) ≤ J.len / 2 :=
      div_le_div_of_nonneg_left hL.le two_pos (by linarith)
    linarith
  have hr0 : 0 < r := by linarith [norm_nonneg ξ]
  have hr1 : r < 1 := by linarith
  set u : ℂ := ξ / (r : ℂ) with hu
  set w : ℂ := (r : ℂ) * circ x with hw
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hun : ‖u‖ = ‖ξ‖ / r := by rw [hu, norm_div, hrn]
  have hwn : ‖w‖ = r := by rw [hw, norm_mul, hrn, norm_circ, mul_one]
  -- depths
  have hu1 : J.len / (2 * Real.exp (2 * (ϱ + 2))) ≤ 1 - ‖u‖ := by
    have : r - ‖ξ‖ ≤ (r - ‖ξ‖) / r := by
      rw [le_div_iff₀ hr0]
      nlinarith
    rw [hun, show 1 - ‖ξ‖ / r = (r - ‖ξ‖) / r by field_simp]
    linarith
  have hu_lt : ‖u‖ < 1 := by
    have : 0 < J.len / (2 * Real.exp (2 * (ϱ + 2))) := by positivity
    linarith
  have hw_lt : ‖w‖ < 1 := by rw [hwn]; exact hr1
  have hu2 : J.len / (2 * Real.exp (2 * (ϱ + 2))) ≤ 1 - ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg u]
  have hw2 : δ ≤ 1 - ‖w‖ ^ 2 := by
    rw [hwn]
    nlinarith
  -- the Euclidean distance
  have e1 : ‖u - ξ‖ ≤ δ := by
    have : u - ξ = u * ((1 - r : ℝ) : ℂ) := by
      rw [hu]
      push_cast
      field_simp
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, hrδ, abs_of_pos hδ0]
    nlinarith [norm_nonneg u]
  have e2 := Arc.norm_sub_center_le_of_hdist_le hξ hξJ
  have e3 := Arc.norm_center_sub_circ_le hx
  have e4 : ‖circ x - w‖ = δ := by
    have : circ x - w = ((1 - r : ℝ) : ℂ) * circ x := by
      rw [hw]
      push_cast
      ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, hrδ, abs_of_pos hδ0, norm_circ,
      mul_one]
  set A : ℝ := 2 + Real.pi + 2 * Real.exp (ϱ + 2) * Real.sinh (ϱ + 2) with hA
  have hsinh : 0 ≤ Real.sinh (ϱ + 2) := Real.sinh_nonneg_iff.2 hϱ
  have hA0 : 0 ≤ A := by
    have := Real.pi_pos
    positivity
  have e5 : ‖u - w‖ ≤ A * J.len := by
    have t1 : u - w = (u - ξ) + (ξ - J.center) + (J.center - circ x) + (circ x - w) := by ring
    have t2 := norm_add₄_le (a := u - ξ) (b := ξ - J.center) (c := J.center - circ x)
      (d := circ x - w)
    rw [← t1] at t2
    rw [hA]
    nlinarith
  -- conclusion
  refine hdist_le_arsinh hu_lt hw_lt (by positivity) ?_
  have hsq : Real.sqrt (2 * Real.exp (2 * (ϱ + 2)) * 2 ^ dRho ϱ) ^ 2 =
      2 * Real.exp (2 * (ϱ + 2)) * 2 ^ dRho ϱ := Real.sq_sqrt (by positivity)
  calc ‖u - w‖ ^ 2 ≤ (A * J.len) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e5 2
    _ = (A * Real.sqrt (2 * Real.exp (2 * (ϱ + 2)) * 2 ^ dRho ϱ)) ^ 2 *
          (J.len / (2 * Real.exp (2 * (ϱ + 2))) * δ) := by
        rw [mul_pow, mul_pow, hsq, hδ]
        field_simp
    _ ≤ (A * Real.sqrt (2 * Real.exp (2 * (ϱ + 2)) * 2 ^ dRho ϱ)) ^ 2 *
          ((1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hu2 hw2 hδ0.le (by nlinarith [norm_nonneg u])) (by positivity)

end StrongCarleson
