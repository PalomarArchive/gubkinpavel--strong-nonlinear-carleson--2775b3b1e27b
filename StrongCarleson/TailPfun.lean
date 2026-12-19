module

public import StrongCarleson.MismatchBounds

/-!
# The positive harmonic function `𝖯_j`

Section 11.1 of the manuscript, formulas (11.3) and (11.4). For a cut `j` the function

`𝖯_j = Re ((1 - u_j s_j) / (1 + u_j s_j)) = (1 - |u_j s_j|²) / |1 + u_j s_j|²`

is positive and harmonic in a neighbourhood of the closed disk, since `u_j s_j` is analytic
there with values in the disk. It is the Poisson integral of its continuous boundary values,
and for `j ≤ N`

`𝖯_j = (e^{d(u_j)} + e^{d(s_j)} - 1) e^{-𝒟_j}`,  `e^{d(u_j) - 𝒟_j} ≤ 𝖯_j ≤ 4 e^{d(u_j)}`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric InnerProductSpace

namespace StrongCarleson

/-- The function `𝖯_j = (1 - |u_j s_j|²) / |1 + u_j s_j|²` of (11.3). -/
def Pfun (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℝ :=
  (1 - ‖fwd α j z * bwd α N j z‖ ^ 2) / ‖1 + fwd α j z * bwd α N j z‖ ^ 2

variable {α : ℕ → ℂ}

/-- `Re ((1 - q) / (1 + q)) = (1 - |q|²) / |1 + q|²` for every complex `q`. -/
theorem re_one_sub_div_one_add (q : ℂ) :
    ((1 - q) / (1 + q)).re = (1 - ‖q‖ ^ 2) / ‖1 + q‖ ^ 2 := by
  rw [Complex.div_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← add_div]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  ring

/-- The first identity in (11.3): `𝖯_j` is the real part of `(1 - u_j s_j) / (1 + u_j s_j)`. -/
theorem Pfun_eq_re (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) :
    Pfun α N j z =
      ((1 - fwd α j z * bwd α N j z) / (1 + fwd α j z * bwd α N j z)).re :=
  (re_one_sub_div_one_add _).symm

/-- `𝖯_j = 1` for the cuts beyond `N`, where the backward response vanishes. -/
theorem Pfun_of_le {N j : ℕ} (h : N ≤ j) (z : ℂ) : Pfun α N j z = 1 := by
  simp [Pfun, bwd_of_le h]

/-- `e^{-d(q)} = 1 - |q|²` in the open disk. -/
theorem exp_neg_dH {q : ℂ} (hq : ‖q‖ < 1) : Real.exp (-dH q) = 1 - ‖q‖ ^ 2 := by
  rw [dH, neg_neg, Real.exp_log (one_sub_norm_sq_pos hq)]

/-- `e^{d(q)} = 1 / (1 - |q|²)` in the open disk. -/
theorem exp_dH {q : ℂ} (hq : ‖q‖ < 1) : Real.exp (dH q) = (1 - ‖q‖ ^ 2)⁻¹ := by
  rw [← exp_neg_dH hq, Real.exp_neg, inv_inv]

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem norm_fwd_mul_bwd_lt_one (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖fwd α j z * bwd α N j z‖ < 1 := by
  rw [norm_mul]
  have h1 := norm_fwd_lt_one hα j hz
  have h2 := norm_bwd_lt_one hα N j hz
  nlinarith [norm_nonneg (fwd α j z), norm_nonneg (bwd α N j z)]

/-- `𝖯_j` is positive in the closed disk. -/
theorem Pfun_pos (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < Pfun α N j z := by
  have h1 := norm_fwd_mul_bwd_lt_one hα N j hz
  have h2 : 0 < ‖1 + fwd α j z * bwd α N j z‖ :=
    norm_pos_iff.mpr (one_add_fwd_mul_bwd_ne_zero hα N j hz)
  have h3 : 0 < 1 - ‖fwd α j z * bwd α N j z‖ ^ 2 := by
    nlinarith [norm_nonneg (fwd α j z * bwd α N j z)]
  rw [Pfun]
  positivity

/-- `𝖯_j` is harmonic at every point of the closed disk. -/
theorem harmonicAt_Pfun (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : HarmonicAt (Pfun α N j) z := by
  have hu := analyticAt_fwd hα j hz
  have hs := analyticAt_bwd hα N j hz
  have han : AnalyticAt ℂ
      (fun w => (1 - fwd α j w * bwd α N j w) / (1 + fwd α j w * bwd α N j w)) z :=
    (analyticAt_const.sub (hu.mul hs)).div (analyticAt_const.add (hu.mul hs))
      (one_add_fwd_mul_bwd_ne_zero hα N j hz)
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => ?_)).mp han.harmonicAt_re
  exact (Pfun_eq_re α N j w).symm

/-- (11.3): `𝖯_j` is harmonic in a neighbourhood of the closed disk. -/
theorem harmonicOnNhd_Pfun (N j : ℕ) : HarmonicOnNhd (Pfun α N j) (closedBall 0 1) :=
  fun _ hz => harmonicAt_Pfun hα N j (by simpa using hz)

/-- `𝖯_j` is continuous on the closed disk. -/
theorem continuousOn_Pfun (N j : ℕ) : ContinuousOn (Pfun α N j) (closedBall 0 1) := by
  have hu := continuousOn_fwd hα j
  have hs := continuousOn_bwd hα N j
  unfold Pfun
  refine ContinuousOn.div ?_ ?_ fun z hz => ?_
  · exact continuousOn_const.sub ((hu.mul hs).norm.pow 2)
  · exact (continuousOn_const.add (hu.mul hs)).norm.pow 2
  · have h := one_add_fwd_mul_bwd_ne_zero hα N j (z := z) (by simpa using hz)
    positivity

/-- The boundary values of `𝖯_j` are continuous. -/
theorem continuous_Pfun_circ (N j : ℕ) :
    Continuous fun x : UnitAddCircle => Pfun α N j (circ x) :=
  (continuousOn_Pfun hα N j).comp_continuous (by fun_prop) fun x => by simp

/-- The boundary values of `𝖯_j` are nonnegative. -/
theorem Pfun_circ_nonneg (N j : ℕ) (x : UnitAddCircle) : 0 ≤ Pfun α N j (circ x) :=
  (Pfun_pos hα N j (by simp)).le

/-- `𝖯_j` is the Poisson integral of its boundary values. -/
theorem poissonInt_Pfun (N j : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    poissonInt (fun x => Pfun α N j (circ x)) z = Pfun α N j z :=
  poissonInt_harmonic (harmonicOnNhd_Pfun hα N j) hz

/-- `e^{-𝒟_j} = (1 - |u_j|²)(1 - |s_j|²) / |1 + u_j s_j|²`. -/
theorem exp_neg_Dmis {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (-Dmis α N j z) = (1 - ‖fwd α j z‖ ^ 2) * (1 - ‖bwd α N j z‖ ^ 2) /
      ‖1 + fwd α j z * bwd α N j z‖ ^ 2 := by
  have h3 : 0 < ‖1 + fwd α j z * bwd α N j z‖ :=
    norm_pos_iff.mpr (one_add_fwd_mul_bwd_ne_zero hα N j hz)
  rw [Dmis_eq_log hα hj hz,
    show -(dH (fwd α j z) + dH (bwd α N j z) + 2 * Real.log ‖1 + fwd α j z * bwd α N j z‖) =
      -dH (fwd α j z) + -dH (bwd α N j z) + -Real.log (‖1 + fwd α j z * bwd α N j z‖ ^ 2) by
      rw [Real.log_pow]; push_cast; ring,
    Real.exp_add, Real.exp_add, exp_neg_dH (norm_fwd_lt_one hα j hz),
    exp_neg_dH (norm_bwd_lt_one hα N j hz), Real.exp_neg, Real.exp_log (by positivity)]
  rfl

/-- The last identity in (11.3): `𝖯_j = (e^{d(u_j)} + e^{d(s_j)} - 1) e^{-𝒟_j}`. -/
theorem Pfun_eq_exp {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Pfun α N j z = (Real.exp (dH (fwd α j z)) + Real.exp (dH (bwd α N j z)) - 1) *
      Real.exp (-Dmis α N j z) := by
  have hu := one_sub_norm_sq_pos (norm_fwd_lt_one hα j hz)
  have hs := one_sub_norm_sq_pos (norm_bwd_lt_one hα N j hz)
  have h3 : 0 < ‖1 + fwd α j z * bwd α N j z‖ :=
    norm_pos_iff.mpr (one_add_fwd_mul_bwd_ne_zero hα N j hz)
  rw [exp_neg_Dmis hα hj hz, exp_dH (norm_fwd_lt_one hα j hz),
    exp_dH (norm_bwd_lt_one hα N j hz), Pfun, norm_mul]
  field_simp
  ring

/-- The lower bound in (11.4): `e^{d(u_j) - 𝒟_j} ≤ 𝖯_j`. -/
theorem exp_sub_le_Pfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Real.exp (dH (fwd α j z) - Dmis α N j z) ≤ Pfun α N j z := by
  rw [Pfun_eq_exp hα hj hz, sub_eq_add_neg, Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h := Real.one_le_exp (dH_nonneg (norm_bwd_lt_one hα N j hz))
  linarith

/-- The upper bound in (11.4): `𝖯_j ≤ 4 e^{d(u_j)}` (for every cut `j`). -/
theorem Pfun_le (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Pfun α N j z ≤ 4 * Real.exp (dH (fwd α j z)) := by
  have hu := norm_fwd_lt_one hα j hz
  have hs := norm_bwd_lt_one hα N j hz
  have hq := norm_fwd_mul_bwd_lt_one hα N j hz
  set u := fwd α j z
  set s := bwd α N j z
  have hu0 := norm_nonneg u
  have hs0 := norm_nonneg s
  have hq0 := norm_nonneg (u * s)
  have hqu : ‖u * s‖ ≤ ‖u‖ := by
    rw [norm_mul]; nlinarith
  -- `|1 + us| ≥ 1 - |us|`
  have h1 : 1 - ‖u * s‖ ≤ ‖1 + u * s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(u * s))
    simpa [sub_neg_eq_add] using this
  have h2 : (1 - ‖u * s‖) ^ 2 ≤ ‖1 + u * s‖ ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have h3 : 0 < (1 - ‖u * s‖) ^ 2 := by nlinarith
  rw [exp_dH hu, Pfun]
  have hpos : 0 < 1 - ‖u‖ ^ 2 := one_sub_norm_sq_pos hu
  rw [div_le_iff₀ (lt_of_lt_of_le h3 h2), ← div_eq_mul_inv, div_mul_eq_mul_div,
    le_div_iff₀ hpos]
  calc (1 - ‖u * s‖ ^ 2) * (1 - ‖u‖ ^ 2)
      ≤ 4 * (1 - ‖u * s‖) ^ 2 := by
        have e1 : 1 - ‖u * s‖ ^ 2 = (1 - ‖u * s‖) * (1 + ‖u * s‖) := by ring
        have e2 : 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u * s‖) := by nlinarith
        rw [e1]
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ‖u * s‖)
          (by linarith : (0 : ℝ) ≤ 1 - ‖u * s‖)]
    _ ≤ 4 * ‖1 + u * s‖ ^ 2 := by linarith

end

end StrongCarleson
