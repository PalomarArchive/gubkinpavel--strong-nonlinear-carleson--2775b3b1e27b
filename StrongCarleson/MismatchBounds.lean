module

public import StrongCarleson.MismatchPoisson
public import StrongCarleson.MaximalDefs

/-!
# The pointwise bounds for the mismatch

Lemma 4.4 (iv) of the manuscript, formula (4.13): for `z` in the open disk and `j ≤ N`

`𝒟_j(z) ≤ (P[√g](z))² ≤ 𝖦(z) ≤ g(z)`, where `𝖦 = (P[g^{3/4}])^{4/3}`.

The first inequality is the Poisson formula for the mismatch vector together with the
triangle inequality for the Bochner integral; the other two are the monotonicity of the
power means with respect to the harmonic measure and the Poisson formula for the harmonic
function `g`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric InnerProductSpace

namespace StrongCarleson

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- The terminal height `g` is continuous on the closed disk. -/
theorem continuousOn_gfun (N : ℕ) : ContinuousOn (gfun α N) (closedBall 0 1) :=
  (harmonicOnNhd_hfwd hα N).continuousOn

/-- The boundary values of `g` are continuous. -/
theorem continuous_gfun_circ (N : ℕ) : Continuous fun x : UnitAddCircle => gfun α N (circ x) :=
  (continuousOn_gfun hα N).comp_continuous continuous_circ fun x => by simp

theorem gfun_circ_nonneg (N : ℕ) (x : UnitAddCircle) : 0 ≤ gfun α N (circ x) :=
  gfun_nonneg hα N (norm_circ x).le

/-- The Poisson formula for the harmonic function `g` on the circles `|z| = r ≤ 1`. -/
theorem circleAverage_poissonKernel_smul_gfun (N : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • gfun α N) 0 r = gfun α N w :=
  HarmonicOnNhd.circleAverage_poissonKernel_smul
    ((harmonicOnNhd_hfwd hα N).mono (closedBall_subset_closedBall hr))
    (show w ∈ ball (0 : ℂ) r by simpa using hw)

/-- `g` is the Poisson integral of its boundary values: `P[g] = g`. -/
theorem poissonInt_gfun (N : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => gfun α N (circ x)) w = gfun α N w :=
  poissonInt_harmonic (harmonicOnNhd_hfwd hα N) hw

/-- The first inequality in (4.13): `𝒟_j ≤ (P[√g])²`. -/
theorem Dmis_le_poissonInt_sqrt_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    Dmis α N j z ≤ (poissonInt (fun x => Real.sqrt (gfun α N (circ x))) z) ^ 2 := by
  have h1 := norm_poissonInt_le hz (fun x => Umis α N j (circ x))
  have h2 : (fun x : UnitAddCircle => ‖Umis α N j (circ x)‖) =
      fun x => Real.sqrt (gfun α N (circ x)) :=
    funext fun x => norm_Umis_circle hα hj (norm_circ x)
  rw [poissonInt_Umis hα N j hz, h2] at h1
  rw [← norm_Umis_sq hα hj hz.le]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The second inequality in (4.13): `(P[√g])² ≤ 𝖦`. -/
theorem poissonInt_sqrt_gfun_sq_le_Gfun (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (poissonInt (fun x => Real.sqrt (gfun α N (circ x))) z) ^ 2 ≤ Gfun α N z :=
  poissonInt_sqrt_sq_le_of_continuous hz (continuous_gfun_circ hα N) (gfun_circ_nonneg hα N)

/-- The third inequality in (4.13): `𝖦 ≤ g`. -/
theorem Gfun_le_gfun (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : Gfun α N z ≤ gfun α N z := by
  rw [← poissonInt_gfun hα N hz]
  exact poissonInt_rpow_three_quarters_le_of_continuous hz (continuous_gfun_circ hα N)
    (gfun_circ_nonneg hα N)

theorem Gfun_nonneg (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ Gfun α N z :=
  Real.rpow_nonneg (poissonInt_nonneg hz (Filter.Eventually.of_forall fun x =>
    Real.rpow_nonneg (gfun_circ_nonneg hα N x) _)) _

theorem Dmis_le_Gfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    Dmis α N j z ≤ Gfun α N z :=
  (Dmis_le_poissonInt_sqrt_sq hα hj hz).trans (poissonInt_sqrt_gfun_sq_le_Gfun hα N hz)

/-- Lemma 4.4 (iv), formula (4.13): `𝒟_j ≤ 𝖦 ≤ g` in the open disk. -/
theorem Dmis_le_Gfun_le_gfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    Dmis α N j z ≤ Gfun α N z ∧ Gfun α N z ≤ gfun α N z :=
  ⟨Dmis_le_Gfun hα hj hz, Gfun_le_gfun hα N hz⟩

end

end StrongCarleson
