module

public import StrongCarleson.PackingFailuresWitness
public import StrongCarleson.PackingFailuresGeom
public import StrongCarleson.PackingGain
public import StrongCarleson.ChainArc

/-!
# Packing of failures: the observation

Step 2 of the proof of Lemma 6.6 of the manuscript (Section 6.4), estimate (6.10).

* `Dflat α N ϱ q T j = ‖P[𝟙_𝖡𝖽 𝖴_j]‖²` is the truncated mismatch `𝒟♭_j`;
* `obsSet α N ϱ q T j m` is the set `𝖮` of directions `y` with `𝒟♭_j(r_m y) ≥ q/16`;
* `cRho_div_le_poissonMeasure`: if `j` fails the test of cost `q` at `J` and `𝖦(z_J) ≤ T`, then
  `ω_{r x}(𝖮) ≥ c_ϱ / Ξ` for every `x ∈ J`, where `r = r_{n(J) + d_ϱ}`;
* `ofReal_mul_measure_le_chainMeasure`: (6.10) in the integrated form
  `(c_ϱ/Ξ) m(A) ≤ P(X ∈ A, 𝒟♭_j(Z_{ν + d_ϱ}) ≥ q/16)` for a measurable set `A` covered by arcs
  of generation `ν` at which `j` fails.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace StrongCarleson

/-- A function bounded by `M` with mean at least `a` on a probability space exceeds `a / 2` on
a set of measure at least `a / (2M)`. -/
theorem div_le_measureReal_of_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ψ : Ω → ℝ} (hψ : Integrable ψ μ) {a M : ℝ} (ha : 0 ≤ a)
    (hM : 0 < M) (hle : ∀ y, ψ y ≤ M) (hint : a ≤ ∫ y, ψ y ∂μ) {S : Set Ω}
    (hS : MeasurableSet S) (hout : ∀ y, y ∉ S → ψ y ≤ a / 2) : a / (2 * M) ≤ μ.real S := by
  have hi : Integrable (fun y => a / 2 + M * S.indicator (1 : Ω → ℝ) y) μ :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hS).const_mul M)
  have h1 : ∫ y, ψ y ∂μ ≤ ∫ y, a / 2 + M * S.indicator (1 : Ω → ℝ) y ∂μ := by
    refine integral_mono hψ hi fun y => ?_
    by_cases hy : y ∈ S
    · have := hle y
      simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
      linarith
    · have := hout y hy
      simp only [Set.indicator_of_notMem hy, mul_zero, add_zero]
      exact this
  have h2 : ∫ y, a / 2 + M * S.indicator (1 : Ω → ℝ) y ∂μ = a / 2 + M * μ.real S := by
    have hi2 : Integrable (fun y => M * S.indicator (1 : Ω → ℝ) y) μ :=
      ((integrable_const (1 : ℝ)).indicator hS).const_mul M
    rw [show (fun y => a / 2 + M * S.indicator (1 : Ω → ℝ) y) =
        (fun _ => a / 2) + fun y => M * S.indicator (1 : Ω → ℝ) y from rfl,
      integral_add' (integrable_const _) hi2, integral_const_mul, integral_indicator_one hS]
    simp
  rw [h2] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The truncated mismatch `𝒟♭_j = ‖P[𝟙_𝖡𝖽 𝖴_j]‖²` of Lemma 6.6. -/
def Dflat (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j : ℕ) (z : ℂ) : ℝ :=
  ‖poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) z‖ ^ 2

/-- The set `𝖮` of directions `y` such that `𝒟♭_j ≥ q/16` at the point `r_m y`. -/
def obsSet (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j m : ℕ) : Set UnitAddCircle :=
  {y | q / 16 ≤ Dflat α N ϱ q T j (((1 - ((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * circ y)}

theorem continuousOn_Dflat (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j : ℕ) :
    ContinuousOn (Dflat α N ϱ q T j) (ball 0 1) :=
  (continuousOn_poissonInt _).norm.pow 2

theorem measurableSet_obsSet (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    MeasurableSet (obsSet α N ϱ q T j m) := by
  have hr : |(1 : ℝ) - ((2 : ℝ) ^ m)⁻¹| < 1 := by
    rw [abs_of_pos (obsRadius_pos hm)]
    exact obsRadius_lt_one m
  have hc : Continuous fun y : UnitAddCircle =>
      Dflat α N ϱ q T j (((1 - ((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * circ y) :=
    ((continuous_poissonInt_mul_circ _ hr).norm).pow 2
  exact measurableSet_le measurable_const hc.measurable

section

variable {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem integrable_bandData (j : ℕ) :
    Integrable ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) mT :=
  (integrable_of_continuous (continuous_Umis_circ hα N j)).indicator
    (measurableSet_band_of_norm_lt hα)

/-- `‖P[𝟙_𝖡𝖽 𝖴_j]‖ ≤ Ξ √q` in the disk. -/
theorem norm_poissonInt_bandData_le (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ}
    (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) z‖ ≤
      Xi ϱ q T * Real.sqrt q :=
  (norm_poissonInt_le hz _).trans
    (poissonInt_le_const hz (integrable_bandData hα j).norm
      (Filter.Eventually.of_forall fun x => norm_bandData_le hα hϱ hq hqT hj x))

/-- Step 2 of Lemma 6.6 at one point: if `j` fails the test of cost `q` at `J` and `𝖦(z_J) ≤ T`,
then the harmonic measure of `𝖮` seen from `r x`, `x ∈ J`, is at least `c_ϱ / Ξ`. -/
theorem cRho_div_le_poissonMeasure (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ}
    (hj : j ≤ N) {J : Arc} (hG : Gfun α N J.center ≤ T) (hfail : ¬Passes α N ϱ q j J)
    {x : UnitAddCircle} (hx : x ∈ J.set) :
    ENNReal.ofReal (cRho ϱ / Xi ϱ q T) ≤
      poissonMeasure (((1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ : ℝ) : ℂ) * circ x)
        (obsSet α N ϱ q T j (J.gen + dRho ϱ)) := by
  unfold Passes at hfail
  push Not at hfail
  obtain ⟨ξ, ⟨hξ, hξJ⟩, hD⟩ := hfail
  have hΞ := Xi_pos hϱ hq hqT
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hm : 1 ≤ J.gen + dRho ϱ := le_add_left (one_le_dRho hϱ)
  have hS := measurableSet_obsSet α N ϱ q T j hm
  have hξr := norm_lt_obsRadius (ϱ := ϱ) hξ hξJ
  have hdu := hdist_div_mul_circ_le hξ hξJ hx
  have hr0 := obsRadius_pos hm
  have hr1 := obsRadius_lt_one (J.gen + dRho ϱ)
  set r : ℝ := 1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ with hr
  set V : UnitAddCircle → L2 := (band α N ϱ q T).indicator fun x => Umis α N j (circ x) with hV
  have hVi : Integrable V mT := integrable_bandData hα j
  have hu : ‖ξ / (r : ℂ)‖ < 1 := norm_div_ofReal_lt_one hξr
  have hw : ‖(r : ℂ) * circ x‖ < 1 := norm_ofReal_mul_circ_lt_one hr0 hr1 x
  set u : ℂ := ξ / (r : ℂ) with hu_def
  -- the trace on the circle of radius `r`
  have hΦc : Continuous fun y : UnitAddCircle => poissonInt V ((r : ℂ) * circ y) :=
    continuous_poissonInt_mul_circ V (by rw [abs_of_pos hr0]; exact hr1)
  have hΦle : ∀ y : UnitAddCircle, ‖poissonInt V ((r : ℂ) * circ y)‖ ≤ Xi ϱ q T * Real.sqrt q :=
    fun y => norm_poissonInt_bandData_le hα hϱ hq hqT hj (norm_ofReal_mul_circ_lt_one hr0 hr1 y)
  have hsemi : poissonInt (fun y => poissonInt V ((r : ℂ) * circ y)) u = poissonInt V ξ := by
    rw [poissonInt_poissonInt_mul_circ hr0 hr1 hu hVi, hu_def, ofReal_mul_div_cancel hξr]
  have h69 : Real.sqrt q / 2 ≤ ‖poissonInt V ξ‖ :=
    half_sqrt_le_norm_poissonInt_band hα hq hqT hj hG hξ hξJ hD
  have := isProbabilityMeasure_poissonMeasure hu
  have hint : Real.sqrt q / 2 ≤
      ∫ y, ‖poissonInt V ((r : ℂ) * circ y)‖ ∂poissonMeasure u := by
    rw [integral_poissonMeasure hu]
    calc Real.sqrt q / 2 ≤ ‖poissonInt V ξ‖ := h69
      _ = ‖poissonInt (fun y => poissonInt V ((r : ℂ) * circ y)) u‖ := by rw [hsemi]
      _ ≤ _ := norm_poissonInt_le hu _
  have hout : ∀ y, y ∉ obsSet α N ϱ q T j (J.gen + dRho ϱ) →
      ‖poissonInt V ((r : ℂ) * circ y)‖ ≤ Real.sqrt q / 2 / 2 := by
    intro y hy
    have hy' : ‖poissonInt V ((r : ℂ) * circ y)‖ ^ 2 < q / 16 := not_le.1 hy
    by_contra hcon
    have h1 : Real.sqrt q / 2 / 2 < ‖poissonInt V ((r : ℂ) * circ y)‖ := not_le.1 hcon
    have h2 := Real.sq_sqrt hq.le
    nlinarith
  have hA := div_le_measureReal_of_le_integral
    ((integrable_poissonMeasure_iff hu).2 (integrable_of_continuous hΦc.norm))
    (by positivity) (mul_pos hΞ hsq) hΦle hint hS hout
  have hH := poissonMeasure_real_le_exp_mul hu hw (obsSet α N ϱ q T j (J.gen + dRho ϱ))
  have hexp : Real.exp (2 * hdist u ((r : ℂ) * circ x)) ≤ Real.exp (2 * obsDist ϱ) :=
    Real.exp_le_exp.2 (by linarith)
  have hreal : cRho ϱ / Xi ϱ q T ≤
      (poissonMeasure ((r : ℂ) * circ x)).real (obsSet α N ϱ q T j (J.gen + dRho ϱ)) := by
    have h1 : Real.sqrt q / 2 / (2 * (Xi ϱ q T * Real.sqrt q)) = 1 / (4 * Xi ϱ q T) := by
      field_simp
      ring
    rw [h1] at hA
    have h2 : 1 / (4 * Xi ϱ q T) ≤ Real.exp (2 * obsDist ϱ) *
        (poissonMeasure ((r : ℂ) * circ x)).real (obsSet α N ϱ q T j (J.gen + dRho ϱ)) :=
      hA.trans (hH.trans (mul_le_mul_of_nonneg_right hexp measureReal_nonneg))
    have h3 : cRho ϱ / Xi ϱ q T =
        Real.exp (-(2 * obsDist ϱ)) * (1 / (4 * Xi ϱ q T)) := by
      rw [cRho]
      field_simp
    rw [h3, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact h2
  have := isProbabilityMeasure_poissonMeasure hw
  calc ENNReal.ofReal (cRho ϱ / Xi ϱ q T)
      ≤ ENNReal.ofReal ((poissonMeasure ((r : ℂ) * circ x)).real
          (obsSet α N ϱ q T j (J.gen + dRho ϱ))) := ENNReal.ofReal_le_ofReal hreal
    _ = poissonMeasure ((r : ℂ) * circ x) (obsSet α N ϱ q T j (J.gen + dRho ϱ)) :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Estimate (6.10) in the integrated form: if every point of the measurable set `A` lies in an
arc `J` of generation `ν` with `𝖦(z_J) ≤ T` at which `j` fails the test of cost `q`, then
`(c_ϱ/Ξ) m(A) ≤ P(X ∈ A, 𝒟♭_j(Z_{ν + d_ϱ}) ≥ q/16)` for the chain of depth `nstar + 1`. -/
theorem ofReal_mul_measure_le_chainMeasure (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ}
    (hj : j ≤ N) {ν nstar : ℕ} (hν : ν + dRho ϱ ≤ nstar) {A : Set UnitAddCircle}
    (hA : MeasurableSet A)
    (hfail : ∀ x ∈ A, ∃ J : Arc, J.gen = ν ∧ x ∈ J.set ∧ Gfun α N J.center ≤ T ∧
      ¬Passes α N ϱ q j J) :
    ENNReal.ofReal (cRho ϱ / Xi ϱ q T) * mT A ≤
      chainMeasure (nstar + 1) {θ | chainEnd (nstar + 1) θ ∈ A ∧
        q / 16 ≤ Dflat α N ϱ q T j (chainPt (nstar + 1) (ν + dRho ϱ) θ)} := by
  have hm : 1 ≤ ν + dRho ϱ := le_add_left (one_le_dRho hϱ)
  have hmn : ν + dRho ϱ ≤ nstar + 1 := hν.trans (Nat.le_succ _)
  have hS := measurableSet_obsSet α N ϱ q T j hm
  have hset : {θ | chainEnd (nstar + 1) θ ∈ A ∧
      q / 16 ≤ Dflat α N ϱ q T j (chainPt (nstar + 1) (ν + dRho ϱ) θ)} =
      {θ | chainDir (ν + dRho ϱ) θ ∈ obsSet α N ϱ q T j (ν + dRho ϱ) ∧
        chainEnd (nstar + 1) θ ∈ A} := by
    ext θ
    simp only [Set.mem_ofPred_eq, obsSet, chainPt_eq_mul_circ hm hmn θ]
    exact and_comm
  rw [hset, chainMeasure_chainDir_chainEnd hm hmn hS hA, ← setLIntegral_const]
  refine setLIntegral_mono' hA fun x hx => ?_
  obtain ⟨J, rfl, hxJ, hG, hf⟩ := hfail x hx
  rw [← poissonMeasure_apply _ hS]
  exact cRho_div_le_poissonMeasure hα hϱ hq hqT hj hG hf hxJ

end

end StrongCarleson
