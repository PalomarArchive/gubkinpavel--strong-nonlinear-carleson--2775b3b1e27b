module

public import StrongCarleson.Interfaces

/-!
# Circle averages and integrals over `UnitAddCircle`

The normalized arc length `m` is the Haar probability measure `mT` on `UnitAddCircle`; the
point of the circle with parameter `x` is `circ x = e^{2πix}`. Mathlib's mean value theorems are
stated for `Real.circleAverage`; this file identifies the two averages.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

theorem volume_unitAddCircle : (volume : Measure UnitAddCircle) = mT := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

/-- `circ` at the class of a real number. -/
theorem circ_coe (t : ℝ) : circ (t : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * t) := by
  rw [circ, AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]
  simp

@[simp] theorem norm_circ (x : UnitAddCircle) : ‖circ x‖ = 1 := by simp [circ]

theorem continuous_circ : Continuous circ :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

/-- The circle average over the unit circle is the integral against `m`. -/
theorem circleAverage_eq_integral_circ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : Real.circleAverage f 0 1 = ∫ x, f (circ x) ∂mT := by
  rw [← volume_unitAddCircle, ← UnitAddCircle.intervalIntegral_preimage 0, Real.circleAverage_def]
  simp only [circ_coe, zero_add]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun θ => f (circleMap 0 1 θ)) (2 * Real.pi)
  rw [mul_zero, mul_one] at h
  rw [← h, smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]

end StrongCarleson
