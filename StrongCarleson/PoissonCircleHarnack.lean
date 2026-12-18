module

public import StrongCarleson.PoissonCircleJensen
public import StrongCarleson.HyperbolicDist

/-!
# Harnack's inequality for the Poisson kernel

Section 5.2 of the manuscript. All uses of Harnack's inequality there are for Poisson integrals
of nonnegative boundary functions or measures, so it is enough to compare the kernels:

* `poissonKernel_circ_le_mul`: `P(z,ζ) ≤ (1 + ρ) / (1 - ρ) · P(w,ζ)`, `ρ = pdist z w`;
* `exp_two_mul_hdist`: `(1 + ρ) / (1 - ρ) = exp (2 β(z,w))`;
* `poissonInt_le_exp_mul`: inequality (5.2) for `P[φ]`, `φ ≥ 0`;
* `setIntegral_poissonKernel_le_exp_mul`, `poissonMeasure_le_exp_smul`: comparison of the
  harmonic measures, `ω_z ≤ exp (2 β(z,w)) ω_w`.

The kernel inequality follows from `P(z,ζ) / P(w,ζ) = P(τz, τζ)` with `τ = φ_{-w}`, written
out through `mob_sub_mob` and `one_sub_pdist_sq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric ComplexConjugate
open scoped ENNReal

namespace StrongCarleson

/-! ### The kernel inequality -/

/-- On the unit circle `|1 - conj w * ζ| = |ζ - w|`. -/
theorem norm_one_sub_conj_mul_circ (w : ℂ) (x : UnitAddCircle) :
    ‖1 - conj w * circ x‖ = ‖circ x - w‖ := by
  have h1 : conj (circ x) * circ x = 1 := by
    rw [Complex.conj_mul', norm_circ]
    simp
  have h2 : 1 - conj w * circ x = conj (circ x - w) * circ x := by
    rw [map_sub, sub_mul, h1]
  rw [h2, norm_mul, RCLike.norm_conj, norm_circ, mul_one]

/-- `φ_{-w}` maps the unit circle to itself. -/
theorem norm_mob_circ {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) : ‖mob (-w) (circ x)‖ = 1 := by
  have h := one_sub_norm_mob_sq (a := -w) (v := circ x) (by rwa [norm_neg])
    (by rw [norm_circ])
  rw [norm_circ] at h
  have h2 : ‖mob (-w) (circ x)‖ ^ 2 = 1 := by
    have h3 : 1 - ‖mob (-w) (circ x)‖ ^ 2 = 0 := by rw [h]; simp
    linarith
  nlinarith [norm_nonneg (mob (-w) (circ x))]

/-- `|φ_{-w}(ζ) - φ_{-w}(z)| = |ζ - z| (1 - |w|²) / (|1 - conj w * z| |ζ - w|)` for `|ζ| = 1`. -/
theorem norm_mob_circ_sub_mob {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    ‖mob (-w) (circ x) - mob (-w) z‖ =
      ‖circ x - z‖ * (1 - ‖w‖ ^ 2) / (‖1 - conj w * z‖ * ‖circ x - w‖) := by
  have h := mob_sub_mob (a := -w) (p := z) (q := circ x) (by rwa [norm_neg]) hz.le
    (by rw [norm_circ])
  have h1 : (1 : ℂ) + conj (-w) * z = 1 - conj w * z := by simp [sub_eq_add_neg]
  have h2 : (1 : ℂ) + conj (-w) * circ x = 1 - conj w * circ x := by simp [sub_eq_add_neg]
  rw [h, h1, h2, norm_neg, norm_div, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (one_sub_norm_sq_pos hw).le, norm_one_sub_conj_mul_circ]

/-- **Harnack's inequality** for the Poisson kernel, in terms of the pseudo-hyperbolic
distance. -/
theorem poissonKernel_circ_le_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    poissonKernel 0 z (circ x) ≤
      (1 + pdist z w) / (1 - pdist z w) * poissonKernel 0 w (circ x) := by
  have hρ0 := pdist_nonneg z w
  have hρ1 := pdist_lt_one hz hw
  have hA : 0 < ‖circ x - z‖ := norm_pos_iff.mpr (circ_sub_ne_zero hz x)
  have hB : 0 < ‖circ x - w‖ := norm_pos_iff.mpr (circ_sub_ne_zero hw x)
  have hN : 0 < ‖1 - conj w * z‖ := norm_one_sub_conj_mul_pos hw hz
  have ha := one_sub_norm_sq_pos hw
  -- `1 - ρ ≤ |τζ - τz|`
  have hD : 1 - pdist z w ≤ ‖mob (-w) (circ x) - mob (-w) z‖ := by
    have h := norm_sub_norm_le (mob (-w) (circ x)) (mob (-w) z)
    rwa [norm_mob_circ hw, ← pdist_eq_norm_mob, pdist_comm] at h
  rw [norm_mob_circ_sub_mob hz hw, le_div_iff₀ (mul_pos hN hB)] at hD
  have h1 : (1 - pdist z w) ^ 2 * (‖1 - conj w * z‖ * ‖circ x - w‖) ^ 2 ≤
      (‖circ x - z‖ * (1 - ‖w‖ ^ 2)) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (mul_pos hN hB).le) hD 2
  have h2 : (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) = (1 - pdist z w ^ 2) * ‖1 - conj w * z‖ ^ 2 := by
    rw [pdist_comm, one_sub_pdist_sq hw hz, div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
  rw [poissonKernel_circ, poissonKernel_circ, div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (mul_pos (by linarith) (by positivity))]
  refine le_of_mul_le_mul_left ?_ ha
  calc (1 - ‖w‖ ^ 2) * ((1 - ‖z‖ ^ 2) * ((1 - pdist z w) * ‖circ x - w‖ ^ 2))
      = (1 + pdist z w) *
          ((1 - pdist z w) ^ 2 * (‖1 - conj w * z‖ * ‖circ x - w‖) ^ 2) := by
        rw [mul_pow]
        linear_combination ((1 - pdist z w) * ‖circ x - w‖ ^ 2) * h2
    _ ≤ (1 + pdist z w) * (‖circ x - z‖ * (1 - ‖w‖ ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (1 - ‖w‖ ^ 2) * ((1 + pdist z w) * (1 - ‖w‖ ^ 2) * ‖circ x - z‖ ^ 2) := by ring

/-- `(1 + ρ) / (1 - ρ) = exp (2 β(z,w))` for the pseudo-hyperbolic distance `ρ`. -/
theorem exp_two_mul_hdist {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.exp (2 * hdist z w) = (1 + pdist z w) / (1 - pdist z w) := by
  have hρ0 := pdist_nonneg z w
  have hρ1 := pdist_lt_one hz hw
  rw [hdist, two_mul, Real.exp_add, Real.exp_artanh (pdist_mem_Ioo hz hw), ← sq,
    Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]

/-- **Harnack's inequality** for the Poisson kernel: `P(z,ζ) ≤ exp (2 β(z,w)) P(w,ζ)`. -/
theorem poissonKernel_circ_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (x : UnitAddCircle) :
    poissonKernel 0 z (circ x) ≤ Real.exp (2 * hdist z w) * poissonKernel 0 w (circ x) := by
  rw [exp_two_mul_hdist hz hw]
  exact poissonKernel_circ_le_mul hz hw x

/-! ### Consequences for Poisson integrals and harmonic measure -/

/-- Inequality (5.2): Harnack's inequality for the Poisson integral of a nonnegative function. -/
theorem poissonInt_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) {φ : UnitAddCircle → ℝ}
    (h0 : 0 ≤ᵐ[mT] φ) : poissonInt φ z ≤ Real.exp (2 * hdist z w) * poissonInt φ w := by
  by_cases hφ : Integrable φ mT
  swap
  · rw [poissonInt_of_not_integrable hz hφ, poissonInt_of_not_integrable hw hφ, mul_zero]
  rw [poissonInt, poissonInt, ← integral_const_mul]
  refine integral_mono_ae (integrable_poissonKernel_smul hz hφ)
    ((integrable_poissonKernel_smul hw hφ).const_mul _) (h0.mono fun x hx => ?_)
  simp only [smul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (poissonKernel_circ_le_exp_mul hz hw x) hx

/-- The lower Harnack bound: `exp (-2 β(z,w)) P[φ](w) ≤ P[φ](z)` for `φ ≥ 0`. -/
theorem exp_neg_mul_poissonInt_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    {φ : UnitAddCircle → ℝ} (h0 : 0 ≤ᵐ[mT] φ) :
    Real.exp (-(2 * hdist z w)) * poissonInt φ w ≤ poissonInt φ z := by
  have h := poissonInt_le_exp_mul hw hz h0
  rw [hdist_comm] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

/-- Comparison of harmonic measures of a set, as integrals of the Poisson kernels. -/
theorem setIntegral_poissonKernel_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    ∫ x in S, poissonKernel 0 z (circ x) ∂mT ≤
      Real.exp (2 * hdist z w) * ∫ x in S, poissonKernel 0 w (circ x) ∂mT := by
  rw [← integral_const_mul]
  exact setIntegral_mono (integrable_poissonKernel_circ hz).integrableOn
    ((integrable_poissonKernel_circ hw).integrableOn.const_mul _)
    fun x => poissonKernel_circ_le_exp_mul hz hw x

/-- Comparison of harmonic measures of a set, as lower Lebesgue integrals. -/
theorem setLIntegral_poissonKernel_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    ∫⁻ x in S, ENNReal.ofReal (poissonKernel 0 z (circ x)) ∂mT ≤
      ENNReal.ofReal (Real.exp (2 * hdist z w)) *
        ∫⁻ x in S, ENNReal.ofReal (poissonKernel 0 w (circ x)) ∂mT := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (poissonKernel_circ_le_exp_mul hz hw x)

/-- Comparison of harmonic measures: `ω_z ≤ exp (2 β(z,w)) ω_w`. -/
theorem poissonMeasure_le_exp_smul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    poissonMeasure z ≤ ENNReal.ofReal (Real.exp (2 * hdist z w)) • poissonMeasure w := by
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, poissonMeasure_apply z hS,
    poissonMeasure_apply w hS]
  exact setLIntegral_poissonKernel_le_exp_mul hz hw S

/-- Comparison of harmonic measures of an arbitrary set. -/
theorem poissonMeasure_apply_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    poissonMeasure z S ≤ ENNReal.ofReal (Real.exp (2 * hdist z w)) * poissonMeasure w S :=
  Measure.le_iff'.mp (poissonMeasure_le_exp_smul hz hw) S

/-- Comparison of harmonic measures of an arbitrary set, as real numbers. -/
theorem poissonMeasure_real_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (S : Set UnitAddCircle) :
    (poissonMeasure z).real S ≤ Real.exp (2 * hdist z w) * (poissonMeasure w).real S := by
  have := isProbabilityMeasure_poissonMeasure hw
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (poissonMeasure w) S))
    (poissonMeasure_apply_le_exp_mul hz hw S)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h

end StrongCarleson
