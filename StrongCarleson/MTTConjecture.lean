module

public import StrongCarleson.TwoParameter

/-!
# Conjecture 1.2 of Muscalu, Tao and Thiele

The comment after Theorem 1.1, estimate (1.3): if `F ∈ L²(ℝ)` vanishes to the left of a point,
the evolution `G(t,ξ)` normalized by `G(−∞,ξ) = Id` satisfies
`∫_ℝ sup_t log |a(t,ξ)| dξ ≤ C ‖F‖²_{L²(ℝ)}`, which is the square of estimate (1.3) and the form
of Conjecture 1.2 in Muscalu, Tao and Thiele (arXiv:math/0205139), stated there for compactly
supported `F`.

The normalization at `−∞` is the integral equation `G(t) = Id + ∫_{(−∞,t]} X(F e^{2iξ·}) G`.
If `F = 0` almost everywhere on `(−∞, R)`, the integral over `(−∞, r]` vanishes for `r = R − 1`,
so `G = Id` on `(−∞, r]` and `G` solves the equation with the value `Id` at `r`. By uniqueness
`G(t,ξ) = G_{[r,t)}(ξ)` for `t > r`, and Theorem 1.1 (`lineIntervalEstimate'`) bounds the
supremum.

* `isScattering_of_leftSupported`, `eq_integral_Iic_of_isScattering`: the solutions normalized
  at `−∞` are exactly the evolutions normalized at `r`; in particular they exist.
* `mttConjecture'`: existence and the estimate, with the constant of Theorem 1.1.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory Set

namespace StrongCarleson

namespace MTT

open Sec13

variable {F : ℝ → ℂ} {ξ R : ℝ} {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}

/-- Where `F` vanishes, so does the integrand of the evolution equation. -/
theorem integrand_ae_zero (hR : ∀ᵐ u ∂volume, u < R → F u = 0) {t : ℝ} (ht : t < R) :
    ∀ᵐ v ∂volume, v ∈ Iic t → scatGen F ξ v * G v = 0 := by
  filter_upwards [hR] with v hv hvt
  simp [scatGen, hv (lt_of_le_of_lt hvt ht), potMatrix_zero]

/-- The integrand of the evolution equation is integrable on every half-line `(−∞, t]`. -/
theorem integrableOn_Iic (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (hR : ∀ᵐ u ∂volume, u < R → F u = 0) (hG : Continuous G) (t : ℝ) :
    IntegrableOn (fun v => scatGen F ξ v * G v) (Iic t) volume := by
  have h0 : IntegrableOn (fun v => scatGen F ξ v * G v) (Iic (R - 1)) volume :=
    integrableOn_zero.congr_fun_ae ((ae_restrict_iff' measurableSet_Iic).2
      ((integrand_ae_zero hR (by linarith : R - 1 < R)).mono fun v hv hvI => (hv hvI).symm))
  have hI : IntegrableOn (fun v => scatGen F ξ v * G v) (Ioc (R - 1) (max t (R - 1))) volume :=
    (((intervalIntegrable_scatGen (hF (R - 1) (max t (R - 1))) ξ).mul_continuousOn
      hG.continuousOn).1)
  have hU := h0.union hI
  rw [Iic_union_Ioc_eq_Iic (le_max_right t (R - 1))] at hU
  exact hU.mono_set (Iic_subset_Iic.2 (le_max_left t (R - 1)))

/-- The integral over `(−∞, t]` is the integral over `[R − 1, t]`. -/
theorem integral_Iic_eq (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (hR : ∀ᵐ u ∂volume, u < R → F u = 0) (hG : Continuous G) (t : ℝ) :
    ∫ v in Iic t, scatGen F ξ v * G v = ∫ v in (R - 1)..t, scatGen F ξ v * G v := by
  have h0 : ∫ v in Iic (R - 1), scatGen F ξ v * G v = 0 :=
    setIntegral_eq_zero_of_ae_eq_zero (integrand_ae_zero hR (by linarith))
  have h := intervalIntegral.integral_Iic_sub_Iic (integrableOn_Iic hF hR hG (ξ := ξ) (R - 1))
    (integrableOn_Iic hF hR hG (ξ := ξ) t)
  rwa [h0, sub_zero] at h

/-- A solution normalized at `−∞` of the equation with `F` vanishing to the left of `R` is the
evolution normalized at `R − 1`. -/
theorem isScattering_of_leftSupported (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (hR : ∀ᵐ u ∂volume, u < R → F u = 0) (hG : Continuous G)
    (hGe : ∀ t, G t = 1 + ∫ v in Iic t, scatGen F ξ v * G v) :
    IsScattering F ξ (R - 1) univ G :=
  ⟨hG.continuousOn, fun t _ => by rw [hGe t, integral_Iic_eq hF hR hG t]⟩

/-- Conversely, the evolution normalized at `R − 1` is normalized at `−∞`. -/
theorem eq_integral_Iic_of_isScattering (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b)
    (hR : ∀ᵐ u ∂volume, u < R → F u = 0) (hS : IsScattering F ξ (R - 1) univ G) :
    Continuous G ∧ ∀ t, G t = 1 + ∫ v in Iic t, scatGen F ξ v * G v := by
  have hG : Continuous G := continuousOn_univ.1 hS.1
  exact ⟨hG, fun t => by rw [integral_Iic_eq hF hR hG t, ← hS.2 t (mem_univ t)]⟩

/-- Left of `R − 1` the solution normalized at `−∞` is the identity. -/
theorem eq_one_of_le (hR : ∀ᵐ u ∂volume, u < R → F u = 0)
    (hGe : ∀ t, G t = 1 + ∫ v in Iic t, scatGen F ξ v * G v) {t : ℝ} (ht : t ≤ R - 1) :
    G t = 1 := by
  rw [hGe t, setIntegral_eq_zero_of_ae_eq_zero (integrand_ae_zero hR (by linarith)), add_zero]

end MTT

open MTT TwoParam Sec13

/-- **Conjecture 1.2 of Muscalu, Tao and Thiele** (estimate (1.3), squared) for `F ∈ L²(ℝ)`
vanishing to the left of a point: the evolution normalized at `−∞` exists, and every such
evolution satisfies the estimate. -/
theorem mttConjecture' :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → (∃ R : ℝ, ∀ᵐ u ∂volume, u < R → F u = 0) →
      (∀ ξ : ℝ, ∃ Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          Continuous Y ∧ ∀ t, Y t = 1 + ∫ v in Set.Iic t, scatGen F ξ v * Y v) ∧
      ∀ G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ ξ, Continuous (G ξ) ∧ ∀ t, G ξ t = 1 + ∫ v in Set.Iic t, scatGen F ξ v * G ξ v) →
        ∫⁻ ξ : ℝ, ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖G ξ t 0 0‖) ≤
          ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := lineIntervalEstimate'
  refine ⟨C, hC, fun F hF ⟨R, hR⟩ => ?_⟩
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := intervalIntegrable_of_memLp_two hF
  refine ⟨fun ξ => ⟨_, eq_integral_Iic_of_isScattering hFi hR
    (isScattering_lineEvolution hFi (R - 1) ξ)⟩, fun G hG => ?_⟩
  refine (lintegral_mono fun ξ => ?_).trans (h F hF)
  have hS := isScattering_of_leftSupported hFi hR (hG ξ).1 (hG ξ).2
  refine iSup_le fun t => ?_
  rcases le_or_gt t (R - 1) with ht | ht
  · simp [eq_one_of_le hR (hG ξ).2 ht]
  · rw [← lineEvolution_eq hFi hS t]
    exact le_iSup_of_le (R - 1) (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

end StrongCarleson
