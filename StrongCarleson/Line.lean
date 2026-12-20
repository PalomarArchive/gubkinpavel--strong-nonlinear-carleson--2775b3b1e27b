module

public import StrongCarleson.HalfLine

/-!
# Data on the line: the comment after Theorem 1.1 and the evolution normalized at `0`

The estimate for data on the line normalized at `−∞` (the comment after Theorem 1.1) and the
estimate for the evolution normalized at `0` (proof of Theorem 1.1 in Section 12), with heights
`log |a|²`, with estimate (11.11) for one-sided sequences as the hypothesis `StrongEstimate C` and
with the constant `πC`. The case of general `r` is in `StrongCarleson.LineNormalized`.

* `leftSupported_of_strongEstimate`: `F ∈ L²(ℝ)` vanishes to the left of `x₀` and the equation
  starts at `x₀`. To the left of `x₀` the solution is the identity. Translating `x₀` to the
  origin conjugates the solution by `diag(e^{ikx₀}, e^{−ikx₀})`, which does not change `Y₁₁`.
* `line_of_strongEstimate`: `F ∈ L²(ℝ)` and the equation starts at `0`. The reflected solution
  `Y(−s, −k)` solves the half-line problem with the potential `−F(−s)`; the two half-line
  bounds are added. The supremum over `x ≥ 0` is a lower semicontinuous, hence measurable,
  function of `k`, so the integral of the sum is the sum of the integrals.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

/-- A function in `L²(ℝ)` is integrable on every bounded interval. -/
theorem intervalIntegrable_of_memLp_two {F : ℝ → ℂ} (hF : MemLp F 2 volume) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  ((hF.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- Where the potential vanishes to the left of `x₀`, the solution is the identity. -/
theorem eq_one_of_ae_zero {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsScattering F k x₀ S Y)
    (hF0 : ∀ᵐ x ∂volume, x < x₀ → F x = 0) {x : ℝ} (hx : x ∈ S) (hle : x ≤ x₀) : Y x = 1 := by
  rw [h.2 x hx]
  have h0 : ∫ t in x₀..x, scatGen F k t * Y t =
      ∫ _t in x₀..x, (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hF0, (countable_singleton x₀).ae_notMem volume] with t ht ht0 htI
    rw [uIoc_of_ge hle] at htI
    have hlt : t < x₀ := lt_of_le_of_ne htI.2 ht0
    simp [scatGen, ht hlt, potMatrix_zero]
  rw [h0, intervalIntegral.integral_zero, add_zero]

/-- The supremum of the heights over `x ≥ 0` is a measurable function of `k`. -/
theorem measurable_iSup_nonneg {F : ℝ → ℂ} (hF : ∀ R : ℝ, IntervalIntegrable F volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsScattering F k 0 (Ici 0) (Y k)) :
    Measurable fun k => ⨆ x : ℝ, ⨆ _ : 0 ≤ x, hgt (Y k x 0 0) :=
  (lowerSemicontinuous_biSup fun x hx =>
    (continuous_hgt.comp ((continuous_param (hF x)
      (fun k => (hY k).isEvolution Icc_subset_Ici_self)
      (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩)).matrix_elem 0 0)).lowerSemicontinuous).measurable

end Sec13

open Sec13 in
/-- **The comment after Theorem 1.1**, data normalized at `−∞`, with the constant `πC`, where `C` is
a constant in estimate (1.6): if `F ∈ L²(ℝ)` vanishes almost everywhere to the left of `x₀` and
`Y(·,k)` solves the equation on `ℝ` with `Y(x₀,k) = I`, then `∫_ℝ sup_{x∈ℝ} log|Y₁₁(x,k)|² dk ≤ πC
∫_ℝ |F|²`. -/
theorem leftSupported_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ x₀ : ℝ, (∀ᵐ x ∂volume, x < x₀ → F x = 0) →
        ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k x₀ Set.univ (Y k)) →
          ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
            ENNReal.ofReal (Real.pi * C * ∫ x, ‖F x‖ ^ 2) := by
  intro F hF x₀ hF0 Y hY
  set F' : ℝ → ℂ := fun s => F (x₀ + s) with hF'
  have hF'L : MemLp F' 2 volume := hF.comp_measurePreserving (measurePreserving_add_left volume x₀)
  set W : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k s =>
    diagU (shiftPhase k x₀)⁻¹ * Y k (x₀ + s) * diagU (shiftPhase k x₀) with hW
  have hWs : ∀ k, IsScattering F' k 0 (Ici 0) (W k) := fun k =>
    ((hY k).shift ordConnected_univ (mem_univ _)
      (fun x _ => intervalIntegrable_of_memLp_two hF _ _)).mono fun _ _ => mem_univ _
  have hW00 : ∀ k s, W k s 0 0 = Y k (x₀ + s) 0 0 := fun k s =>
    diagU_conj_apply (shiftPhase_ne_zero k x₀) _
  have hsq : Integrable (fun s => ‖F' s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF'L.aestronglyMeasurable).1 hF'L
  have hint : ∫ s in Ioi 0, ‖F' s‖ ^ 2 ≤ ∫ x, ‖F x‖ ^ 2 := by
    rw [← integral_add_left_eq_self (fun x => ‖F x‖ ^ 2) x₀]
    exact setIntegral_le_integral hsq (Eventually.of_forall fun s => sq_nonneg _)
  refine le_trans (lintegral_mono fun k => iSup_le fun x => ?_)
    ((halfLine_of_strongEstimate hC h F' (hF'L.restrict _) W hWs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hint (by positivity))))
  rcases le_total x₀ x with hle | hle
  · have hs : 0 ≤ x - x₀ := sub_nonneg.2 hle
    have := le_iSup₂ (f := fun s (_ : 0 ≤ s) => ENNReal.ofReal (Real.log (‖W k s 0 0‖ ^ 2)))
      (x - x₀) hs
    simpa only [hW00, add_sub_cancel] using this
  · rw [eq_one_of_ae_zero (hY k) hF0 (mem_univ x) hle]
    simp

open Sec13 in
/-- **The evolution normalized at `0`**, with the constant `πC`, where `C` is a constant in estimate
(1.6): for `F ∈ L²(ℝ)` and the solutions on `ℝ` with `Y(0,k) = I`,
`∫_ℝ sup_{x∈ℝ} log|Y₁₁(x,k)|² dk ≤ πC ∫_ℝ |F|²`. -/
theorem line_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 Set.univ (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (Real.pi * C * ∫ x, ‖F x‖ ^ 2) := by
  intro F hF Y hY
  have hsq : Integrable (fun x => ‖F x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  -- the right half-line
  have hYr : ∀ k, IsScattering F k 0 (Ici 0) (Y k) := fun k => (hY k).mono (subset_univ _)
  have hA := halfLine_of_strongEstimate hC h F (hF.restrict _) Y hYr
  have hAm := measurable_iSup_nonneg (fun R => intervalIntegrable_of_memLp_two hF 0 R) hYr
  -- the left half-line, reflected
  set F' : ℝ → ℂ := fun s => -F (-s) with hF'
  have hF'L : MemLp F' 2 volume :=
    (hF.comp_measurePreserving (Measure.measurePreserving_neg volume)).neg
  set Z : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k s => Y (-k) (-s) with hZ
  have hZs : ∀ k, IsScattering F' k 0 (Ici 0) (Z k) := fun k => by
    have := (hY (-k)).reflect
    rw [neg_neg, neg_zero] at this
    exact this.mono fun _ _ => mem_univ _
  have hB := halfLine_of_strongEstimate hC h F' (hF'L.restrict _) Z hZs
  have hBint : ∫ s in Ioi 0, ‖F' s‖ ^ 2 = ∫ x in Iic 0, ‖F x‖ ^ 2 := by
    have := integral_comp_neg_Ioi 0 (fun x => ‖F x‖ ^ 2)
    simpa [F'] using this
  have hBk : ∫⁻ k, ⨆ s : ℝ, ⨆ _ : 0 ≤ s, ENNReal.ofReal (Real.log (‖Y k (-s) 0 0‖ ^ 2)) =
      ∫⁻ k, ⨆ s : ℝ, ⨆ _ : 0 ≤ s, ENNReal.ofReal (Real.log (‖Z k s 0 0‖ ^ 2)) :=
    ((Measure.measurePreserving_neg volume).lintegral_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun k => ⨆ s : ℝ, ⨆ _ : 0 ≤ s, ENNReal.ofReal (Real.log (‖Y k (-s) 0 0‖ ^ 2)))).symm
  calc ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2))
      ≤ ∫⁻ k : ℝ, ((⨆ x : ℝ, ⨆ _ : 0 ≤ x, hgt (Y k x 0 0)) +
          ⨆ s : ℝ, ⨆ _ : 0 ≤ s, ENNReal.ofReal (Real.log (‖Y k (-s) 0 0‖ ^ 2))) := by
        refine lintegral_mono fun k => iSup_le fun x => ?_
        rcases le_total 0 x with hx | hx
        · exact le_add_right (le_iSup₂ (f := fun x (_ : 0 ≤ x) => hgt (Y k x 0 0)) x hx)
        · have := le_iSup₂ (f := fun s (_ : 0 ≤ s) =>
            ENNReal.ofReal (Real.log (‖Y k (-s) 0 0‖ ^ 2))) (-x) (neg_nonneg.2 hx)
          rw [neg_neg] at this
          exact le_add_left this
    _ = (∫⁻ k : ℝ, ⨆ x : ℝ, ⨆ _ : 0 ≤ x, hgt (Y k x 0 0)) +
          ∫⁻ k, ⨆ s : ℝ, ⨆ _ : 0 ≤ s, ENNReal.ofReal (Real.log (‖Y k (-s) 0 0‖ ^ 2)) :=
        lintegral_add_left hAm _
    _ ≤ ENNReal.ofReal (Real.pi * C * ∫ x in Ioi 0, ‖F x‖ ^ 2) +
          ENNReal.ofReal (Real.pi * C * ∫ x in Iic 0, ‖F x‖ ^ 2) := by
        rw [hBk, ← hBint]
        exact add_le_add hA hB
    _ = ENNReal.ofReal (Real.pi * C * ∫ x, ‖F x‖ ^ 2) := by
        have hpos : ∀ s : Set ℝ, 0 ≤ Real.pi * C * ∫ x in s, ‖F x‖ ^ 2 := fun s =>
          mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)
        rw [← ENNReal.ofReal_add (hpos _) (hpos _), ← mul_add, add_comm,
          intervalIntegral.integral_Iic_add_Ioi hsq.integrableOn hsq.integrableOn]

end StrongCarleson
