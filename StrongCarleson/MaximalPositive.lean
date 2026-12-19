module

public import StrongCarleson.MaximalNontangential
public import StrongCarleson.CountDefs

/-!
# Lemma 5.2: positive harmonic functions on dyadic arcs

Lemma 5.2 of the manuscript for `𝖯 = P[h]` with `h ≥ 0` continuous on the circle: for a dyadic
arc `I` and `λ > 0`, the union of the dyadic arcs `Q ⊆ I` with `𝖯(z_Q) ≥ λ` has measure at most
`C₅ |I| 𝖯(z_I) / λ`, with the absolute constant `C₅ = 24 (1 + π)² · 8 (2 + π)²` (`arcConst`).

The proof follows the manuscript. For `Q ⊆ I` the kernels satisfy
`p_{z_Q} ≤ 4 p_{z_I} + 4 (1 + π)² |I| p_{z_Q} p_{z_I}` (`poissonKernel_center_le`); integrating
against `h` and using the nontangential estimate (F8) at the points of `Q` gives
`𝖯(z_Q) ≤ 4 𝖯(z_I) + 4 (1 + π)² |I| C 𝖬(h p_{z_I})(x)` for `x ∈ Q`. If `λ ≤ 8 𝖯(z_I)` the
claim follows from the size of `I`, otherwise from the weak type `(1,1)` of `𝖬`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace StrongCarleson

/-- The absolute constant `C₅` of Lemma 5.2. -/
def arcConst : ℝ := 24 * (1 + Real.pi) ^ 2 * ntConst (1 + Real.pi)

theorem arcConst_pos : 0 < arcConst := by
  have := ntConst_pos (A := 1 + Real.pi) (by positivity)
  unfold arcConst
  positivity

theorem eight_le_arcConst : 8 ≤ arcConst := by
  have h1 : (1 : ℝ) ≤ (1 + Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.pi_pos])
  have h2 : (1 : ℝ) ≤ (1 + (1 + Real.pi)) ^ 2 := one_le_pow₀ (by linarith [Real.pi_pos])
  unfold arcConst ntConst
  nlinarith

/-- The ratio of the Poisson kernels at the centers of nested arcs: for `Q ⊆ I`
`p_{z_Q} ≤ 4 p_{z_I} + 4 (1 + π)² |I| p_{z_Q} p_{z_I}`. -/
theorem poissonKernel_center_le {Q I : Arc} (h : Q ≤ I) (y : UnitAddCircle) :
    poissonKernel 0 Q.center (circ y) ≤ 4 * poissonKernel 0 I.center (circ y) +
      4 * (1 + Real.pi) ^ 2 * I.len *
        (poissonKernel 0 Q.center (circ y) * poissonKernel 0 I.center (circ y)) := by
  have hq := Q.len_pos
  have hqi : Q.len ≤ I.len := Arc.len_le_len_of_le h
  have hi1 := I.len_le_one
  have hPq := poissonKernel_circ_nonneg Q.norm_center_lt_one y
  have ha : 0 < ‖circ y - Q.center‖ := norm_pos_iff.mpr (circ_sub_ne_zero Q.norm_center_lt_one y)
  have hb : 0 < ‖circ y - I.center‖ := norm_pos_iff.mpr (circ_sub_ne_zero I.norm_center_lt_one y)
  have hcc : ‖Q.center - I.center‖ ≤ (1 + Real.pi) * I.len :=
    (Arc.norm_center_sub_center_le h).trans (by gcongr; linarith)
  have hba : ‖circ y - I.center‖ ≤ ‖circ y - Q.center‖ + (1 + Real.pi) * I.len :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by gcongr)
  have hb2 : ‖circ y - I.center‖ ^ 2 ≤
      2 * ‖circ y - Q.center‖ ^ 2 + 2 * ((1 + Real.pi) * I.len) ^ 2 := by
    have h1 := pow_le_pow_left₀ hb.le hba 2
    nlinarith [sq_nonneg (‖circ y - Q.center‖ - (1 + Real.pi) * I.len)]
  have hPqa : poissonKernel 0 Q.center (circ y) * ‖circ y - Q.center‖ ^ 2 =
      Q.len * (2 - Q.len) := by
    rw [poissonKernel_circ, Arc.norm_center, div_mul_cancel₀ _ (by positivity)]
    ring
  have hkey : poissonKernel 0 Q.center (circ y) * ‖circ y - I.center‖ ^ 2 ≤
      (4 + 4 * (1 + Real.pi) ^ 2 * I.len * poissonKernel 0 Q.center (circ y)) *
        (1 - ‖I.center‖ ^ 2) := by
    rw [Arc.norm_center]
    have h1 : poissonKernel 0 Q.center (circ y) * ‖circ y - I.center‖ ^ 2 ≤
        2 * (Q.len * (2 - Q.len)) +
          2 * ((1 + Real.pi) * I.len) ^ 2 * poissonKernel 0 Q.center (circ y) := by
      rw [← hPqa]
      nlinarith [mul_le_mul_of_nonneg_left hb2 hPq]
    have h2 : 2 * (Q.len * (2 - Q.len)) ≤ 4 * I.len := by nlinarith
    have h3 : 0 ≤ (1 + Real.pi) ^ 2 * I.len ^ 2 * poissonKernel 0 Q.center (circ y) := by
      positivity
    have h4 : I.len ≤ 1 - (1 - I.len) ^ 2 := by nlinarith [I.len_pos]
    have h5 : 0 ≤ (1 + Real.pi) ^ 2 * I.len * poissonKernel 0 Q.center (circ y) := by
      have := I.len_pos
      positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 h5]
  have hdiv : poissonKernel 0 Q.center (circ y) ≤
      (4 + 4 * (1 + Real.pi) ^ 2 * I.len * poissonKernel 0 Q.center (circ y)) *
        (1 - ‖I.center‖ ^ 2) / ‖circ y - I.center‖ ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr hkey
  rw [poissonKernel_circ I.center]
  rw [mul_div_assoc] at hdiv
  linarith

/-- For `Q ⊆ I`: `P[h](z_Q) ≤ 4 P[h](z_I) + 4 (1 + π)² |I| P[h p_{z_I}](z_Q)`. -/
theorem poissonInt_center_le {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    {Q I : Arc} (h : Q ≤ I) :
    poissonInt φ Q.center ≤ 4 * poissonInt φ I.center + 4 * (1 + Real.pi) ^ 2 * I.len *
      poissonInt (fun y => poissonKernel 0 I.center (circ y) * φ y) Q.center := by
  have hcQ := continuous_poissonKernel_circ Q.norm_center_lt_one
  have hcI := continuous_poissonKernel_circ I.norm_center_lt_one
  have hi1 : Integrable (fun y => poissonKernel 0 I.center (circ y) • φ y) mT :=
    integrable_of_continuous (hcI.smul hφ)
  have hi2 : Integrable (fun y => poissonKernel 0 Q.center (circ y) •
      (poissonKernel 0 I.center (circ y) * φ y)) mT :=
    integrable_of_continuous (hcQ.smul (hcI.mul hφ))
  unfold poissonInt
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _)
    (hi2.const_mul _)]
  refine integral_mono (integrable_of_continuous (hcQ.smul hφ))
    ((hi1.const_mul _).add (hi2.const_mul _)) fun y => ?_
  have hk := mul_le_mul_of_nonneg_right (poissonKernel_center_le h y) (h0 y)
  simp only [smul_eq_mul]
  linarith

/-- The pointwise step of Lemma 5.2: if `Q ⊆ I`, `𝖯(z_Q) ≥ λ > 8 𝖯(z_I)`, then the maximal
function of `h p_{z_I}` is large on `Q`. -/
theorem arc_set_subset_HLmax {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    {Q I : Arc} (h : Q ≤ I) {lam : ℝ} (hQ : lam ≤ poissonInt φ Q.center)
    (hI : 8 * poissonInt φ I.center < lam) :
    Q.set ⊆ {x | ENNReal.ofReal (lam / (8 * (1 + Real.pi) ^ 2 * I.len * ntConst (1 + Real.pi))) <
      HLmax (fun y => poissonKernel 0 I.center (circ y) * φ y) x} := by
  intro x hx
  have hC := ntConst_pos (A := 1 + Real.pi) (by positivity)
  have hi := I.len_pos
  have hψ0 : ∀ y, 0 ≤ poissonKernel 0 I.center (circ y) * φ y := fun y =>
    mul_nonneg (poissonKernel_circ_nonneg I.norm_center_lt_one y) (h0 y)
  have hcone : ‖Q.center - circ x‖ ≤ (1 + Real.pi) * (1 - ‖Q.center‖) := by
    rw [Arc.norm_center, sub_sub_cancel]
    exact Arc.norm_center_sub_circ_le hx
  have hnt := ofReal_poissonInt_le_HLmax (A := 1 + Real.pi) (by positivity) hψ0
    Q.norm_center_lt_one hcone
  have hle := poissonInt_center_le hφ h0 h
  have hW : lam / (8 * (1 + Real.pi) ^ 2 * I.len) <
      poissonInt (fun y => poissonKernel 0 I.center (circ y) * φ y) Q.center := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  change ENNReal.ofReal _ < HLmax _ x
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := hnt.trans (mul_le_mul' le_rfl hcon)
  rw [← ENNReal.ofReal_mul hC.le] at h1
  have h2 : ntConst (1 + Real.pi) *
      (lam / (8 * (1 + Real.pi) ^ 2 * I.len * ntConst (1 + Real.pi))) =
      lam / (8 * (1 + Real.pi) ^ 2 * I.len) := by
    field_simp
  rw [h2] at h1
  have hl : 0 < lam := by
    have := poissonInt_nonneg I.norm_center_lt_one (φ := φ) (Filter.Eventually.of_forall h0)
    linarith
  have hq : 0 ≤ lam / (8 * (1 + Real.pi) ^ 2 * I.len) := by positivity
  exact absurd ((ENNReal.ofReal_le_ofReal_iff hq).mp h1) (not_le.mpr hW)

/-- Lemma 5.2 for Poisson integrals of continuous nonnegative functions, for an arbitrary
family of dyadic arcs `Q ⊆ I` with `𝖯(z_Q) ≥ λ` (in particular for the family of all such
arcs): the union has measure at most `C₅ |I| 𝖯(z_I) / λ`. -/
theorem measure_biUnion_arc_le {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (I : Arc) {lam : ℝ} (hlam : 0 < lam) (𝒬 : Set Arc)
    (h𝒬 : ∀ Q ∈ 𝒬, Q ≤ I ∧ lam ≤ poissonInt φ Q.center) :
    mT (⋃ Q ∈ 𝒬, Q.set) ≤ ENNReal.ofReal (arcConst * I.len * poissonInt φ I.center / lam) := by
  have hi := I.len_pos
  have hC := ntConst_pos (A := 1 + Real.pi) (by positivity)
  rcases le_or_gt lam (8 * poissonInt φ I.center) with hcase | hcase
  · have hsub : ⋃ Q ∈ 𝒬, Q.set ⊆ I.set :=
      iUnion₂_subset fun Q hQ => Arc.set_subset_of_le (h𝒬 Q hQ).1
    refine (measure_mono hsub).trans ?_
    rw [Arc.measure_set]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hlam]
    have h8 := eight_le_arcConst
    have hP : 0 ≤ poissonInt φ I.center := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h8 hP, mul_le_mul_of_nonneg_left hcase hi.le,
      mul_nonneg hi.le (mul_nonneg (sub_nonneg.mpr h8) hP)]
  · have hsub : ⋃ Q ∈ 𝒬, Q.set ⊆ {x | ENNReal.ofReal
        (lam / (8 * (1 + Real.pi) ^ 2 * I.len * ntConst (1 + Real.pi))) <
        HLmax (fun y => poissonKernel 0 I.center (circ y) * φ y) x} :=
      iUnion₂_subset fun Q hQ => arc_set_subset_HLmax hφ h0 (h𝒬 Q hQ).1 (h𝒬 Q hQ).2 hcase
    have hψ0 : ∀ y, 0 ≤ poissonKernel 0 I.center (circ y) * φ y := fun y =>
      mul_nonneg (poissonKernel_circ_nonneg I.norm_center_lt_one y) (h0 y)
    have hint : Integrable (fun y => poissonKernel 0 I.center (circ y) * φ y) mT :=
      integrable_of_continuous ((continuous_poissonKernel_circ I.norm_center_lt_one).mul hφ)
    have hL : ∫⁻ y, ‖poissonKernel 0 I.center (circ y) * φ y‖ₑ ∂mT =
        ENNReal.ofReal (poissonInt φ I.center) := by
      unfold poissonInt
      rw [ofReal_integral_eq_lintegral_ofReal (by simpa using hint)
        (Filter.Eventually.of_forall fun y => by simpa using hψ0 y)]
      exact lintegral_congr fun y => by rw [Real.eNorm_of_nonneg (hψ0 y), smul_eq_mul]
    refine (measure_mono hsub).trans ((measure_ofReal_lt_HLmax_le _ (by positivity)).trans ?_)
    rw [hL, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold arcConst
    field_simp
    ring

/-- Lemma 5.2 for the union of all dyadic arcs `Q ⊆ I` with `𝖯(z_Q) ≥ λ`. -/
theorem measure_biUnion_arc_all_le {φ : UnitAddCircle → ℝ} (hφ : Continuous φ)
    (h0 : ∀ x, 0 ≤ φ x) (I : Arc) {lam : ℝ} (hlam : 0 < lam) :
    mT (⋃ Q ∈ {Q : Arc | Q ≤ I ∧ lam ≤ poissonInt φ Q.center}, Q.set) ≤
      ENNReal.ofReal (arcConst * I.len * poissonInt φ I.center / lam) :=
  measure_biUnion_arc_le hφ h0 I hlam _ fun _ hQ => hQ

/-- Lemma 5.2 in the form of the interface `ArcWeakType`. -/
theorem arcWeakType_arcConst : ArcWeakType arcConst := fun _ hφ h0 I _ hlam 𝒬 h𝒬 =>
  measure_biUnion_arc_le hφ h0 I hlam (𝒬 : Set Arc) h𝒬

/-- Lemma 5.2: there is an absolute constant `C₅` with `ArcWeakType C₅`. -/
theorem arcWeakType : ∃ C₅ : ℝ, 0 < C₅ ∧ ArcWeakType C₅ :=
  ⟨arcConst, arcConst_pos, arcWeakType_arcConst⟩

end StrongCarleson
