module

public import StrongCarleson.ChainDefs

/-!
# The Poisson chain: the laws of the single points

Lemma 5.1 (ii) of the manuscript: the endpoint `X` of the Poisson chain has law `m`, and so does
the direction of every point `Z_k`. Consequently the expectation of a function of `Z_k` is its
mean over the circle `|z| = 1 - 2^{-k}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory AveragedCuts Set
open scoped ENNReal

namespace StrongCarleson

/-- The class of an angle in `UnitAddCircle`. -/
def angleT (t : ℝ) : UnitAddCircle := ((t / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem measurable_angleT : Measurable angleT :=
  AddCircle.measurable_mk'.comp (measurable_id.div_const _)

theorem circ_angleT (t : ℝ) : circ (angleT t) = circleMap 0 1 t := circ_angle t

theorem circleMap_eq_mul_circ_angleT (r t : ℝ) : circleMap 0 r t = (r : ℂ) * circ (angleT t) :=
  circleMap_eq_mul_circ r t

/-- The uniform law on angles is mapped to the normalized arc length `m`. -/
theorem map_uniformAngleLaw_angleT : uniformAngleLaw.map angleT = mT := by
  let L := 2 * Real.pi
  let f (θ : ℝ) := θ / L
  have hL : 0 < L := Real.two_pi_pos
  have hf : Measurable f := measurable_id.div_const _
  have hpre : f ⁻¹' Ioc (0 : ℝ) 1 = Ioc 0 L := by
    ext x
    change 0 < x / L ∧ x / L ≤ 1 ↔ 0 < x ∧ x ≤ L
    rw [lt_div_iff₀ hL, div_le_iff₀ hL, zero_mul, one_mul]
  have hfe : f = (L⁻¹ * ·) := by
    funext x
    exact div_eq_inv_mul x L
  have hnormalized : uniformAngleLaw.map f = volume.restrict (Ioc (0 : ℝ) 1) := by
    change (ENNReal.ofReal L⁻¹ • volume.restrict (Ioc 0 L)).map f = _
    rw [Measure.map_smul _ hf.aemeasurable, ← hpre, ← Measure.restrict_map hf measurableSet_Ioc,
      hfe, Real.map_volume_mul_left (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL,
      Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one, one_smul]
  change uniformAngleLaw.map (((↑) : ℝ → UnitAddCircle) ∘ f) = _
  rw [← Measure.map_map AddCircle.measurable_mk' hf, hnormalized]
  simpa only [zero_add, volume_unitAddCircle] using (UnitAddCircle.measurePreserving_mk 0).map_eq

/-- Every coordinate of the chain has the uniform law. -/
theorem map_eval_chainMeasure (n i : ℕ) :
    (chainMeasure n).map (fun θ => θ i) = uniformAngleLaw :=
  poissonPathMeasure_uniform_marginal (chainRadius_nonneg n) (chainRadius_lt n) i

/-- **Lemma 5.1 (ii).** The direction of `Z_k` has law `m`. -/
theorem map_chainDir (n k : ℕ) : (chainMeasure n).map (chainDir k) = mT := by
  change (chainMeasure n).map (angleT ∘ fun θ => θ (k - 1)) = mT
  rw [← Measure.map_map measurable_angleT (measurable_pi_apply _), map_eval_chainMeasure,
    map_uniformAngleLaw_angleT]

/-- **Lemma 5.1 (ii).** The endpoint `X` of the Poisson chain has law `m`. -/
theorem map_chainEnd (n : ℕ) : (chainMeasure n).map (chainEnd n) = mT := map_chainDir n (n + 1)

theorem lintegral_chainDir (n k : ℕ) {f : UnitAddCircle → ℝ≥0∞} (hf : AEMeasurable f mT) :
    ∫⁻ θ, f (chainDir k θ) ∂chainMeasure n = ∫⁻ x, f x ∂mT := by
  rw [← map_chainDir n k] at hf ⊢
  exact (lintegral_map' hf (measurable_chainDir k).aemeasurable).symm

theorem integral_chainDir (n k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f mT) :
    ∫ θ, f (chainDir k θ) ∂chainMeasure n = ∫ x, f x ∂mT := by
  rw [← map_chainDir n k] at hf ⊢
  exact (integral_map (measurable_chainDir k).aemeasurable hf).symm

theorem integrable_comp_chainDir (n k : ℕ) {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Integrable f mT) :
    Integrable (fun θ => f (chainDir k θ)) (chainMeasure n) := by
  rw [← map_chainDir n k] at hf
  exact hf.comp_measurable (measurable_chainDir k)

/-- Functions equal `m`-almost everywhere agree almost surely at the direction of `Z_k`. -/
theorem ae_eq_comp_chainDir (n k : ℕ) {β : Type*} {f g : UnitAddCircle → β} (h : f =ᵐ[mT] g) :
    (fun θ => f (chainDir k θ)) =ᵐ[chainMeasure n] fun θ => g (chainDir k θ) := by
  rw [← map_chainDir n k] at h
  exact ae_eq_comp (measurable_chainDir k).aemeasurable h

theorem lintegral_chainEnd (n : ℕ) {f : UnitAddCircle → ℝ≥0∞} (hf : AEMeasurable f mT) :
    ∫⁻ θ, f (chainEnd n θ) ∂chainMeasure n = ∫⁻ x, f x ∂mT := lintegral_chainDir n (n + 1) hf

/-- `E φ(X) = ∫ φ dm`. -/
theorem integral_chainEnd (n : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : UnitAddCircle → E} (hf : AEStronglyMeasurable f mT) :
    ∫ θ, f (chainEnd n θ) ∂chainMeasure n = ∫ x, f x ∂mT := integral_chainDir n (n + 1) hf

theorem integrable_comp_chainEnd (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Integrable f mT) :
    Integrable (fun θ => f (chainEnd n θ)) (chainMeasure n) := integrable_comp_chainDir n (n + 1) hf

/-- The probability that `X` lies in a Borel set is its normalized length. -/
theorem chainMeasure_chainEnd_mem (n : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    chainMeasure n {θ | chainEnd n θ ∈ A} = mT A := by
  rw [← map_chainEnd n, Measure.map_apply (measurable_chainEnd n) hA]
  rfl

/-- **Lemma 5.1 (ii).** The expectation of a nonnegative function of `Z_k`, `1 ≤ k ≤ n`, is its
mean over the circle `|z| = 1 - 2^{-k}`. -/
theorem lintegral_chainPt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {f : ℂ → ℝ≥0∞}
    (hf : AEMeasurable (fun x => f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x)) mT) :
    ∫⁻ θ, f (chainPt n k θ) ∂chainMeasure n =
      ∫⁻ x, f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) ∂mT := by
  simp_rw [chainPt_eq_mul_circ hk hkn]
  exact lintegral_chainDir n k hf

/-- **Lemma 5.1 (ii).** The expectation of a function of `Z_k`, `1 ≤ k ≤ n`, is its mean over the
circle `|z| = 1 - 2^{-k}`. -/
theorem integral_chainPt {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E}
    (hf : AEStronglyMeasurable (fun x => f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x)) mT) :
    ∫ θ, f (chainPt n k θ) ∂chainMeasure n =
      ∫ x, f (((1 - ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * circ x) ∂mT := by
  simp_rw [chainPt_eq_mul_circ hk hkn]
  exact integral_chainDir n k hf

/-- The expectation of a function of `Z_{k+1}` is its circle average. -/
theorem integral_chainPt_succ_eq_circleAverage (n k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℂ → E}
    (hf : AEStronglyMeasurable (fun t => f (circleMap 0 (chainRadius n k) t)) uniformAngleLaw) :
    ∫ θ, f (chainPt n (k + 1) θ) ∂chainMeasure n = Real.circleAverage f 0 (chainRadius n k) := by
  simp_rw [chainPt_succ]
  rw [← map_eval_chainMeasure n k] at hf
  have hm : Measurable (fun θ : ℕ → ℝ => θ k) := measurable_pi_apply k
  have h := integral_map hm.aemeasurable hf
  rw [map_eval_chainMeasure] at h
  rw [← h, uniformAngleLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]

end StrongCarleson
