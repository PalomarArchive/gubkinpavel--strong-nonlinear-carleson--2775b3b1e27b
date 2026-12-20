module

public import StrongCarleson.MainTheoremTail

/-!
# Theorem 1.2 from the main propositions

Section 11.5 of the manuscript. Given Proposition 9.1 (`SmallHeights`), Proposition 11.1
(`TailBound`) and the maximal estimates (5.11), (5.12) of Lemma 5.3 (`WeakMaxBound`,
`StrongMaxBound`), the layer cake formula `∫ H^* dm = ∫_0^∞ m{H^* > T} dT` gives estimate
(11.11), `∫ H^* dm ≤ C 𝓔` (`strongEstimate_of_interfaces`), and monotone convergence extends it
to infinite sequences (`strong_of_finite`).

The constant is `strongConst … + 1`; the manuscript does not specify it.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace StrongCarleson

/-! ### Monotonicity of the interfaces in the constant -/

theorem SmallHeights.mono {C C' : ℝ} (h : SmallHeights C) (hC : C ≤ C') :
    SmallHeights C' := fun N α hα M =>
  (h N α hα M).trans (mul_le_mul_of_nonneg_right hC (entropy_nonneg hα))

theorem TailBound.mono {δ σs K₁ C C' : ℝ} (hσ : 0 ≤ σs) (h : TailBound δ σs K₁ C)
    (hC : C ≤ C') : TailBound δ σs K₁ C' := by
  intro N α hα σ hσ'
  have h2 := entropy_nonneg hα
  have h3 : C * Real.exp (-σ) * entropy α N / σ ≤ C' * Real.exp (-σ) * entropy α N / σ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) h2) (hσ.trans hσ')
  linarith [h N α hα σ hσ']

theorem WeakMaxBound.mono {C C' : ℝ} (h : WeakMaxBound C) (hC : C ≤ C') :
    WeakMaxBound C' := fun N α hα lam hlam =>
  (h N α hα lam hlam).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (entropy_nonneg hα)) hlam.le)

theorem StrongMaxBound.mono {C C' : ℝ} (h : StrongMaxBound C) (hC : C ≤ C') :
    StrongMaxBound C' := fun N α hα =>
  (h N α hα).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (entropy_nonneg hα)))

/-! ### The estimate (11.11) -/

/-- The constant of (11.11) produced by the argument of Section 11.5 from the constants of
Propositions 9.1, 11.1 and of Lemma 5.3. -/
def strongConst (δ σs K₁ C₁ C₂ C₃ C₄ : ℝ) : ℝ :=
  3 * C₁ + (max 1 (K₁ * σs) - 1) * C₁ + ((δ / K₁)⁻¹ * C₄ + (C₃ + C₂) * K₁ ^ 2)

theorem strongConst_nonneg {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K₁)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄) :
    0 ≤ strongConst δ σs K₁ C₁ C₂ C₃ C₄ := by
  have hA : (0 : ℝ) ≤ max 1 (K₁ * σs) - 1 := by linarith [le_max_left 1 (K₁ * σs)]
  have hc : 0 ≤ (δ / K₁)⁻¹ := inv_nonneg.2 (div_nonneg hδ hK)
  unfold strongConst
  refine add_nonneg (add_nonneg (mul_nonneg (by norm_num) h1) (mul_nonneg hA h1))
    (add_nonneg (mul_nonneg hc h4) (mul_nonneg (add_nonneg h3 h2) (sq_nonneg _)))

/-- Section 11.5 with nonnegative constants: the layer cake formula, split into the ranges
`(0,1]`, `(1,A]` and `(A,∞)` with `A = max(1, K₁σ_*)`. -/
theorem integral_maxHeight_le {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hK : 0 < K₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (h1 : SmallHeights C₁) (h2 : TailBound δ σs K₁ C₂) (h3 : WeakMaxBound C₃)
    (h4 : StrongMaxBound C₄) {N : ℕ} {α : ℕ → ℂ} (hα : ∀ j < N, ‖α j‖ < 1) :
    ∫ x, maxHeight α N x ∂mT ≤ strongConst δ σs K₁ C₁ C₂ C₃ C₄ * entropy α N := by
  have hE := entropy_nonneg hα
  have hA1 : (1 : ℝ) ≤ max 1 (K₁ * σs) := le_max_left _ _
  have hlayer := lintegral_eq_lintegral_meas_lt mT (f := maxHeight α N)
    (Eventually.of_forall (maxHeight_nonneg α N)) (measurable_maxHeight hα).aemeasurable
  have hsmall := lintegral_Ioc_meas_lt_le_small mT (H := maxHeight α N) (h1 N α hα)
  have hmid := lintegral_Ioc_meas_lt_le_middle mT (H := maxHeight α N)
    (B := C₁ * entropy α N) hA1 (by simpa using h1 N α hα 1)
  have htail := lintegral_Ioi_meas_lt_le_tail mT (H := maxHeight α N)
    (measurable_dyadMax (Gfun α N)) hδ hK hA1 (le_max_right _ _) hE hC₂ hC₃ hC₄
    (h2 N α hα) (h3 N α hα) (h4 N α hα)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ (Ioc 1 (max 1 (K₁ * σs)) ∪ Ioi (max 1 (K₁ * σs))) := by
    rw [Ioc_union_Ioi_eq_Ioi hA1, Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hc : 0 ≤ (δ / K₁)⁻¹ := inv_nonneg.2 (div_pos hδ hK).le
  have hAm : (0 : ℝ) ≤ max 1 (K₁ * σs) - 1 := by linarith
  have hB : 0 ≤ C₁ * entropy α N := mul_nonneg hC₁ hE
  have hD : 0 ≤ ((δ / K₁)⁻¹ * C₄ + (C₃ + C₂) * K₁ ^ 2) * entropy α N :=
    mul_nonneg (add_nonneg (mul_nonneg hc hC₄) (mul_nonneg (add_nonneg hC₃ hC₂)
      (sq_nonneg _))) hE
  have hsum : ∫⁻ t in Ioi (0 : ℝ), mT {x | t < maxHeight α N x} ≤
      ENNReal.ofReal (3 * (C₁ * entropy α N) + ((max 1 (K₁ * σs) - 1) * (C₁ * entropy α N) +
        ((δ / K₁)⁻¹ * C₄ + (C₃ + C₂) * K₁ ^ 2) * entropy α N)) := by
    rw [hsplit, ENNReal.ofReal_add (mul_nonneg (by norm_num) hB)
        (add_nonneg (mul_nonneg hAm hB) hD),
      ENNReal.ofReal_add (mul_nonneg hAm hB) hD]
    exact (lintegral_union_le _ _ _).trans
      (add_le_add hsmall ((lintegral_union_le _ _ _).trans (add_le_add hmid htail)))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (maxHeight_nonneg α N))
    (measurable_maxHeight hα).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (strongConst_nonneg hδ.le hK.le hC₁ hC₂ hC₃ hC₄) hE) ?_
  rw [hlayer]
  refine hsum.trans_eq ?_
  rw [strongConst]
  congr 1
  ring

/-- **Estimate (11.11)**, `∫ H^* dm ≤ C 𝓔`, derived in Section 11.5 from Proposition 9.1,
Proposition 11.1 and the estimates (5.11), (5.12) of Lemma 5.3. -/
theorem strongEstimate_of_interfaces {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ) (hσ : 1 ≤ σs)
    (hK : 0 < K₁) (h1 : SmallHeights C₁) (h2 : TailBound δ σs K₁ C₂)
    (h3 : WeakMaxBound C₃) (h4 : StrongMaxBound C₄) :
    ∃ C : ℝ, 0 < C ∧ StrongEstimate C := by
  have hc := strongConst_nonneg (σs := σs) hδ.le hK.le (le_max_right C₁ 0)
    (le_max_right C₂ 0) (le_max_right C₃ 0) (le_max_right C₄ 0)
  refine ⟨strongConst δ σs K₁ (max C₁ 0) (max C₂ 0) (max C₃ 0) (max C₄ 0) + 1,
    by linarith, fun N α hα => ?_⟩
  refine (integral_maxHeight_le hδ hK (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (h1.mono (le_max_left _ _))
    (h2.mono (zero_le_one.trans hσ) (le_max_left _ _)) (h3.mono (le_max_left _ _))
    (h4.mono (le_max_left _ _)) hα).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (entropy_nonneg hα)

/-! ### The strong estimate (1.6) -/

theorem neg_log_one_sub_sq_nonneg {a : ℂ} (ha : ‖a‖ < 1) : 0 ≤ -Real.log (1 - ‖a‖ ^ 2) := by
  have h : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have := Real.log_nonpos h (by nlinarith [norm_nonneg a])
  linarith

/-- The supremum of all heights is the supremum of the maximal functions of the truncations. -/
theorem iSup_ofReal_height (α : ℕ → ℂ) (x : UnitAddCircle) :
    ⨆ n : ℕ, ENNReal.ofReal (height α n x) = ⨆ N : ℕ, ENNReal.ofReal (maxHeight α N x) := by
  refine le_antisymm
    (iSup_mono fun n => ENNReal.ofReal_le_ofReal (height_le_maxHeight le_rfl x))
    (iSup_le fun N => ?_)
  obtain ⟨n, -, hn⟩ := exists_height_eq_maxHeight α N x
  rw [← hn]
  exact le_iSup (fun n => ENNReal.ofReal (height α n x)) n

/-- **Theorem 1.2 for one-sided sequences, estimate (1.6)** from (11.11): the finite estimate is (11.11),
and the estimate for infinite sequences follows by monotone convergence. -/
theorem strong_of_finite {C : ℝ} (hC : 0 < C) (hfin : StrongEstimate C) :
    (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ∂mT ≤ C * entropy α N) ∧
    ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
      ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x) ∂mT ≤
        ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)) := by
  refine ⟨hfin, fun α hα => ?_⟩
  simp_rw [iSup_ofReal_height]
  rw [lintegral_iSup (f := fun N x => ENNReal.ofReal (maxHeight α N x))
    (fun N => ENNReal.measurable_ofReal.comp (measurable_maxHeight fun j _ => hα j))
    (fun N N' hN x => ENNReal.ofReal_le_ofReal (maxHeight_mono hN x))]
  refine iSup_le fun N => ?_
  have hαN : ∀ j < N, ‖α j‖ < 1 := fun j _ => hα j
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_maxHeight hαN)
    (Eventually.of_forall (maxHeight_nonneg α N))]
  refine (ENNReal.ofReal_le_ofReal (hfin N α hαN)).trans ?_
  rw [ENNReal.ofReal_mul hC.le, entropy,
    ENNReal.ofReal_sum_of_nonneg fun j _ => neg_log_one_sub_sq_nonneg (hα j)]
  exact mul_le_mul' le_rfl (sum_le_tsum _)

/-- **Theorem 1.2 for one-sided sequences, estimate (1.6)** in the form of `strongMaximalEstimate`, from the
interfaces of Section 11.5. -/
theorem strongMaximalEstimate_of_interfaces {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hσ : 1 ≤ σs) (hK : 0 < K₁) (h1 : SmallHeights C₁) (h2 : TailBound δ σs K₁ C₂)
    (h3 : WeakMaxBound C₃) (h4 : StrongMaxBound C₄) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
        ∫ x, maxHeight α N x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * entropy α N) ∧
      ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := strongEstimate_of_interfaces hδ hσ hK h1 h2 h3 h4
  exact ⟨C, hC, strong_of_finite hC h⟩

end StrongCarleson
