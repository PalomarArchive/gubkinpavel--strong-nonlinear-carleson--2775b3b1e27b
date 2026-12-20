module

public import StrongCarleson.MainTheoremTail

/-!
# Theorem 1.2 from the main propositions

Section 11.5 of the manuscript. Given Proposition 9.1 (`SmallHeights`), Proposition 11.1
(`TailBound`) and the maximal estimates (5.11), (5.12) of Lemma 5.3 (`WeakMaxBound`,
`StrongMaxBound`), the layer cake formula gives the moment estimate (1.7)
(`moment_of_interfaces`). The case `p = 1` with the Plancherel identity (1.5) is estimate (1.6),
and monotone convergence extends it to infinite sequences (`strong_of_moment`).

The constant is `momentConst … + 1`; the manuscript does not specify it.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace StrongCarleson

/-! ### Monotonicity of the interfaces in the constant -/

theorem SmallHeights.mono {p C C' : ℝ} (h : SmallHeights p C) (hC : C ≤ C') :
    SmallHeights p C' := fun N α hα M =>
  (h N α hα M).trans (mul_le_mul_of_nonneg_right hC (Ep_nonneg hα p))

theorem TailBound.mono {p δ σs K₁ C C' : ℝ} (hσ : 0 ≤ σs) (h : TailBound p δ σs K₁ C)
    (hC : C ≤ C') : TailBound p δ σs K₁ C' := by
  intro N α hα σ hσ'
  have h1 : 0 ≤ σ ^ p := Real.rpow_nonneg (hσ.trans hσ') p
  have h2 := Ep_nonneg hα p
  have h3 : C * Real.exp (-σ) * Ep p α N / σ ^ p ≤ C' * Real.exp (-σ) * Ep p α N / σ ^ p :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) h2) h1
  linarith [h N α hα σ hσ']

theorem WeakMaxBound.mono {p C C' : ℝ} (h : WeakMaxBound p C) (hC : C ≤ C') :
    WeakMaxBound p C' := fun N α hα lam hlam =>
  (h N α hα lam hlam).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Ep_nonneg hα p)) (Real.rpow_nonneg hlam.le p))

theorem StrongMaxBound.mono {p C C' : ℝ} (h : StrongMaxBound p C) (hC : C ≤ C') :
    StrongMaxBound p C' := fun N α hα =>
  (h N α hα).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Ep_nonneg hα p)))

/-! ### The moment estimate (1.7) -/

/-- The constant of (1.7) produced by the argument of Section 11.5 from the constants of
Propositions 9.1, 11.1 and of Lemma 5.3. -/
def momentConst (p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ) : ℝ :=
  p * (4 ^ p * C₁ + max 1 (K₁ * σs) ^ p * C₁ +
    ((p * (δ / K₁) ^ p)⁻¹ * C₄ + (C₃ * (K₁ ^ p) ^ 2 + C₂ * (K₁ ^ p * K₁))))

theorem momentConst_nonneg {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hK : 0 ≤ K₁)
    (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄) :
    0 ≤ momentConst p δ σs K₁ C₁ C₂ C₃ C₄ := by
  have hA : (0 : ℝ) ≤ max 1 (K₁ * σs) := zero_le_one.trans (le_max_left _ _)
  have hKp : 0 ≤ K₁ ^ p := Real.rpow_nonneg hK p
  have hc : 0 ≤ (p * (δ / K₁) ^ p)⁻¹ :=
    inv_nonneg.2 (mul_nonneg hp (Real.rpow_nonneg (div_nonneg hδ hK) p))
  have h4p : (0 : ℝ) ≤ 4 ^ p := Real.rpow_nonneg (by norm_num) p
  unfold momentConst
  refine mul_nonneg hp (add_nonneg (add_nonneg (mul_nonneg h4p h1)
    (mul_nonneg (Real.rpow_nonneg hA p) h1)) (add_nonneg (mul_nonneg hc h4)
    (add_nonneg (mul_nonneg h3 (sq_nonneg _)) (mul_nonneg h2 (mul_nonneg hKp hK)))))

/-- Section 11.5 with nonnegative constants: the layer cake formula, split into the ranges
`(0,1]`, `(1,A]` and `(A,∞)` with `A = max(1, K₁σ_*)`. -/
theorem integral_maxHeight_rpow_le {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ)
    (hK : 0 < K₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (h1 : SmallHeights p C₁) (h2 : TailBound p δ σs K₁ C₂) (h3 : WeakMaxBound p C₃)
    (h4 : StrongMaxBound p C₄) {N : ℕ} {α : ℕ → ℂ} (hα : ∀ j < N, ‖α j‖ < 1) :
    ∫ x, maxHeight α N x ^ p ∂mT ≤ momentConst p δ σs K₁ C₁ C₂ C₃ C₄ * Ep p α N := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hE := Ep_nonneg hα p
  have hA1 : (1 : ℝ) ≤ max 1 (K₁ * σs) := le_max_left _ _
  have hlayer := lintegral_rpow_eq_lintegral_meas_lt_mul mT (f := maxHeight α N)
    (Eventually.of_forall (maxHeight_nonneg α N)) (measurable_maxHeight hα).aemeasurable hp0
  have hsmall := lintegral_Ioc_meas_lt_le_small mT (H := maxHeight α N) hp (h1 N α hα)
  have hmid := lintegral_Ioc_meas_lt_le_middle mT (H := maxHeight α N)
    (B := C₁ * Ep p α N) hp hA1 (by simpa using h1 N α hα 1)
  have htail := lintegral_Ioi_meas_lt_le_tail mT (H := maxHeight α N)
    (measurable_dyadMax (Gfun α N)) hp hδ hK hA1 (le_max_right _ _) hE hC₂ hC₃ hC₄
    (h2 N α hα) (h3 N α hα) (h4 N α hα)
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ (Ioc 1 (max 1 (K₁ * σs)) ∪ Ioi (max 1 (K₁ * σs))) := by
    rw [Ioc_union_Ioi_eq_Ioi hA1, Ioc_union_Ioi_eq_Ioi zero_le_one]
  have hKp : 0 ≤ K₁ ^ p := Real.rpow_nonneg hK.le p
  have hc : 0 ≤ (p * (δ / K₁) ^ p)⁻¹ :=
    inv_nonneg.2 (mul_nonneg hp0.le (Real.rpow_nonneg (div_pos hδ hK).le p))
  have h4p : (0 : ℝ) ≤ 4 ^ p := Real.rpow_nonneg (by norm_num) p
  have hAp : 0 ≤ max 1 (K₁ * σs) ^ p := Real.rpow_nonneg (zero_le_one.trans hA1) p
  have hB : 0 ≤ C₁ * Ep p α N := mul_nonneg hC₁ hE
  have hD : 0 ≤ ((p * (δ / K₁) ^ p)⁻¹ * C₄ + (C₃ * (K₁ ^ p) ^ 2 + C₂ * (K₁ ^ p * K₁))) *
      Ep p α N :=
    mul_nonneg (add_nonneg (mul_nonneg hc hC₄) (add_nonneg (mul_nonneg hC₃ (sq_nonneg _))
      (mul_nonneg hC₂ (mul_nonneg hKp hK.le)))) hE
  have hsum : ∫⁻ t in Ioi (0 : ℝ),
      mT {x | t < maxHeight α N x} * ENNReal.ofReal (t ^ (p - 1)) ≤
      ENNReal.ofReal (4 ^ p * (C₁ * Ep p α N) + (max 1 (K₁ * σs) ^ p * (C₁ * Ep p α N) +
        ((p * (δ / K₁) ^ p)⁻¹ * C₄ + (C₃ * (K₁ ^ p) ^ 2 + C₂ * (K₁ ^ p * K₁))) * Ep p α N)) := by
    rw [hsplit, ENNReal.ofReal_add (mul_nonneg h4p hB) (add_nonneg (mul_nonneg hAp hB) hD),
      ENNReal.ofReal_add (mul_nonneg hAp hB) hD]
    exact (lintegral_union_le _ _ _).trans
      (add_le_add hsmall ((lintegral_union_le _ _ _).trans (add_le_add hmid htail)))
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => Real.rpow_nonneg (maxHeight_nonneg α N x) p)
    (measurable_maxHeight_rpow hα p).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (momentConst_nonneg hp0.le hδ.le hK.le hC₁ hC₂ hC₃ hC₄) hE) ?_
  rw [hlayer]
  refine (mul_le_mul' le_rfl hsum).trans_eq ?_
  rw [← ENNReal.ofReal_mul hp0.le, momentConst]
  congr 1
  ring

/-- **Theorem 1.2 for `M = 0`, estimate (1.7)**, derived in Section 11.5 from Proposition 9.1,
Proposition 11.1 and the estimates (5.11), (5.12) of Lemma 5.3. -/
theorem moment_of_interfaces {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (hσ : 1 ≤ σs)
    (hK : 0 < K₁) (h1 : SmallHeights p C₁) (h2 : TailBound p δ σs K₁ C₂)
    (h3 : WeakMaxBound p C₃) (h4 : StrongMaxBound p C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂mT ≤ C * Ep p α N := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hc := momentConst_nonneg (σs := σs) hp0 hδ.le hK.le (le_max_right C₁ 0)
    (le_max_right C₂ 0) (le_max_right C₃ 0) (le_max_right C₄ 0)
  refine ⟨momentConst p δ σs K₁ (max C₁ 0) (max C₂ 0) (max C₃ 0) (max C₄ 0) + 1,
    by linarith, fun N α hα => ?_⟩
  refine (integral_maxHeight_rpow_le hp hδ hK (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) (h1.mono (le_max_left _ _))
    (h2.mono (zero_le_one.trans hσ) (le_max_left _ _)) (h3.mono (le_max_left _ _))
    (h4.mono (le_max_left _ _)) hα).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Ep_nonneg hα p)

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

/-- **Theorem 1.2 for `M = 0`, estimate (1.6)** from the case `p = 1` of (1.7): the finite
estimate follows from `E_1 = E`, and the estimate for infinite sequences by monotone convergence. -/
theorem strong_of_moment {C : ℝ} (hC : 0 < C)
    (h : ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ (1 : ℝ) ∂mT ≤ C * Ep 1 α N) :
    (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ∂mT ≤ C * entropy α N) ∧
    ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
      ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x) ∂mT ≤
        ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)) := by
  have hfin : ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ∂mT ≤ C * entropy α N := by
    intro N α hα
    have h0 := h N α hα
    simp only [Real.rpow_one] at h0
    rwa [Ep_one hα] at h0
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

/-- Estimate (1.6) in the form of the interface `StrongEstimate`. -/
theorem strongEstimate_of_moment {C : ℝ} (hC : 0 < C)
    (h : ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ (1 : ℝ) ∂mT ≤ C * Ep 1 α N) : StrongEstimate C :=
  (strong_of_moment hC h).1

/-- **Theorem 1.2 for `M = 0`, estimate (1.7)** in the form of `momentMaximalEstimate`. -/
theorem momentMaximalEstimate_of_interfaces {p δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hp : 1 ≤ p)
    (hδ : 0 < δ) (hσ : 1 ≤ σs) (hK : 0 < K₁) (h1 : SmallHeights p C₁)
    (h2 : TailBound p δ σs K₁ C₂) (h3 : WeakMaxBound p C₃) (h4 : StrongMaxBound p C₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, height α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) :=
  moment_of_interfaces hp hδ hσ hK h1 h2 h3 h4

/-- **Theorem 1.2 for `M = 0`, estimate (1.6)** in the form of `strongMaximalEstimate`, from the
interfaces at `p = 1`. -/
theorem strongMaximalEstimate_of_interfaces {δ σs K₁ C₁ C₂ C₃ C₄ : ℝ} (hδ : 0 < δ)
    (hσ : 1 ≤ σs) (hK : 0 < K₁) (h1 : SmallHeights 1 C₁) (h2 : TailBound 1 δ σs K₁ C₂)
    (h3 : WeakMaxBound 1 C₃) (h4 : StrongMaxBound 1 C₄) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
        ∫ x, maxHeight α N x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * entropy α N) ∧
      ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)) := by
  obtain ⟨C, hC, h⟩ := moment_of_interfaces le_rfl hδ hσ hK h1 h2 h3 h4
  exact ⟨C, hC, strong_of_moment hC h⟩

end StrongCarleson
