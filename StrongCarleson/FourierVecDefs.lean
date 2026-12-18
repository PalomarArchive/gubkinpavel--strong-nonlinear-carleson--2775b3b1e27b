module

public import StrongCarleson.PoissonCircleJensen
public import StrongCarleson.EmbeddingMob
public import StrongCarleson.EmbeddingDiag

/-!
# The Hilbert space `L²(𝕋; ℓ²)` and pointwise operators on it

Preparation for Lemma 6.2 of the manuscript (Fourier splitting, Section 6.1).

* `H0 = Lp L2 2 mT` is `L²(𝕋; ℓ²)`;
* `coordL l` is the coordinate functional `c ↦ c l` on `ℓ²`;
* `ptOp G C hC hG` is the operator `(ptOp h)(x) = G x (h x)` given by a uniformly bounded
  family `G x` of operators on `ℓ²`;
* `ptwise T` is the pointwise action of a single operator `T`;
* `mulL φ hφ C hC` is the multiplication by a bounded measurable real function `φ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

/-- The Hilbert space `L²(𝕋; ℓ²)`. -/
abbrev H0 : Type := Lp L2 2 mT

/-! ### Coordinates in `ℓ²` -/

/-- The coordinate functional `c ↦ c l` on `ℓ²`. -/
def coordL (l : ℕ) : L2 →L[ℂ] ℂ := innerSL ℂ (lp.single 2 l (1 : ℂ) : L2)

@[simp]
theorem coordL_apply (l : ℕ) (c : L2) : coordL l c = c l := by
  simp [coordL, lp.inner_single_left]

/-- Real and complex scalars act on `ℓ²` compatibly. -/
theorem L2_real_smul (r : ℝ) (c : L2) : r • c = (r : ℂ) • c :=
  RCLike.real_smul_eq_coe_smul (K := ℂ) r c

/-! ### Functions of class `L²` -/

theorem H0_integrable (h : H0) : Integrable (⇑h) mT :=
  (Lp.memLp h).integrable one_le_two

theorem H0_integrable_norm_sq (h : H0) : Integrable (fun x => ‖h x‖ ^ 2) mT :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable h)).1 (Lp.memLp h)

/-- `‖h‖² = ∫ ‖h(x)‖² dm`. -/
theorem H0_norm_sq (h : H0) : ‖h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 ∂mT := by
  have h1 : (‖h‖ ^ 2 : ℂ) = ⟪h, h⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h).symm
  rw [MeasureTheory.L2.inner_def] at h1
  have h2 : (fun x => ⟪h x, h x⟫_ℂ) = fun x => ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
    funext x
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h2, integral_complex_ofReal] at h1
  exact_mod_cast h1

/-- `⟪f, g⟫ = ∫ ⟪f(x), g(x)⟫ dm`. -/
theorem H0_inner (f g : H0) : ⟪f, g⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ ∂mT :=
  MeasureTheory.L2.inner_def f g

theorem H0_integrable_inner (f g : H0) : Integrable (fun x => ⟪f x, g x⟫_ℂ) mT :=
  MeasureTheory.L2.integrable_inner f g

/-! ### Pointwise operators -/

section PtOp

variable {G : UnitAddCircle → L2 →L[ℂ] L2} {C : ℝ}

theorem memLp_ptOp (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    MemLp (fun x => G x (h x)) 2 mT :=
  (Lp.memLp h).of_le_mul (hG _ (Lp.aestronglyMeasurable h))
    (Filter.Eventually.of_forall fun x => hC x (h x))

/-- The pointwise operator as a linear map. -/
def ptOpLin (G : UnitAddCircle → L2 →L[ℂ] L2) (C : ℝ) (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) : H0 →ₗ[ℂ] H0 where
  toFun h := (memLp_ptOp hC hG h).toLp _
  map_add' h k := by
    apply Lp.ext
    filter_upwards [(memLp_ptOp hC hG (h + k)).coeFn_toLp, Lp.coeFn_add h k,
      Lp.coeFn_add ((memLp_ptOp hC hG h).toLp _) ((memLp_ptOp hC hG k).toLp _),
      (memLp_ptOp hC hG h).coeFn_toLp, (memLp_ptOp hC hG k).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h3, Pi.add_apply, h4, h5, h2, Pi.add_apply, map_add]
  map_smul' t h := by
    apply Lp.ext
    filter_upwards [(memLp_ptOp hC hG (t • h)).coeFn_toLp, Lp.coeFn_smul t h,
      Lp.coeFn_smul t ((memLp_ptOp hC hG h).toLp _),
      (memLp_ptOp hC hG h).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h4, h2, Pi.smul_apply, map_smul]

theorem ptOpLin_ae (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    ptOpLin G C hC hG h =ᵐ[mT] fun x => G x (h x) :=
  (memLp_ptOp hC hG h).coeFn_toLp

/-- The operator `(ptOp h)(x) = G x (h x)` on `L²(𝕋; ℓ²)` given by a uniformly bounded family
of operators `G x` on `ℓ²` which maps measurable functions to measurable functions. -/
def ptOp (G : UnitAddCircle → L2 →L[ℂ] L2) (C : ℝ) (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) : H0 →L[ℂ] H0 :=
  (ptOpLin G C hC hG).mkContinuous C fun h => by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [ptOpLin_ae hC hG h] with x hx
    rw [hx]
    exact hC x (h x)

theorem ptOp_ae (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    ptOp G C hC hG h =ᵐ[mT] fun x => G x (h x) :=
  ptOpLin_ae hC hG h

theorem norm_ptOp_le (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (h : H0) :
    ‖ptOp G C hC hG h‖ ≤ C * ‖h‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [ptOp_ae hC hG h] with x hx
  rw [hx]
  exact hC x (h x)

/-- A pointwise operator given by isometries is an isometry. -/
theorem norm_ptOp_of_isometry (hC : ∀ x c, ‖G x c‖ ≤ C * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (hiso : ∀ x c, ‖G x c‖ = ‖c‖) (h : H0) :
    ‖ptOp G C hC hG h‖ = ‖h‖ := by
  have h1 : ∀ᵐ x ∂mT, ‖ptOp G C hC hG h x‖ = ‖h x‖ := by
    filter_upwards [ptOp_ae hC hG h] with x hx
    rw [hx, hiso]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) h1]

end PtOp

/-! ### The pointwise action of one operator -/

/-- The pointwise action `(ptwise T h)(x) = T (h x)` of an operator `T` on `ℓ²`. -/
def ptwise (T : L2 →L[ℂ] L2) : H0 →L[ℂ] H0 :=
  ptOp (fun _ => T) ‖T‖ (fun _ c => T.le_opNorm c)
    (fun _ hg => T.continuous.comp_aestronglyMeasurable hg)

theorem ptwise_ae (T : L2 →L[ℂ] L2) (h : H0) : ptwise T h =ᵐ[mT] fun x => T (h x) :=
  ptOp_ae _ _ h

theorem norm_ptwise_le (T : L2 →L[ℂ] L2) (h : H0) : ‖ptwise T h‖ ≤ ‖T‖ * ‖h‖ :=
  norm_ptOp_le _ _ h

/-! ### Multiplication by a bounded real function -/

/-- Multiplication by a bounded measurable real function: `(mulL φ h)(x) = φ(x) h(x)`. -/
def mulL (φ : UnitAddCircle → ℝ) (hφ : Measurable φ) (C : ℝ) (hC : ∀ x, |φ x| ≤ C) :
    H0 →L[ℂ] H0 :=
  ptOp (fun x => (φ x : ℂ) • ContinuousLinearMap.id ℂ L2) C
    (fun x c => by
      rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg c))
    (fun _ hg => (Complex.measurable_ofReal.comp hφ).aestronglyMeasurable.smul hg)

variable {φ : UnitAddCircle → ℝ} {C : ℝ}

theorem mulL_ae (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    mulL φ hφ C hC h =ᵐ[mT] fun x => (φ x : ℂ) • h x :=
  ptOp_ae _ _ h

theorem norm_mulL_le (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    ‖mulL φ hφ C hC h‖ ≤ C * ‖h‖ :=
  norm_ptOp_le _ _ h

/-- `‖φ h‖² = ∫ φ² ‖h‖² dm`. -/
theorem norm_mulL_sq (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (h : H0) :
    ‖mulL φ hφ C hC h‖ ^ 2 = ∫ x, φ x ^ 2 * ‖h x‖ ^ 2 ∂mT := by
  rw [H0_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [mulL_ae hφ hC h] with x hx
  rw [hx, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- `⟪φ k, h⟫ = ∫ φ ⟪k, h⟫ dm`. -/
theorem inner_mulL_left (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (k h : H0) :
    ⟪mulL φ hφ C hC k, h⟫_ℂ = ∫ x, (φ x : ℂ) * ⟪k x, h x⟫_ℂ ∂mT := by
  rw [H0_inner]
  refine integral_congr_ae ?_
  filter_upwards [mulL_ae hφ hC k] with x hx
  rw [hx, inner_smul_left, Complex.conj_ofReal]

/-- `⟪k, φ h⟫ = ∫ φ ⟪k, h⟫ dm`. -/
theorem inner_mulL_right (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (k h : H0) :
    ⟪k, mulL φ hφ C hC h⟫_ℂ = ∫ x, (φ x : ℂ) * ⟪k x, h x⟫_ℂ ∂mT := by
  rw [H0_inner]
  refine integral_congr_ae ?_
  filter_upwards [mulL_ae hφ hC h] with x hx
  rw [hx, inner_smul_right]

/-- Multiplication by a real function is self-adjoint. -/
theorem inner_mulL_comm (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C) (k h : H0) :
    ⟪mulL φ hφ C hC k, h⟫_ℂ = ⟪k, mulL φ hφ C hC h⟫_ℂ := by
  rw [inner_mulL_left, inner_mulL_right]

/-- Multiplication by a scalar function commutes with pointwise operators. -/
theorem ptOp_mulL {G : UnitAddCircle → L2 →L[ℂ] L2} {C' : ℝ} (hC' : ∀ x c, ‖G x c‖ ≤ C' * ‖c‖)
    (hG : ∀ g : UnitAddCircle → L2, AEStronglyMeasurable g mT →
      AEStronglyMeasurable (fun x => G x (g x)) mT) (hφ : Measurable φ) (hC : ∀ x, |φ x| ≤ C)
    (h : H0) :
    ptOp G C' hC' hG (mulL φ hφ C hC h) = mulL φ hφ C hC (ptOp G C' hC' hG h) := by
  apply Lp.ext
  filter_upwards [ptOp_ae hC' hG (mulL φ hφ C hC h), mulL_ae hφ hC h,
    mulL_ae hφ hC (ptOp G C' hC' hG h), ptOp_ae hC' hG h] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smul]

end StrongCarleson
