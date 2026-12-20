module

public import Mathlib

/-!
# Extension of an isometry from a total family

Abstract step in the proof of Lemma 4.3 (ii) of the manuscript: a map `f i ↦ g i` between
two families of vectors which preserves inner products extends, "by linearity and
continuity", to a linear isometry of the closed linear span of the family `f`. Here the span
of `f` is assumed dense, so the isometry is defined on the whole space.

* `exists_linearIsometry_of_inner_eq`: existence of `T : H →ₗᵢ[ℂ] K` with `T (f i) = g i`;
* `continuousLinearMap_ext_of_dense_span`: uniqueness among continuous linear maps.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace StrongCarleson

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] {ι : Type*}

/-- Inner product of two finite linear combinations of a family, as a double sum over the
Gram kernel `⟪f i, f j⟫`. -/
theorem inner_linearCombination_linearCombination (f : ι → H) (c d : ι →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ f c, Finsupp.linearCombination ℂ f d⟫_ℂ =
      c.sum fun i ci => d.sum fun j dj => conj ci * dj * ⟪f i, f j⟫_ℂ := by
  simp_rw [Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
    inner_smul_left, inner_smul_right, mul_assoc]

/-- If two families have the same Gram kernel, then the corresponding finite linear
combinations have the same norms. -/
theorem norm_linearCombination_eq_of_inner_eq {f : ι → H} {g : ι → K}
    (hfg : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ g c‖ = ‖Finsupp.linearCombination ℂ f c‖ := by
  have h : ⟪Finsupp.linearCombination ℂ g c, Finsupp.linearCombination ℂ g c⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ f c, Finsupp.linearCombination ℂ f c⟫_ℂ := by
    simp_rw [inner_linearCombination_linearCombination, hfg]
  have h2 : ‖Finsupp.linearCombination ℂ g c‖ ^ 2 = ‖Finsupp.linearCombination ℂ f c‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- **Extension of an isometry from a total family** (used for Lemma 4.3 (ii)). If
`⟪g i, g j⟫ = ⟪f i, f j⟫` for all `i, j` and the linear span of the family `f` is dense in
`H`, then there is a linear isometry `T : H →ₗᵢ[ℂ] K` with `T (f i) = g i`. -/
theorem exists_linearIsometry_of_inner_eq [CompleteSpace K] {f : ι → H} {g : ι → K}
    (hfg : ∀ i j, ⟪g i, g j⟫_ℂ = ⟪f i, f j⟫_ℂ)
    (hf : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) :
    ∃ T : H →ₗᵢ[ℂ] K, ∀ i, T (f i) = g i := by
  have hdense : DenseRange (Finsupp.linearCombination ℂ f) := by
    have h1 : Dense ((Submodule.span ℂ (Set.range f) : Submodule ℂ H) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr hf
    rw [← Finsupp.range_linearCombination] at h1
    exact h1
  refine ⟨(Finsupp.linearCombination ℂ g).extendOfIsometry hdense
    (norm_linearCombination_eq_of_inner_eq hfg), fun i => ?_⟩
  have h := LinearMap.extendOfIsometry_eq (Finsupp.linearCombination ℂ g) hdense
    (norm_linearCombination_eq_of_inner_eq hfg) (Finsupp.single i 1)
  simpa using h

/-- Uniqueness of the extension: two continuous linear maps which agree on a family with
dense linear span are equal. -/
theorem continuousLinearMap_ext_of_dense_span {f : ι → H}
    (hf : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) {S T : H →L[ℂ] K}
    (h : ∀ i, S (f i) = T (f i)) : S = T :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hf)
    (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Uniqueness of the extension for linear isometries. -/
theorem linearIsometry_ext_of_dense_span {f : ι → H}
    (hf : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) {S T : H →ₗᵢ[ℂ] K}
    (h : ∀ i, S (f i) = T (f i)) : S = T := by
  have h1 : S.toContinuousLinearMap = T.toContinuousLinearMap :=
    continuousLinearMap_ext_of_dense_span hf h
  ext x
  exact congrArg (fun U : H →L[ℂ] K => U x) h1

end StrongCarleson
