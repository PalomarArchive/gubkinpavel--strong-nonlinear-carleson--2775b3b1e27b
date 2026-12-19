module

public import StrongCarleson.Defs
public import StrongCarleson.ProductAnalytic
public import StrongCarleson.ScatteringWellPosed
public import StrongCarleson.Final

/-!
# Solution

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
Every theorem has the statement of `Challenge.lean` and is proved from the library
`StrongCarleson`. The definitions used in the statements come from `StrongCarleson.Defs`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory Filter Topology

namespace StrongCarleson


/-! ### Theorem 1.2 -/

/-- **Identity (1.4)**, the nonlinear Plancherel identity: `∫ H_n dm = E_{[0,n)}`. In
particular `E_1 = E` in Theorem 1.2. -/
theorem integral_height_eq_entropy (α : ℕ → ℂ) (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) :
    ∫ x, height α n x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = entropy α n := by
  exact integral_height_eq_entropy' α n hα

/-- **Theorem 1.2**, estimate (1.5). There is an absolute constant `C` such that
`∫ max_{0≤n≤N} log|a_n|² dm ≤ C E` for every `N` and all `α_0, …, α_{N−1}` in the disk, and
such that for every infinite sequence in the disk
`∫ sup_{n≥0} log|a_n|² dm ≤ C ∑_j −log(1 − |α_j|²)`. The second estimate is stated in
`ℝ≥0∞`, so it is trivial when the entropy is infinite; the manuscript assumes finite
entropy. The case `N = 0` (excluded in the manuscript) is trivial. -/
theorem strongMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
        ∫ x, maxHeight α N x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * entropy α N) ∧
      ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)) := by
  exact strongMaximalEstimate'

/-- **Theorem 1.2**, estimate (1.6). For every real `1 ≤ p < ∞` there is a constant `C_p`,
depending only on `p`, such that `∫ (H^*)^p dm ≤ C_p ∫ H_N^p dm` for every finite product. -/
theorem momentMaximalEstimate (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, height α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  exact momentMaximalEstimate' p hp

/-! ### Section 13 -/

/-- Well-posedness of the equation of Section 13 in integral form: on an interval `S`
containing the initial point `x₀`, for a potential that is integrable on every bounded
subinterval, the solution exists and is unique on `S`. -/
theorem scattering_wellPosed (F : ℝ → ℂ) (k x₀ : ℝ) (S : Set ℝ) (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    ∃ Y, IsScattering F k x₀ S Y ∧ ∀ Z, IsScattering F k x₀ S Z → ∀ x ∈ S, Z x = Y x := by
  exact scattering_wellPosed' F k x₀ S hS h₀ hF

/-- **Corollary 13.1**. For `F ∈ L²(0,∞)` and the solution `Y(·,k)` of `∂ₓY = 𝒲(x,k)Y`,
`Y(0,k) = I` on `[0,∞)`,
`∫_ℝ sup_{x≥0} log|Y₁₁(x,k)|² dk ≤ C ∫_0^∞ |F|²` with an absolute constant `C`. The
manuscript gives the constant `πC` with `C` of Theorem 1.2; here the constant is
quantified separately. The left side is an integral in `ℝ≥0∞`. -/
theorem halfLineStrongMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Set.Ioi 0)) →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 (Set.Ici 0) (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ⨆ _ : 0 ≤ x, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (C * ∫ x in Set.Ioi 0, ‖F x‖ ^ 2) := by
  exact halfLineStrongMaximalEstimate'

/-- **Remark 13.2**, first part. Let `F ∈ L²(ℝ)` vanish almost everywhere to the left of
`x₀`, and let `Y(·,k)` solve the equation on `ℝ` with `Y(x₀,k) = I` (so `Y = I` to the left
of the support). Then `∫_ℝ sup_{x∈ℝ} log|Y₁₁(x,k)|² dk ≤ C ∫_ℝ |F|²`. The manuscript assumes
compact support; only the bound of the support from the left is used. -/
theorem leftSupportedStrongMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ x₀ : ℝ, (∀ᵐ x ∂volume, x < x₀ → F x = 0) →
        ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k x₀ Set.univ (Y k)) →
          ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
            ENNReal.ofReal (C * ∫ x, ‖F x‖ ^ 2) := by
  exact leftSupportedStrongMaximalEstimate'

/-- **Remark 13.2**, second part. For `F ∈ L²(ℝ)` and the solution on `ℝ` with
`Y(0,k) = I`, `∫_ℝ sup_{x∈ℝ} log|Y₁₁(x,k)|² dk ≤ C ∫_ℝ |F|²`. -/
theorem lineStrongMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 Set.univ (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (C * ∫ x, ‖F x‖ ^ 2) := by
  exact lineStrongMaximalEstimate'

end StrongCarleson
