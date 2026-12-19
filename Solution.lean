module

public import StrongCarleson.Defs
public import StrongCarleson.ProductAnalytic
public import StrongCarleson.ScatteringWellPosed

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



/-! ### Section 13 -/

/-- Well-posedness of the equation of Section 13 in integral form: on an interval `S`
containing the initial point `x₀`, for a potential that is integrable on every bounded
subinterval, the solution exists and is unique on `S`. -/
theorem scattering_wellPosed (F : ℝ → ℂ) (k x₀ : ℝ) (S : Set ℝ) (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    ∃ Y, IsScattering F k x₀ S Y ∧ ∀ Z, IsScattering F k x₀ S Z → ∀ x ∈ S, Z x = Y x := by
  exact scattering_wellPosed' F k x₀ S hS h₀ hF




end StrongCarleson
