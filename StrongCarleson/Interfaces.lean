module

public import StrongCarleson.OneSidedDefs

/-!
# Interfaces between the parts of the proof

`StrongEstimate C` is estimate (1.6) of Theorem 1.2 for one-sided sequences with the constant `C`, written
with the heights `log |a|²`. The continuous results of Section 12 are derived from it.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

/-- Normalized arc length `m` on the circle. -/
abbrev mT : Measure UnitAddCircle := AddCircle.haarAddCircle

/-- Estimate (1.6) with the constant `C`, for all finite products. -/
def StrongEstimate (C : ℝ) : Prop :=
  ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
    ∫ x, maxHeight α N x ∂mT ≤ C * entropy α N

end StrongCarleson
