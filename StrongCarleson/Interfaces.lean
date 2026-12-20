module

public import StrongCarleson.OneSidedDefs

/-!
# Interfaces between the parts of the proof

`StrongEstimate C` is estimate (1.6) of Theorem 1.2 for `M = 0` with the constant `C`, written
with the heights `log |a|²`. The continuous results of Section 12 are derived from it.
`Ep p α N` is the terminal moment `𝓔_p = ∫ H_N^p dm`.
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

/-- The terminal moment `E_p = ∫ H_N^p dm`. -/
def Ep (p : ℝ) (α : ℕ → ℂ) (N : ℕ) : ℝ := ∫ x, height α N x ^ p ∂mT

end StrongCarleson
