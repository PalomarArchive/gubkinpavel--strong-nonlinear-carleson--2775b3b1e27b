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


/-! ### Theorem 1.3 -/

/-- **Identity (1.7)**, the nonlinear Plancherel identity: `∫ H_n dm = E_{[0,n)}`. In
particular `E_1 = E` in Theorem 1.3. -/
theorem integral_height_eq_entropy (α : ℕ → ℂ) (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) :
    ∫ x, height α n x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = entropy α n := by
  exact integral_height_eq_entropy' α n hα

/-- **Theorem 1.3**, estimate (1.8). There is an absolute constant `C` such that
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

/-- **Theorem 1.3**, estimate (1.9). For every real `1 ≤ p < ∞` there is a constant `C_p`,
depending only on `p`, such that `∫ (H^*)^p dm ≤ C_p ∫ H_N^p dm` for every finite product. -/
theorem momentMaximalEstimate (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, height α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  exact momentMaximalEstimate' p hp

/-! ### Theorem 1.1 -/

/-- Well-posedness of the definition of `lineTransfer`: for `F` integrable on `[s,t]` the
solution of `∂ₓG = 𝒲(x,k) G`, `G(s) = I` on `[s,t]` exists and is unique, and
`lineTransfer F s t k` is its value at `t`. -/
theorem lineTransfer_wellPosed (F : ℝ → ℂ) (s t k : ℝ) (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) :
    ∃ Y, IsScattering F k s (Set.Icc s t) Y ∧ Y t = lineTransfer F s t k ∧
      ∀ Z, IsScattering F k s (Set.Icc s t) Z → ∀ x ∈ Set.Icc s t, Z x = Y x := by
  exact lineTransfer_wellPosed' F s t k hst hF

/-- **Theorem 1.1**, estimate (1.2). There is an absolute constant `C` such that for every
`s ∈ ℝ` and `F ∈ L²(s,∞)`, `∫_ℝ sup_{t>s} log|a_{[s,t)}(k)|² dk ≤ C ∫_s^∞ |F|²`. For `F`
vanishing on `(−∞,s)` this is the estimate for data on the line normalized at `−∞` stated after
Theorem 1.1. The manuscript takes `C` to be `π` times the constant of Theorem 1.3; here `C` is
quantified separately. The left side is an integral in `ℝ≥0∞`. -/
theorem lineStrongMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (s : ℝ), MemLp F 2 (volume.restrict (Set.Ioi s)) →
      ∫⁻ k : ℝ, ⨆ t : ℝ, ⨆ _ : s < t,
          ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2)) ≤
        ENNReal.ofReal (C * ∫ x in Set.Ioi s, ‖F x‖ ^ 2) := by
  exact lineStrongMaximalEstimate'

/-- **Theorem 1.1**, estimate (1.3): the left endpoint varies. There is an absolute constant `C`
such that for every `t ∈ ℝ` and `F ∈ L²(−∞,t)`,
`∫_ℝ sup_{s<t} log|a_{[s,t)}(k)|² dk ≤ C ∫_{−∞}^t |F|²`. -/
theorem lineStrongMaximalEstimate_leftEndpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (t : ℝ), MemLp F 2 (volume.restrict (Set.Iio t)) →
      ∫⁻ k : ℝ, ⨆ s : ℝ, ⨆ _ : s < t,
          ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2)) ≤
        ENNReal.ofReal (C * ∫ x in Set.Iio t, ‖F x‖ ^ 2) := by
  exact lineStrongMaximalEstimate_leftEndpoint'

end StrongCarleson
