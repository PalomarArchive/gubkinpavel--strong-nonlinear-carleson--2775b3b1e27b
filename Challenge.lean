module

public import Mathlib

/-!
# The strong nonlinear Carleson inequality: statements

Main results of `strong Carleson/strong Carleson.tex` ("The theory of NLFT: Part III,
maximal bounds and a.e. convergence", version of 14 December 2026) that are in the scope of
this formalization.

* Identity (1.4) (`integral_height_eq_entropy`): `∫ H_n dm = E_{[0,n)}`.
* Theorem 1.2, estimate (1.5) for finite products and for infinite sequences
  (`strongMaximalEstimate`).
* Theorem 1.2, estimate (1.6) for `1 ≤ p < ∞` (`momentMaximalEstimate`).
* Corollary 13.1 (`halfLineStrongMaximalEstimate`), with the well-posedness of the
  differential equation in integral form (`scattering_wellPosed`).
* Remark 13.2 (`leftSupportedStrongMaximalEstimate`, `lineStrongMaximalEstimate`).

The circle `𝕋` is `ℝ ⧸ ℤ` with normalized Haar measure `m`, and `e(x)` is `AddCircle.toCircle x`.
Matrices carry the operator norm on Euclidean `ℂ²`; it is used only to define the integral
in `IsScattering`, whose value does not depend on the choice of the norm. Divergences from
the manuscript are stated in the docstrings.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory Filter Topology

namespace StrongCarleson

/-! ### The discrete nonlinear Fourier transform -/

/-- The point `e(x) = exp(2πix)` of the unit circle. -/
abbrev circ (x : UnitAddCircle) : ℂ := ((AddCircle.toCircle x : Circle) : ℂ)

/-- `ρ = √(1 − |a|²)` for a parameter `a` in the unit disk. -/
def rho (a : ℂ) : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)

/-- The `j`th factor of (1.2): `ρ_j⁻¹ [[1, α_j ζ^j], [conj α_j · ζ^{−j}, 1]]`. -/
def nlftFactor (α : ℕ → ℂ) (j : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho (α j) : ℂ)⁻¹) • !![1, α j * ζ ^ j; starRingEnd ℂ (α j) * (ζ ^ j)⁻¹, 1]

/-- The ordered product `G_n(ζ)` of (1.2): the factors `0, …, n − 1`, ordered by increasing
index from left to right. The empty product is the identity. -/
def nlft (α : ℕ → ℂ) (n : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range n).map fun j => nlftFactor α j ζ).prod

/-- The height `H_n(x) = log |a_n(e(x))|²`, where `a_n` is the upper left entry of `G_n`. -/
def height (α : ℕ → ℂ) (n : ℕ) (x : UnitAddCircle) : ℝ :=
  Real.log (‖nlft α n (circ x) 0 0‖ ^ 2)

/-- The maximal function `H^*(x) = max_{0 ≤ n ≤ N} H_n(x)`. -/
def maxHeight (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) : ℝ :=
  ⨆ n : Fin (N + 1), height α n x

/-- The entropy `E_{[0,N)} = ∑_{j<N} −log(1 − |α_j|²)`. -/
def entropy (α : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, -Real.log (1 - ‖α j‖ ^ 2)

/-! ### The continuous model -/

/-- The matrix `[[0, c], [conj c, 0]]`. -/
def potMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, c; starRingEnd ℂ c, 0]

/-- The generator `𝒲(x,k) = [[0, F(x) e^{2ikx}], [conj F(x) · e^{−2ikx}, 0]]` of Section 13. -/
def scatGen (F : ℝ → ℂ) (k x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  potMatrix (F x * Complex.exp (2 * Complex.I * k * x))

/-- `Y` solves `∂ₓY = 𝒲(x,k) Y`, `Y(x₀) = I` on the set `S`, in integral form:
`Y` is continuous on `S` and `Y(x) = I + ∫_{x₀}^x 𝒲(t,k) Y(t) dt` for `x ∈ S`.
For a locally integrable `F` on an interval `S ∋ x₀` this is the locally absolutely
continuous solution of the manuscript. -/
def IsScattering (F : ℝ → ℂ) (k x₀ : ℝ) (S : Set ℝ) (Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ContinuousOn Y S ∧ ∀ x ∈ S, Y x = 1 + ∫ t in x₀..x, scatGen F k t * Y t

/-! ### Theorem 1.2 -/

/-- **Identity (1.4)**, the nonlinear Plancherel identity: `∫ H_n dm = E_{[0,n)}`. In
particular `E_1 = E` in Theorem 1.2. -/
theorem integral_height_eq_entropy (α : ℕ → ℂ) (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) :
    ∫ x, height α n x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = entropy α n := by
  sorry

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
  sorry

/-- **Theorem 1.2**, estimate (1.6). For every real `1 ≤ p < ∞` there is a constant `C_p`,
depending only on `p`, such that `∫ (H^*)^p dm ≤ C_p ∫ H_N^p dm` for every finite product. -/
theorem momentMaximalEstimate (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, height α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  sorry

/-! ### Section 13 -/

/-- Well-posedness of the equation of Section 13 in integral form: on an interval `S`
containing the initial point `x₀`, for a potential that is integrable on every bounded
subinterval, the solution exists and is unique on `S`. -/
theorem scattering_wellPosed (F : ℝ → ℂ) (k x₀ : ℝ) (S : Set ℝ) (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    ∃ Y, IsScattering F k x₀ S Y ∧ ∀ Z, IsScattering F k x₀ S Z → ∀ x ∈ S, Z x = Y x := by
  sorry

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
  sorry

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
  sorry

/-- **Remark 13.2**, second part. For `F ∈ L²(ℝ)` and the solution on `ℝ` with
`Y(0,k) = I`, `∫_ℝ sup_{x∈ℝ} log|Y₁₁(x,k)|² dk ≤ C ∫_ℝ |F|²`. -/
theorem lineStrongMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 Set.univ (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (C * ∫ x, ‖F x‖ ^ 2) := by
  sorry

end StrongCarleson
