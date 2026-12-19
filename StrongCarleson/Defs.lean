module

public import Mathlib

/-!
# Definitions used in the statements

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
It contains exactly the definitions of `Challenge.lean`.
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

/-- `G_{[s,t)}(k)`: the value at `t` of the solution of `∂ₓG = 𝒲(x,k) G`, `G(s) = I` on
`[s,t]` (the identity when no solution exists; see `lineTransfer_wellPosed`). Its upper left
entry `lineTransfer F s t k 0 0` is `a_{[s,t)}(k)`. -/
def lineTransfer (F : ℝ → ℂ) (s t k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  open Classical in
  if h : ∃ Y, IsScattering F k s (Set.Icc s t) Y then Classical.choose h t else 1

end StrongCarleson
