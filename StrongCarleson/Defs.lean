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
/-! ### The nonlinear Fourier transform on the integer lattice (Section 1.2) -/

/-- The point `e(x) = exp(2πix)` of the unit circle. -/
abbrev circ (x : UnitAddCircle) : ℂ := ((AddCircle.toCircle x : Circle) : ℂ)

/-- `ρ = √(1 − |a|²)` for a parameter `a` in the unit disk. -/
def rho (a : ℂ) : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)

/-- The factor with index `k` of (1.4): `ρ_k⁻¹ [[1, −α_k z^{k+1}], [−conj α_k · z^{−k−1}, 1]]`. -/
def oscFactor (α : ℤ → ℂ) (k : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho (α k) : ℂ)⁻¹) •
    !![1, -(α k * z ^ (k + 1)); -(starRingEnd ℂ (α k) * z ^ (-(k + 1))), 1]

/-- The oscillating product `G_{[s,t)}(z)` of (1.4): the factors with indices `s, …, t − 1`,
larger indices on the left. The empty product (`t ≤ s`) is the identity. -/
def oscProd (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range (t - s).toNat).reverse.map fun i : ℕ => oscFactor α (s + i) z).prod

/-! ### The nonlinear Fourier transform on the real line (Section 1.1) -/

/-- The matrix `X(c) = [[0, c], [conj c, 0]]`. -/
def potMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, c; starRingEnd ℂ c, 0]

/-- The generator `X(F(u) e^{2iξu})` of (1.1). -/
def scatGen (F : ℝ → ℂ) (ξ u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  potMatrix (F u * Complex.exp (2 * Complex.I * ξ * u))

/-- `Y` solves `∂ᵤY = X(F(u) e^{2iξu}) Y`, `Y(u₀) = Id` on the set `S`, in integral form:
`Y` is continuous on `S` and `Y(u) = Id + ∫_{u₀}^u X(F(v) e^{2iξv}) Y(v) dv` for `u ∈ S`.
For a locally integrable `F` on an interval `S ∋ u₀` this is the absolutely continuous
solution of the manuscript. -/
def IsScattering (F : ℝ → ℂ) (ξ u₀ : ℝ) (S : Set ℝ) (Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ContinuousOn Y S ∧ ∀ u ∈ S, Y u = 1 + ∫ v in u₀..u, scatGen F ξ v * Y v

/-- The evolution normalized at `r`: the value at `t` of the solution on `ℝ` of
`∂ₜG = X(F(t) e^{2iξt}) G`, `G(r,ξ) = Id` (the identity when no solution exists; see
`lineEvolution_wellPosed`). For `r < t` it is the transfer `G_{[r,t)}(ξ)` of (1.1), the value at
`t` of the solution on `[r,t]` with the value `Id` at `r`, and `lineEvolution F r t ξ 0 0` is
`a_{[r,t)}(ξ)`. -/
def lineEvolution (F : ℝ → ℂ) (r t ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  open Classical in
  if h : ∃ Y, IsScattering F ξ r Set.univ Y then Classical.choose h t else 1

end StrongCarleson
