module

public import StrongCarleson.Defs

/-!
# One-sided products in the convention of the proof

The proof of the estimate (11.11) for one-sided sequences (Sections 3–11 of the manuscript) is
formalized for the one-sided products `nlft α n ζ = A_0(ζ) ⋯ A_{n−1}(ζ)`, ordered by increasing
index from left to right, with the factors `A_j(ζ) = ρ_j⁻¹ [[1, α_j ζ^j], [conj α_j · ζ^{−j}, 1]]`.
On the circle the factors are Hermitian, and conjugation by a diagonal unitary matrix turns the
adjoint of `nlft α n ζ` into the oscillating product `G_{[0,n)}(ζ)` of (1.4)
(`StrongCarleson.LatticeBridge`). So `|a_{[0,n)}| = |(nlft α n ζ)₀₀|` on the circle.

The heights are `H_n = log |a_{[0,n)}|² = 2 log |a_{[0,n)}|` as in Section 1.3, and
`entropy α N = ∑_{j<N} −log(1 − |α_j|²)` equals the energy `𝓔_{[0,N)}` of (1.4).

`lineTransfer F s t k = G_{[s,t)}(k)` is the transfer of (1.1) on the line, used in
estimates (12.1) and (12.2).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory Filter Topology

namespace StrongCarleson

/-- The `j`th factor `A_j(ζ) = ρ_j⁻¹ [[1, α_j ζ^j], [conj α_j · ζ^{−j}, 1]]` of the one-sided
product. -/
def nlftFactor (α : ℕ → ℂ) (j : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho (α j) : ℂ)⁻¹) • !![1, α j * ζ ^ j; starRingEnd ℂ (α j) * (ζ ^ j)⁻¹, 1]

/-- The one-sided product `A_0(ζ) ⋯ A_{n−1}(ζ)`, ordered by increasing index from left to
right. The empty product is the identity. -/
def nlft (α : ℕ → ℂ) (n : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((List.range n).map fun j => nlftFactor α j ζ).prod

/-- The height `H_n(x) = log |a_n(e(x))|²`, where `a_n` is the upper left entry of the
one-sided product. -/
def height (α : ℕ → ℂ) (n : ℕ) (x : UnitAddCircle) : ℝ :=
  Real.log (‖nlft α n (circ x) 0 0‖ ^ 2)

/-- The maximal function `H^*(x) = max_{0 ≤ n ≤ N} H_n(x)`. -/
def maxHeight (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) : ℝ :=
  ⨆ n : Fin (N + 1), height α n x

/-- The energy `𝓔_{[0,N)} = ∑_{j<N} −log(1 − |α_j|²)` of a one-sided sequence. -/
def entropy (α : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, -Real.log (1 - ‖α j‖ ^ 2)

/-- `G_{[s,t)}(k)`: the value at `t` of the solution of `∂ₓG = 𝒲(x,k) G`, `G(s) = I` on
`[s,t]` (the identity when no solution exists; see `lineTransfer_wellPosed'`). Its upper left
entry `lineTransfer F s t k 0 0` is `a_{[s,t)}(k)`. -/
def lineTransfer (F : ℝ → ℂ) (s t k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  open Classical in
  if h : ∃ Y, IsScattering F k s (Set.Icc s t) Y then Classical.choose h t else 1

end StrongCarleson
