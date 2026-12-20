module

public import Mathlib

/-!
# The strong nonlinear Carleson inequality: statements

Main results of `strong Carleson/strong Carleson.tex` ("The theory of NLFT: Part III,
maximal bounds and a.e. convergence") that are in the scope of this formalization.

* Theorem 1.1, estimate (1.2) (`lineStrongMaximalEstimate`): the strong maximal estimate on the
  real line for the upper left entry `a_{[s,t)}` of the transfer, with the left endpoint fixed,
  and the well-posedness of the transfer (`lineTransfer_wellPosed`).
* Theorem 1.1, estimate (1.3) (`lineStrongMaximalEstimate_leftEndpoint`): the same with the
  right endpoint fixed.
* Theorem 1.3, estimate (1.8) for finite products and for infinite sequences
  (`strongMaximalEstimate`).
* Theorem 1.3, estimate (1.9) for `1 ≤ p < ∞` (`momentMaximalEstimate`).
* Identity (1.7) (`integral_height_eq_entropy`): `∫ H_n dm = E_{[0,n)}`.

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

/-- The `j`th factor of (1.5): `ρ_j⁻¹ [[1, α_j ζ^j], [conj α_j · ζ^{−j}, 1]]`. -/
def nlftFactor (α : ℕ → ℂ) (j : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho (α j) : ℂ)⁻¹) • !![1, α j * ζ ^ j; starRingEnd ℂ (α j) * (ζ ^ j)⁻¹, 1]

/-- The ordered product `G_n(ζ)` of (1.5): the factors `0, …, n − 1`, ordered by increasing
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

/-! ### Theorem 1.3 -/

/-- **Identity (1.7)**, the nonlinear Plancherel identity: `∫ H_n dm = E_{[0,n)}`. In
particular `E_1 = E` in Theorem 1.3. -/
theorem integral_height_eq_entropy (α : ℕ → ℂ) (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) :
    ∫ x, height α n x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = entropy α n := by
  sorry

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
  sorry

/-- **Theorem 1.3**, estimate (1.9). For every real `1 ≤ p < ∞` there is a constant `C_p`,
depending only on `p`, such that `∫ (H^*)^p dm ≤ C_p ∫ H_N^p dm` for every finite product. -/
theorem momentMaximalEstimate (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, height α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  sorry

/-! ### Theorem 1.1 -/

/-- Well-posedness of the definition of `lineTransfer`: for `F` integrable on `[s,t]` the
solution of `∂ₓG = 𝒲(x,k) G`, `G(s) = I` on `[s,t]` exists and is unique, and
`lineTransfer F s t k` is its value at `t`. -/
theorem lineTransfer_wellPosed (F : ℝ → ℂ) (s t k : ℝ) (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) :
    ∃ Y, IsScattering F k s (Set.Icc s t) Y ∧ Y t = lineTransfer F s t k ∧
      ∀ Z, IsScattering F k s (Set.Icc s t) Z → ∀ x ∈ Set.Icc s t, Z x = Y x := by
  sorry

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
  sorry

/-- **Theorem 1.1**, estimate (1.3): the left endpoint varies. There is an absolute constant `C`
such that for every `t ∈ ℝ` and `F ∈ L²(−∞,t)`,
`∫_ℝ sup_{s<t} log|a_{[s,t)}(k)|² dk ≤ C ∫_{−∞}^t |F|²`. -/
theorem lineStrongMaximalEstimate_leftEndpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (t : ℝ), MemLp F 2 (volume.restrict (Set.Iio t)) →
      ∫⁻ k : ℝ, ⨆ s : ℝ, ⨆ _ : s < t,
          ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2)) ≤
        ENNReal.ofReal (C * ∫ x in Set.Iio t, ‖F x‖ ^ 2) := by
  sorry

end StrongCarleson
