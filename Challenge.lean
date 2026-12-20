module

public import Mathlib

/-!
# The strong nonlinear Carleson conjecture: statements

Main results of `strong Carleson/strong Carleson.tex` ("The strong nonlinear Carleson
conjecture holds") that are in the scope of this formalization.

* Theorem 1.1, estimate (1.2) (`lineMaximalEstimate`): the strong maximal estimate on the real
  line for the evolution normalized at an arbitrary point `r`, and the well-posedness of that
  evolution (`lineEvolution_wellPosed`).
* Theorem 1.2, estimate (1.6) for two-sided finite sequences and for sequences of finite energy
  (`latticeMaximalEstimate`).
* Theorem 1.2, estimate (1.7) for `1 ≤ p < ∞` (`latticeMomentEstimate`).
* Identity (1.5), the discrete Plancherel identity (`integral_log_oscProd`).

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

/-- The discrete evolution `G_n` normalized by `G_0 = Id` (Section 1.2): `G_n = G_{[0,n)}` for
`n ≥ 0` and `G_n = G_{[n,0)}⁻¹` for `n < 0`. Its upper left entry is `a_n`. -/
def latticeEvolution (α : ℤ → ℂ) (n : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if 0 ≤ n then oscProd α 0 n z else (oscProd α n 0 z)⁻¹

/-- The energy `𝓔_{[s,t)} = −2 ∑_{s ≤ k < t} log ρ_k` of the block `[s,t)`. -/
def energy (α : ℤ → ℂ) (s t : ℤ) : ℝ :=
  -2 * ∑ k ∈ Finset.Ico s t, Real.log (rho (α k))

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

/-- The evolution `G(t,ξ)` normalized at `r` (Section 1.1): the value at `t` of the solution
on `ℝ` of `∂ₜG = X(F(t) e^{2iξt}) G`, `G(r,ξ) = Id` (the identity when no solution exists; see
`lineEvolution_wellPosed`). Its upper left entry `lineEvolution F r t ξ 0 0` is `a(t,ξ)`. -/
def lineEvolution (F : ℝ → ℂ) (r t ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  open Classical in
  if h : ∃ Y, IsScattering F ξ r Set.univ Y then Classical.choose h t else 1

/-! ### Theorem 1.2 -/

/-- **Identity (1.5)**, the discrete Plancherel identity:
`∫_𝕋 log |a_{[s,t)}(e(x))| dm(x) = ½ 𝓔_{[s,t)}` for `s ≤ t`. -/
theorem integral_log_oscProd (α : ℤ → ℂ) (s t : ℤ) (hst : s ≤ t)
    (hα : ∀ k ∈ Finset.Ico s t, ‖α k‖ < 1) :
    ∫ x, Real.log ‖oscProd α s t (circ x) 0 0‖
        ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = energy α s t / 2 := by
  sorry

/-- **Theorem 1.2**, estimate (1.6). There is an absolute constant `C` such that for all
`M, N ≥ 0` and every sequence `α` in the disk with `α_k = 0` for `k ∉ [−M,N)`,
`∫_𝕋 max_{−M≤n≤N} log |a_n(e(x))| dm(x) ≤ C 𝓔`, and such that for every sequence in the disk
`∫_𝕋 sup_{n∈ℤ} log |a_n(e(x))| dm(x) ≤ C 𝓔`. Here `𝓔 = 𝓔_ℤ`; in the first estimate it equals
`𝓔_{[−M,N)}` because `α` vanishes outside `[−M,N)`. The second estimate is stated in `ℝ≥0∞`,
so it is trivial when the energy is infinite; the manuscript assumes `𝓔 < ∞`. -/
theorem latticeMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧
      (∀ (M N : ℕ) (α : ℤ → ℂ), (∀ k, ‖α k‖ < 1) →
        (∀ k, k ∉ Finset.Ico (-(M : ℤ)) N → α k = 0) →
        ∫ x, ⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * energy α (-(M : ℤ)) N) ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) →
        ∫⁻ x, ⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k))) := by
  sorry

/-- **Theorem 1.2**, estimate (1.7). For every real `1 ≤ p < ∞` there is a constant `C_p`,
depending only on `p`, such that for all `M, N ≥ 0` and every sequence `α` in the disk with
`α_k = 0` for `k ∉ [−M,N)`,
`∫_𝕋 (max_{−M≤n≤N} log |a_n|)^p dm ≤ C_p ∫_𝕋 ((log |a_N|)^p + (log |a_{−M}|)^p) dm`. -/
theorem latticeMomentEstimate (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (α : ℤ → ℂ), (∀ k, ‖α k‖ < 1) →
      (∀ k, k ∉ Finset.Ico (-(M : ℤ)) N → α k = 0) →
      ∫ x, (⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖) ^ p
          ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, (Real.log ‖latticeEvolution α N (circ x) 0 0‖ ^ p +
            Real.log ‖latticeEvolution α (-(M : ℤ)) (circ x) 0 0‖ ^ p)
          ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  sorry

/-! ### Theorem 1.1 -/

/-- Well-posedness of the definition of `lineEvolution`: for `F` integrable on bounded
intervals (in particular for `F ∈ L²(ℝ)`) the solution on `ℝ` of `∂ₜG = X(F(t) e^{2iξt}) G`,
`G(r,ξ) = Id` exists and is unique, and `lineEvolution F r t ξ` is its value at `t`. -/
theorem lineEvolution_wellPosed (F : ℝ → ℂ) (r ξ : ℝ)
    (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b) :
    ∃ Y, IsScattering F ξ r Set.univ Y ∧ (∀ t, Y t = lineEvolution F r t ξ) ∧
      ∀ Z, IsScattering F ξ r Set.univ Z → ∀ t, Z t = Y t := by
  sorry

/-- **Theorem 1.1**, estimate (1.2). There is an absolute constant `C` such that for every
`F ∈ L²(ℝ)` and every `r ∈ ℝ`, `∫_ℝ sup_{t∈ℝ} log |a(t,ξ)| dξ ≤ C ‖F‖²_{L²(ℝ)}`, where `a(t,ξ)`
is the upper left entry of the evolution normalized by `G(r,ξ) = Id`. The manuscript takes `C`
to be `π` times the constant of Theorem 1.2; here `C` is quantified separately. The left side
is an integral in `ℝ≥0∞`. -/
theorem lineMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ r : ℝ,
      ∫⁻ ξ : ℝ, ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖lineEvolution F r t ξ 0 0‖) ≤
        ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  sorry

end StrongCarleson
