module

public import Mathlib

/-!
# The strong nonlinear Carleson conjecture: statements

Main results of `strong Carleson/strong Carleson.tex` ("The strong nonlinear Carleson
conjecture holds") that are in the scope of this formalization.

* Theorem 1.1, estimate (1.2) (`lineMaximalEstimate`): the strong maximal estimate on the real
  line, uniformly over all bounded truncation intervals `[s,t)`, and the well-posedness of the
  evolution that defines the transfers `G_{[s,t)}` (`lineEvolution_wellPosed`).
* Estimate (1.3) after Theorem 1.1 (`mttConjecture`): Conjecture 1.2 of Muscalu, Tao and Thiele,
  the consequence of Theorem 1.1 for `F` vanishing to the left of a point, with the evolution
  normalized at `−∞`.
* Theorem 1.2, estimate (1.6) (`latticeMaximalEstimate`): the same on the integer lattice, for
  two-sided sequences of finite energy with possibly infinite support.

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

/-- The factor with index `k` of (1.4): `ρ_k⁻¹ [[1, −α_k z^k], [−conj α_k · z^{−k}, 1]]`. -/
def oscFactor (α : ℤ → ℂ) (k : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho (α k) : ℂ)⁻¹) •
    !![1, -(α k * z ^ k); -(starRingEnd ℂ (α k) * z ^ (-k)), 1]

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

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2**, estimate (1.6). There is an absolute constant `C` such that for every
sequence `α = (α_k)_{k∈ℤ}` in the disk
`∫_𝕋 sup_{s,t∈ℤ, s<t} log |a_{[s,t)}(e(x))| dm(x) ≤ C 𝓔`, where `𝓔 = −2 ∑_{k∈ℤ} log ρ_k`. The
support of `α` may be infinite. The supremum, the integral and the energy are taken in `ℝ≥0∞`,
so the estimate is trivial when the energy is infinite; the manuscript assumes `𝓔 < ∞`. -/
theorem latticeMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) →
        ∫⁻ x, ⨆ s : ℤ, ⨆ t : ℤ, ⨆ (_ : s < t),
            ENNReal.ofReal (Real.log ‖oscProd α s t (circ x) 0 0‖)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k))) := by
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
`F ∈ L²(ℝ)`, `∫_ℝ sup_{s<t} log |a_{[s,t)}(ξ)| dξ ≤ C ‖F‖²_{L²(ℝ)}`, where `a_{[s,t)}(ξ)` is the
upper left entry of the transfer `G_{[s,t)}(ξ) = lineEvolution F s t ξ` over `[s,t)`. The
supremum and the integral are taken in `ℝ≥0∞`. The manuscript takes `C` to be `π` times the
constant of Theorem 1.2; here `C` is quantified separately. -/
theorem lineMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∫⁻ ξ : ℝ, ⨆ s : ℝ, ⨆ t : ℝ, ⨆ (_ : s < t),
          ENNReal.ofReal (Real.log ‖lineEvolution F s t ξ 0 0‖) ≤
        ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  sorry

/-- **Conjecture 1.2 of Muscalu, Tao and Thiele**, estimate (1.3), a consequence of Theorem 1.1.
Let `F ∈ L²(ℝ)` vanish to the left of a point. The evolution `G(t,ξ)` normalized by
`G(−∞,ξ) = Id` is a continuous solution of `G(t) = Id + ∫_{(−∞,t]} X(F(v) e^{2iξv}) G(v) dv`.
It exists, and if `a(t,ξ)` is its upper left entry, then
`∫_ℝ sup_{t∈ℝ} log |a(t,ξ)| dξ ≤ C ‖F‖²_{L²(ℝ)}` with an absolute constant `C`. This is the square
of `‖sup_t √(log |a(t,ξ)|)‖_{L²(dξ)} ≤ C^{1/2} ‖F‖_{L²(ℝ)}`, the form of Conjecture 1.2 in
arXiv:math/0205139, where `F` is compactly supported. The supremum and the integral are taken
in `ℝ≥0∞`. -/
theorem mttConjecture :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → (∃ R : ℝ, ∀ᵐ u ∂volume, u < R → F u = 0) →
      (∀ ξ : ℝ, ∃ Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          Continuous Y ∧ ∀ t, Y t = 1 + ∫ v in Set.Iic t, scatGen F ξ v * Y v) ∧
      ∀ G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ ξ, Continuous (G ξ) ∧ ∀ t, G ξ t = 1 + ∫ v in Set.Iic t, scatGen F ξ v * G ξ v) →
        ∫⁻ ξ : ℝ, ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖G ξ t 0 0‖) ≤
          ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  sorry

end StrongCarleson
