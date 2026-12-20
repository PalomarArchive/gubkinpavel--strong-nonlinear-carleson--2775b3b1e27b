module

public import StrongCarleson.Defs
public import StrongCarleson.Lattice
public import StrongCarleson.LineNormalized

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


/-! ### Theorem 1.2 -/

/-- **Identity (1.5)**, the discrete Plancherel identity:
`∫_𝕋 log |a_{[s,t)}(e(x))| dm(x) = ½ 𝓔_{[s,t)}` for `s ≤ t`. -/
theorem integral_log_oscProd (α : ℤ → ℂ) (s t : ℤ) (hst : s ≤ t)
    (hα : ∀ k ∈ Finset.Ico s t, ‖α k‖ < 1) :
    ∫ x, Real.log ‖oscProd α s t (circ x) 0 0‖
        ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = energy α s t / 2 := by
  exact integral_log_oscProd' α s t hst hα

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
  exact latticeMaximalEstimate'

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
  exact latticeMomentEstimate' p hp

/-! ### Theorem 1.1 -/

/-- Well-posedness of the definition of `lineEvolution`: for `F` integrable on bounded
intervals (in particular for `F ∈ L²(ℝ)`) the solution on `ℝ` of `∂ₜG = X(F(t) e^{2iξt}) G`,
`G(r,ξ) = Id` exists and is unique, and `lineEvolution F r t ξ` is its value at `t`. -/
theorem lineEvolution_wellPosed (F : ℝ → ℂ) (r ξ : ℝ)
    (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b) :
    ∃ Y, IsScattering F ξ r Set.univ Y ∧ (∀ t, Y t = lineEvolution F r t ξ) ∧
      ∀ Z, IsScattering F ξ r Set.univ Z → ∀ t, Z t = Y t := by
  exact lineEvolution_wellPosed' F r ξ hF

/-- **Theorem 1.1**, estimate (1.2). There is an absolute constant `C` such that for every
`F ∈ L²(ℝ)` and every `r ∈ ℝ`, `∫_ℝ sup_{t∈ℝ} log |a(t,ξ)| dξ ≤ C ‖F‖²_{L²(ℝ)}`, where `a(t,ξ)`
is the upper left entry of the evolution normalized by `G(r,ξ) = Id`. The manuscript takes `C`
to be `π` times the constant of Theorem 1.2; here `C` is quantified separately. The left side
is an integral in `ℝ≥0∞`. -/
theorem lineMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ r : ℝ,
      ∫⁻ ξ : ℝ, ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖lineEvolution F r t ξ 0 0‖) ≤
        ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  exact lineMaximalEstimate'

end StrongCarleson
