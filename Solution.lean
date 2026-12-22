module

public import StrongCarleson.Defs
public import StrongCarleson.MTTConjecture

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
  exact latticeIntervalEstimate'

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
`F ∈ L²(ℝ)`, `∫_ℝ sup_{s<t} log |a_{[s,t)}(ξ)| dξ ≤ C ‖F‖²_{L²(ℝ)}`, where `a_{[s,t)}(ξ)` is the
upper left entry of the transfer `G_{[s,t)}(ξ) = lineEvolution F s t ξ` over `[s,t)`. The
supremum and the integral are taken in `ℝ≥0∞`. The manuscript takes `C` to be `π` times the
constant of Theorem 1.2; here `C` is quantified separately. -/
theorem lineMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∫⁻ ξ : ℝ, ⨆ s : ℝ, ⨆ t : ℝ, ⨆ (_ : s < t),
          ENNReal.ofReal (Real.log ‖lineEvolution F s t ξ 0 0‖) ≤
        ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  exact lineIntervalEstimate'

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
  exact mttConjecture'

end StrongCarleson
