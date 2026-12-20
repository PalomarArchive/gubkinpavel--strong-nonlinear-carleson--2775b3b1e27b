module

public import StrongCarleson.Line
public import StrongCarleson.Final
public import StrongCarleson.ScatteringWellPosed

/-!
# The evolution normalized at an arbitrary point

* `lineEvolution_wellPosed'`: the solution on `ℝ` with `G(r,ξ) = Id` exists and is unique
  (`scattering_wellPosed'` with `S = ℝ`), and `lineEvolution F r t ξ` is its value at `t`.
* `lineMaximalEstimate'`: the estimate for the evolution normalized at `r` (the supremum of
  `log |a_{[s,t)}|` over the intervals with one endpoint at `r`), with the constant `πC`, where
  `C` is a constant in the estimate (11.11) for one-sided sequences in the form `StrongEstimate C`
  (heights `log |a|²`). Translating `r` to the origin conjugates the evolution by `diag(e^{iξr}, e^{−iξr})`,
  which does not change the upper left entry; for the evolution normalized at `0` the estimate with
  `log |a|²` is `line_of_strongEstimate` (the two half-lines of Section 12, estimates (12.1) and
  (12.2), added). Finally `log |a| ≤ log |a|²` where `log |a| ≥ 0`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix
open MeasureTheory Set

namespace StrongCarleson

open Sec13

/-- Well-posedness of `lineEvolution`. -/
theorem lineEvolution_wellPosed' (F : ℝ → ℂ) (r ξ : ℝ)
    (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b) :
    ∃ Y, IsScattering F ξ r Set.univ Y ∧ (∀ t, Y t = lineEvolution F r t ξ) ∧
      ∀ Z, IsScattering F ξ r Set.univ Z → ∀ t, Z t = Y t := by
  obtain ⟨Y, hY, huniq⟩ :=
    scattering_wellPosed' F ξ r univ ordConnected_univ (mem_univ r) fun x _ => hF r x
  have h : ∃ Y, IsScattering F ξ r Set.univ Y := ⟨Y, hY⟩
  refine ⟨Y, hY, fun t => ?_, fun Z hZ t => huniq Z hZ t (mem_univ t)⟩
  rw [lineEvolution, dite_eq_left h]
  exact (huniq _ (Classical.choose_spec h) t (mem_univ t)).symm

theorem ofReal_log_le_ofReal_log_sq (y : ℝ) :
    ENNReal.ofReal (Real.log y) ≤ ENNReal.ofReal (Real.log (y ^ 2)) := by
  rw [Real.log_pow]
  by_cases h : 0 ≤ Real.log y
  · exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  · rw [ENNReal.ofReal_of_nonpos (le_of_lt (not_le.1 h))]
    exact bot_le

/-- The estimate for the evolution normalized at `r`, with the constant `πC`. Theorem 1.1 follows
from it in `StrongCarleson.TwoParameter` with the constant `4πC`. -/
theorem lineMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ r : ℝ,
      ∫⁻ ξ : ℝ, ⨆ t : ℝ, ENNReal.ofReal (Real.log ‖lineEvolution F r t ξ 0 0‖) ≤
        ENNReal.ofReal (C * ∫ t, ‖F t‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_strongEstimate
  refine ⟨Real.pi * C, by positivity, fun F hF r => ?_⟩
  have hFi : ∀ a b : ℝ, IntervalIntegrable F volume a b := intervalIntegrable_of_memLp_two hF
  -- the evolution normalized at `r` solves the equation on `ℝ`
  have hY : ∀ ξ, IsScattering F ξ r univ (fun t => lineEvolution F r t ξ) := fun ξ => by
    obtain ⟨Y, hY, hYe, -⟩ := lineEvolution_wellPosed' F r ξ hFi
    exact hY.congr ordConnected_univ (mem_univ r) fun t _ => (hYe t).symm
  -- translate `r` to the origin
  set F' : ℝ → ℂ := fun s => F (r + s) with hF'
  have hF'L : MemLp F' 2 volume := hF.comp_measurePreserving (measurePreserving_add_left volume r)
  set W : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ξ s =>
    diagU (shiftPhase ξ r)⁻¹ * lineEvolution F r (r + s) ξ * diagU (shiftPhase ξ r) with hW
  have hWs : ∀ ξ, IsScattering F' ξ 0 univ (W ξ) := fun ξ =>
    (hY ξ).shift ordConnected_univ (mem_univ _) fun x _ => hFi _ _
  have hW00 : ∀ ξ s, W ξ s 0 0 = lineEvolution F r (r + s) ξ 0 0 := fun ξ s =>
    diagU_conj_apply (shiftPhase_ne_zero ξ r) _
  have hint : ∫ s, ‖F' s‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 :=
    integral_add_left_eq_self (fun t => ‖F t‖ ^ 2) r
  refine le_trans (lintegral_mono fun ξ => iSup_le fun t => ?_)
    ((line_of_strongEstimate hC h F' hF'L W hWs).trans_eq (by rw [hint]))
  refine (ofReal_log_le_ofReal_log_sq _).trans ?_
  have := le_iSup (fun s => ENNReal.ofReal (Real.log (‖W ξ s 0 0‖ ^ 2))) (t - r)
  simpa only [hW00, add_sub_cancel] using this

end StrongCarleson
