module

public import StrongCarleson.Assembly
public import StrongCarleson.PackingFailures
public import StrongCarleson.NarrowCount
public import StrongCarleson.LineTransfer

/-!
# Theorem 1.2 for one-sided sequences and estimates (12.1), (12.2)

The one-sided estimates for the products `nlft` of `StrongCarleson.OneSidedDefs`, with the
heights `H_n = log |a_{[0,n)}|²`. The statements of `Challenge.lean` are derived from them in
`StrongCarleson.Lattice` and `StrongCarleson.LineNormalized`.

* `interfaces`: the four interfaces of Section 11.5 (Propositions 9.1, 11.1, estimates (5.11),
  (5.12));
* `strongMaximalEstimate'`: estimate (1.6) for one-sided sequences, finite and infinite case (the finite
  case is estimate (11.11), `∫ H^* dm ≤ C 𝓔`);
* `exists_strongEstimate`: the finite case as `StrongEstimate C`;
* `lineStrongMaximalEstimate'`, `lineStrongMaximalEstimate_leftEndpoint'`: estimates (12.1)
  and (12.2) (with `log |a|²`), for the transfer `G_{[s,t)}` on the line.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

/-- The four interfaces of Section 11.5. -/
theorem interfaces :
    ∃ σs K₁ C₁ C₂ C₃ C₄ : ℝ, 1 ≤ σs ∧ 0 < K₁ ∧ SmallHeights C₁ ∧
      TailBound (2⁻¹ ^ 10) σs K₁ C₂ ∧ WeakMaxBound C₃ ∧ StrongMaxBound C₄ :=
  interfaces_of (fun _ hϱ => packingFailures hϱ) (fun _ _ h6 h' h => narrowCount_of h6 h' h)

/-- **Theorem 1.2 for one-sided sequences, estimate (1.6)**, for finite and for infinite sequences. The
finite case is estimate (11.11), `∫ H^* dm ≤ C 𝓔`. -/
theorem strongMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
        ∫ x, maxHeight α N x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * entropy α N) ∧
      ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)) := by
  obtain ⟨σs, K₁, C₁, C₂, C₃, C₄, hσ, hK, h1, h2, h3, h4⟩ := interfaces
  exact strongMaximalEstimate_of_interfaces (by positivity) hσ hK h1 h2 h3 h4

/-- The finite case of (1.6), estimate (11.11), as the interface `StrongEstimate`. -/
theorem exists_strongEstimate : ∃ C : ℝ, 0 < C ∧ StrongEstimate C := by
  obtain ⟨C, hC, h, -⟩ := strongMaximalEstimate'
  exact ⟨C, hC, h⟩

/-- **Estimate (12.1)**, for the transfer `G_{[s,t)}` with the left endpoint fixed. -/
theorem lineStrongMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (s : ℝ), MemLp F 2 (volume.restrict (Set.Ioi s)) →
      ∫⁻ k : ℝ, ⨆ t : ℝ, ⨆ _ : s < t,
          ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2)) ≤
        ENNReal.ofReal (C * ∫ x in Set.Ioi s, ‖F x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_strongEstimate
  exact ⟨Real.pi * C, by positivity, fun F s hF =>
    (lineStrong_of_strongEstimate hC h F s hF).trans_eq (by rw [mul_assoc])⟩

/-- **Estimate (12.2)**, for the transfer `G_{[s,t)}` with the right endpoint fixed. -/
theorem lineStrongMaximalEstimate_leftEndpoint' :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℝ → ℂ) (t : ℝ), MemLp F 2 (volume.restrict (Set.Iio t)) →
      ∫⁻ k : ℝ, ⨆ s : ℝ, ⨆ _ : s < t,
          ENNReal.ofReal (Real.log (‖lineTransfer F s t k 0 0‖ ^ 2)) ≤
        ENNReal.ofReal (C * ∫ x in Set.Iio t, ‖F x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_strongEstimate
  exact ⟨Real.pi * C, by positivity, fun F t hF =>
    (lineStrongLeft_of_strongEstimate hC h F t hF).trans_eq (by rw [mul_assoc])⟩

end StrongCarleson
