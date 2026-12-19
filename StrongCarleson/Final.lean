module

public import StrongCarleson.Assembly
public import StrongCarleson.PackingFailures
public import StrongCarleson.NarrowCount
public import StrongCarleson.HalfLine
public import StrongCarleson.Line

/-!
# Theorem 1.2 and its continuous versions

The final statements, in the form of `Challenge.lean`:

* `interfaces`: the four interfaces of Section 11.5 (Propositions 9.1, 11.1, estimates (5.11),
  (5.12)) for every `p ≥ 1`;
* `momentMaximalEstimate'`: estimate (1.6);
* `strongMaximalEstimate'`: estimate (1.5), finite and infinite case;
* `exists_strongEstimate`: the finite case as `StrongEstimate C`;
* `halfLineStrongMaximalEstimate'`, `leftSupportedStrongMaximalEstimate'`,
  `lineStrongMaximalEstimate'`: Corollary 13.1 and Remark 13.2.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

/-- The four interfaces of Section 11.5 for every `p ≥ 1`. -/
theorem interfaces {p : ℝ} (hp : 1 ≤ p) :
    ∃ σs K₁ C₁ C₂ C₃ C₄ : ℝ, 1 ≤ σs ∧ 0 < K₁ ∧ SmallHeights p C₁ ∧
      TailBound p (2⁻¹ ^ 10) σs K₁ C₂ ∧ WeakMaxBound p C₃ ∧ StrongMaxBound p C₄ :=
  interfaces_of hp (fun _ hϱ => packingFailures hϱ)
    (fun _ _ h6 h' h => narrowCount_of hp h6 h' h)

/-- **Theorem 1.2, estimate (1.6).** -/
theorem momentMaximalEstimate' (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, height α N x ^ p ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  obtain ⟨σs, K₁, C₁, C₂, C₃, C₄, hσ, hK, h1, h2, h3, h4⟩ := interfaces hp
  exact momentMaximalEstimate_of_interfaces hp (by positivity) hσ hK h1 h2 h3 h4

/-- **Theorem 1.2, estimate (1.5)**, for finite and for infinite sequences. -/
theorem strongMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧
      (∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
        ∫ x, maxHeight α N x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * entropy α N) ∧
      ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
        ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)) := by
  obtain ⟨σs, K₁, C₁, C₂, C₃, C₄, hσ, hK, h1, h2, h3, h4⟩ := interfaces (le_refl (1 : ℝ))
  exact strongMaximalEstimate_of_interfaces (by positivity) hσ hK h1 h2 h3 h4

/-- The finite case of (1.5) as the interface `StrongEstimate`. -/
theorem exists_strongEstimate : ∃ C : ℝ, 0 < C ∧ StrongEstimate C := by
  obtain ⟨C, hC, h, -⟩ := strongMaximalEstimate'
  exact ⟨C, hC, h⟩

/-- **Corollary 13.1.** -/
theorem halfLineStrongMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Set.Ioi 0)) →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 (Set.Ici 0) (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ⨆ _ : 0 ≤ x, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (C * ∫ x in Set.Ioi 0, ‖F x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_strongEstimate
  exact ⟨Real.pi * C, by positivity, halfLine_of_strongEstimate hC h⟩

/-- **Remark 13.2**, data vanishing to the left of the initial point. -/
theorem leftSupportedStrongMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ x₀ : ℝ, (∀ᵐ x ∂volume, x < x₀ → F x = 0) →
        ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k x₀ Set.univ (Y k)) →
          ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
            ENNReal.ofReal (C * ∫ x, ‖F x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_strongEstimate
  exact ⟨Real.pi * C, by positivity, leftSupported_of_strongEstimate hC h⟩

/-- **Remark 13.2**, data on the line, solution normalized at the origin. -/
theorem lineStrongMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 Set.univ (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (C * ∫ x, ‖F x‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := exists_strongEstimate
  exact ⟨Real.pi * C, by positivity, line_of_strongEstimate hC h⟩

end StrongCarleson
