module

public import StrongCarleson.SmallHeights
public import StrongCarleson.Recursion
public import StrongCarleson.TailBound
public import StrongCarleson.Displacement
public import StrongCarleson.MaximalSum
public import StrongCarleson.MainTheorem

/-!
# Assembly of the constants

The sections of the manuscript are connected through interface propositions with explicit
constants. This file chooses the constants in the order of the manuscript:

* `p_* = 4^{-(p+2)}`, so that `p_* · 4^{p+3/2} = 1/2` (Proposition 9.2);
* `c_* = 3/64`, `ϱ = dispRadius p_*` and `ε₀` from Lemma 8.1;
* the constant of Lemma 6.6 for this `ϱ`;
* `𝖬₀` from the recursion (9.6);
* `δ = 2^{-10}` (Lemma 10.2), then `σ_*`, `K₁` from Proposition 11.1.

`interfaces_of` takes Lemma 6.6 and Lemma 10.2 as hypotheses and returns the four interfaces of
Section 11.5.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

/-- The contraction factor `p_* = 4^{-(p+2)}` of the recursion (9.6). -/
def pStar (p : ℝ) : ℝ := (4 : ℝ) ^ (-(p + 2))

theorem pStar_pos (p : ℝ) : 0 < pStar p := Real.rpow_pos_of_pos (by norm_num) _

theorem pStar_lt_one {p : ℝ} (hp : 1 ≤ p) : pStar p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

theorem pStar_mul_le (p : ℝ) : pStar p * (4 : ℝ) ^ (p + 3 / 2 : ℝ) ≤ 1 / 2 := by
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [pStar, ← Real.rpow_add (by norm_num), show -(p + 2) + (p + 3 / 2) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by norm_num), h4]
  norm_num

/-- The four interfaces of Section 11.5 from Lemma 6.6 and Lemma 10.2. -/
theorem interfaces_of {p : ℝ} (hp : 1 ≤ p)
    (hPF : ∀ ϱ : ℝ, rho0 ≤ ϱ → ∃ C : ℝ, 0 < C ∧ PackingFailures ϱ C)
    (hNC : ∀ C₆ C' : ℝ, 0 < C₆ → 0 < C' → CoarseCount p C₆ C' →
      ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ NarrowCount p (2⁻¹ ^ 10) C₀ C) :
    ∃ σs K₁ C₁ C₂ C₃ C₄ : ℝ, 1 ≤ σs ∧ 0 < K₁ ∧ SmallHeights p C₁ ∧
      TailBound p (2⁻¹ ^ 10) σs K₁ C₂ ∧ WeakMaxBound p C₃ ∧ StrongMaxBound p C₄ := by
  have hϱ := rho0_le_dispRadius (pStar p)
  obtain ⟨ε₀, hε, -, hD⟩ :=
    displacement (pStar_pos p) (pStar_lt_one hp) (by norm_num : (0 : ℝ) < 3 / 64)
  obtain ⟨Cϱ, hCϱ, hF⟩ := hPF _ hϱ
  obtain ⟨M₁, hM⟩ := recursionStep_of (pStar_pos p) hϱ hε hCϱ hD hF
  have hR := hM (max M₁ 1) (le_max_left _ _)
  have hM0 : 1 ≤ max M₁ 1 := le_max_right _ _
  obtain ⟨C₄, -, hS⟩ := strongMaxBound hp
  obtain ⟨C₃, -, hW⟩ := weakMaxBound hp
  obtain ⟨C₁, hSH⟩ := smallHeights_of hp (pStar_pos p) (pStar_mul_le p) hCϱ hM0 hR hS
  obtain ⟨C₆, C', hC₆, hC', hCC⟩ :=
    coarseCount_of hp (pStar_pos p) (pStar_mul_le p) hCϱ hM0 hϱ hR
  obtain ⟨C₀, C, hC₀, hC, hN⟩ := hNC C₆ C' hC₆ hC' hCC
  obtain ⟨C₅, hC₅, h5⟩ := arcWeakType
  obtain ⟨σs, K₁, C₂, hσ, hK, hT⟩ :=
    tailBound_of hp (by positivity) (by norm_num) hC₀ hC hN hC₅ h5
  exact ⟨σs, K₁, C₁, C₂, C₃, C₄, hσ, hK, hSH, hT, hW, hS⟩

end StrongCarleson
