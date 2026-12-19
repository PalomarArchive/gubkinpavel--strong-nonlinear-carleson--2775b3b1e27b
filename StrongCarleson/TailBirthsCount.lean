module

public import StrongCarleson.TailBirths
public import StrongCarleson.TailBirthsGrouping
public import StrongCarleson.TailRareGrowth
public import StrongCarleson.MainTheoremHeights

/-!
# Counting the representatives

Section 11.3 of the manuscript. The grouping algorithm is run on a tree `𝒯` with the caps
(10.1), with the heights `fwdHt α`, the thresholds `σ`, `𝖫 = 10σ` and `θ = tailTheta σ`.

* `sum_len_grpRootBirths_le`: (11.8) before the choice of `C₁₁`: Lemma 10.2 (`NarrowCount`)
  applied to the lists of root births;
* `sum_len_grpChildrenOf_le_mul`: the children of a birth `(j, I)` have total length at most
  `2C₈e^{(1+δ)σ-𝖫}|I|`, by Lemma 11.2 with `t = 𝖫` (`C₈ = 4C₅e^{2ϱ₀}`);
* `sum_len_grpBirths_le_of_narrowCount`: (11.9), the total length of all births is at most
  twice the bound for the root births, once `2C₈e^{(1+δ)σ-𝖫} ≤ 1/2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ} {p δ σ C₀ C C₅ : ℝ} {𝒯 : Finset Arc}

section

variable (hα : ∀ j, ‖α j‖ < 1)

include hα

/-- (11.8) before the choice of `C₁₁`: Lemma 10.2 for the root births of the tree. -/
theorem sum_len_grpRootBirths_le (hC : 0 ≤ C) (hN : NarrowCount p δ C₀ C) (hσ : 1 ≤ σ)
    (hT : CappedTree α N δ σ 𝒯) {n₁ : ℕ} (h𝒯 : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    ∑ a ∈ grpRootBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯, a.2.len ≤
      C * σ ^ (-p) * ((1 + σ ^ 2) ^ (2 * p + 3) +
        (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1)) * Ep p α N := by
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have h := hN α N hα σ hσ (tailTheta σ) (tailTheta_pos σ) (tailTheta_le_one hσ0) 𝒯 hT n₁
    (grpRootList N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯) (branchLists_grpRootList h𝒯)
    (fun x q hq => by
      obtain ⟨⟨h1, h2⟩, -⟩ := mem_grpRootBirths.mp (mem_grpRootList.mp hq).1
      exact ⟨h1, le_ht_of_mem_grpBirth h2⟩)
    separated_grpRootList
  rw [lintegral_card_grpRootList, ← ENNReal.ofReal_sum_of_nonneg fun a _ => a.2.len_pos.le] at h
  refine (ENNReal.ofReal_le_ofReal_iff ?_).mp h
  have hE : 0 ≤ Ep p α N := Ep_nonneg (fun j _ => hα j) p
  have h1 : 0 ≤ (1 + σ ^ 2) ^ (2 * p + 3) := Real.rpow_nonneg (by positivity) _
  have h2 : 0 ≤ (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (tailTheta_pos σ).le) _
  have h3 : 0 ≤ σ ^ (-p) := Real.rpow_nonneg hσ0 _
  exact mul_nonneg (mul_nonneg (mul_nonneg hC h3) (by linarith)) hE

/-- The children of a birth `(j, I)` are born at arcs `Q ⊆ I` with `d(u_j(z_Q)) > 𝖫`, at most
two on a branch; by Lemma 11.2 their total length is at most `2C₈e^{(1+δ)σ-𝖫}|I|`. -/
theorem sum_len_grpChildrenOf_le_mul (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) (hδ : 0 < δ)
    (hσ : 0 < σ) (hT : CappedTree α N δ σ 𝒯) {L θ : ℝ} {a : ℕ × Arc}
    (ha : a ∈ grpBirths N (fwdHt α) σ L θ 𝒯) :
    ∑ c ∈ grpChildrenOf N (fwdHt α) σ L θ 𝒯 a, c.2.len ≤
      2 * (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - L)) * a.2.len := by
  obtain ⟨haT, haB⟩ := mem_grpBirths.mp ha
  have h1 := sum_len_grpChildrenOf_le (N := N) (ht := fwdHt α) (σ := σ) (L := L) (θ := θ)
    (𝒯 := 𝒯) a
  have h2 : mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ a.2 ∧ L ≤ fwdHt α Q a.1}, Q.set) ≤
      ENNReal.ofReal (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - L) * a.2.len) :=
    rare_growth hα hC₅ h5 hδ hσ hT (mem_grpBirth.mp haB).1 haT
      (fwdHt_le_of_mem_grpBirth hα hσ.le haB) L
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => c.2.len_pos.le,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)] at h3
  have hnn : 0 ≤ 2 * (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - L) * a.2.len) := by
    have := a.2.len_pos
    positivity
  have h4 := (ENNReal.ofReal_le_ofReal_iff hnn).mp h3
  linarith

/-- (11.9): the total length of all births is at most twice the bound of Lemma 10.2 for the
root births, provided `2C₈e^{(1+δ)σ-𝖫} ≤ 1/2`. -/
theorem sum_len_grpBirths_le_of_narrowCount (hC : 0 ≤ C) (hN : NarrowCount p δ C₀ C)
    (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) (hδ : 0 < δ) (hσ : 1 ≤ σ)
    (hT : CappedTree α N δ σ 𝒯) {n₁ : ℕ} (h𝒯 : ∀ J ∈ 𝒯, J.gen ≤ n₁)
    (hsmall : 2 * (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - 10 * σ)) ≤ 1 / 2) :
    ∑ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯, a.2.len ≤
      2 * (C * σ ^ (-p) * ((1 + σ ^ 2) ^ (2 * p + 3) +
        (narrowK C₀ σ (tailTheta σ) / tailTheta σ) ^ (p + 1)) * Ep p α N) := by
  have h1 := sum_len_grpRootBirths_le hα hC hN hσ hT h𝒯
  refine (sum_len_grpBirths_le hT.anc fun a ha => ?_).trans (by linarith)
  have h2 := sum_len_grpChildrenOf_le_mul hα hC₅ h5 hδ (by linarith) hT ha
  have h3 := mul_le_mul_of_nonneg_right hsmall a.2.len_pos.le
  linarith

end

end StrongCarleson
