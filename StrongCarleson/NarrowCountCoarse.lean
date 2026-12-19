module

public import StrongCarleson.NarrowCountObs
public import StrongCarleson.CountDefs
public import StrongCarleson.TreeCount

/-!
# The coarse pairs in Lemma 10.2

Section 10.2 of the manuscript, the second paragraph of the proof of Lemma 10.2. Listed pairs
`(b, J)` with `d(u_b(z_U)) ≥ σ/4` at the ancestor `U = J.anc l` are replaced by the pairs
`(b, U)` (`ancList`). Then `U` is not the root, the separation of the new pairs is greater
than `θ 2^l max(Λ_U, Λ_{U'})` (`separated_ancList`), the number of pairs does not change
(`card_ancList`), and Lemma 10.1 applies on the same tree (`narrow_coarse_count`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ} {N n₁ : ℕ} {𝓐 : UnitAddCircle → Finset (ℕ × Arc)}

/-- The pairs (cut, ancestor `l` generations above the arc) of the listed pairs. -/
def ancList (l : ℕ) (𝓐 : UnitAddCircle → Finset (ℕ × Arc)) (x : UnitAddCircle) :
    Finset (ℕ × Arc) :=
  (𝓐 x).image fun q => (q.1, q.2.anc l)

theorem branchLists_ancList (h𝓐 : BranchLists N n₁ 𝓐) (l : ℕ) :
    BranchLists N n₁ (ancList l 𝓐) where
  mem := by
    intro x q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    have h := h𝓐.mem x q hq
    exact ⟨Arc.mem_anc_set h.1 l, (Nat.sub_le _ _).trans h.2.1, h.2.2⟩
  const := fun x y hxy => by rw [ancList, ancList, h𝓐.const x y hxy]

/-- Distinct pairs of a separated list have distinct cuts. -/
theorem Separated.fst_ne {D : ℝ} (hD : 0 ≤ D) (hsep : Separated D 𝓐) {x : UnitAddCircle}
    {q q' : ℕ × Arc} (hq : q ∈ 𝓐 x) (hq' : q' ∈ 𝓐 x) (hne : q ≠ q') : q.1 ≠ q'.1 := by
  intro h
  have h1 := hsep x q hq q' hq' hne
  rw [h, sub_self, abs_zero] at h1
  have h2 : 0 ≤ D * max ((2 : ℝ) ^ q.2.gen) ((2 : ℝ) ^ q'.2.gen) := by positivity
  linarith

/-- Passing to the ancestors does not change the number of pairs of a separated list. -/
theorem card_ancList {D : ℝ} (hD : 0 ≤ D) (hsep : Separated D 𝓐) (l : ℕ)
    (x : UnitAddCircle) : (ancList l 𝓐 x).card = (𝓐 x).card := by
  refine Finset.card_image_of_injOn fun q hq q' hq' h => ?_
  by_contra hne
  exact hsep.fst_ne hD hq hq' hne (Prod.mk.inj h).1

/-- The separation of the pairs (cut, ancestor) is `2^l` times larger. -/
theorem separated_ancList {θ D : ℝ} (hsep : Separated θ 𝓐) {l : ℕ} (hD : D ≤ θ * 2 ^ l)
    (hgen : ∀ x, ∀ q ∈ 𝓐 x, l ≤ q.2.gen) : Separated D (ancList l 𝓐) := by
  intro x p hp p' hp' hne
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp'
  have hne' : q ≠ q' := fun h => hne (by rw [h])
  have h1 := hsep x q hq q' hq' hne'
  have e : ∀ q ∈ 𝓐 x, (2 : ℝ) ^ q.2.gen = 2 ^ l * 2 ^ (q.2.anc l).gen := fun q hq => by
    rw [Arc.anc_gen, ← pow_add]
    congr 1
    have := hgen x q hq
    omega
  rw [e q hq, e q' hq', ← mul_max_of_nonneg _ _ (by positivity), ← mul_assoc] at h1
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hD (by positivity)) h1

/-- Lemma 10.2, the count of the coarse pairs: if `d(u_b(z_U)) ≥ σ/4` at the ancestor
`U = J.anc l` of every listed pair `(b, J)` and `C₆(1 + log σ) ≤ θ 2^l`, then Lemma 10.1
applies to the pairs `(b, U)`. -/
theorem narrow_coarse_count {p C₆ C' : ℝ} (h : CoarseCount p C₆ C')
    (hα : ∀ j, ‖α j‖ < 1) {σ θ : ℝ} (hσ : 1 ≤ σ) (hθ : 0 < θ) {𝒯 : Finset Arc}
    (h𝒯 : CappedTree α N ((2⁻¹ : ℝ) ^ 10) σ 𝒯) (h𝓐 : BranchLists N n₁ 𝓐) {l : ℕ}
    (hmem : ∀ x, ∀ q ∈ 𝓐 x, q.2 ∈ 𝒯 ∧ σ / 4 ≤ dH (fwd α q.1 (q.2.anc l).center))
    (hsep : Separated θ 𝓐) (hl : C₆ * (1 + Real.log σ) ≤ θ * 2 ^ l) :
    ∫⁻ x, ((𝓐 x).card : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (C' * σ ^ (-p) * (1 + σ ^ 2) ^ (2 * p + 3) * Ep p α N) := by
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  have hst : StoppedTree α N σ (σ ^ 2) 𝒯 :=
    ⟨h𝒯.anc, fun J hJ => (h𝒯.G_le J hJ).trans
      (mul_le_of_le_one_left hσ0.le (by norm_num)), h𝒯.d_lt⟩
  have hgen : ∀ x, ∀ q ∈ 𝓐 x, l ≤ q.2.gen := fun x q hq => by
    have h1 := one_le_gen_of_dH_fwd_pos
      (lt_of_lt_of_le (by positivity : 0 < σ / 4) (hmem x q hq).2)
    rw [Arc.anc_gen] at h1
    omega
  have hmem' : ∀ x, ∀ q' ∈ ancList l 𝓐 x, q'.2 ∈ 𝒯 ∧ σ / 4 ≤ dH (fwd α q'.1 q'.2.center) := by
    intro x q' hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    exact ⟨h𝒯.anc _ (hmem x q hq).1 _ (q.2.le_anc l), (hmem x q hq).2⟩
  have hfin := h α N hα σ hσ 𝒯 hst n₁ (ancList l 𝓐) (branchLists_ancList h𝓐 l) hmem'
    (separated_ancList hsep hl hgen)
  simpa only [card_ancList hθ.le hsep] using hfin

end StrongCarleson
