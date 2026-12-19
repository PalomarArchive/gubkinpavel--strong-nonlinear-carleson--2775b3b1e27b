module

public import StrongCarleson.SmallHeightsIter

/-!
# First crossings on a stopped tree and the nearest accepted pair

Used in the proof of Lemma 10.1 and in Section 9.2 of the manuscript. If the forward height
`d(u_b(z_J))` of a cut `b ≤ N` reaches a threshold `ς` at an arc `J` of a tree closed under
ancestors, then the first arc on the path from the root to `J` where this happens carries an
offer `(b, K)`, `K ⊇ J` (`exists_mem_crossSet`). By (A2) there is an accepted pair `(b', K')`
with `K' ⊇ J` and `|b − b'| ≤ Θ Λ_J` (`exists_accAt_crossSet_near`). Consequently a list of
pairs on the branch of `x` that is `2Θ`-separated is not longer than the number of accepted
pairs on that branch (`card_le_accCount_of_separated`).
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ} {𝒯 : Finset Arc} {ς Θ : ℝ} {J : Arc} {b : ℕ}

theorem mem_crossSet :
    b ∈ crossSet α N 𝒯 ς J ↔ J ∈ 𝒯 ∧ b ≤ N ∧ ς ≤ dH (fwd α b J.center) ∧
      ∀ K : Arc, J ≤ K → K ≠ J → dH (fwd α b K.center) < ς := by
  classical
  unfold crossSet
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The first arc on the path from the root to `J` where a function of the arc reaches `ς`. -/
theorem exists_first_crossing (f : Arc → ℝ) (ς : ℝ) (J : Arc) (hJ : ς ≤ f J) :
    ∃ K, J ≤ K ∧ ς ≤ f K ∧ ∀ M : Arc, K ≤ M → M ≠ K → f M < ς := by
  induction h : J.gen using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    by_cases hall : ∀ M : Arc, J ≤ M → M ≠ J → f M < ς
    · exact ⟨J, le_rfl, hJ, hall⟩
    · push Not at hall
      obtain ⟨M, hJM, hne, hM⟩ := hall
      have hlt : M.gen < J.gen := Arc.gen_lt_of_lt (lt_of_le_of_ne hJM (Ne.symm hne))
      obtain ⟨K, hMK, hK⟩ := ih M.gen (h ▸ hlt) M hM rfl
      exact ⟨K, hJM.trans hMK, hK⟩

/-- A cut whose forward height reaches `ς` at an arc of the tree is offered at height `ς` at
that arc or at one of its ancestors. -/
theorem exists_mem_crossSet (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯) (hJ : J ∈ 𝒯)
    (hb : b ≤ N) (h : ς ≤ dH (fwd α b J.center)) : ∃ K, J ≤ K ∧ b ∈ crossSet α N 𝒯 ς K := by
  obtain ⟨K, hJK, hK, hKM⟩ := exists_first_crossing (fun K => dH (fwd α b K.center)) ς J h
  exact ⟨K, hJK, mem_crossSet.2 ⟨hanc J hJ K hJK, hb, hK, hKM⟩⟩

/-- A cut whose forward height reaches `ς` at an arc `J` of the tree lies within `Θ Λ_J` of a
cut accepted at `J` or at one of its ancestors: the first crossing and (A2). -/
theorem exists_accAt_crossSet_near (hΘ : 0 ≤ Θ) (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯)
    (hJ : J ∈ 𝒯) (hb : b ≤ N) (h : ς ≤ dH (fwd α b J.center)) :
    ∃ K, J ≤ K ∧ ∃ b' ∈ accAt (crossSet α N 𝒯 ς) Θ K, |(b : ℝ) - b'| ≤ Θ * 2 ^ J.gen := by
  obtain ⟨K₀, hJK₀, hmem⟩ := exists_mem_crossSet hanc hJ hb h
  obtain ⟨K, hK, b', hb', hd⟩ := exists_accAt_near hΘ hmem
  refine ⟨K, hJK₀.trans hK, b', hb', hd.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hJK₀.1) hΘ

/-- A `2Θ`-separated list of pairs with forward heights at least `ς` on the branch of `x` is
not longer than the number of pairs accepted on that branch. -/
theorem card_le_accCount_of_separated {L : Finset (ℕ × Arc)} {x : UnitAddCircle} {n₁ : ℕ}
    {D : ℝ} (hΘ : 0 ≤ Θ) (hD : 2 * Θ ≤ D) (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯)
    (hmem : ∀ p ∈ L, x ∈ p.2.set ∧ p.2.gen ≤ n₁ ∧ p.1 ≤ N)
    (hcross : ∀ p ∈ L, p.2 ∈ 𝒯 ∧ ς ≤ dH (fwd α p.1 p.2.center))
    (hsep : ∀ p ∈ L, ∀ p' ∈ L, p ≠ p' →
      D * max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) < |(p.1 : ℝ) - p'.1|) :
    L.card ≤ accCount (crossSet α N 𝒯 ς) Θ n₁ x := by
  classical
  rw [accCount_eq_card]
  refine Finset.card_le_card_of_forall_subsingleton
    (fun p q : ℕ × Arc => |(p.1 : ℝ) - q.1| ≤ Θ * 2 ^ p.2.gen) (fun p hp => ?_)
    (fun q _ p hp p' hp' => ?_)
  · obtain ⟨K, hK, b', hb', hd⟩ := exists_accAt_crossSet_near hΘ hanc (hcross p hp).1
      (hmem p hp).2.2 (hcross p hp).2
    exact ⟨(b', K), Finset.mem_filter.2 ⟨mem_pairsUpTo.2 ⟨hK.1.trans (hmem p hp).2.1, hb'⟩,
      Arc.set_subset_of_le hK (hmem p hp).1⟩, hd⟩
  · by_contra hne
    have h1 := hsep p hp.1 p' hp'.1 hne
    have h2 : |(p.1 : ℝ) - q.1| ≤ Θ * 2 ^ p.2.gen := hp.2
    have h3 : |(p'.1 : ℝ) - q.1| ≤ Θ * 2 ^ p'.2.gen := hp'.2
    have h4 : |(p.1 : ℝ) - p'.1| ≤ |(p.1 : ℝ) - q.1| + |(p'.1 : ℝ) - q.1| := by
      rw [abs_sub_comm (p'.1 : ℝ)]
      exact abs_sub_le _ _ _
    have hm : (0 : ℝ) ≤ max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) :=
      le_max_of_le_left (by positivity)
    have h5 : Θ * 2 ^ p.2.gen ≤ Θ * max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hΘ
    have h6 : Θ * 2 ^ p'.2.gen ≤ Θ * max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hΘ
    have h7 := mul_le_mul_of_nonneg_right hD hm
    linarith

end StrongCarleson
