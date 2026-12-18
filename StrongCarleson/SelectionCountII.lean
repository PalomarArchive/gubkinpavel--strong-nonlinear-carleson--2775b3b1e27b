module

public import StrongCarleson.SelectionOps

/-!
# The selection process of Lemma 6.4: counting in case (II)

Lemma 6.4 of the manuscript, paragraph "Counting the list", case (II). Every listed pair
(candidate cut, step) is assigned to an operation of an earlier or the same step containing the
cut. The cuts assigned to one operation of step `i` lie in an interval of length at most
`12 * k * 2 ^ i` and are separated by more than `λ * 2 ^ i`, so there are at most
`1 + 12 * k / λ` of them. Since there are at most twice as many operations as selections, the
list has at most `2 * (1 + 12 * k / λ)` times as many members as there are selections.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {k : ℕ} {c : ℕ → Finset ℕ}

/-- Points of an interval of length `len` with mutual distances greater than `δ` number at most
`1 + len / δ`. -/
theorem selPacking {ι : Type*} (A : Finset ι) (pos : ι → ℝ) {lo len δ : ℝ} (hδ : 0 < δ)
    (hlen : 0 ≤ len) (hin : ∀ x ∈ A, lo ≤ pos x ∧ pos x ≤ lo + len)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ < |pos x - pos y|) :
    (A.card : ℝ) ≤ 1 + len / δ := by
  have hcard : A.card ≤ (Finset.range (⌊len / δ⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => ⌊(pos x - lo) / δ⌋₊) ?_ ?_
    · intro x hx
      have := hin x hx
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono ?_)))
      exact div_le_div_of_nonneg_right (by linarith) hδ.le
    · intro x hx y hy hxy
      by_contra hne
      have hs := hsep x hx y hy hne
      have hx0 : 0 ≤ (pos x - lo) / δ := div_nonneg (by linarith [(hin x hx).1]) hδ.le
      have hy0 : 0 ≤ (pos y - lo) / δ := div_nonneg (by linarith [(hin y hy).1]) hδ.le
      have h1 := Nat.floor_le hx0
      have h2 := Nat.lt_floor_add_one ((pos x - lo) / δ)
      have h3 := Nat.floor_le hy0
      have h4 := Nat.lt_floor_add_one ((pos y - lo) / δ)
      simp only at hxy
      rw [hxy] at h1 h2
      have h5 : |(pos x - lo) / δ - (pos y - lo) / δ| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have h6 : (pos x - lo) / δ - (pos y - lo) / δ = (pos x - pos y) / δ := by ring
      rw [h6, abs_div, abs_of_pos hδ, div_lt_one hδ] at h5
      linarith
  rw [Finset.card_range] at hcard
  have h1 := Nat.floor_le (div_nonneg hlen hδ.le)
  have h2 : (A.card : ℝ) ≤ (⌊len / δ⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- At most `1 + 12 * k / λ` listed pairs are assigned to one operation `o` of step `i`. -/
theorem selFiber_card_le {lam : ℝ} (hlam : 0 < lam) (i : ℕ) (o : ℕ × ℕ)
    (ho : o.2 ≤ o.1 + 12 * k * 2 ^ i) (F : Finset (ℕ × ℕ))
    (hF : ∀ x ∈ F, i ≤ x.2 ∧ o.1 ≤ x.1 ∧ x.1 ≤ o.2)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      lam * max ((2 : ℝ) ^ x.2) ((2 : ℝ) ^ y.2) < |(x.1 : ℝ) - (y.1 : ℝ)|) :
    (F.card : ℝ) ≤ 1 + 12 * k / lam := by
  have hδ : 0 < lam * (2 : ℝ) ^ i := by positivity
  have hlen : (0 : ℝ) ≤ 12 * k * 2 ^ i := by positivity
  have hin : ∀ x ∈ F, (o.1 : ℝ) ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) ≤ o.1 + 12 * k * 2 ^ i := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := hF x hx
    have h3 : x.1 ≤ o.1 + 12 * k * 2 ^ i := h2.trans ho
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h3⟩
  have hs : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → lam * (2 : ℝ) ^ i < |(x.1 : ℝ) - (y.1 : ℝ)| := by
    intro x hx y hy hne
    refine lt_of_le_of_lt ?_ (hsep x hx y hy hne)
    have : (2 : ℝ) ^ i ≤ max ((2 : ℝ) ^ x.2) ((2 : ℝ) ^ y.2) :=
      le_trans (pow_le_pow_right₀ (by norm_num) (hF x hx).1) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left this hlam.le
  have h := selPacking F (fun x => (x.1 : ℝ)) hδ hlen hin hs
  have he : (12 * (k : ℝ) * 2 ^ i) / (lam * 2 ^ i) = 12 * k / lam := by
    field_simp
  rwa [he] at h

/-- Item 10. Lemma 6.4, "Counting the list", case (II): a list of pairs (candidate cut, step)
whose cuts are separated by more than `λ * max (2 ^ n) (2 ^ n')` has at most
`2 * (1 + 12 * k / λ)` times as many members as there are selections up to step `m`. -/
theorem card_le_sum_card_selSel_caseII (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {m : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (L : Finset (ℕ × ℕ)) (hL : ∀ x ∈ L, x.2 ≤ m ∧ x.1 ∈ c x.2)
    (hsep : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      lam * max ((2 : ℝ) ^ x.2) ((2 : ℝ) ^ y.2) < |(x.1 : ℝ) - (y.1 : ℝ)|) :
    (L.card : ℝ) ≤
      2 * (1 + 12 * k / lam) * ∑ i ∈ Finset.range (m + 1), ((selSel k true c i).card : ℝ) := by
  classical
  set T : Finset (Σ _ : ℕ, ℕ × ℕ) :=
    (Finset.range (m + 1)).sigma (fun i => selOps k true c i) with hT
  have hex : ∀ x ∈ L, ∃ t : Σ _ : ℕ, ℕ × ℕ,
      t.1 ≤ x.2 ∧ t.2 ∈ selOps k true c t.1 ∧ t.2.1 ≤ x.1 ∧ x.1 ≤ t.2.2 := by
    intro x hx
    obtain ⟨i, hi, o, ho, h1, h2⟩ := exists_selOps_covering k c (hL x hx).2
    exact ⟨⟨i, o⟩, hi, ho, h1, h2⟩
  choose! f hf using hex
  have hmaps : (L : Set (ℕ × ℕ)).MapsTo f T := by
    intro x hx
    have h1 := hf x hx
    have h2 := (hL x hx).1
    exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by omega), h1.2.1⟩)
  have hfib : ∀ t ∈ T, ((L.filter fun x => f x = t).card : ℝ) ≤ 1 + 12 * k / lam := by
    intro t ht
    refine selFiber_card_le hlam t.1 t.2 (selOps_length_le (Finset.mem_sigma.mp ht).2) _ ?_ ?_
    · intro x hx
      obtain ⟨hxL, rfl⟩ := Finset.mem_filter.mp hx
      exact ⟨(hf x hxL).1, (hf x hxL).2.2⟩
    · intro x hx y hy hne
      exact hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
  have hcard : (L.card : ℝ) = ∑ t ∈ T, ((L.filter fun x => f x = t).card : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    push_cast
    rfl
  have hTcard : (T.card : ℝ) ≤ 2 * ∑ i ∈ Finset.range (m + 1), ((selSel k true c i).card : ℝ) := by
    have h := sum_card_selOps_le hk true c m
    rw [hT, Finset.card_sigma]
    exact_mod_cast h
  have hpos : (0 : ℝ) ≤ 1 + 12 * k / lam := by positivity
  calc (L.card : ℝ) = ∑ t ∈ T, ((L.filter fun x => f x = t).card : ℝ) := hcard
    _ ≤ ∑ _t ∈ T, (1 + 12 * (k : ℝ) / lam) := Finset.sum_le_sum hfib
    _ = T.card * (1 + 12 * k / lam) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ∑ i ∈ Finset.range (m + 1), ((selSel k true c i).card : ℝ)) *
        (1 + 12 * k / lam) := mul_le_mul_of_nonneg_right hTcard hpos
    _ = _ := by ring

end StrongCarleson
