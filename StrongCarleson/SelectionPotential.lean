module

public import StrongCarleson.SelectionInvariants

/-!
# The selection process of Lemma 6.4: the compensated sum

The deterministic inequalities behind the paragraph "Expected number of selections" in the proof
of Lemma 6.4 of the manuscript, for `selPhi a b c0 S = ∑ (b t - a s - c0)` over the intervals
`[s,t]` of `S`:

* merging does not decrease the sum (`selPhi_selState_le_selMerged`);
* the update increases it by at least `L` per selected cut
  (`selPhi_selMerged_add_le_caseI`, `selPhi_selMerged_add_le_of_monotoneOn`);
* the sum just before step `n` is at most `G` (`selPhi_selState_le`).
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {k : ℕ} {II : Bool} {c : ℕ → Finset ℕ} {n N : ℕ}

/-! ### Sums over lists -/

theorem selList_sum_le_sum {α : Type*} (l : List α) (F F' : α → ℝ)
    (h : ∀ x ∈ l, F x ≤ F' x) : (l.map F).sum ≤ (l.map F').sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons]
    linarith

theorem selList_mul_length_le_sum {α : Type*} (l : List α) (F : α → ℝ) (w : ℝ)
    (h : ∀ x ∈ l, w ≤ F x) : w * l.length ≤ (l.map F).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem selPhi_toFinset (a b : ℕ → ℝ) (c0 : ℝ) {l : List (ℕ × ℕ)} (hl : l.Nodup) :
    selPhi a b c0 l.toFinset = (l.map fun p => b p.2 - a p.1 - c0).sum :=
  List.sum_toFinset _ hl

theorem selSortL_nodup (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    (selSortL (selStateL k II c n)).Nodup :=
  (selSortL_perm _).nodup_iff.mpr (selStateL_nodup hk II c n)

theorem selState_eq_toFinset_selSortL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    selState k II c n = (selSortL (selStateL k II c n)).toFinset :=
  (List.toFinset_eq_of_perm _ _ (selSortL_perm _)).symm

/-! ### Merging (item 3) -/

/-- Lemma 6.4, "Expected number of selections": merging does not decrease the compensated sum,
provided `b t - a s' ≤ c0` whenever `t + k * 2 ^ n ≤ s'`. -/
theorem selPhi_selState_le_selMerged (hk : 1 ≤ k) (hc : ∀ i, c i ⊆ Finset.range (N + 1))
    {a b : ℕ → ℝ} {c0 : ℝ}
    (H : ∀ t s', s' ≤ N → t + k * 2 ^ n ≤ s' → b t - a s' ≤ c0) :
    selPhi a b c0 (selState k II c n) ≤ selPhi a b c0 (selMerged k II c n) := by
  rw [selState_eq_toFinset_selSortL, selPhi_toFinset a b c0 (selSortL_nodup hk II c n), selMerged,
    selPhi_toFinset a b c0 (selMergedL_nodup hk II c n)]
  refine sum_le_sum_selMergeL _ a b c0 (selGood_selSortL_selStateL hk II c n) ?_
  intro x _ y hy hxy
  exact H x.2 y.1 (selStateL_le_N hc n y (mem_selSortL.mp hy)).1 hxy

/-! ### The upper bound (item 6) -/

theorem sum_selGood_le {g : ℕ} (a b : ℕ → ℝ) (c0 G : ℝ) :
    ∀ (l : List (ℕ × ℕ)) (p : ℕ × ℕ), SelGood g (p :: l) → (∀ x ∈ p :: l, b x.2 ≤ G) →
      (∀ x ∈ p :: l, ∀ y ∈ p :: l, x.2 + g ≤ y.1 → b x.2 - a y.1 ≤ c0) →
      ((p :: l).map fun p => b p.2 - a p.1 - c0).sum ≤ G - a p.1 - c0
  | [], p, _, hb, _ => by
    have := hb p (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
  | q :: l, p, h, hb, H => by
    have ih := sum_selGood_le a b c0 G l q h.tail (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (fun x hx y hy => H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    have := H p (by simp) q (by simp) h.head_le
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- Lemma 6.4, "Expected number of selections": the compensated sum just before step `n` is at
most `G`, when `0 ≤ a`, `b ≤ G` and `b t - a s' ≤ c0` whenever `t + k * 2 ^ n ≤ s'`. -/
theorem selPhi_selState_le (hk : 1 ≤ k) (hc : ∀ i, c i ⊆ Finset.range (N + 1))
    {a b : ℕ → ℝ} {c0 G : ℝ} (hc0 : 0 ≤ c0) (hG : 0 ≤ G) (ha : ∀ s ≤ N, 0 ≤ a s)
    (hb : ∀ t ≤ N, b t ≤ G)
    (H : ∀ t s', s' ≤ N → t + k * 2 ^ n ≤ s' → b t - a s' ≤ c0) :
    selPhi a b c0 (selState k II c n) ≤ G := by
  rw [selState_eq_toFinset_selSortL, selPhi_toFinset a b c0 (selSortL_nodup hk II c n)]
  have hgood := selGood_selSortL_selStateL hk II c n
  have hN : ∀ x ∈ selSortL (selStateL k II c n), x.1 ≤ N ∧ x.2 ≤ N := fun x hx =>
    selStateL_le_N hc n x (mem_selSortL.mp hx)
  cases hl : selSortL (selStateL k II c n) with
  | nil => simpa using hG
  | cons p l =>
    rw [hl] at hgood hN
    have h1 := sum_selGood_le a b c0 G l p hgood (fun x hx => hb x.2 (hN x hx).2)
      (fun x _ y hy hxy => H x.2 y.1 (hN y hy).1 hxy)
    have h2 := ha p.1 (hN p (by simp)).1
    linarith

/-! ### The update (item 4) -/

/-- In case (I) all selected cuts form singletons (list form). -/
theorem selStateL_succ_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) (n : ℕ) :
    selStateL k false c (n + 1) =
      selMergedL k false c n ++ (selSelL k false c n).map (fun σ => (σ, σ)) := by
  rw [selStateL_succ]
  refine selUpdate_eq_of_far fun σ hσ p hp => ?_
  have h := (mem_selSelOf hσ).2 p hp
  have hv := (selUpd_selStateL hk false c n).good.2 p hp
  simp only [Bool.false_eq_true, ite_false] at h
  unfold SelNear
  omega

/-- Lemma 6.4, "Selection", case (I): the update only adds the singletons of the selected
cuts. -/
theorem selState_succ_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) (n : ℕ) :
    selState k false c (n + 1) =
      selMerged k false c n ∪ (selSel k false c n).image (fun σ => (σ, σ)) := by
  rw [selState, selStateL_succ_caseI hk, List.toFinset_append, List.toFinset_map]
  rfl

/-- In case (I) the new singletons are not intervals of `Mg_n`. -/
theorem selMerged_disjoint_caseI (k : ℕ) (c : ℕ → Finset ℕ) (n : ℕ) :
    Disjoint (selMerged k false c n) ((selSel k false c n).image (fun σ => (σ, σ))) := by
  rw [Finset.disjoint_right]
  intro x hx hx'
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
  exact not_selCovered_selMerged hσ ⟨(σ, σ), hx', le_rfl, le_rfl⟩

/-- Lemma 6.4, "Expected number of selections", case (I): each selected cut `σ` adds
`b σ - a σ - c0 ≥ L` to the compensated sum. -/
theorem selPhi_selMerged_add_le_caseI (hk : 1 ≤ k) {a b : ℕ → ℝ} {c0 L : ℝ}
    (hsel : ∀ σ ∈ selSel k false c n, L ≤ b σ - a σ - c0) :
    selPhi a b c0 (selMerged k false c n) + L * (selSel k false c n).card ≤
      selPhi a b c0 (selState k false c (n + 1)) := by
  rw [selState, selPhi_toFinset a b c0 (selStateL_nodup hk false c (n + 1)), selMerged,
    selPhi_toFinset a b c0 (selMergedL_nodup hk false c n), card_selSel hk,
    selStateL_succ_caseI hk, List.map_append, List.sum_append, List.map_map]
  have := selList_mul_length_le_sum (selSelL k false c n)
    ((fun p : ℕ × ℕ => b p.2 - a p.1 - c0) ∘ fun σ => (σ, σ)) L
    (fun σ hσ => hsel σ (List.mem_toFinset.mpr hσ))
  linarith

/-- The update increases the compensated sum by at least `L ≤ 0` per selected cut when moving
an endpoint outwards does not decrease the summand (list form). -/
theorem sum_selUpdate_ge {r : ℕ} {Mg : List (ℕ × ℕ)} {sel : List ℕ} (a b : ℕ → ℝ) (c0 : ℝ)
    {L : ℝ} (hL : L ≤ 0)
    (hmono : ∀ p ∈ Mg, a (selNewL r sel p) ≤ a p.1 ∧ b p.2 ≤ b (selNewR r sel p))
    (hsel : ∀ σ ∈ sel, L ≤ b σ - a σ - c0) :
    (Mg.map fun p => b p.2 - a p.1 - c0).sum + L * sel.length ≤
      ((selUpdate r Mg sel).map fun p => b p.2 - a p.1 - c0).sum := by
  rw [selUpdate, List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 := selList_sum_le_sum Mg (fun p => b p.2 - a p.1 - c0)
    ((fun p : ℕ × ℕ => b p.2 - a p.1 - c0) ∘ fun p => (selNewL r sel p, selNewR r sel p))
    (fun p hp => by have := hmono p hp; simp only [Function.comp]; linarith)
  have h2 := selList_mul_length_le_sum (selSingles r Mg sel)
    ((fun p : ℕ × ℕ => b p.2 - a p.1 - c0) ∘ fun σ => (σ, σ)) L
    (fun σ hσ => hsel σ (mem_selSingles.mp hσ).1)
  have h3 : ((selSingles r Mg sel).length : ℝ) ≤ sel.length := by
    exact_mod_cast List.length_filter_le _ _
  nlinarith

/-- Lemma 6.4, "Expected number of selections", case (II) (valid in both cases): if `a` and `b`
are monotone on `[0, N]` and `L ≤ 0`, the update increases the compensated sum by at least `L`
per selected cut. -/
theorem selPhi_selMerged_add_le_of_monotoneOn (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {a b : ℕ → ℝ} {c0 L : ℝ} (hL : L ≤ 0)
    (ha : MonotoneOn a (Set.Iic N)) (hb : MonotoneOn b (Set.Iic N))
    (hsel : ∀ σ ∈ selSel k II c n, L ≤ b σ - a σ - c0) :
    selPhi a b c0 (selMerged k II c n) + L * (selSel k II c n).card ≤
      selPhi a b c0 (selState k II c (n + 1)) := by
  rw [selState, selPhi_toFinset a b c0 (selStateL_nodup hk II c (n + 1)), selMerged,
    selPhi_toFinset a b c0 (selMergedL_nodup hk II c n), card_selSel hk, selStateL_succ]
  refine sum_selUpdate_ge a b c0 hL (fun p hp => ?_) fun σ hσ => hsel σ (List.mem_toFinset.mpr hσ)
  have h1 := selMergedL_le_N hc n p hp
  have h2 := selStateL_le_N hc (n + 1) _ (selStateL_succ k II c n ▸ mem_selUpdate_of_mem hp)
  exact ⟨ha (Set.mem_Iic.mpr h2.1) (Set.mem_Iic.mpr h1.1) (selNewL_le _ _ p),
    hb (Set.mem_Iic.mpr h1.2) (Set.mem_Iic.mpr h2.2) (le_selNewR _ _ p)⟩

/-- The same with `a`, `b` monotone on `ℕ` and no bound on the candidates. -/
theorem selPhi_selMerged_add_le_of_monotone (hk : 1 ≤ k) {a b : ℕ → ℝ} {c0 L : ℝ}
    (hL : L ≤ 0) (ha : Monotone a) (hb : Monotone b)
    (hsel : ∀ σ ∈ selSel k II c n, L ≤ b σ - a σ - c0) :
    selPhi a b c0 (selMerged k II c n) + L * (selSel k II c n).card ≤
      selPhi a b c0 (selState k II c (n + 1)) := by
  rw [selState, selPhi_toFinset a b c0 (selStateL_nodup hk II c (n + 1)), selMerged,
    selPhi_toFinset a b c0 (selMergedL_nodup hk II c n), card_selSel hk, selStateL_succ]
  exact sum_selUpdate_ge a b c0 hL
    (fun p _ => ⟨ha (selNewL_le _ _ p), hb (le_selNewR _ _ p)⟩)
    fun σ hσ => hsel σ (List.mem_toFinset.mpr hσ)

end StrongCarleson
