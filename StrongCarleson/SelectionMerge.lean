module

public import StrongCarleson.SelectionProcess

/-!
# The selection process of Lemma 6.4: merging

Properties of the merging pass `selMergeL` and of the sorting `selSortL` (Lemma 6.4 of the
manuscript, paragraph "Selection"): the merged family has gaps at least `G`, its endpoints are
endpoints of the old family, covered cuts stay covered, every newly covered cut lies in a filled
gap, and the compensated sum does not decrease when each filled gap `(t, s')` satisfies
`b t - a s' ≤ c0` (paragraph "Expected number of selections").
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {G g : ℕ}

theorem selMergeL_cons (G : ℕ) (p : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    selMergeL G (p :: l) = selMergeStep G p (selMergeL G l) := rfl

/-- The shape of the merged family: the first interval keeps its left endpoint. -/
theorem selMergeL_cons_cons (G : ℕ) (p q : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    ∃ t r, selMergeL G (q :: l) = (q.1, t) :: r ∧
      selMergeL G (p :: q :: l) =
        if q.1 < p.2 + G then (p.1, t) :: r else p :: (q.1, t) :: r := by
  have h : ∃ t r, selMergeL G (q :: l) = (q.1, t) :: r := by
    rw [selMergeL_cons]
    cases selMergeL G l with
    | nil => exact ⟨q.2, [], rfl⟩
    | cons q' r' =>
      by_cases hq : q'.1 < q.2 + G
      · exact ⟨q'.2, r', by simp [selMergeStep, hq]⟩
      · exact ⟨q.2, q' :: r', by simp [selMergeStep, hq]⟩
  obtain ⟨t, r, h⟩ := h
  refine ⟨t, r, h, ?_⟩
  rw [selMergeL_cons, h]
  rfl

/-- Induction principle for `selMergeL`. -/
theorem selMergeL_induction {G : ℕ} {P : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop}
    (nil : P [] []) (single : ∀ p, P [p] [p])
    (merge : ∀ p q l t r, q.1 < p.2 + G → selMergeL G (q :: l) = (q.1, t) :: r →
      P (q :: l) ((q.1, t) :: r) → P (p :: q :: l) ((p.1, t) :: r))
    (keep : ∀ p q l t r, p.2 + G ≤ q.1 → selMergeL G (q :: l) = (q.1, t) :: r →
      P (q :: l) ((q.1, t) :: r) → P (p :: q :: l) (p :: (q.1, t) :: r))
    (l : List (ℕ × ℕ)) : P l (selMergeL G l) := by
  induction l with
  | nil => exact nil
  | cons p l ih =>
    cases l with
    | nil => exact single p
    | cons q l =>
      obtain ⟨t, r, h1, h2⟩ := selMergeL_cons_cons G p q l
      rw [h1] at ih
      rw [h2]
      by_cases hc : q.1 < p.2 + G
      · simp only [hc, ↓reduceIte]; exact merge p q l t r hc h1 ih
      · simp only [hc, ↓reduceIte]; exact keep p q l t r (not_lt.mp hc) h1 ih

/-- Endpoints of the merged family are endpoints of the old family. -/
theorem mem_selMergeL_endpoints (G : ℕ) (l : List (ℕ × ℕ)) :
    ∀ x ∈ selMergeL G l, (∃ p ∈ l, p.1 = x.1) ∧ (∃ p ∈ l, p.2 = x.2) := by
  refine selMergeL_induction (P := fun l m => ∀ x ∈ m, (∃ p ∈ l, p.1 = x.1) ∧ (∃ p ∈ l, p.2 = x.2))
    (by simp) (by simp) ?_ ?_ l
  · intro p q l t r _ _ ih x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨y, hy, hy2⟩ := (ih (q.1, t) (by simp)).2
      exact ⟨⟨p, by simp, rfl⟩, ⟨y, List.mem_cons_of_mem _ hy, hy2⟩⟩
    · obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz2⟩⟩ := ih x (List.mem_cons_of_mem _ hx)
      exact ⟨⟨y, List.mem_cons_of_mem _ hy, hy1⟩, ⟨z, List.mem_cons_of_mem _ hz, hz2⟩⟩
  · intro p q l t r _ _ ih x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨x, by simp, rfl⟩, ⟨x, by simp, rfl⟩⟩
    · obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz2⟩⟩ := ih x hx
      exact ⟨⟨y, List.mem_cons_of_mem _ hy, hy1⟩, ⟨z, List.mem_cons_of_mem _ hz, hz2⟩⟩

theorem SelGood.tail {p : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : SelGood g (p :: l)) : SelGood g l :=
  ⟨(List.pairwise_cons.mp h.1).2, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩

theorem SelGood.head_le {p q : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : SelGood g (p :: q :: l)) :
    p.2 + g ≤ q.1 :=
  (List.pairwise_cons.mp h.1).1 q (by simp)

/-- After merging all gaps are at least `G`. -/
theorem selGood_selMergeL (G : ℕ) {l : List (ℕ × ℕ)} (hl : SelGood g l) :
    SelGood G (selMergeL G l) := by
  revert hl
  refine selMergeL_induction (P := fun l m => SelGood g l → SelGood G m)
    (fun h => ⟨List.Pairwise.nil, by simp⟩)
    (fun p h => ⟨List.pairwise_singleton _ _, h.2⟩) ?_ ?_ l
  · intro p q l t r _ _ ih h
    have hm := ih h.tail
    have hpq := h.head_le
    have hp := h.2 p (by simp)
    have hqt : q.1 ≤ t := hm.2 (q.1, t) (by simp)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hm.1
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => h1 x hx, h2⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · show p.1 ≤ t
      omega
    · exact hm.2 x (List.mem_cons_of_mem _ hx)
  · intro p q l t r hc _ ih h
    have hm := ih h.tail
    have hp := h.2 p (by simp)
    have hqt : q.1 ≤ t := hm.2 (q.1, t) (by simp)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hm.1
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, hm.1⟩, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · have := h1 x hx
        simp only at this
        omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact hm.2 x hx

/-- Covered cuts stay covered after merging. -/
theorem selCov_selMergeL (G : ℕ) {l : List (ℕ × ℕ)} (hl : SelGood g l) {j : ℕ}
    (hj : SelCov l j) : SelCov (selMergeL G l) j := by
  revert hl j
  refine selMergeL_induction (P := fun l m => SelGood g l → ∀ {j}, SelCov l j → SelCov m j)
    (fun _ _ h => h) (fun _ _ _ h => h) ?_ ?_ l
  · intro p q l t r _ hm ih h j hj
    have hgm : SelGood G ((q.1, t) :: r) := hm ▸ selGood_selMergeL G h.tail
    have hpq := h.head_le
    have hp := h.2 p (by simp)
    have hqt : q.1 ≤ t := hgm.2 (q.1, t) (by simp)
    obtain ⟨x, hx, hx1, hx2⟩ := hj
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨(x.1, t), by simp, le_refl _ |>.trans hx1, by simp only; omega⟩
    · obtain ⟨y, hy, hy1, hy2⟩ := ih h.tail ⟨x, hx, hx1, hx2⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨(p.1, t), by simp, by simp only at hy1 ⊢; omega, hy2⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2⟩
  · intro p q l t r _ _ ih h j hj
    obtain ⟨x, hx, hx1, hx2⟩ := hj
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨x, by simp, hx1, hx2⟩
    · obtain ⟨y, hy, hy1, hy2⟩ := ih h.tail ⟨x, hx, hx1, hx2⟩
      exact ⟨y, List.mem_cons_of_mem _ hy, hy1, hy2⟩

theorem selMergeOps_cons_cons (G : ℕ) (p q : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    selMergeOps G (p :: q :: l) =
      if q.1 < p.2 + G then (p.2, q.1) :: selMergeOps G (q :: l) else selMergeOps G (q :: l) :=
  rfl

/-- A filled gap `(t, s')` is shorter than `G`; `t` is a right endpoint and `s'` a left endpoint
of the old family. -/
theorem mem_selMergeOps (G : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (o : ℕ × ℕ), o ∈ selMergeOps G l →
      o.2 < o.1 + G ∧ (∃ p ∈ l, p.2 = o.1) ∧ (∃ q ∈ l, q.1 = o.2)
  | [], o, h => by simp [selMergeOps] at h
  | [_], o, h => by simp [selMergeOps] at h
  | p :: q :: l, o, h => by
    have ih := mem_selMergeOps G (q :: l) o
    rw [selMergeOps_cons_cons] at h
    have key : o ∈ selMergeOps G (q :: l) →
        o.2 < o.1 + G ∧ (∃ p' ∈ p :: q :: l, p'.2 = o.1) ∧ (∃ q' ∈ p :: q :: l, q'.1 = o.2) := by
      intro ho
      obtain ⟨h1, ⟨y, hy, hy1⟩, ⟨z, hz, hz1⟩⟩ := ih ho
      exact ⟨h1, ⟨y, List.mem_cons_of_mem _ hy, hy1⟩, ⟨z, List.mem_cons_of_mem _ hz, hz1⟩⟩
    split_ifs at h with hc
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨hc, ⟨p, by simp, rfl⟩, ⟨q, by simp, rfl⟩⟩
      · exact key h
    · exact key h

/-- A cut covered after merging was covered before or lies in a filled gap. -/
theorem selCov_selMergeL_cases (G : ℕ) (l : List (ℕ × ℕ)) {j : ℕ}
    (hj : SelCov (selMergeL G l) j) :
    SelCov l j ∨ ∃ o ∈ selMergeOps G l, o.1 ≤ j ∧ j ≤ o.2 := by
  revert j
  refine selMergeL_induction
    (P := fun l m => ∀ {j}, SelCov m j → SelCov l j ∨ ∃ o ∈ selMergeOps G l, o.1 ≤ j ∧ j ≤ o.2)
    (fun h => Or.inl h) (fun _ _ h => Or.inl h) ?_ ?_ l
  · intro p q l t r hc _ ih j hj
    simp only [selMergeOps_cons_cons, hc, ↓reduceIte]
    have lift : SelCov ((q.1, t) :: r) j →
        SelCov (p :: q :: l) j ∨ ∃ o ∈ (p.2, q.1) :: selMergeOps G (q :: l), o.1 ≤ j ∧ j ≤ o.2 := by
      intro h'
      rcases ih h' with ⟨y, hy, hy'⟩ | ⟨o, ho, ho'⟩
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
      · exact Or.inr ⟨o, List.mem_cons_of_mem _ ho, ho'⟩
    obtain ⟨x, hx, hx1, hx2⟩ := hj
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only at hx1 hx2
      by_cases h1 : j ≤ p.2
      · exact Or.inl ⟨p, by simp, hx1, h1⟩
      · by_cases h2 : j ≤ q.1
        · exact Or.inr ⟨(p.2, q.1), by simp, by simp only; omega, h2⟩
        · exact lift ⟨(q.1, t), by simp, by simp only; omega, hx2⟩
    · exact lift ⟨x, List.mem_cons_of_mem _ hx, hx1, hx2⟩
  · intro p q l t r hc _ ih j hj
    simp only [selMergeOps_cons_cons, not_lt.mpr hc, ↓reduceIte]
    obtain ⟨x, hx, hx1, hx2⟩ := hj
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl ⟨x, by simp, hx1, hx2⟩
    · rcases ih ⟨x, hx, hx1, hx2⟩ with ⟨y, hy, hy'⟩ | h
      · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
      · exact Or.inr h

/-- Each elementary merger removes one interval. -/
theorem length_selMergeL_add (G : ℕ) (l : List (ℕ × ℕ)) :
    (selMergeL G l).length + (selMergeOps G l).length = l.length := by
  refine selMergeL_induction
    (P := fun l m => m.length + (selMergeOps G l).length = l.length) rfl (fun _ => rfl) ?_ ?_ l
  · intro p q l t r hc _ ih
    simp only [selMergeOps_cons_cons, hc, ↓reduceIte]
    simp only [List.length_cons] at ih ⊢
    omega
  · intro p q l t r hc _ ih
    simp only [selMergeOps_cons_cons, not_lt.mpr hc, ↓reduceIte]
    simp only [List.length_cons] at ih ⊢
    omega

/-- Merging does not decrease the compensated sum when `b t - a s' ≤ c0` across each gap. -/
theorem sum_le_sum_selMergeL (G : ℕ) (a b : ℕ → ℝ) (c0 : ℝ) {l : List (ℕ × ℕ)}
    (hl : SelGood g l)
    (H : ∀ x ∈ l, ∀ y ∈ l, x.2 + g ≤ y.1 → b x.2 - a y.1 ≤ c0) :
    (l.map fun p => b p.2 - a p.1 - c0).sum ≤
      ((selMergeL G l).map fun p => b p.2 - a p.1 - c0).sum := by
  revert hl H
  refine selMergeL_induction
    (P := fun l m => SelGood g l →
      (∀ x ∈ l, ∀ y ∈ l, x.2 + g ≤ y.1 → b x.2 - a y.1 ≤ c0) →
      (l.map fun p => b p.2 - a p.1 - c0).sum ≤ (m.map fun p => b p.2 - a p.1 - c0).sum)
    (fun _ _ => le_rfl) (fun _ _ _ => le_rfl) ?_ ?_ l
  · intro p q l t r _ _ ih h H
    have ih' := ih h.tail fun x hx y hy =>
      H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hpq := H p (by simp) q (by simp) h.head_le
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    linarith
  · intro p q l t r _ _ ih h H
    have ih' := ih h.tail fun x hx y hy =>
      H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    linarith

/-! ### Sorting -/

theorem selSortL_perm (l : List (ℕ × ℕ)) : (selSortL l).Perm l :=
  List.perm_insertionSort _ l

@[simp] theorem mem_selSortL {l : List (ℕ × ℕ)} {x : ℕ × ℕ} : x ∈ selSortL l ↔ x ∈ l :=
  (selSortL_perm l).mem_iff

theorem selCov_selSortL {l : List (ℕ × ℕ)} {j : ℕ} : SelCov (selSortL l) j ↔ SelCov l j := by
  simp [SelCov]

/-- A separated family, sorted by left endpoints, is increasing with the same gaps. -/
theorem selGood_selSortL {l : List (ℕ × ℕ)} (hl : SelSep g l) (hg : 1 ≤ g) :
    SelGood g (selSortL l) := by
  have hval : ∀ p ∈ selSortL l, p.1 ≤ p.2 := fun p hp => hl.2 p (mem_selSortL.mp hp)
  have hs : (selSortL l).Pairwise (fun p q : ℕ × ℕ => p.1 ≤ q.1) := by
    have : Std.Total (fun p q : ℕ × ℕ => p.1 ≤ q.1) := ⟨fun p q => le_total p.1 q.1⟩
    have : IsTrans (ℕ × ℕ) (fun p q => p.1 ≤ q.1) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
    exact List.pairwise_insertionSort _ l
  have hsep : (selSortL l).Pairwise (fun p q : ℕ × ℕ => p.2 + g ≤ q.1 ∨ q.2 + g ≤ p.1) :=
    ((selSortL_perm l).pairwise_iff (fun h => h.symm)).mpr hl.1
  refine ⟨?_, hval⟩
  refine (hs.and hsep).imp_of_mem ?_
  rintro p q hp hq ⟨h1, h2 | h2⟩
  · exact h2
  · have := hval q hq
    omega

end StrongCarleson
