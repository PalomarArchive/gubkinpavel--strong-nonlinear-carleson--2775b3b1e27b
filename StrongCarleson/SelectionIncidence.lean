module

public import StrongCarleson.SelectionPotential

/-!
# The selection process of Lemma 6.4: incidences of selected cuts and endpoints

Every cut selected at step `n` is an endpoint of an interval of the next family, and different
selected cuts occupy different slots (interval, side). Hence, for nonnegative weights `da`, `db`
that are at least `w` at the selected cuts,
`w * #Sel_n ≤ ∑ (db t + da s)` over the intervals `[s,t]` of `S_{n+1}`
(Lemma 6.4 of the manuscript, "Expected number of selections", case (II): each moved endpoint
and each singleton gains in conditional mean).
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {k : ℕ} {II : Bool} {c : ℕ → Finset ℕ} {n N : ℕ}
variable {r : ℕ} {Mg : List (ℕ × ℕ)} {sel : List ℕ}

theorem selList_mul_length_filter_le_sum {α : Type*} (l : List α) (P : α → Bool) (F : α → ℝ)
    (w : ℝ) (h0 : ∀ x ∈ l, 0 ≤ F x) (hw : ∀ x ∈ l, P x = true → w ≤ F x) :
    w * (l.filter P).length ≤ (l.map F).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h2 := ih (fun y hy => h0 y (List.mem_cons_of_mem _ hy))
      (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    by_cases hP : P x = true
    · have := hw x (by simp) hP
      simp only [List.filter_cons, hP, ↓reduceIte, List.length_cons, List.map_cons, List.sum_cons,
        Nat.cast_add, Nat.cast_one]
      linarith
    · have := h0 x (by simp)
      simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      linarith

theorem selList_sum_map_add {α : Type*} (l : List α) (F F' : α → ℝ) :
    (l.map fun x => F x + F' x).sum = (l.map F).sum + (l.map F').sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Every selected cut is a singleton, a moved left endpoint or a moved right endpoint, and
different cuts occupy different slots. -/
theorem SelUpd.length_le_slots (h : SelUpd r Mg sel) :
    sel.length ≤ (selSingles r Mg sel).length +
      ((Mg.filter fun p => decide (selNewL r sel p < p.1)).length +
        (Mg.filter fun p => decide (p.2 < selNewR r sel p)).length) := by
  have hsplit := List.length_eq_length_filter_add (l := sel)
    (fun σ => decide (∀ p ∈ Mg, ¬ SelNear r σ p))
  have hnd : (sel.filter (fun σ => !decide (∀ p ∈ Mg, ¬ SelNear r σ p))).Nodup :=
    h.nodup.filter _
  have hsub : sel.filter (fun σ => !decide (∀ p ∈ Mg, ¬ SelNear r σ p)) ⊆
      (Mg.filter fun p => decide (selNewL r sel p < p.1)).map (selNewL r sel) ++
        (Mg.filter fun p => decide (p.2 < selNewR r sel p)).map (selNewR r sel) := by
    intro σ hσ
    obtain ⟨hs, hn⟩ := List.mem_filter.mp hσ
    have hn' : ¬ ∀ p ∈ Mg, ¬ SelNear r σ p := by simpa using hn
    push Not at hn'
    obtain ⟨p, hp, hnear⟩ := hn'
    rw [List.mem_append]
    rcases hnear with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have he := h.selNewL_eq hs h1 h2
      exact Or.inl (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [he, h1]⟩, he⟩)
    · have he := h.selNewR_eq hs h1 h2
      exact Or.inr (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [he, h1]⟩, he⟩)
  have hlen := (hnd.subperm hsub).length_le
  simp only [List.length_append, List.length_map] at hlen
  unfold selSingles
  omega

/-- The incidence bound for one update (list form). -/
theorem SelUpd.incidence (h : SelUpd r Mg sel) (da db : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (h0 : ∀ x ∈ selUpdate r Mg sel, 0 ≤ da x.1 ∧ 0 ≤ db x.2)
    (hsel : ∀ σ ∈ sel, w ≤ da σ ∧ w ≤ db σ) :
    w * sel.length ≤ ((selUpdate r Mg sel).map fun p => db p.2 + da p.1).sum := by
  have hL := selList_mul_length_filter_le_sum Mg (fun p => decide (selNewL r sel p < p.1))
    (fun p => da (selNewL r sel p)) w (fun p hp => (h0 _ (mem_selUpdate_of_mem hp)).1)
    (fun p _ hP => by
      have hP' : selNewL r sel p < p.1 := by simpa using hP
      rcases selNewL_cases r sel p with h1 | h1
      · omega
      · exact (hsel _ h1.1).1)
  have hR := selList_mul_length_filter_le_sum Mg (fun p => decide (p.2 < selNewR r sel p))
    (fun p => db (selNewR r sel p)) w (fun p hp => (h0 _ (mem_selUpdate_of_mem hp)).2)
    (fun p _ hP => by
      have hP' : p.2 < selNewR r sel p := by simpa using hP
      rcases selNewR_cases r sel p with h1 | h1
      · omega
      · exact (hsel _ h1.1).2)
  have hS := selList_mul_length_le_sum (selSingles r Mg sel) (fun σ => db σ + da σ) w
    (fun σ hσ => by have := hsel σ (mem_selSingles.mp hσ).1; linarith)
  have hcount : (sel.length : ℝ) ≤ (selSingles r Mg sel).length +
      (((Mg.filter fun p => decide (selNewL r sel p < p.1)).length : ℝ) +
        (Mg.filter fun p => decide (p.2 < selNewR r sel p)).length) := by
    exact_mod_cast h.length_le_slots
  have hsum : ((selUpdate r Mg sel).map fun p => db p.2 + da p.1).sum =
      (Mg.map fun p => db (selNewR r sel p)).sum + (Mg.map fun p => da (selNewL r sel p)).sum +
        ((selSingles r Mg sel).map fun σ => db σ + da σ).sum := by
    rw [selUpdate, List.map_append, List.sum_append, List.map_map, List.map_map,
      ← selList_sum_map_add]
    rfl
  have hmul := mul_le_mul_of_nonneg_left hcount hw
  rw [hsum]
  linarith

/-- Item 5: each selected cut is an endpoint of an interval of `S_{n+1}`, in its own slot.
Lemma 6.4, "Expected number of selections", case (II). -/
theorem selIncidence (hk : 1 ≤ k) (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {da db : ℕ → ℝ}
    {w : ℝ} (hw : 0 ≤ w) (hda : ∀ j ≤ N, 0 ≤ da j) (hdb : ∀ j ≤ N, 0 ≤ db j)
    (hsel : ∀ σ ∈ selSel k II c n, w ≤ da σ ∧ w ≤ db σ) :
    w * (selSel k II c n).card ≤ ∑ p ∈ selState k II c (n + 1), (db p.2 + da p.1) := by
  rw [selState, List.sum_toFinset _ (selStateL_nodup hk II c (n + 1)), card_selSel hk,
    selStateL_succ]
  refine (selUpd_selStateL hk II c n).incidence da db hw (fun x hx => ?_)
    fun σ hσ => hsel σ (List.mem_toFinset.mpr hσ)
  have := selStateL_le_N hc (n + 1) x (selStateL_succ k II c n ▸ hx)
  exact ⟨hda _ this.1, hdb _ this.2⟩

/-- Item 5 with weights nonnegative everywhere and no bound on the candidates. -/
theorem selIncidence' (hk : 1 ≤ k) {da db : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hda : ∀ j, 0 ≤ da j) (hdb : ∀ j, 0 ≤ db j)
    (hsel : ∀ σ ∈ selSel k II c n, w ≤ da σ ∧ w ≤ db σ) :
    w * (selSel k II c n).card ≤ ∑ p ∈ selState k II c (n + 1), (db p.2 + da p.1) := by
  rw [selState, List.sum_toFinset _ (selStateL_nodup hk II c (n + 1)), card_selSel hk,
    selStateL_succ]
  exact (selUpd_selStateL hk II c n).incidence da db hw (fun x _ => ⟨hda _, hdb _⟩)
    fun σ hσ => hsel σ (List.mem_toFinset.mpr hσ)

end StrongCarleson
