module

public import StrongCarleson.SelectionUpdate

/-!
# The selection process of Lemma 6.4: invariants

Correctness of the process (Lemma 6.4 of the manuscript, paragraph "Selection"): just before
step `n` the intervals are valid with gaps at least `k * 2 ^ n`, after merging the gaps are at
least `8 * k * 2 ^ n`, all endpoints are candidates of earlier steps, the selected cuts are
uncovered candidates, coverage is monotone, and the sets of selected cuts of different steps are
disjoint.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {k : ℕ} {II : Bool} {c : ℕ → Finset ℕ} {n N : ℕ}

/-! ### List level -/

theorem SelGood.selSep {g : ℕ} {l : List (ℕ × ℕ)} (h : SelGood g l) : SelSep g l :=
  ⟨h.1.imp Or.inl, h.2⟩

theorem SelSep.nodup {g : ℕ} {l : List (ℕ × ℕ)} (h : SelSep g l) (hg : 1 ≤ g) : l.Nodup := by
  refine h.1.imp_of_mem ?_
  rintro p q hp - hpq rfl
  have := h.2 p hp
  omega

theorem SelSep.apart {g : ℕ} {l : List (ℕ × ℕ)} (h : SelSep g l) {p q : ℕ × ℕ} (hp : p ∈ l)
    (hq : q ∈ l) (hne : p ≠ q) : p.2 + g ≤ q.1 ∨ q.2 + g ≤ p.1 := by
  rcases selPairwise_or h.1 hp hq hne with h1 | h1
  · exact h1
  · exact h1.symm

theorem one_le_mul_two_pow (hk : 1 ≤ k) (n : ℕ) : 1 ≤ k * 2 ^ n :=
  Nat.mul_pos hk (Nat.two_pow_pos n)

/-- Just before step `n` all gaps are at least `k * 2 ^ n`. -/
theorem selSep_selStateL (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    SelSep (k * 2 ^ n) (selStateL k II c n) := by
  induction n with
  | zero => exact ⟨List.Pairwise.nil, by simp [selStateL]⟩
  | succ n ih =>
    rw [← selR_eq]
    exact (selUpd_step II (c n) ih (one_le_mul_two_pow hk n)).selSep_selUpdate

theorem selGood_selSortL_selStateL (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    SelGood (k * 2 ^ n) (selSortL (selStateL k II c n)) :=
  selGood_selSortL (selSep_selStateL hk II c n) (one_le_mul_two_pow hk n)

/-- The hypotheses of the update hold at every step. -/
theorem selUpd_selStateL (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    SelUpd (selR k n) (selMergedL k II c n) (selSelL k II c n) :=
  selUpd_step II (c n) (selSep_selStateL hk II c n) (one_le_mul_two_pow hk n)

theorem selStateL_nodup (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    (selStateL k II c n).Nodup :=
  (selSep_selStateL hk II c n).nodup (one_le_mul_two_pow hk n)

theorem selMergedL_nodup (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    (selMergedL k II c n).Nodup :=
  (selUpd_selStateL hk II c n).good.selSep.nodup (by have := selR_pos hk n; omega)

theorem selSelL_nodup (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    (selSelL k II c n).Nodup :=
  (selUpd_selStateL hk II c n).nodup

theorem card_selSel (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    (selSel k II c n).card = (selSelL k II c n).length :=
  List.toFinset_card_of_nodup (selSelL_nodup hk II c n)

theorem selCov_selMergedL_of_selStateL (hk : 1 ≤ k) {j : ℕ}
    (hj : SelCov (selStateL k II c n) j) : SelCov (selMergedL k II c n) j :=
  selCov_selMergeL _ (selGood_selSortL_selStateL hk II c n) (selCov_selSortL.mpr hj)

theorem selCov_selStateL_succ_of_selMergedL {j : ℕ} (hj : SelCov (selMergedL k II c n) j) :
    SelCov (selStateL k II c (n + 1)) j :=
  selCov_selUpdate hj

theorem selCov_selStateL_mono (hk : 1 ≤ k) {i n j : ℕ} (hin : i ≤ n)
    (hj : SelCov (selStateL k II c i) j) : SelCov (selStateL k II c n) j := by
  induction n, hin using Nat.le_induction with
  | base => exact hj
  | succ n _ ih =>
    exact selCov_selStateL_succ_of_selMergedL (selCov_selMergedL_of_selStateL hk ih)

theorem selCov_selStateL_succ_of_mem (hk : 1 ≤ k) {σ : ℕ} (hσ : σ ∈ selSelL k II c n) :
    SelCov (selStateL k II c (n + 1)) σ :=
  (selUpd_selStateL hk II c n).selCov_of_mem hσ

theorem not_mem_selSelL_of_lt (hk : 1 ≤ k) {i n σ : ℕ} (hin : i < n)
    (hσ : σ ∈ selSelL k II c i) : σ ∉ selSelL k II c n := fun h =>
  (selUpd_selStateL hk II c n).unc σ h (selCov_selMergedL_of_selStateL hk
    (selCov_selStateL_mono hk hin (selCov_selStateL_succ_of_mem hk hσ)))

theorem selSelL_subset {σ : ℕ} (hσ : σ ∈ selSelL k II c n) : σ ∈ c n :=
  (mem_selSelOf hσ).1

theorem selMergedL_endpoints {x : ℕ × ℕ} (hx : x ∈ selMergedL k II c n) :
    (∃ p ∈ selStateL k II c n, p.1 = x.1) ∧ ∃ p ∈ selStateL k II c n, p.2 = x.2 := by
  obtain ⟨⟨p, hp, hp1⟩, ⟨q, hq, hq2⟩⟩ := mem_selMergeL_endpoints _ _ x hx
  exact ⟨⟨p, mem_selSortL.mp hp, hp1⟩, ⟨q, mem_selSortL.mp hq, hq2⟩⟩

theorem selStateL_le_N (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (n : ℕ) :
    ∀ p ∈ selStateL k II c n, p.1 ≤ N ∧ p.2 ≤ N := by
  induction n with
  | zero => simp [selStateL]
  | succ n ih =>
    intro x hx
    have hsel : ∀ σ ∈ selSelL k II c n, σ ≤ N := fun σ hσ =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc n (selSelL_subset hσ)))
    have hmg : ∀ p ∈ selMergedL k II c n, p.1 ≤ N ∧ p.2 ≤ N := by
      intro p hp
      obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz2⟩⟩ := selMergedL_endpoints hp
      exact ⟨hy1 ▸ (ih y hy).1, hz2 ▸ (ih z hz).2⟩
    obtain ⟨h1, h2⟩ := mem_selUpdate_endpoints (selStateL_succ k II c n ▸ hx)
    constructor
    · rcases h1 with h1 | ⟨p, hp, hp1⟩
      · exact hsel _ h1
      · exact hp1 ▸ (hmg p hp).1
    · rcases h2 with h2 | ⟨p, hp, hp2⟩
      · exact hsel _ h2
      · exact hp2 ▸ (hmg p hp).2

theorem selMergedL_le_N (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (n : ℕ) :
    ∀ p ∈ selMergedL k II c n, p.1 ≤ N ∧ p.2 ≤ N := by
  intro p hp
  obtain ⟨⟨y, hy, hy1⟩, ⟨z, hz, hz2⟩⟩ := selMergedL_endpoints hp
  exact ⟨hy1 ▸ (selStateL_le_N hc n y hy).1, hz2 ▸ (selStateL_le_N hc n z hz).2⟩

/-! ### Interface (item 2) -/

/-- The cut `j` is covered by the family `S`. -/
def selCovered (S : Finset (ℕ × ℕ)) (j : ℕ) : Prop := ∃ p ∈ S, p.1 ≤ j ∧ j ≤ p.2

theorem selCovered_toFinset {l : List (ℕ × ℕ)} {j : ℕ} : selCovered l.toFinset j ↔ SelCov l j := by
  simp [selCovered, SelCov]

/-- Intervals of `S_n` are valid (Lemma 6.4, "Selection"). -/
theorem selState_le (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : p ∈ selState k II c n) : p.1 ≤ p.2 :=
  (selSep_selStateL hk II c n).2 p (List.mem_toFinset.mp hp)

/-- Just before step `n` the gaps are at least `k * 2 ^ n` (Lemma 6.4, "Selection"). -/
theorem selState_sep (hk : 1 ≤ k) {p q : ℕ × ℕ} (hp : p ∈ selState k II c n)
    (hq : q ∈ selState k II c n) (hne : p ≠ q) :
    p.2 + k * 2 ^ n ≤ q.1 ∨ q.2 + k * 2 ^ n ≤ p.1 :=
  (selSep_selStateL hk II c n).apart (List.mem_toFinset.mp hp) (List.mem_toFinset.mp hq) hne

/-- Intervals of `Mg_n` are valid. -/
theorem selMerged_le (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : p ∈ selMerged k II c n) : p.1 ≤ p.2 :=
  (selUpd_selStateL hk II c n).good.2 p (List.mem_toFinset.mp hp)

/-- After the merging of step `n` the gaps are at least `8 * k * 2 ^ n`. -/
theorem selMerged_sep (hk : 1 ≤ k) {p q : ℕ × ℕ} (hp : p ∈ selMerged k II c n)
    (hq : q ∈ selMerged k II c n) (hne : p ≠ q) :
    p.2 + 8 * k * 2 ^ n ≤ q.1 ∨ q.2 + 8 * k * 2 ^ n ≤ p.1 := by
  rw [← four_selR]
  exact (selUpd_selStateL hk II c n).good.selSep.apart (List.mem_toFinset.mp hp)
    (List.mem_toFinset.mp hq) hne

/-- Endpoints of `S_n` are at most `N` when all candidates are. -/
theorem selState_le_N (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {p : ℕ × ℕ}
    (hp : p ∈ selState k II c n) : p.1 ≤ N ∧ p.2 ≤ N :=
  selStateL_le_N hc n p (List.mem_toFinset.mp hp)

/-- Endpoints of `Mg_n` are at most `N` when all candidates are. -/
theorem selMerged_le_N (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {p : ℕ × ℕ}
    (hp : p ∈ selMerged k II c n) : p.1 ≤ N ∧ p.2 ≤ N :=
  selMergedL_le_N hc n p (List.mem_toFinset.mp hp)

/-- Selected cuts are candidates. -/
theorem selSel_subset (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : selSel k II c n ⊆ c n :=
  fun _ hσ => selSelL_subset (List.mem_toFinset.mp hσ)

/-- Selected cuts are not covered by `Mg_n`. -/
theorem not_selCovered_selMerged {σ : ℕ} (hσ : σ ∈ selSel k II c n) :
    ¬ selCovered (selMerged k II c n) σ := fun h =>
  not_selCov_of_mem_selSelOf (List.mem_toFinset.mp hσ) (selCovered_toFinset.mp h)

/-- In case (I) selected cuts are farther than `2 * k * 2 ^ n` from every interval of `Mg_n`. -/
theorem selSel_far {σ : ℕ} (hσ : σ ∈ selSel k false c n) {p : ℕ × ℕ}
    (hp : p ∈ selMerged k false c n) : σ + 2 * k * 2 ^ n < p.1 ∨ p.2 + 2 * k * 2 ^ n < σ := by
  simpa [selR] using (mem_selSelOf (List.mem_toFinset.mp hσ)).2 p (List.mem_toFinset.mp hp)

/-- Monotonicity of coverage: `S_n` to `Mg_n`. -/
theorem selCovered_selMerged_of_selState (hk : 1 ≤ k) {j : ℕ}
    (hj : selCovered (selState k II c n) j) : selCovered (selMerged k II c n) j :=
  selCovered_toFinset.mpr (selCov_selMergedL_of_selStateL hk (selCovered_toFinset.mp hj))

/-- Monotonicity of coverage: `Mg_n` to `S_{n+1}`. -/
theorem selCovered_selState_succ_of_selMerged {j : ℕ}
    (hj : selCovered (selMerged k II c n) j) : selCovered (selState k II c (n + 1)) j :=
  selCovered_toFinset.mpr (selCov_selStateL_succ_of_selMergedL (selCovered_toFinset.mp hj))

/-- Monotonicity of coverage: `S_i` to `S_n` for `i ≤ n`. -/
theorem selCovered_selState_mono (hk : 1 ≤ k) {i n j : ℕ} (hin : i ≤ n)
    (hj : selCovered (selState k II c i) j) : selCovered (selState k II c n) j :=
  selCovered_toFinset.mpr (selCov_selStateL_mono hk hin (selCovered_toFinset.mp hj))

/-- A selected cut is covered from the next step on. -/
theorem selCovered_selState_succ_of_mem (hk : 1 ≤ k) {σ : ℕ} (hσ : σ ∈ selSel k II c n) :
    selCovered (selState k II c (n + 1)) σ :=
  selCovered_toFinset.mpr (selCov_selStateL_succ_of_mem hk (List.mem_toFinset.mp hσ))

/-- The sets of cuts selected at different steps are disjoint. -/
theorem selSel_disjoint (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (selSel k II c i) (selSel k II c j) := by
  rw [Finset.disjoint_left]
  intro σ hi hj
  rw [selSel, List.mem_toFinset] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact not_mem_selSelL_of_lt hk h hi hj
  · exact not_mem_selSelL_of_lt hk h hj hi

end StrongCarleson
