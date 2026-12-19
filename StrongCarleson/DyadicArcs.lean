module

public import StrongCarleson.ArcDefs

/-!
# Dyadic arcs: combinatorics

Section 5.1 of the manuscript. Lengths, membership, ancestors and the order `J ≤ K`
(`K` is `J` or an ancestor of `J`) on dyadic arcs. Two dyadic arcs are either nested or disjoint.
Every statement is reduced to the branch `arcOf n x` of a point `x` of the arc.
-/

@[expose] public section

noncomputable section

open WeakCarleson MeasureTheory

namespace StrongCarleson

namespace Arc

variable {J K L : Arc} {x : UnitAddCircle}

/-- Two arcs with the same generation and the same position are equal. -/
theorem ext' (hg : J.gen = K.gen) (hi : (J.idx : ℕ) = K.idx) : J = K := by
  obtain ⟨g, i⟩ := J
  obtain ⟨g', i'⟩ := K
  dsimp only at hg hi
  subst hg
  congr
  exact Fin.ext hi

instance : DecidableEq Arc := fun J K =>
  decidable_of_iff (J.gen = K.gen ∧ (J.idx : ℕ) = K.idx)
    ⟨fun h => ext' h.1 h.2, fun h => by subst h; exact ⟨rfl, rfl⟩⟩

/-! ### Lengths -/

theorem len_pos (J : Arc) : 0 < J.len := by unfold len; positivity

theorem len_le_one (J : Arc) : J.len ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

/-- The length decreases with the generation. -/
theorem len_le_len_of_gen_le (h : K.gen ≤ J.gen) : J.len ≤ K.len :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)

/-- An arc of a strictly later generation is at most half as long. -/
theorem two_mul_len_le_of_gen_lt (h : K.gen < J.gen) : 2 * J.len ≤ K.len := by
  have h1 : (2 : ℝ) ^ (K.gen + 1) ≤ 2 ^ J.gen := pow_le_pow_right₀ one_le_two h
  have h2 : ((2 : ℝ) ^ J.gen)⁻¹ ≤ (2 ^ (K.gen + 1))⁻¹ := inv_anti₀ (by positivity) h1
  have h3 : ((2 : ℝ) ^ (K.gen + 1))⁻¹ = (2 ^ K.gen)⁻¹ / 2 := by rw [pow_succ]; field_simp
  unfold len
  linarith

theorem len_le_half (h : 1 ≤ J.gen) : J.len ≤ 1 / 2 := by
  have h1 : ((2 : ℝ) ^ J.gen)⁻¹ ≤ (2 ^ 1)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)
  unfold len
  linarith

theorem len_eq_one_iff : J.len = 1 ↔ J.gen = 0 := by
  constructor
  · intro h
    by_contra hn
    have := len_le_half (J := J) (by omega)
    linarith
  · intro h
    simp [len, h]

/-! ### The set of an arc -/

theorem mem_set_iff : x ∈ J.set ↔ dyadicIndex J.gen x = J.idx := Iff.rfl

/-- `x ∈ J` if and only if `J` is the arc of its generation containing `x`. -/
theorem mem_set_iff_arcOf : x ∈ J.set ↔ arcOf J.gen x = J := by
  obtain ⟨g, i⟩ := J
  constructor
  · intro h
    exact ext' rfl (congrArg Fin.val (mem_set_iff.1 h))
  · intro h
    exact mem_set_iff.2 (Fin.ext (congrArg (fun K : Arc => (K.idx : ℕ)) h))

theorem eq_arcOf_of_mem (hx : x ∈ J.set) : J = arcOf J.gen x := (mem_set_iff_arcOf.1 hx).symm

/-- Membership in an arc in terms of the coordinate in `[0,1)`. -/
theorem mem_set_iff_coord :
    x ∈ J.set ↔ ((J.idx : ℕ) : ℝ) / 2 ^ J.gen ≤ unitCoordinate x ∧
      unitCoordinate x < (((J.idx : ℕ) : ℝ) + 1) / 2 ^ J.gen := by
  rw [Arc.set, mem_dyadicCell_iff]
  push_cast
  rfl

/-- Membership of the class of a real number of `[0,1)` in an arc. -/
theorem coe_mem_set_iff {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (t : UnitAddCircle) ∈ J.set ↔ ((J.idx : ℕ) : ℝ) / 2 ^ J.gen ≤ t ∧
      t < (((J.idx : ℕ) : ℝ) + 1) / 2 ^ J.gen := by
  rw [mem_set_iff_coord, unitCoordinate_coe ht]

/-- The midpoint of the arc as a point of `UnitAddCircle`; `J.mid = circ J.midPt`. -/
def midPt (J : Arc) : UnitAddCircle := ((((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen : ℝ)

theorem mid_eq (J : Arc) : J.mid = circ J.midPt := rfl

theorem idx_add_one_le (J : Arc) : ((J.idx : ℕ) : ℝ) + 1 ≤ 2 ^ J.gen := by
  exact_mod_cast J.idx.isLt

/-- The parameter of the midpoint lies in `[0,1)`. -/
theorem midParam_mem (J : Arc) :
    (((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen ∈ Set.Ico (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 2 ^ J.gen := by positivity
  have h := J.idx_add_one_le
  have h0 : (0 : ℝ) ≤ ((J.idx : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hpos]
  linarith

/-- The midpoint of an arc belongs to the arc. -/
theorem midPt_mem_set (J : Arc) : J.midPt ∈ J.set := by
  have hpos : (0 : ℝ) < 2 ^ J.gen := by positivity
  rw [midPt, coe_mem_set_iff J.midParam_mem]
  constructor
  · apply div_le_div_of_nonneg_right _ hpos.le
    linarith
  · apply div_lt_div_of_pos_right _ hpos
    linarith

theorem set_nonempty (J : Arc) : J.set.Nonempty := ⟨J.midPt, J.midPt_mem_set⟩

theorem measurableSet_set (J : Arc) : MeasurableSet J.set := measurableSet_dyadicCell J.idx

/-- `m(J) = |J|`. -/
theorem measure_set (J : Arc) : mT J.set = ENNReal.ofReal J.len := by
  rw [Arc.set, mT, measure_dyadicCell, len]
  congr 1
  push_cast
  rw [one_div]

/-- Distinct arcs of the same generation are disjoint. -/
theorem disjoint_set_of_gen_eq (hg : J.gen = K.gen) (hne : J ≠ K) : Disjoint J.set K.set := by
  rw [Set.disjoint_left]
  intro x hx hy
  rw [mem_set_iff_arcOf] at hx hy
  rw [← hg] at hy
  exact hne (hx.symm.trans hy)

end Arc

@[simp] theorem arcOf_gen (n : ℕ) (x : UnitAddCircle) : (arcOf n x).gen = n := rfl

theorem mem_arcOf_set (n : ℕ) (x : UnitAddCircle) : x ∈ (arcOf n x).set :=
  Arc.mem_set_iff.2 rfl

/-- The arcs of generation `n` cover the circle. -/
theorem exists_arc_gen_mem (n : ℕ) (x : UnitAddCircle) : ∃ J : Arc, J.gen = n ∧ x ∈ J.set :=
  ⟨arcOf n x, rfl, mem_arcOf_set n x⟩

/-- The arcs of generation `n` cover the circle. -/
theorem iUnion_set_gen (n : ℕ) : ⋃ i : Fin (2 ^ n), (Arc.mk n i).set = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨dyadicIndex n x, rfl⟩

/-- The arcs of generation `n` are pairwise disjoint. -/
theorem pairwise_disjoint_set_gen (n : ℕ) :
    Pairwise fun i j : Fin (2 ^ n) => Disjoint (Arc.mk n i).set (Arc.mk n j).set :=
  pairwiseDisjoint_dyadicCell n

namespace Arc

variable {J K L : Arc} {x : UnitAddCircle}

/-! ### Ancestors -/

@[simp] theorem anc_gen (J : Arc) (k : ℕ) : (J.anc k).gen = J.gen - k := rfl

@[simp] theorem parent_gen (J : Arc) : J.parent.gen = J.gen - 1 := rfl

/-- The ancestors of the branch of `x` are the branch of `x`. -/
theorem _root_.StrongCarleson.arcOf_anc (n k : ℕ) (x : UnitAddCircle) :
    (arcOf n x).anc k = arcOf (n - k) x :=
  ext' rfl (congrArg Fin.val (dyadicIndex_ancestor (Nat.sub_le n k) x))

theorem anc_eq_arcOf (hx : x ∈ J.set) (k : ℕ) : J.anc k = arcOf (J.gen - k) x := by
  have h := arcOf_anc J.gen k x
  rwa [mem_set_iff_arcOf.1 hx] at h

theorem mem_anc_set (hx : x ∈ J.set) (k : ℕ) : x ∈ (J.anc k).set := by
  rw [anc_eq_arcOf hx k]
  exact mem_arcOf_set _ x

/-- An arc is contained in its ancestors. -/
theorem set_subset_anc (J : Arc) (k : ℕ) : J.set ⊆ (J.anc k).set := fun _ hx => mem_anc_set hx k

@[simp] theorem anc_zero (J : Arc) : J.anc 0 = J := by
  obtain ⟨x, hx⟩ := J.set_nonempty
  rw [anc_eq_arcOf hx 0, Nat.sub_zero]
  exact mem_set_iff_arcOf.1 hx

theorem anc_anc (J : Arc) (k l : ℕ) : (J.anc k).anc l = J.anc (k + l) := by
  obtain ⟨x, hx⟩ := J.set_nonempty
  rw [anc_eq_arcOf (mem_anc_set hx k) l, anc_eq_arcOf hx (k + l), anc_gen, Nat.sub_sub]

theorem len_anc {k : ℕ} (h : k ≤ J.gen) : (J.anc k).len = 2 ^ k * J.len := by
  unfold len
  rw [anc_gen]
  have h2 : (2 : ℝ) ^ J.gen = 2 ^ (J.gen - k) * 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [h2]
  field_simp

/-- `|J⁻| = 2|J|`. -/
theorem parent_len (h : 1 ≤ J.gen) : J.parent.len = 2 * J.len := by
  rw [parent, len_anc h, pow_one]

theorem parent_arcOf_succ (n : ℕ) (x : UnitAddCircle) : (arcOf (n + 1) x).parent = arcOf n x := by
  rw [parent, arcOf_anc, Nat.add_sub_cancel]

/-! ### The order -/

/-- If `x ∈ J`, then `K` is an ancestor of `J` if and only if `K` is at least as coarse as `J`
and contains `x`. -/
theorem le_iff_of_mem (hx : x ∈ J.set) : J ≤ K ↔ K.gen ≤ J.gen ∧ x ∈ K.set := by
  rw [le_def]
  refine and_congr_right fun h => ?_
  rw [anc_eq_arcOf hx, Nat.sub_sub_self h, mem_set_iff_arcOf]

/-- `J ≤ K` if and only if `K` is at least as coarse as `J` and contains `J`. -/
theorem le_iff_subset : J ≤ K ↔ K.gen ≤ J.gen ∧ J.set ⊆ K.set := by
  constructor
  · intro h
    exact ⟨h.1, fun x hx => ((le_iff_of_mem hx).1 h).2⟩
  · rintro ⟨hg, hs⟩
    obtain ⟨x, hx⟩ := J.set_nonempty
    exact (le_iff_of_mem hx).2 ⟨hg, hs hx⟩

/-- `J ≤ K` if and only if `K` is at least as coarse as `J` and meets `J`. -/
theorem le_iff_exists_mem : J ≤ K ↔ K.gen ≤ J.gen ∧ ∃ x ∈ J.set, x ∈ K.set := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := J.set_nonempty
    exact ⟨h.1, x, hx, ((le_iff_of_mem hx).1 h).2⟩
  · rintro ⟨hg, x, hx, hxK⟩
    exact (le_iff_of_mem hx).2 ⟨hg, hxK⟩

theorem gen_le_of_le (h : J ≤ K) : K.gen ≤ J.gen := h.1

theorem set_subset_of_le (h : J ≤ K) : J.set ⊆ K.set := (le_iff_subset.1 h).2

/-- The order on arcs: `J ≤ K` if `K` is `J` or an ancestor of `J`. -/
instance : PartialOrder Arc :=
  { (inferInstance : LE Arc) with
    le_refl := fun J => le_iff_subset.2 ⟨le_rfl, subset_rfl⟩
    le_trans := fun J K L hJK hKL =>
      le_iff_subset.2 ⟨hKL.1.trans hJK.1, (set_subset_of_le hJK).trans (set_subset_of_le hKL)⟩
    le_antisymm := fun J K hJK hKJ => by
      obtain ⟨x, hx⟩ := J.set_nonempty
      have hg : J.gen = K.gen := le_antisymm hKJ.1 hJK.1
      have hxK := set_subset_of_le hJK hx
      rw [mem_set_iff_arcOf] at hx hxK
      rw [← hx, ← hxK, hg] }

theorem root_set : Arc.root.set = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [mem_set_iff]
  apply Fin.ext
  have h1 : (dyadicIndex 0 x : ℕ) < 1 := (dyadicIndex 0 x).isLt.trans_eq (pow_zero 2)
  have h2 : (Arc.root.idx : ℕ) < 1 := Arc.root.idx.isLt.trans_eq (pow_zero 2)
  change (dyadicIndex 0 x : ℕ) = (Arc.root.idx : ℕ)
  omega

@[simp] theorem root_gen : Arc.root.gen = 0 := rfl

@[simp] theorem root_len : Arc.root.len = 1 := by simp [len]

/-- `z_𝕋 = 0`. -/
@[simp] theorem root_center : Arc.root.center = 0 := by simp [center]

/-- Every arc is contained in the root. -/
theorem le_root (J : Arc) : J ≤ Arc.root :=
  le_iff_subset.2 ⟨Nat.zero_le _, by rw [root_set]; exact Set.subset_univ _⟩

/-- An arc of generation `0` is the root. -/
theorem eq_root_of_gen_eq_zero (h : J.gen = 0) : J = Arc.root := by
  have h1 : (J.idx : ℕ) < 1 := J.idx.isLt.trans_eq (by rw [h, pow_zero])
  have h2 : (Arc.root.idx : ℕ) < 1 := Arc.root.idx.isLt.trans_eq (pow_zero 2)
  exact ext' h (by omega)

theorem le_anc (J : Arc) (k : ℕ) : J ≤ J.anc k :=
  le_iff_subset.2 ⟨Nat.sub_le _ _, J.set_subset_anc k⟩

theorem le_parent (J : Arc) : J ≤ J.parent := J.le_anc 1

theorem _root_.StrongCarleson.arcOf_le_arcOf {m n : ℕ} (h : m ≤ n) (x : UnitAddCircle) :
    arcOf n x ≤ arcOf m x :=
  (le_iff_of_mem (mem_arcOf_set n x)).2 ⟨h, mem_arcOf_set m x⟩

/-- Two dyadic arcs with a common point are nested. -/
theorem le_or_le_of_mem (hJ : x ∈ J.set) (hK : x ∈ K.set) : J ≤ K ∨ K ≤ J := by
  rcases le_total K.gen J.gen with h | h
  · exact Or.inl ((le_iff_of_mem hJ).2 ⟨h, hK⟩)
  · exact Or.inr ((le_iff_of_mem hK).2 ⟨h, hJ⟩)

/-- Two dyadic arcs are nested or disjoint. -/
theorem le_or_le_or_disjoint (J K : Arc) : J ≤ K ∨ K ≤ J ∨ Disjoint J.set K.set := by
  by_cases h : Disjoint J.set K.set
  · exact Or.inr (Or.inr h)
  · obtain ⟨x, hJ, hK⟩ := Set.not_disjoint_iff.1 h
    rcases le_or_le_of_mem hJ hK with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Incomparable arcs are disjoint. -/
theorem disjoint_of_not_le (h1 : ¬J ≤ K) (h2 : ¬K ≤ J) : Disjoint J.set K.set := by
  rcases le_or_le_or_disjoint J K with h | h | h
  · exact absurd h h1
  · exact absurd h h2
  · exact h

theorem eq_anc_of_le (h : J ≤ K) : K = J.anc (J.gen - K.gen) := h.2.symm

/-- The arcs above `J` are the chain of its ancestors. -/
theorem le_iff_exists_anc : J ≤ K ↔ ∃ k ≤ J.gen, J.anc k = K := by
  constructor
  · intro h
    exact ⟨J.gen - K.gen, Nat.sub_le _ _, h.2⟩
  · rintro ⟨k, -, rfl⟩
    exact J.le_anc k

theorem setOf_le_eq (J : Arc) : {K | J ≤ K} = {K | ∃ k ≤ J.gen, J.anc k = K} :=
  Set.ext fun _ => le_iff_exists_anc

theorem len_le_len_of_le (h : J ≤ K) : J.len ≤ K.len := len_le_len_of_gen_le h.1

theorem gen_lt_of_lt (h : J < K) : K.gen < J.gen := by
  rcases Nat.lt_or_ge K.gen J.gen with hg | hg
  · exact hg
  · exfalso
    obtain ⟨x, hx⟩ := J.set_nonempty
    exact h.not_ge ((le_iff_of_mem (set_subset_of_le h.le hx)).2 ⟨hg, hx⟩)

theorem two_mul_len_le_of_lt (h : J < K) : 2 * J.len ≤ K.len :=
  two_mul_len_le_of_gen_lt (gen_lt_of_lt h)

end Arc

/-! ### The arcs of generation at most `n` -/

/-- The finite set of all dyadic arcs of generation at most `n`. -/
def arcsUpTo (n : ℕ) : Finset Arc :=
  ((Finset.range (n + 1)).sigma fun k => (Finset.univ : Finset (Fin (2 ^ k)))).image
    fun p => ⟨p.1, p.2⟩

theorem mem_arcsUpTo {n : ℕ} {J : Arc} : J ∈ arcsUpTo n ↔ J.gen ≤ n := by
  simp only [arcsUpTo, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ,
    and_true]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact Nat.lt_succ_iff.1 hp
  · intro h
    exact ⟨⟨J.gen, J.idx⟩, Nat.lt_succ_iff.2 h, rfl⟩

end StrongCarleson
