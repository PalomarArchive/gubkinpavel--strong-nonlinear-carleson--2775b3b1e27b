module

public import StrongCarleson.ChainArc
public import StrongCarleson.CountDefs
public import StrongCarleson.TreeCount

/-!
# Observing the arcs of a list along the Poisson chain

Preparation for the selection step in the proof of Lemma 10.2 (Section 10.2 of the
manuscript). Let `𝓐` be lists of pairs (cut, arc) as in `BranchLists N n₁ 𝓐` such that every
listed pair `(b, J)` has a property `P b J` and `J` is not the root.

* `arcCand N n₁ P n θ`: the candidates at step `1 ≤ n ≤ n₁` of the chain are the cuts `b ≤ N`
  with `P b J` at the observed arc `J = arcOf n (chainDir n θ)`; there are no candidates at
  the other steps. These sets are known at step `n` (`measurableSet_mem_arcCand`);
* `narrowGenList 𝓐`: the lists of pairs (cut, generation) of the listed pairs, the form required by
  Lemma 6.4; same cardinality (`card_narrowGenList`), measurable (`measurableSet_mem_narrowGenList`);
* `chainConst_mul_measure_narrowGenList_le`: the observation hypothesis of Lemma 6.4 with
  `η = (1 + 2π)^{-2}` and `d = 0`, by (5.9) applied to every arc of the generation of the pair.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

/-- The candidates at step `n` of the chain: the cuts `b ≤ N` with the property `P` at the
observed arc of generation `n`, for `1 ≤ n ≤ n₁`; no candidates at the other steps. -/
def arcCand (N n₁ : ℕ) (P : ℕ → Arc → Prop) (n : ℕ) (θ : ℕ → ℝ) : Finset ℕ :=
  open Classical in
  if 1 ≤ n ∧ n ≤ n₁ then (Finset.range (N + 1)).filter fun b => P b (arcOf n (chainDir n θ))
  else ∅

/-- The pairs (cut, generation) of the listed pairs (cut, arc). -/
def narrowGenList (𝓐 : UnitAddCircle → Finset (ℕ × Arc)) (x : UnitAddCircle) : Finset (ℕ × ℕ) :=
  (𝓐 x).image fun p => (p.1, p.2.gen)

variable {N n₁ : ℕ} {P : ℕ → Arc → Prop} {𝓐 : UnitAddCircle → Finset (ℕ × Arc)}

theorem mem_arcCand {n b : ℕ} {θ : ℕ → ℝ} :
    b ∈ arcCand N n₁ P n θ ↔ (1 ≤ n ∧ n ≤ n₁) ∧ b ≤ N ∧ P b (arcOf n (chainDir n θ)) := by
  classical
  unfold arcCand
  split_ifs with h
  · simp [h]
  · simp [h]

theorem arcCand_subset (N n₁ : ℕ) (P : ℕ → Arc → Prop) (n : ℕ) (θ : ℕ → ℝ) :
    arcCand N n₁ P n θ ⊆ Finset.range (N + 1) := fun _ hb =>
  Finset.mem_range.2 (Nat.lt_succ_of_le (mem_arcCand.1 hb).2.1)

/-- The candidates of step `n` are known at step `n`. -/
theorem measurableSet_mem_arcCand (N n₁ : ℕ) (P : ℕ → Arc → Prop) (n j : ℕ) :
    MeasurableSet[chainFiltration n] {θ | j ∈ arcCand N n₁ P n θ} := by
  by_cases h : (1 ≤ n ∧ n ≤ n₁) ∧ j ≤ N
  · have hS : MeasurableSet {y : UnitAddCircle | P j (arcOf n y)} :=
      measurableSet_setOfPred.mpr (measurable_of_arcOf_const (n := n)
        (F := fun y => P j (arcOf n y)) fun x y hxy => by rw [hxy])
    have he : {θ | j ∈ arcCand N n₁ P n θ} =
        chainDir n ⁻¹' {y : UnitAddCircle | P j (arcOf n y)} := by
      ext θ
      simp [mem_arcCand, h.1, h.2]
    rw [he]
    exact measurable_chainDir_chainFiltration h.1.1 le_rfl hS
  · have he : {θ | j ∈ arcCand N n₁ P n θ} = ∅ := by
      ext θ
      simp only [mem_arcCand, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h' => h ⟨h'.1, h'.2.1⟩
    rw [he]
    exact @MeasurableSet.empty _ (chainFiltration n)

theorem mem_narrowGenList {p : ℕ × ℕ} {x : UnitAddCircle} :
    p ∈ narrowGenList 𝓐 x ↔ ∃ J : Arc, (p.1, J) ∈ 𝓐 x ∧ J.gen = p.2 := by
  simp only [narrowGenList, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨b, J, hJ, rfl⟩
    exact ⟨J, hJ, rfl⟩
  · rintro ⟨J, hJ, hg⟩
    exact ⟨p.1, J, hJ, by rw [hg]⟩

/-- A listed pair of generation `ν` is the pair of the arc of generation `ν` through the
point. -/
theorem mem_narrowGenList_iff (h𝓐 : BranchLists N n₁ 𝓐) {b ν : ℕ} {x : UnitAddCircle} :
    (b, ν) ∈ narrowGenList 𝓐 x ↔ (b, arcOf ν x) ∈ 𝓐 x := by
  rw [mem_narrowGenList]
  constructor
  · rintro ⟨J, hJ, hg⟩
    have hx := (h𝓐.mem x _ hJ).1
    have hg' : J.gen = ν := hg
    have : J = arcOf ν x := by
      rw [← hg']
      exact Arc.eq_arcOf_of_mem hx
    rwa [← this]
  · intro h
    exact ⟨arcOf ν x, h, rfl⟩

/-- The lists of generations are measurable. -/
theorem measurableSet_mem_narrowGenList (h𝓐 : BranchLists N n₁ 𝓐) (p : ℕ × ℕ) :
    MeasurableSet {x | p ∈ narrowGenList 𝓐 x} :=
  measurableSet_setOfPred.mpr (measurable_of_arcOf_const (n := n₁)
    (F := fun x => p ∈ narrowGenList 𝓐 x) fun x y hxy => by rw [narrowGenList, narrowGenList, h𝓐.const x y hxy])

theorem narrowGenList_bounds (h𝓐 : BranchLists N n₁ 𝓐) (x : UnitAddCircle) :
    ∀ p ∈ narrowGenList 𝓐 x, p.1 ≤ N ∧ p.2 + 0 ≤ n₁ := by
  intro p hp
  obtain ⟨J, hJ, hg⟩ := mem_narrowGenList.1 hp
  have h := h𝓐.mem x _ hJ
  exact ⟨h.2.2, by rw [add_zero, ← hg]; exact h.2.1⟩

/-- Passing to generations does not change the number of pairs. -/
theorem card_narrowGenList (h𝓐 : BranchLists N n₁ 𝓐) (x : UnitAddCircle) :
    (narrowGenList 𝓐 x).card = (𝓐 x).card := by
  refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
  simp only [Prod.mk.injEq] at hpq
  have h1 : p.2 = arcOf p.2.gen x := Arc.eq_arcOf_of_mem (h𝓐.mem x p hp).1
  have h2 : q.2 = arcOf q.2.gen x := Arc.eq_arcOf_of_mem (h𝓐.mem x q hq).1
  refine Prod.ext hpq.1 ?_
  rw [h1, h2, hpq.2]

/-- The separation of the pairs (cut, arc) is the separation of the pairs (cut, generation)
in the form required by Lemma 6.4 with `d = 0`. -/
theorem narrowGenList_separated {D : ℝ} (hsep : Separated D 𝓐) (x : UnitAddCircle) :
    ∀ p ∈ narrowGenList 𝓐 x, ∀ p' ∈ narrowGenList 𝓐 x, p ≠ p' →
      D * 2 ^ 0 * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1| := by
  intro p hp p' hp' hne
  obtain ⟨J, hJ, hg⟩ := mem_narrowGenList.1 hp
  obtain ⟨J', hJ', hg'⟩ := mem_narrowGenList.1 hp'
  have hne' : (p.1, J) ≠ (p'.1, J') := by
    intro h
    simp only [Prod.mk.injEq] at h
    exact hne (Prod.ext h.1 (by rw [← hg, ← hg', h.2]))
  have := hsep x _ hJ _ hJ' hne'
  simpa [hg, hg'] using this

/-- The observation hypothesis of Lemma 6.4 for the lists of generations, with
`η = (1 + 2π)^{-2}` and `d = 0`: by (5.9), for almost every point `x` of the set where the
pair is listed the chain observes the arc of the pair with conditional probability at least
`η` given the endpoint `x`. -/
theorem chainConst_mul_measure_narrowGenList_le (h𝓐 : BranchLists N n₁ 𝓐)
    (hP : ∀ x, ∀ p ∈ 𝓐 x, P p.1 p.2 ∧ 1 ≤ p.2.gen) (p : ℕ × ℕ) :
    ENNReal.ofReal chainConst * mT {x | p ∈ narrowGenList 𝓐 x} ≤
      chainMeasure (n₁ + 1)
        {θ | p ∈ narrowGenList 𝓐 (chainEnd (n₁ + 1) θ) ∧ p.1 ∈ arcCand N n₁ P (p.2 + 0) θ} := by
  obtain ⟨b, ν⟩ := p
  have hA : MeasurableSet {x | (b, ν) ∈ narrowGenList 𝓐 x} := measurableSet_mem_narrowGenList h𝓐 _
  have key : ∀ x, (b, ν) ∈ narrowGenList 𝓐 x →
      (1 ≤ ν ∧ ν ≤ n₁) ∧ b ≤ N ∧ P b (arcOf ν x) := by
    intro x hx
    have h1 := (mem_narrowGenList_iff h𝓐).1 hx
    have h2 := h𝓐.mem x _ h1
    have h3 := hP x _ h1
    exact ⟨⟨h3.2, h2.2.1⟩, h2.2.2, h3.1⟩
  by_cases hν : 1 ≤ ν ∧ ν ≤ n₁
  swap
  · have he : {x | (b, ν) ∈ narrowGenList 𝓐 x} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hν (key x hx).1
    rw [he, measure_empty, mul_zero]
    exact zero_le
  set A : Set UnitAddCircle := {x | (b, ν) ∈ narrowGenList 𝓐 x} with hAdef
  let E : Fin (2 ^ ν) → Set (ℕ → ℝ) := fun i =>
    {θ | chainPt (n₁ + 1) (Arc.mk ν i).gen θ ∈ (Arc.mk ν i).cone ∧
      chainEnd (n₁ + 1) θ ∈ A ∩ (Arc.mk ν i).set}
  have hJn : ∀ i : Fin (2 ^ ν), (Arc.mk ν i).gen ≤ n₁ + 1 := fun i => hν.2.trans (Nat.le_succ _)
  have hE : ∀ i, ENNReal.ofReal chainConst * mT (A ∩ (Arc.mk ν i).set) ≤
      chainMeasure (n₁ + 1) (E i) := fun i =>
    chainConst_mul_le_chainMeasure (hJn i) (hA.inter (Arc.mk ν i).measurableSet_set)
      Set.inter_subset_right
  have hEsub : ∀ i, E i ⊆ {θ | (b, ν) ∈ narrowGenList 𝓐 (chainEnd (n₁ + 1) θ) ∧
      (b, ν).1 ∈ arcCand N n₁ P ((b, ν).2 + 0) θ} := by
    rintro i θ ⟨hcone, hxA, hxJ⟩
    have hk := key _ hxA
    have h1 : arcOf ν (chainEnd (n₁ + 1) θ) = Arc.mk ν i := Arc.mem_set_iff_arcOf.1 hxJ
    have h2 : arcOf ν (chainDir ν θ) = Arc.mk ν i :=
      Arc.mem_set_iff_arcOf.1 ((chainPt_mem_cone_iff (J := Arc.mk ν i) hν.1 (hJn i) θ).1 hcone)
    refine ⟨hxA, ?_⟩
    rw [add_zero, mem_arcCand, h2, ← h1]
    exact hk
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.2 fun θ hi hj => ?_
    exact Set.disjoint_left.1 (pairwise_disjoint_set_gen ν hij) hi.2.2 hj.2.2
  have hEmeas : ∀ i, MeasurableSet (E i) := fun i =>
    (chainFiltration.le _ _ (measurableSet_chainPt_mem_cone (J := Arc.mk ν i) hν.1 (hJn i))).inter
      (measurable_chainEnd _ (hA.inter (Arc.mk ν i).measurableSet_set))
  have hAeq : A = ⋃ i : Fin (2 ^ ν), A ∩ (Arc.mk ν i).set := by
    rw [← Set.inter_iUnion, iUnion_set_gen, Set.inter_univ]
  calc ENNReal.ofReal chainConst * mT A
      = ENNReal.ofReal chainConst * mT (⋃ i : Fin (2 ^ ν), A ∩ (Arc.mk ν i).set) := by
        rw [← hAeq]
    _ ≤ ENNReal.ofReal chainConst * ∑ i : Fin (2 ^ ν), mT (A ∩ (Arc.mk ν i).set) := by
        gcongr
        exact measure_iUnion_fintype_le _ _
    _ = ∑ i : Fin (2 ^ ν), ENNReal.ofReal chainConst * mT (A ∩ (Arc.mk ν i).set) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin (2 ^ ν), chainMeasure (n₁ + 1) (E i) := Finset.sum_le_sum fun i _ => hE i
    _ = chainMeasure (n₁ + 1) (⋃ i, E i) := by
        rw [measure_iUnion hEdisj hEmeas, tsum_fintype]
    _ ≤ _ := measure_mono (Set.iUnion_subset hEsub)

end StrongCarleson
