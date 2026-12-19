module

public import StrongCarleson.TailRareGrowth
public import StrongCarleson.MainTheoremHeights
public import StrongCarleson.DyadicGeometry

/-!
# The trees of Proposition 11.1

Section 11.4 of the manuscript, the reduction of Proposition 11.1 to finite trees.

* `capTree α N δ σ n₁` is the finite tree of the arcs of generation at most `n₁` on which the
  caps of (10.1) hold: `𝖦 ≤ δσ` and `g ≤ σ²` at the arc and its ancestors, and all forward
  heights are below `σ²` at the strict ancestors. It is a `CappedTree` and increases with `n₁`.
* `exists_mem_capTree_of_lt_maxHeight`: if `𝖦^*(x) ≤ δσ`, `g^*(x) ≤ σ²` and `H^*(x) > K₁σ`,
  then the first arc of the branch of `x` at which some forward height exceeds `K₁σ` lies in
  one of these trees.
* `measure_lt_maxHeight_le`: a bound, uniform in the depth `n₁`, for the measure of the arcs
  of `capTree` with a forward height above `K₁σ` gives the inequality (11.2) with that bound
  in place of the last term.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace StrongCarleson

open Classical in
/-- Arcs of generation at most `n₁` with the caps of (10.1) at the arc and all its ancestors
and all forward heights below `σ²` at the strict ancestors. -/
def capTree (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (n₁ : ℕ) : Finset Arc :=
  (arcsUpTo n₁).filter fun J =>
    (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ δ * σ ∧ gfun α N K.center ≤ σ ^ 2) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < σ ^ 2

variable {α : ℕ → ℂ} {N : ℕ} {δ σ : ℝ} {n₁ : ℕ}

theorem mem_capTree {J : Arc} : J ∈ capTree α N δ σ n₁ ↔ J.gen ≤ n₁ ∧
    (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ δ * σ ∧ gfun α N K.center ≤ σ ^ 2) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < σ ^ 2 := by
  simp only [capTree, Finset.mem_filter, mem_arcsUpTo]

/-- The arcs of `capTree … n₁` have generation at most `n₁`. -/
theorem gen_le_of_mem_capTree {J : Arc} (hJ : J ∈ capTree α N δ σ n₁) : J.gen ≤ n₁ :=
  (mem_capTree.mp hJ).1

/-- The trees `capTree … n₁` increase with the depth. -/
theorem capTree_mono {a b : ℕ} (h : a ≤ b) : capTree α N δ σ a ⊆ capTree α N δ σ b := by
  intro J hJ
  rw [mem_capTree] at hJ ⊢
  exact ⟨hJ.1.trans h, hJ.2⟩

theorem capTree_subset_succ (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (n₁ : ℕ) :
    capTree α N δ σ n₁ ⊆ capTree α N δ σ (n₁ + 1) :=
  capTree_mono (Nat.le_succ n₁)

/-- `capTree` is a tree with the caps (10.1). -/
theorem cappedTree_capTree (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (n₁ : ℕ) :
    CappedTree α N δ σ (capTree α N δ σ n₁) where
  anc := by
    intro J hJ K hJK
    rw [mem_capTree] at hJ ⊢
    refine ⟨(Arc.gen_le_of_le hJK).trans hJ.1, fun K' hK' => hJ.2.1 K' (hJK.trans hK'),
      fun M hM hne => hJ.2.2 M (hJK.trans hM) ?_⟩
    rintro rfl
    exact hne (le_antisymm hJK hM)
  G_le := fun J hJ => ((mem_capTree.mp hJ).2.1 J le_rfl).1
  g_le := fun J hJ => ((mem_capTree.mp hJ).2.1 J le_rfl).2
  d_lt := fun _ hJ => (mem_capTree.mp hJ).2.2

/-- The centers of the arcs of the branch of `x` converge to `x`. -/
theorem tendsto_center_arcOf (x : UnitAddCircle) :
    Tendsto (fun m => (arcOf m x).center) atTop (𝓝 (circ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun m : ℕ => (1 + Real.pi) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (1 + Real.pi)
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h0
  have h := Arc.norm_center_sub_circ_le (mem_arcOf_set m x)
  have e : (arcOf m x).len = (1 / 2 : ℝ) ^ m := by
    rw [Arc.len, arcOf_gen, one_div, inv_pow]
  rwa [e] at h

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- The forward heights `z ↦ d(u_n(z))` are continuous on the closed disk. -/
theorem continuousOn_dH_fwd (n : ℕ) :
    ContinuousOn (fun z => dH (fwd α n z)) (closedBall 0 1) := by
  unfold dH
  refine (ContinuousOn.log (continuousOn_const.sub ((continuousOn_fwd hα n).norm.pow 2))
    fun z hz => ?_).neg
  exact (one_sub_norm_sq_pos (norm_fwd_lt_one hα n (by simpa using hz))).ne'

/-- Along the branch of `x` the forward heights at the centers converge to the height at
`x`. -/
theorem tendsto_dH_fwd_center_arcOf (n : ℕ) (x : UnitAddCircle) :
    Tendsto (fun m => dH (fwd α n (arcOf m x).center)) atTop (𝓝 (dH (fwd α n (circ x)))) := by
  have hx : circ x ∈ closedBall (0 : ℂ) 1 := by simp
  have h1 : Tendsto (fun m => (arcOf m x).center) atTop (𝓝[closedBall (0 : ℂ) 1] (circ x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_center_arcOf x, Eventually.of_forall fun m => by
      simpa using (arcOf m x).norm_center_lt_one.le⟩
  exact ((continuousOn_dH_fwd hα n).continuousWithinAt hx).tendsto.comp h1

set_option linter.unusedVariables false in
/-- The first arc of a branch with a large forward height: if the dyadic maximal functions
of `𝖦` and `g` at `x` are at most `δσ` and `σ²` and `H^*(x) > K₁σ`, then some arc `Q ∋ x` of a
tree `capTree … n₁` has a forward height above `K₁σ`. The hypothesis `hK₁` is not used. -/
theorem exists_mem_capTree_of_lt_maxHeight {K₁ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hK : K₁ * σ < σ ^ 2) (hK₁ : 0 ≤ K₁) {x : UnitAddCircle}
    (hG : dyadMax (Gfun α N) x ≤ ENNReal.ofReal (δ * σ))
    (hg : dyadMax (gfun α N) x ≤ ENNReal.ofReal (σ ^ 2)) (hx : K₁ * σ < maxHeight α N x) :
    ∃ n₁, ∃ Q ∈ capTree α N δ σ n₁, x ∈ Q.set ∧ ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center) := by
  classical
  have hex : ∃ m, ∃ i ≤ N, K₁ * σ < dH (fwd α i (arcOf m x).center) := by
    obtain ⟨n, hn, hnx⟩ := exists_height_eq_maxHeight α N x
    rw [← hnx, height_eq_hfwd hα, hfwd_eq_dH hα n (norm_circ x)] at hx
    obtain ⟨m, hm⟩ := ((tendsto_dH_fwd_center_arcOf hα n x).eventually_const_lt hx).exists
    exact ⟨m, n, hn, hm⟩
  refine ⟨Nat.find hex, arcOf (Nat.find hex) x, ?_, mem_arcOf_set _ _, Nat.find_spec hex⟩
  have hanc : ∀ K : Arc, arcOf (Nat.find hex) x ≤ K → ∃ k ≤ Nat.find hex, K = arcOf k x := by
    intro K hK
    have h := (Arc.le_iff_of_mem (mem_arcOf_set _ x)).mp hK
    exact ⟨K.gen, by simpa using h.1, Arc.eq_arcOf_of_mem h.2⟩
  rw [mem_capTree]
  refine ⟨by simp, fun K hK => ?_, fun M hM hne i hi => ?_⟩
  · obtain ⟨k, -, rfl⟩ := hanc K hK
    constructor
    · have h := (le_iSup (fun n => ENNReal.ofReal (Gfun α N (arcOf n x).center)) k).trans hG
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    · have h := (le_iSup (fun n => ENNReal.ofReal (gfun α N (arcOf n x).center)) k).trans hg
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
  · obtain ⟨k, hk, rfl⟩ := hanc M hM
    have hlt : k < Nat.find hex := lt_of_le_of_ne hk fun h => hne (by rw [h])
    have h := Nat.find_min hex hlt
    exact (not_lt.mp fun hlt' => h ⟨i, hi, hlt'⟩).trans_lt hK

/-- The limit in the depth: a bound uniform in `n₁` for the arcs of `capTree … n₁` with a
forward height above `K₁σ` gives the inequality (11.2) with that bound as the last term. -/
theorem measure_lt_maxHeight_le {K₁ B : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hK : K₁ * σ < σ ^ 2)
    (hK₁ : 0 ≤ K₁) (hB : 0 ≤ B)
    (h : ∀ n₁, mT (⋃ Q ∈ {Q : Arc | Q ∈ capTree α N δ σ n₁ ∧
      ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set) ≤ ENNReal.ofReal B) :
    (mT {x | K₁ * σ < maxHeight α N x}).toReal ≤
      (mT {x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x}).toReal +
        (mT {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}).toReal + B := by
  set U : ℕ → Set UnitAddCircle := fun n₁ => ⋃ Q ∈ {Q : Arc | Q ∈ capTree α N δ σ n₁ ∧
    ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set with hU
  have hmono : Monotone U := by
    intro a b hab
    refine Set.biUnion_subset_biUnion_left ?_
    rintro Q ⟨hQ, hi⟩
    exact ⟨capTree_mono hab hQ, hi⟩
  have hsub : {x | K₁ * σ < maxHeight α N x} ⊆
      ({x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x} ∪
        {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}) ∪ ⋃ n, U n := by
    intro x hx
    by_cases hG : dyadMax (Gfun α N) x ≤ ENNReal.ofReal (δ * σ)
    · by_cases hg : dyadMax (gfun α N) x ≤ ENNReal.ofReal (σ ^ 2)
      · obtain ⟨n₁, Q, hQ, hxQ, hi⟩ :=
          exists_mem_capTree_of_lt_maxHeight hα hδ hσ hK hK₁ hG hg hx
        exact Or.inr (Set.mem_iUnion.mpr ⟨n₁, Set.mem_biUnion ⟨hQ, hi⟩ hxQ⟩)
      · exact Or.inl (Or.inr (not_le.mp hg))
    · exact Or.inl (Or.inl (not_le.mp hG))
  have hUle : mT (⋃ n, U n) ≤ ENNReal.ofReal B := by
    rw [hmono.measure_iUnion]
    exact iSup_le h
  have hle := (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) hUle))
  have h1 := measure_ne_top mT {x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x}
  have h2 := measure_ne_top mT {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}
  have h3 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1, h2⟩, ENNReal.ofReal_ne_top⟩) hle
  rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal hB] at h3

end

end StrongCarleson
