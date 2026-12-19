module

public import StrongCarleson.CoarseCount
public import StrongCarleson.MismatchDefs
public import StrongCarleson.DyadicGeometry

/-!
# The stopped trees of Section 9.2

For a threshold `T > 0` and a depth limit `n₁`, `shTree α N T n₁` is the set of dyadic arcs of
generation at most `n₁` such that `𝖦 ≤ T` at their centers and at all ancestor centers, and all
forward heights are below `T` at the strict ancestor centers. This is a tree as in (9.2) with
`σ = B = T` (`stoppedTree_shTree`).

If `H^*(x) > T` and `𝖦^*(x) ≤ T`, then for a suitable depth the branch of `x` carries a pair
accepted at level zero (`exists_one_le_accCount`); the sets `{𝒩₀ ≥ 1}` increase with the depth
(`accCount_shTree_mono`), and their measures are bounded by `L₀`. This gives
`measure_maxHeight_gt_le`: `m{H^* > T} ≤ m{𝖦^* > T} + sup_{n₁} L₀`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric

open scoped ENNReal Topology

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ} {T ς Θ ϱ : ℝ} {M0 : ℕ} {J : Arc} {m n n₁ : ℕ}

/-! ### Forward heights along a branch -/

/-- The centers of the arcs of the branch of `x` converge to `e(x)`. -/
theorem tendsto_center_arcOf (x : UnitAddCircle) :
    Tendsto (fun n => (arcOf n x).center) atTop (𝓝 (circ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : ∀ n, ‖(arcOf n x).center - circ x‖ ≤ (1 + Real.pi) * (2⁻¹ : ℝ) ^ n := fun n => by
    have h1 := Arc.norm_center_sub_circ_le (mem_arcOf_set n x)
    rwa [Arc.len, ← inv_pow] at h1
  have h0 : Tendsto (fun n : ℕ => (1 + Real.pi) * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
      (by norm_num)).const_mul (1 + Real.pi)
  exact squeeze_zero (fun n => norm_nonneg _) h h0

/-- The forward heights at the centers of the branch of `x` converge to the height at `x`. -/
theorem tendsto_dH_fwd_center (hα : ∀ j, ‖α j‖ < 1) (i : ℕ) (x : UnitAddCircle) :
    Tendsto (fun n => dH (fwd α i (arcOf n x).center)) atTop (𝓝 (height α i x)) := by
  have hz : ‖circ x‖ ≤ 1 := (norm_circ x).le
  have hu := norm_fwd_lt_one hα i hz
  have hne : 1 - ‖fwd α i (circ x)‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (fwd α i (circ x))]
  have hd : ContinuousAt dH (fwd α i (circ x)) :=
    ((continuousAt_const.sub (continuous_norm.continuousAt.pow 2)).log hne).neg
  have hc : ContinuousWithinAt (fun w => dH (fwd α i w)) (closedBall 0 1) (circ x) :=
    hd.comp_continuousWithinAt (continuousOn_fwd hα i _ (mem_closedBall_zero_iff.2 hz))
  have ht : Tendsto (fun n => (arcOf n x).center) atTop (𝓝[closedBall 0 1] (circ x)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_center_arcOf x, Eventually.of_forall fun n =>
      mem_closedBall_zero_iff.2 (arcOf n x).norm_center_lt_one.le⟩
  have h := hc.tendsto.comp ht
  rwa [← hfwd_eq_dH hα i (norm_circ x), ← height_eq_hfwd hα i x] at h

/-! ### The trees -/

/-- The tree of Section 9.2 with threshold `T` and depth limit `n₁`. -/
def shTree (α : ℕ → ℂ) (N : ℕ) (T : ℝ) (n₁ : ℕ) : Finset Arc :=
  open Classical in
  (arcsUpTo n₁).filter fun J =>
    (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ T) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < T

theorem mem_shTree :
    J ∈ shTree α N T n₁ ↔ J.gen ≤ n₁ ∧ (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ T) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < T := by
  classical
  unfold shTree
  rw [Finset.mem_filter, mem_arcsUpTo]

/-- The trees of Section 9.2 are trees as in (9.2) with `σ = B = T`. -/
theorem stoppedTree_shTree (α : ℕ → ℂ) (N : ℕ) (T : ℝ) (n₁ : ℕ) :
    StoppedTree α N T T (shTree α N T n₁) where
  anc := fun J hJ K hJK => by
    obtain ⟨h1, h2, h3⟩ := mem_shTree.1 hJ
    refine mem_shTree.2 ⟨hJK.1.trans h1, fun K' hK' => h2 K' (hJK.trans hK'),
      fun M hM hne => h3 M (hJK.trans hM) ?_⟩
    rintro rfl
    exact hne (le_antisymm hJK hM)
  G_le := fun J hJ => (mem_shTree.1 hJ).2.1 J le_rfl
  d_lt := fun J hJ => (mem_shTree.1 hJ).2.2

theorem mem_shTree_iff_of_le (hmn : m ≤ n) (hJ : J.gen ≤ m) :
    J ∈ shTree α N T m ↔ J ∈ shTree α N T n := by
  rw [mem_shTree, mem_shTree]
  exact and_congr_left fun _ => ⟨fun _ => hJ.trans hmn, fun _ => hJ⟩

/-- Acceptance at an arc does not depend on the depth limit. -/
theorem accAt_crossSet_shTree_eq (hmn : m ≤ n) (hJ : J.gen ≤ m) :
    accAt (crossSet α N (shTree α N T m) ς) Θ J =
      accAt (crossSet α N (shTree α N T n) ς) Θ J := by
  refine accAt_congr fun K hK => ?_
  ext b
  rw [mem_crossSet, mem_crossSet, mem_shTree_iff_of_le hmn (hK.1.trans hJ)]

/-- The number of accepted pairs on a branch increases with the depth limit. -/
theorem accCount_shTree_mono (hmn : m ≤ n) (x : UnitAddCircle) :
    accCount (crossSet α N (shTree α N T m) ς) Θ m x ≤
      accCount (crossSet α N (shTree α N T n) ς) Θ n x := by
  unfold accCount branchCount
  calc ∑ k ∈ Finset.range (m + 1), (accAt (crossSet α N (shTree α N T m) ς) Θ (arcOf k x)).card
      = ∑ k ∈ Finset.range (m + 1),
          (accAt (crossSet α N (shTree α N T n) ς) Θ (arcOf k x)).card :=
        Finset.sum_congr rfl fun k hk => by
          rw [accAt_crossSet_shTree_eq hmn (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hmn))

/-! ### A point of large height has an accepted pair on its branch -/

/-- If `H^*(x) > T` and `𝖦^*(x) ≤ T`, then for a suitable depth limit the branch of `x` carries
a pair accepted at a threshold `ς ≤ T`. -/
theorem exists_one_le_accCount (hα : ∀ j, ‖α j‖ < 1) (hT : 0 < T) (hςT : ς ≤ T) (hΘ : 0 ≤ Θ)
    {x : UnitAddCircle} (hx1 : T < maxHeight α N x)
    (hx2 : dyadMax (Gfun α N) x ≤ ENNReal.ofReal T) :
    ∃ n₁, 1 ≤ accCount (crossSet α N (shTree α N T n₁) ς) Θ n₁ x := by
  classical
  obtain ⟨i, hi, hie⟩ := exists_height_eq_maxHeight α N x
  have hev : ∀ᶠ n in atTop, T < dH (fwd α i (arcOf n x).center) :=
    (tendsto_dH_fwd_center hα i x).eventually (lt_mem_nhds (hie ▸ hx1))
  obtain ⟨n', hn'⟩ := hev.exists
  have hP : ∃ n, ∃ i ≤ N, T ≤ dH (fwd α i (arcOf n x).center) := ⟨n', i, hi, hn'.le⟩
  obtain ⟨b, hb, hbT⟩ := Nat.find_spec hP
  have hG : ∀ n, Gfun α N (arcOf n x).center ≤ T := fun n =>
    (ENNReal.ofReal_le_ofReal_iff hT.le).1
      ((le_iSup (fun n => ENNReal.ofReal (Gfun α N (arcOf n x).center)) n).trans hx2)
  have hmem : arcOf (Nat.find hP) x ∈ shTree α N T (Nat.find hP) := by
    refine mem_shTree.2 ⟨le_rfl, fun K hK => ?_, fun M hM hne i hi => ?_⟩
    · rw [Arc.eq_arcOf_of_mem (Arc.set_subset_of_le hK (mem_arcOf_set _ x))]
      exact hG _
    · have hlt : M.gen < Nat.find hP := Arc.gen_lt_of_lt (lt_of_le_of_ne hM (Ne.symm hne))
      have hmin := Nat.find_min hP hlt
      rw [Arc.eq_arcOf_of_mem (Arc.set_subset_of_le hM (mem_arcOf_set _ x))]
      by_contra hc
      exact hmin ⟨i, hi, not_lt.1 hc⟩
  obtain ⟨K, hK, b', hb', -⟩ := exists_accAt_crossSet_near (ς := ς) hΘ
    (stoppedTree_shTree α N T (Nat.find hP)).anc hmem hb (hςT.trans hbT)
  refine ⟨Nat.find hP, ?_⟩
  have hKe := Arc.eq_arcOf_of_mem (Arc.set_subset_of_le hK (mem_arcOf_set _ x))
  have hc : 1 ≤ (accAt (crossSet α N (shTree α N T (Nat.find hP)) ς) Θ (arcOf K.gen x)).card := by
    rw [← hKe]
    exact Finset.card_pos.2 ⟨b', hb'⟩
  unfold accCount branchCount
  exact hc.trans (Finset.single_le_sum
    (f := fun n => (accAt (crossSet α N (shTree α N T (Nat.find hP)) ς) Θ (arcOf n x)).card)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hK.1)))

/-- Section 9.2: `m{H^* > T} ≤ m{𝖦^* > T} + sup_{n₁} L₀`, where `L₀` is the count of the tree
of depth `n₁` with `σ = B = T`. -/
theorem measure_maxHeight_gt_le (hα : ∀ j, ‖α j‖ < 1) (hT : 0 < T) {b : ℝ}
    (hb : ∀ n₁, Lcount α N (shTree α N T n₁) ϱ M0 T T 0 ≤ b) :
    (mT {x | T < maxHeight α N x}).toReal ≤
      (mT {x | ENNReal.ofReal T < dyadMax (Gfun α N) x}).toReal + b := by
  set S : ℕ → Set UnitAddCircle := fun n₁ =>
    {x | 1 ≤ accCount (crossSet α N (shTree α N T n₁) (sigL T 0)) (ThetaL ϱ M0 T T 0) n₁ x}
    with hSdef
  have hmono : Monotone S := fun m n hmn x hx => le_trans hx (accCount_shTree_mono hmn x)
  have hS : ∀ n₁, mT (S n₁) ≤ ENNReal.ofReal b := fun n₁ => by
    have h0 : S n₁ ⊆ {x | (1 : ℝ≥0∞) ≤ (accCount (crossSet α N (shTree α N T n₁) (sigL T 0))
        (ThetaL ϱ M0 T T 0) n₁ x : ℝ≥0∞)} := fun x hx => by
      have hx' : 1 ≤ accCount (crossSet α N (shTree α N T n₁) (sigL T 0))
        (ThetaL ϱ M0 T T 0) n₁ x := hx
      change (1 : ℝ≥0∞) ≤ _
      exact_mod_cast hx'
    have h1 := meas_ge_le_lintegral_div (μ := mT)
      (measurable_branchCount_ennreal (fun J => (accAt (crossSet α N (shTree α N T n₁) (sigL T 0))
        (ThetaL ϱ M0 T T 0) J).card) n₁).aemeasurable one_ne_zero ENNReal.one_ne_top
    rw [div_one] at h1
    exact (measure_mono h0).trans (h1.trans ((lintegral_accCount_le _ _ _ _ _ _ _ _ _).trans
      (ENNReal.ofReal_le_ofReal (hb n₁))))
  have hsig : sigL T 0 ≤ T := by
    unfold sigL
    nlinarith
  have hsub : {x | T < maxHeight α N x} ⊆
      {x | ENNReal.ofReal T < dyadMax (Gfun α N) x} ∪ ⋃ n, S n := by
    intro x hx
    by_cases h : ENNReal.ofReal T < dyadMax (Gfun α N) x
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2
        (exists_one_le_accCount hα hT hsig (ThetaL_nonneg ϱ M0 T T 0) hx (not_lt.1 h)))
  have h2 : mT {x | T < maxHeight α N x} ≤
      mT {x | ENNReal.ofReal T < dyadMax (Gfun α N) x} + ENNReal.ofReal b :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (by rw [hmono.measure_iUnion]; exact iSup_le hS)))
  have hb0 : 0 ≤ b := Lcount_nonneg.trans (hb 0)
  have h3 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) h2
  rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hb0] at h3

end StrongCarleson
