module

public import StrongCarleson.DyadicGeometry

/-!
# Dyadic arcs: separation of disjoint arcs

Two facts used in the proof of Lemma 8.1. The midpoints of disjoint dyadic arcs `J`, `J'` are
separated: `‖ζ_J - ζ_{J'}‖ ≥ 2(|J| + |J'|)`. Pairwise disjoint dyadic arcs of length at most `R`
whose midpoints lie within `R` of a common point have total length at most `(1 + π/2) R`.
-/

@[expose] public section

noncomputable section

open AveragedCuts MeasureTheory

namespace StrongCarleson

namespace Arc

variable {J K : Arc} {z : ℂ}

/-- Disjoint dyadic arcs are disjoint intervals of `[0,1)`: one of them lies to the left of the
other. -/
theorem left_add_len_le_or_of_disjoint (h : Disjoint J.set K.set) :
    ((J.idx : ℕ) : ℝ) * J.len + J.len ≤ ((K.idx : ℕ) : ℝ) * K.len ∨
      ((K.idx : ℕ) : ℝ) * K.len + K.len ≤ ((J.idx : ℕ) : ℝ) * J.len := by
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hJ0 := J.left_nonneg
  have hJ1 := J.left_add_len_le_one
  have hu1 : ((J.idx : ℕ) : ℝ) * J.len ≤
      max (((J.idx : ℕ) : ℝ) * J.len) (((K.idx : ℕ) : ℝ) * K.len) := le_max_left _ _
  have hu2 : ((K.idx : ℕ) : ℝ) * K.len ≤
      max (((J.idx : ℕ) : ℝ) * J.len) (((K.idx : ℕ) : ℝ) * K.len) := le_max_right _ _
  have hu3 : max (((J.idx : ℕ) : ℝ) * J.len) (((K.idx : ℕ) : ℝ) * K.len) <
      ((J.idx : ℕ) : ℝ) * J.len + J.len := max_lt (by linarith [J.len_pos]) h1
  have hu4 : max (((J.idx : ℕ) : ℝ) * J.len) (((K.idx : ℕ) : ℝ) * K.len) <
      ((K.idx : ℕ) : ℝ) * K.len + K.len := max_lt h2 (by linarith [K.len_pos])
  have hmem : max (((J.idx : ℕ) : ℝ) * J.len) (((K.idx : ℕ) : ℝ) * K.len) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hJ0.trans hu1, by linarith⟩
  have hxJ : ((max (((J.idx : ℕ) : ℝ) * J.len) (((K.idx : ℕ) : ℝ) * K.len) : ℝ) :
      UnitAddCircle) ∈ J.set := by
    rw [mem_set_iff_coord', unitCoordinate_coe hmem]; exact ⟨hu1, hu3⟩
  have hxK : ((max (((J.idx : ℕ) : ℝ) * J.len) (((K.idx : ℕ) : ℝ) * K.len) : ℝ) :
      UnitAddCircle) ∈ K.set := by
    rw [mem_set_iff_coord', unitCoordinate_coe hmem]; exact ⟨hu2, hu4⟩
  exact Set.disjoint_left.1 h hxJ hxK

/-- The midpoints of disjoint dyadic arcs are separated: `‖ζ_J - ζ_K‖ ≥ 2(|J| + |K|)`. -/
theorem two_mul_len_add_len_le_norm_mid_sub_mid (h : Disjoint J.set K.set) :
    2 * (J.len + K.len) ≤ ‖J.mid - K.mid‖ := by
  have hJ0 := J.left_nonneg
  have hJ1 := J.left_add_len_le_one
  have hK0 := K.left_nonneg
  have hK1 := K.left_add_len_le_one
  have hJl := J.len_pos
  have hKl := K.len_pos
  rw [mid, mid, norm_circ_coe_sub_circ_coe, midParam_eq, midParam_eq]
  have hs := two_mul_le_abs_sin
    (δ := ((J.idx : ℕ) : ℝ) * J.len + J.len / 2 - (((K.idx : ℕ) : ℝ) * K.len + K.len / 2))
    (c := (J.len + K.len) / 2) ?_ ?_
  · linarith
  · rcases left_add_len_le_or_of_disjoint h with h1 | h1
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
  · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- If `z` is within `|J|` of the midpoint of `J` and `K` is disjoint from `J`, then `z` is at
distance at least `|J| + 2|K|` from the midpoint of `K`. -/
theorem len_add_two_mul_len_le_of_disjoint (h : Disjoint J.set K.set) (hz : ‖z - J.mid‖ ≤ J.len) :
    J.len + 2 * K.len ≤ ‖z - K.mid‖ := by
  have h1 := two_mul_len_add_len_le_norm_mid_sub_mid h
  have h2 := norm_sub_le_norm_sub_add_norm_sub J.mid z K.mid
  rw [norm_sub_rev J.mid z] at h2
  linarith

/-- If `z` is within `|J|` of the midpoint of `J` and `K` is disjoint from `J`, then `z` is
farther than `|K|` from the midpoint of `K`. -/
theorem len_lt_norm_sub_mid_of_disjoint (h : Disjoint J.set K.set) (hz : ‖z - J.mid‖ ≤ J.len) :
    K.len < ‖z - K.mid‖ := by
  have h1 := len_add_two_mul_len_le_of_disjoint h hz
  linarith [J.len_pos, K.len_pos]

/-- The total length of pairwise disjoint dyadic arcs. -/
theorem measure_biUnion_set {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) :
    mT (⋃ J ∈ 𝒥, J.set) = ENNReal.ofReal (∑ J ∈ 𝒥, J.len) := by
  rw [measure_biUnion_finset hd (fun J _ => J.measurableSet_set),
    ENNReal.ofReal_sum_of_nonneg (fun J _ => J.len_pos.le)]
  exact Finset.sum_congr rfl fun J _ => J.measure_set

/-- Pairwise disjoint dyadic arcs of length at most `R` whose midpoints are within `R` of a
point `z₀` have total length at most `(1 + π/2) R`. -/
theorem sum_len_le_of_near' {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ J ∈ 𝒥, ‖z₀ - J.mid‖ ≤ R ∧ J.len ≤ R) :
    ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi / 2) * R := by
  have hpi := Real.pi_pos
  rcases 𝒥.eq_empty_or_nonempty with rfl | ⟨J₀, hJ₀⟩
  · simp only [Finset.sum_empty]; positivity
  have hsub : (⋃ J ∈ 𝒥, J.set) ⊆ Metric.closedBall J₀.midPt ((2 + Real.pi) * R / 4) := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨J, hJ, hxJ⟩ := hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 := four_mul_norm_sub_le x J₀.midPt
    have h2 := norm_circ_sub_mid_le hxJ
    have h3 := (h J hJ).1
    have h4 := (h J hJ).2
    have h5 := (h J₀ hJ₀).1
    have h6 : ‖circ x - circ J₀.midPt‖ ≤ ‖circ x - J.mid‖ + ‖z₀ - J.mid‖ + ‖z₀ - J₀.mid‖ := by
      rw [← mid_eq, norm_sub_rev z₀ J.mid]
      exact (norm_sub_le_norm_sub_add_norm_sub _ z₀ _).trans
        (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ J.mid _) _)
    nlinarith
  have hball : mT (Metric.closedBall J₀.midPt ((2 + Real.pi) * R / 4)) =
      ENNReal.ofReal (min 1 (2 * ((2 + Real.pi) * R / 4))) := by
    rw [← volume_unitAddCircle, AddCircle.volume_closedBall]
  have hle := measure_mono (μ := mT) hsub
  rw [measure_biUnion_set hd, hball, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have := min_le_right 1 (2 * ((2 + Real.pi) * R / 4))
  linarith

/-- Pairwise disjoint dyadic arcs of length at most `R` whose midpoints are within `R` of a
point `z₀` have total length at most `(1 + π) R`. -/
theorem sum_len_le_of_near {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ J ∈ 𝒥, ‖z₀ - J.mid‖ ≤ R ∧ J.len ≤ R) :
    ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi) * R := by
  have h1 := sum_len_le_of_near' hd hR h
  nlinarith [Real.pi_pos]

end Arc

end StrongCarleson
