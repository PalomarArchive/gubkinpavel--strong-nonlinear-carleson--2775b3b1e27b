module

public import StrongCarleson.DisplacementRegion

/-!
# Chains of arcs near the region of the harmonic comparison

Section 8 of the manuscript, proof of Lemma 8.1. This file contains the combinatorial part of
the proof and the choice of the radius `ϱ`:

* `maxArcs G` are the maximal arcs of a finite family `G`; they are pairwise disjoint and cover
  the union of `G`;
* every point `z` of `dispRegionCl 𝒥 η` is within hyperbolic distance `ϱ` of the center of an
  arc `K` on the chain from `J₀` to a nearest arc `J ∈ 𝒥` (`exists_chain_arc_hdist_le`);
* if `|z - ζ_J| = |J|`, one can take `K = J` (`hdist_le_dispRadius_of_dist_eq_len`).

The constants are `η = p_* / (2(1 + π)²)`, `A = 8(1 + π) / η`,
`C(η) = A √(2/η) + (1 + π) √A` and `ϱ = max(ϱ₀, arsinh C(η))`.
-/

@[expose] public section

noncomputable section

open AveragedCuts MeasureTheory

namespace StrongCarleson

/-! ## Maximal arcs -/

open Classical in
/-- The maximal arcs of a finite family of dyadic arcs. -/
def maxArcs (G : Finset Arc) : Finset Arc := G.filter fun J => Maximal (· ∈ G) J

/-- Membership in `maxArcs G`. -/
theorem mem_maxArcs {G : Finset Arc} {J : Arc} : J ∈ maxArcs G ↔ Maximal (· ∈ G) J := by
  classical
  rw [maxArcs, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- The maximal arcs belong to the family. -/
theorem maxArcs_subset (G : Finset Arc) : maxArcs G ⊆ G := fun _ hJ => (mem_maxArcs.mp hJ).1

/-- Every arc of a finite family lies in a maximal arc of the family. -/
theorem exists_le_mem_maxArcs {G : Finset Arc} {J : Arc} (hJ : J ∈ G) :
    ∃ K ∈ maxArcs G, J ≤ K := by
  obtain ⟨K, hJK, hK⟩ := G.exists_le_maximal hJ
  exact ⟨K, mem_maxArcs.mpr hK, hJK⟩

/-- The maximal arcs of a finite family are pairwise disjoint. -/
theorem pairwiseDisjoint_maxArcs (G : Finset Arc) :
    ((maxArcs G : Finset Arc) : Set Arc).PairwiseDisjoint Arc.set := by
  intro J hJ K hK hne
  have hJ' := mem_maxArcs.mp (Finset.mem_coe.mp hJ)
  have hK' := mem_maxArcs.mp (Finset.mem_coe.mp hK)
  rcases Arc.le_or_le_or_disjoint J K with h | h | h
  · exact absurd (le_antisymm h (hJ'.2 hK'.1 h)) hne
  · exact absurd (le_antisymm (hK'.2 hJ'.1 h) h) hne
  · exact h

/-- Pairwise disjoint subarcs of `J₀` have total length at most `|J₀|`. -/
theorem sum_len_le_len {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {J₀ : Arc} (h : ∀ J ∈ 𝒥, J ≤ J₀) : ∑ J ∈ 𝒥, J.len ≤ J₀.len := by
  have h1 : mT (⋃ J ∈ 𝒥, J.set) ≤ mT J₀.set :=
    measure_mono (Set.iUnion₂_subset fun J hJ => Arc.set_subset_of_le (h J hJ))
  rw [Arc.measure_biUnion_set hd, Arc.measure_set] at h1
  exact (ENNReal.ofReal_le_ofReal_iff J₀.len_pos.le).mp h1

/-! ## An arc of the chain at a given scale -/

/-- If `|J| ≤ y ≤ |J₀|` and `J ⊆ J₀`, the chain from `J₀` to `J` contains an arc `K` with
`y ≤ |K| < 2y`. -/
theorem exists_anc_len {J J₀ : Arc} (hJ : J ≤ J₀) {y : ℝ} (h1 : J.len ≤ y) (h2 : y ≤ J₀.len) :
    ∃ K : Arc, J ≤ K ∧ K ≤ J₀ ∧ y ≤ K.len ∧ K.len < 2 * y := by
  classical
  have hJ₀ : J₀ = J.anc (J.gen - J₀.gen) := Arc.eq_anc_of_le hJ
  have hex : ∃ i, i ≤ J.gen - J₀.gen ∧ y ≤ (J.anc i).len :=
    ⟨J.gen - J₀.gen, le_rfl, by rw [← hJ₀]; exact h2⟩
  obtain ⟨i, ⟨hi1, hi2⟩, hmin⟩ : ∃ i, (i ≤ J.gen - J₀.gen ∧ y ≤ (J.anc i).len) ∧
      ∀ m < i, ¬(m ≤ J.gen - J₀.gen ∧ y ≤ (J.anc m).len) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hig : i ≤ J.gen := hi1.trans (Nat.sub_le _ _)
  refine ⟨J.anc i, J.le_anc i, ?_, hi2, ?_⟩
  · have h3 : J₀ = (J.anc i).anc (J.gen - J₀.gen - i) := by
      rw [Arc.anc_anc, Nat.add_sub_cancel' hi1]
      exact hJ₀
    rw [h3]
    exact Arc.le_anc _ _
  · have hy : 0 < y := J.len_pos.trans_le h1
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [h0, Arc.anc_zero]
      linarith
    · have h4 := hmin (i - 1) (by omega)
      rw [not_and] at h4
      have h5 := not_le.mp (h4 (by omega))
      rw [Arc.len_anc (by omega)] at h5
      rw [Arc.len_anc hig]
      have h6 : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [h6]
      linarith

/-- The choice of the arc `K` in the proof of Lemma 8.1: if `y ≤ 2|J₀|/η` and `|J| ≤ A y`, the
chain from `J₀` to `J` contains an arc `K` with `(η/2) y ≤ |K| ≤ A y`. -/
theorem exists_chain_arc {J J₀ : Arc} (hJ : J ≤ J₀) {y η A : ℝ} (hy : 0 < y) (hη : 0 < η)
    (hη2 : η ≤ 2) (hA : 2 ≤ A) (h1 : y ≤ 2 * J₀.len / η) (h2 : J.len ≤ A * y) :
    ∃ K : Arc, J ≤ K ∧ K ≤ J₀ ∧ η / 2 * y ≤ K.len ∧ K.len ≤ A * y := by
  have h3 : η / 2 * y ≤ y := by nlinarith
  have h4 : 2 * y ≤ A * y := by nlinarith
  rcases lt_or_ge J₀.len y with hc | hc
  · refine ⟨J₀, hJ, le_rfl, ?_, by linarith⟩
    rw [le_div_iff₀ hη] at h1
    linarith
  rcases lt_or_ge y J.len with hc' | hc'
  · exact ⟨J, le_rfl, hJ, by linarith, h2⟩
  · obtain ⟨K, hK1, hK2, hK3, hK4⟩ := exists_anc_len hJ hc' hc
    exact ⟨K, hK1, hK2, by linarith, by linarith⟩

/-- If `ζ_J` is within `A y` of `z`, `y = 1 - |z|`, and `K ⊇ J` has `(η/2) y ≤ |K| ≤ A y`, then
`sinh β(z, z_K) ≤ A √(2/η) + (1 + π) √A`. -/
theorem sinh_hdist_center_le {J K : Arc} (hJK : J ≤ K) {z : ℂ} (hz : ‖z‖ < 1) {η A : ℝ}
    (hη : 0 < η) (hA : 0 ≤ A) (hr : ‖z - J.mid‖ ≤ A * (1 - ‖z‖))
    (hK1 : η / 2 * (1 - ‖z‖) ≤ K.len) (hK2 : K.len ≤ A * (1 - ‖z‖)) :
    Real.sinh (hdist z K.center) ≤ A * Real.sqrt (2 / η) + (1 + Real.pi) * Real.sqrt A := by
  have hpi := Real.pi_pos
  have hy : 0 < 1 - ‖z‖ := by linarith
  have hl := K.len_pos
  have h1 := sinh_hdist_le hz K.norm_center_lt_one
  rw [K.norm_center, sub_sub_cancel] at h1
  have hs : 0 < Real.sqrt ((1 - ‖z‖) * K.len) := Real.sqrt_pos.mpr (by positivity)
  have h2 : ‖z - K.center‖ ≤ A * (1 - ‖z‖) + (1 + Real.pi) * K.len := by
    have h3 : ‖K.center - J.mid‖ ≤ (1 + Real.pi) * K.len := by
      rw [J.mid_eq]
      exact Arc.norm_center_sub_circ_le (Arc.set_subset_of_le hJK J.midPt_mem_set)
    have h4 := norm_sub_le_norm_sub_add_norm_sub z J.mid K.center
    rw [norm_sub_rev J.mid] at h4
    linarith
  have h5 : 1 - ‖z‖ ≤ Real.sqrt (2 / η) * Real.sqrt ((1 - ‖z‖) * K.len) := by
    rw [← Real.sqrt_mul (by positivity), Real.le_sqrt' hy]
    have h6 : 1 - ‖z‖ ≤ 2 / η * K.len := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      linarith
    nlinarith
  have h7 : K.len ≤ Real.sqrt A * Real.sqrt ((1 - ‖z‖) * K.len) := by
    rw [← Real.sqrt_mul hA, Real.le_sqrt' hl]
    nlinarith
  refine h1.trans ?_
  rw [div_le_iff₀ hs]
  nlinarith [mul_le_mul_of_nonneg_left h5 hA,
    mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 1 + Real.pi)]

/-! ## The constants -/

/-- The level `η = p_* / (2(1 + π)²)` of the proof of Lemma 8.1. -/
def dispEta (pstar : ℝ) : ℝ := pstar / (2 * (1 + Real.pi) ^ 2)

/-- The constant `A = 8(1 + π) / η` of (8.2). -/
def dispA (pstar : ℝ) : ℝ := 8 * (1 + Real.pi) / dispEta pstar

/-- The constant `C(η) = A √(2/η) + (1 + π) √A` bounding `sinh β(z, z_K)`. -/
def dispC (pstar : ℝ) : ℝ :=
  dispA pstar * Real.sqrt (2 / dispEta pstar) + (1 + Real.pi) * Real.sqrt (dispA pstar)

/-- The radius `ϱ = max(ϱ₀, arsinh C(η))` of Lemma 8.1; it depends only on `p_*`. -/
def dispRadius (pstar : ℝ) : ℝ := max rho0 (Real.arsinh (dispC pstar))

variable {pstar : ℝ}

/-- `ϱ ≥ ϱ₀`. -/
theorem rho0_le_dispRadius (pstar : ℝ) : rho0 ≤ dispRadius pstar := le_max_left _ _

/-- `ϱ ≥ 0`. -/
theorem dispRadius_nonneg (pstar : ℝ) : 0 ≤ dispRadius pstar :=
  rho0_nonneg.trans (rho0_le_dispRadius pstar)

/-- `η > 0`. -/
theorem dispEta_pos (hp : 0 < pstar) : 0 < dispEta pstar := by
  have hpi := Real.pi_pos
  rw [dispEta]
  positivity

/-- `η ≤ 1`. -/
theorem dispEta_le_one (hp1 : pstar < 1) : dispEta pstar ≤ 1 := by
  have hpi := Real.pi_pos
  rw [dispEta, div_le_one (by positivity)]
  nlinarith

/-- `(1 + π)² η = p_* / 2`. -/
theorem sq_mul_dispEta (pstar : ℝ) : (1 + Real.pi) ^ 2 * dispEta pstar = pstar / 2 := by
  have hpi := Real.pi_pos
  rw [dispEta]
  field_simp

/-- `A ≥ 2`. -/
theorem two_le_dispA (hp : 0 < pstar) (hp1 : pstar < 1) : 2 ≤ dispA pstar := by
  have hpi := Real.pi_pos
  have h1 := dispEta_pos hp
  have h2 := dispEta_le_one hp1
  rw [dispA, le_div_iff₀ h1]
  nlinarith

/-- If `sinh β(z,w) ≤ C(η)`, then `β(z,w) ≤ ϱ`. -/
theorem hdist_le_dispRadius_of_sinh_le {z w : ℂ} (h : Real.sinh (hdist z w) ≤ dispC pstar) :
    hdist z w ≤ dispRadius pstar := by
  rw [← Real.arsinh_sinh (hdist z w)]
  exact (Real.arsinh_le_arsinh.mpr h).trans (le_max_right _ _)

/-! ## Points of the region are close to the chains -/

/-- The choice of `K`: every point of `dispRegionCl 𝒥 η` is within hyperbolic distance `ϱ` of
the center of an arc `K` on the chain from `J₀` to some `J ∈ 𝒥`. -/
theorem exists_chain_arc_hdist_le (hp : 0 < pstar) (hp1 : pstar < 1) {𝒥 : Finset Arc}
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {J₀ : Arc} (hle : ∀ J ∈ 𝒥, J ≤ J₀) {z : ℂ}
    (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar)) :
    ∃ J ∈ 𝒥, ∃ K : Arc, J ≤ K ∧ K ≤ J₀ ∧ hdist z K.center ≤ dispRadius pstar := by
  have hη := dispEta_pos hp
  have hA := two_le_dispA hp hp1
  have hy : 0 < 1 - ‖z‖ := by linarith [hz.1]
  obtain ⟨J, hJ, hmin⟩ := exists_nearest_mid hη hz
  have hr : ‖z - J.mid‖ ≤ dispA pstar * (1 - ‖z‖) := dist_nearest_le hd hη hz hJ hmin
  obtain ⟨K, hK1, hK2, hK3, hK4⟩ := exists_chain_arc (hle J hJ) hy hη
    ((dispEta_le_one hp1).trans one_le_two) hA (depth_le (sum_len_le_len hd hle) hη hz)
    ((hz.2.2 J hJ).trans hr)
  refine ⟨J, hJ, K, hK1, hK2, hdist_le_dispRadius_of_sinh_le ?_⟩
  exact sinh_hdist_center_le hK1 hz.1 hη (by linarith) hr hK3 hK4

/-- On the part `|z - ζ_J| = |J|` of the boundary, `z` is within hyperbolic distance `ϱ` of the
center of `J`. -/
theorem hdist_le_dispRadius_of_dist_eq_len (hp : 0 < pstar) (hp1 : pstar < 1) {𝒥 : Finset Arc}
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {z : ℂ}
    (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar)) {J : Arc} (hJ : J ∈ 𝒥)
    (hzJ : ‖z - J.mid‖ = J.len) : hdist z J.center ≤ dispRadius pstar := by
  have hη := dispEta_pos hp
  have hη1 := dispEta_le_one hp1
  have hA := two_le_dispA hp hp1
  have hy : 0 < 1 - ‖z‖ := by linarith [hz.1]
  have hr : ‖z - J.mid‖ ≤ dispA pstar * (1 - ‖z‖) :=
    dist_nearest_le hd hη hz hJ (nearest_of_dist_eq_len hd hJ hzJ)
  have hyJ := one_sub_norm_le_norm_sub_mid J z
  refine hdist_le_dispRadius_of_sinh_le ?_
  refine sinh_hdist_center_le (le_refl J) hz.1 hη (by linarith) hr ?_ (by linarith)
  nlinarith

end StrongCarleson
