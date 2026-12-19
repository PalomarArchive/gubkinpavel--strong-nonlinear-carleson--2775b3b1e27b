module

public import StrongCarleson.DisplacementAnnuli

/-!
# The region of the harmonic comparison

Section 8 of the manuscript, proof of Lemma 8.1, "Geometry of the region". For a finite family
`𝒥` of dyadic arcs and `η > 0`,
`Ω = {z ∈ 𝔻 : 𝗵_𝒥(z) > η, |z - ζ_J| > |J| for all J ∈ 𝒥}` (`dispRegion`). It is open, its
closure lies in the set `dispRegionCl` given by the non-strict inequalities inside the open
disk, and on its boundary either `𝗵_𝒥 = η` or `|z - ζ_J| = |J|` for some `J`. On `dispRegionCl`
the estimates (8.2) bound the distance to the nearest midpoint and the depth.
-/

@[expose] public section

noncomputable section

open Metric Filter Topology

namespace StrongCarleson

variable {𝒥 : Finset Arc} {η : ℝ} {z : ℂ}

/-- The region `Ω = {z ∈ 𝔻 : 𝗵_𝒥(z) > η, |z - ζ_J| > |J| for all J ∈ 𝒥}`. -/
def dispRegion (𝒥 : Finset Arc) (η : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ η < hker 𝒥 z ∧ ∀ J ∈ 𝒥, J.len < ‖z - J.mid‖}

/-- The set `{z ∈ 𝔻 : 𝗵_𝒥(z) ≥ η, |z - ζ_J| ≥ |J| for all J ∈ 𝒥}`, which contains the closure
of `Ω`. -/
def dispRegionCl (𝒥 : Finset Arc) (η : ℝ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ η ≤ hker 𝒥 z ∧ ∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖}

/-- A point of the open disk is not a midpoint `ζ_J`. -/
theorem ne_mid_of_norm_lt_one (hz : ‖z‖ < 1) (J : Arc) : z ≠ J.mid := by
  intro h
  rw [h, J.norm_mid] at hz
  exact lt_irrefl _ hz

/-- A point at distance at least `|J|` from `ζ_J` is not `ζ_J`. -/
theorem ne_mid_of_len_le {J : Arc} (h : J.len ≤ ‖z - J.mid‖) : z ≠ J.mid := by
  intro h1
  rw [h1, sub_self, norm_zero] at h
  exact absurd J.len_pos (not_lt.mpr h)

/-- `Ω` is open. -/
theorem isOpen_dispRegion (𝒥 : Finset Arc) (η : ℝ) : IsOpen (dispRegion 𝒥 η) := by
  have h1 : IsOpen (ball (0 : ℂ) 1 ∩ hker 𝒥 ⁻¹' Set.Ioi η) :=
    ContinuousOn.isOpen_inter_preimage (fun z hz => (continuousAt_hker fun J _ =>
      ne_mid_of_norm_lt_one (mem_ball_zero_iff.mp hz) J).continuousWithinAt) isOpen_ball isOpen_Ioi
  have h2 : IsOpen (⋂ J ∈ 𝒥, {z : ℂ | J.len < ‖z - J.mid‖}) :=
    isOpen_biInter_finset fun J _ => isOpen_lt continuous_const (by fun_prop)
  convert h1.inter h2 using 1
  ext z
  simp [dispRegion, and_assoc]

/-- `Ω` is bounded. -/
theorem isBounded_dispRegion (𝒥 : Finset Arc) (η : ℝ) : Bornology.IsBounded (dispRegion 𝒥 η) :=
  (isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun _ hz => mem_ball_zero_iff.mpr hz.1

/-- The closure of `Ω` is contained in `dispRegionCl`; in particular it lies in the open disk,
because `𝗵_𝒥` vanishes on the circle away from the midpoints. -/
theorem closure_dispRegion_subset (𝒥 : Finset Arc) (hη : 0 < η) :
    closure (dispRegion 𝒥 η) ⊆ dispRegionCl 𝒥 η := by
  intro z hz
  have hn : ‖z‖ ≤ 1 := closure_minimal (s := dispRegion 𝒥 η) (t := {z : ℂ | ‖z‖ ≤ 1})
    (fun w hw => hw.1.le) (isClosed_le continuous_norm continuous_const) hz
  have hdist : ∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖ := fun J hJ =>
    closure_minimal (s := dispRegion 𝒥 η) (t := {z : ℂ | J.len ≤ ‖z - J.mid‖})
      (fun w hw => (hw.2.2 J hJ).le) (isClosed_le continuous_const (by fun_prop)) hz
  have hc := continuousAt_hker fun J hJ => ne_mid_of_len_le (hdist J hJ)
  have hη' : η ≤ hker 𝒥 z := by
    have : (𝓝[dispRegion 𝒥 η] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun w (hw : w ∈ dispRegion 𝒥 η) => hw.2.1.le)
  refine ⟨lt_of_le_of_ne hn fun h1 => ?_, hη', hdist⟩
  rw [hker_eq_zero_of_norm_eq_one 𝒥 h1] at hη'
  linarith

/-- On the boundary of `Ω` either `𝗵_𝒥 = η` or `|z - ζ_J| = |J|` for some `J ∈ 𝒥`. -/
theorem frontier_dispRegion_subset (𝒥 : Finset Arc) (hη : 0 < η)
    (hz : z ∈ frontier (dispRegion 𝒥 η)) :
    z ∈ dispRegionCl 𝒥 η ∧ (hker 𝒥 z = η ∨ ∃ J ∈ 𝒥, ‖z - J.mid‖ = J.len) := by
  rw [(isOpen_dispRegion 𝒥 η).frontier_eq] at hz
  obtain ⟨h1, h2⟩ := hz
  have h3 := closure_dispRegion_subset 𝒥 hη h1
  refine ⟨h3, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  exact h2 ⟨h3.1, lt_of_le_of_ne h3.2.1 (Ne.symm hcon.1), fun J hJ =>
    lt_of_le_of_ne (h3.2.2 J hJ) fun h => hcon.2 ⟨J, hJ, h.symm⟩⟩

/-- A point of `dispRegionCl` has a nearest midpoint. -/
theorem exists_nearest_mid (hη : 0 < η) (hz : z ∈ dispRegionCl 𝒥 η) :
    ∃ J ∈ 𝒥, ∀ J' ∈ 𝒥, ‖z - J.mid‖ ≤ ‖z - J'.mid‖ := by
  refine Finset.exists_min_image 𝒥 (fun J => ‖z - J.mid‖) (Finset.ne_empty_iff_nonempty.mp ?_)
  rintro rfl
  have := hz.2.1
  rw [hker_empty] at this
  linarith

/-- Estimate (8.2): on `dispRegionCl` the distance `r` to the nearest midpoint is at most
`8(1 + π) y / η`, where `y = 1 - |z|`. -/
theorem dist_nearest_le (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hη : 0 < η)
    (hz : z ∈ dispRegionCl 𝒥 η) {J : Arc} (hJ : J ∈ 𝒥)
    (hmin : ∀ J' ∈ 𝒥, ‖z - J.mid‖ ≤ ‖z - J'.mid‖) :
    ‖z - J.mid‖ ≤ 8 * (1 + Real.pi) / η * (1 - ‖z‖) := by
  have hr : 0 < ‖z - J.mid‖ := J.len_pos.trans_le (hz.2.2 J hJ)
  have h1 := hker_le_of_dist hd hz.1 hr fun J' hJ' => ⟨hz.2.2 J' hJ', hmin J' hJ'⟩
  have h2 := hz.2.1.trans h1
  rw [le_div_iff₀ hr] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hη]
  linarith

/-- Estimate (8.2): on `dispRegionCl` the depth `y = 1 - |z|` is at most `2 y₀ / η` if the total
length of `𝒥` is at most `y₀`. -/
theorem depth_le {y₀ : ℝ} (hsum : ∑ J ∈ 𝒥, J.len ≤ y₀) (hη : 0 < η)
    (hz : z ∈ dispRegionCl 𝒥 η) : 1 - ‖z‖ ≤ 2 * y₀ / η := by
  have hy : 0 < 1 - ‖z‖ := by linarith [hz.1]
  have h1 := hz.2.1.trans (hker_le_two_mul_div hz.1 hsum)
  rw [le_div_iff₀ hy] at h1
  rw [le_div_iff₀ hη]
  linarith

/-- If `|z - ζ_J| = |J|` for an arc of a pairwise disjoint family, then `ζ_J` is a nearest
midpoint. -/
theorem nearest_of_dist_eq_len (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {J : Arc}
    (hJ : J ∈ 𝒥) (hzJ : ‖z - J.mid‖ = J.len) : ∀ J' ∈ 𝒥, ‖z - J.mid‖ ≤ ‖z - J'.mid‖ := by
  intro J' hJ'
  by_cases h : J' = J
  · rw [h]
  · have h1 := Arc.len_add_two_mul_len_le_of_disjoint (hd hJ hJ' (Ne.symm h)) hzJ.le
    linarith [J'.len_pos]

/-- If `z ∈ dispRegionCl` and `|z - ζ_J| = |J|`, then `𝗵_𝒥(z) ≤ 8(1 + π)`. -/
theorem hker_le_of_dist_eq_len (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    (hz : z ∈ dispRegionCl 𝒥 η) {J : Arc} (hJ : J ∈ 𝒥) (hzJ : ‖z - J.mid‖ = J.len) :
    hker 𝒥 z ≤ 8 * (1 + Real.pi) := by
  have hpi := Real.pi_pos
  have hr : 0 < ‖z - J.mid‖ := J.len_pos.trans_le (hz.2.2 J hJ)
  have h1 := hker_le_of_dist hd hz.1 hr fun J' hJ' =>
    ⟨hz.2.2 J' hJ', nearest_of_dist_eq_len hd hJ hzJ J' hJ'⟩
  refine h1.trans ?_
  rw [div_le_iff₀ hr]
  exact mul_le_mul_of_nonneg_left (one_sub_norm_le_norm_sub_mid J z) (by positivity)

end StrongCarleson
