module

public import StrongCarleson.DisplacementKernel

/-!
# The Poisson sum away from the midpoints

Section 8 of the manuscript, the first upper bound of (8.2): if the arcs of `𝒥` are pairwise
disjoint and every midpoint `ζ_J` is at distance at least `max(|J|, r)` from `z`, then
`𝗵_𝒥(z) ≤ 8(1 + π)(1 - |z|) / r`. The proof sums over the annuli
`2ⁿ r ≤ |z - ζ_J| < 2ⁿ⁺¹ r`: the arcs of one annulus have total length at most
`(1 + π) 2ⁿ⁺¹ r`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- One annulus: pairwise disjoint arcs with `max(|J|, ρ) ≤ |z - ζ_J| < 2ρ` satisfy
`∑ |J| / |z - ζ_J|² ≤ 2(1 + π) / ρ`. -/
theorem sum_len_div_sq_annulus_le {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖ ∧ ρ ≤ ‖z - J.mid‖ ∧ ‖z - J.mid‖ < 2 * ρ) :
    ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 ≤ 2 * (1 + Real.pi) / ρ := by
  have hpi := Real.pi_pos
  have h1 : ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi) * (2 * ρ) :=
    Arc.sum_len_le_of_near hd (by positivity) fun J hJ =>
      ⟨(h J hJ).2.2.le, (h J hJ).1.trans (h J hJ).2.2.le⟩
  have h2 : ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 ≤ ∑ J ∈ 𝒥, J.len / ρ ^ 2 :=
    Finset.sum_le_sum fun J hJ => div_le_div_of_nonneg_left J.len_pos.le (by positivity)
      (pow_le_pow_left₀ hρ.le (h J hJ).2.1 2)
  rw [← Finset.sum_div] at h2
  calc ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 ≤ (∑ J ∈ 𝒥, J.len) / ρ ^ 2 := h2
    _ ≤ (1 + Real.pi) * (2 * ρ) / ρ ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
    _ = 2 * (1 + Real.pi) / ρ := by field_simp

/-- Finitely many annuli: pairwise disjoint arcs with `max(|J|, r) ≤ |z - ζ_J| < 2^M r` satisfy
`∑ |J| / |z - ζ_J|² ≤ (4(1 + π) / r)(1 - 2^{-M})`. -/
theorem sum_len_div_sq_le {z : ℂ} {r : ℝ} (hr : 0 < r) (M : ℕ) :
    ∀ 𝒥 : Finset Arc, (𝒥 : Set Arc).PairwiseDisjoint Arc.set →
      (∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖ ∧ r ≤ ‖z - J.mid‖ ∧ ‖z - J.mid‖ < 2 ^ M * r) →
      ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 ≤ 4 * (1 + Real.pi) / r * (1 - (1 / 2) ^ M) := by
  induction M with
  | zero =>
    intro 𝒥 _ h
    have h0 : 𝒥 = ∅ := Finset.eq_empty_of_forall_notMem fun J hJ => by
      have h1 := h J hJ
      rw [pow_zero, one_mul] at h1
      linarith
    simp [h0]
  | succ M ih =>
    intro 𝒥 hd h
    have hρ : 0 < 2 ^ M * r := by positivity
    have h1 := ih (𝒥.filter fun J => ‖z - J.mid‖ < 2 ^ M * r)
      (hd.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))) fun J hJ => by
        rw [Finset.mem_filter] at hJ
        exact ⟨(h J hJ.1).1, (h J hJ.1).2.1, hJ.2⟩
    have h2 := sum_len_div_sq_annulus_le (𝒥 := 𝒥.filter fun J => ¬ ‖z - J.mid‖ < 2 ^ M * r)
      (hd.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))) (z := z) hρ fun J hJ => by
        rw [Finset.mem_filter] at hJ
        refine ⟨(h J hJ.1).1, not_lt.mp hJ.2, ?_⟩
        have h3 := (h J hJ.1).2.2
        rwa [pow_succ, mul_comm (2 ^ M) 2, mul_assoc] at h3
    rw [← Finset.sum_filter_add_sum_filter_not 𝒥 (fun J => ‖z - J.mid‖ < 2 ^ M * r)]
    have h4 : 4 * (1 + Real.pi) / r * (1 - (1 / 2) ^ M) + 2 * (1 + Real.pi) / (2 ^ M * r) =
        4 * (1 + Real.pi) / r * (1 - (1 / 2) ^ (M + 1)) := by
      have h5 : (2 : ℝ) ^ M ≠ 0 := by positivity
      rw [pow_succ, one_div_pow]
      field_simp
      ring
    linarith

/-- Estimate (8.2), first part: `𝗵_𝒥(z) ≤ 8(1 + π)(1 - |z|) / r` if the arcs of `𝒥` are pairwise
disjoint and `max(|J|, r) ≤ |z - ζ_J|` for every `J ∈ 𝒥`. -/
theorem hker_le_of_dist {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) {z : ℂ}
    {r : ℝ} (hz : ‖z‖ < 1) (hr : 0 < r) (h : ∀ J ∈ 𝒥, J.len ≤ ‖z - J.mid‖ ∧ r ≤ ‖z - J.mid‖) :
    hker 𝒥 z ≤ 8 * (1 + Real.pi) * (1 - ‖z‖) / r := by
  have hpi := Real.pi_pos
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (2 / r) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hr] at hM
  have h1 := sum_len_div_sq_le hr M 𝒥 hd fun J hJ => by
    refine ⟨(h J hJ).1, (h J hJ).2, lt_of_le_of_lt ?_ hM⟩
    have h2 := norm_sub_le z J.mid
    rw [J.norm_mid] at h2
    linarith
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  have h4 : 0 ≤ 4 * (1 + Real.pi) / r := by positivity
  have h5 : ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 ≤ 4 * (1 + Real.pi) / r := by nlinarith
  have h6 : hker 𝒥 z = (1 - ‖z‖ ^ 2) * ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 := by
    rw [hker, Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ => by ring
  have h7 : 0 ≤ ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 :=
    Finset.sum_nonneg fun J _ => div_nonneg J.len_pos.le (by positivity)
  have h8 : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
  have h9 : 0 ≤ 1 - ‖z‖ := by linarith
  calc hker 𝒥 z = (1 - ‖z‖ ^ 2) * ∑ J ∈ 𝒥, J.len / ‖z - J.mid‖ ^ 2 := h6
    _ ≤ 2 * (1 - ‖z‖) * (4 * (1 + Real.pi) / r) :=
      mul_le_mul h8 h5 h7 (by positivity)
    _ = 8 * (1 + Real.pi) * (1 - ‖z‖) / r := by ring

end StrongCarleson
