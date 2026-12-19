module

public import StrongCarleson.DisplacementChain
public import StrongCarleson.Motion
public import StrongCarleson.MaxPrinciple
public import StrongCarleson.CountDefs

/-!
# Displacement on a chain of passing tests

Lemma 8.1 of the manuscript: for `0 < p_* < 1` and `c_* > 0` there are a radius `ϱ ≥ ϱ₀`
depending only on `p_*` and `ε₀ ∈ (0,1]` such that, for `0 < q ≤ ε₀ σ`, the union of the arcs `J`
of a finite tree with root `J₀` at which the cut `j` passes the test of cost `q` along the whole
chain from `J₀` and `β(u_j(z_J), u_j(z_{J₀})) ≥ c_* Ψ(σ)` has measure at most `p_* |J₀|`.

The proof compares the Poisson sum `𝗵_𝒥` of the maximal such arcs with the harmonic function
`𝖡 = d(𝔭, u_j) + d(𝔳, s_j) - 𝒟_j + q` of (4.4) (`motionFn` at the root `J₀`) on the region
`dispRegion`, by the maximum principle applied to `𝗵_𝒥 - η - (C/σ) 𝖡` (`dispFn`).

The constants are `c = min(c_*/2, 1)`, `C = 8(1 + π) / c²` and
`ε₀ = min(1, (c_* / (4 𝖧_ϱ))², p_* / (2(1 + π)² C))`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate InnerProductSpace Metric AveragedCuts MeasureTheory

namespace StrongCarleson

/-! ## The constants -/

/-- The constant `c = min(c_*/2, 1)` of the explicit form of (2.8). -/
def dispCc (cstar : ℝ) : ℝ := min (cstar / 2) 1

/-- The constant `C = 8(1 + π) / c²` of the harmonic comparison. -/
def dispK (cstar : ℝ) : ℝ := 8 * (1 + Real.pi) / dispCc cstar ^ 2

/-- The constant `ε₀ = min(1, (c_* / (4 𝖧_ϱ))², p_* / (2(1 + π)² C))` of Lemma 8.1. -/
def dispEps (pstar cstar : ℝ) : ℝ :=
  min 1 (min ((cstar / (4 * harnackConst (dispRadius pstar))) ^ 2)
    (pstar / (2 * (1 + Real.pi) ^ 2 * dispK cstar)))

variable {pstar cstar σ q : ℝ}

/-- `c > 0`. -/
theorem dispCc_pos (hc : 0 < cstar) : 0 < dispCc cstar := lt_min (by positivity) one_pos

/-- `c ≤ 1`. -/
theorem dispCc_le_one (cstar : ℝ) : dispCc cstar ≤ 1 := min_le_right _ _

/-- `C > 0`. -/
theorem dispK_pos (hc : 0 < cstar) : 0 < dispK cstar := by
  have hpi := Real.pi_pos
  have := dispCc_pos hc
  rw [dispK]
  positivity

/-- `ε₀ > 0`. -/
theorem dispEps_pos (hp : 0 < pstar) (hc : 0 < cstar) : 0 < dispEps pstar cstar := by
  have hpi := Real.pi_pos
  have hH := harnackConst_pos (dispRadius pstar)
  have hK := dispK_pos hc
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

/-- `ε₀ ≤ 1`. -/
theorem dispEps_le_one (pstar cstar : ℝ) : dispEps pstar cstar ≤ 1 := min_le_left _ _

/-- `Ψ(σ) > 0` for `σ > 0`. -/
theorem Psi_pos (hσ : 0 < σ) : 0 < Psi σ := by
  rw [Psi]
  positivity

/-- The choice of `ε₀` absorbs the motion of Lemma 7.2: `2 𝖧_ϱ Ψ(q) ≤ (c_*/2) Ψ(σ)` if
`q ≤ ε₀ σ`. -/
theorem two_harnackConst_mul_Psi_le (hp : 0 < pstar) (hc : 0 < cstar) (hσ : 0 < σ)
    (hqε : q ≤ dispEps pstar cstar * σ) :
    2 * harnackConst (dispRadius pstar) * Psi q ≤ cstar / 2 * Psi σ := by
  have hε := dispEps_pos hp hc
  have hε1 := dispEps_le_one pstar cstar
  have hH := harnackConst_pos (dispRadius pstar)
  have h1 : Psi q ≤ max (dispEps pstar cstar) (Real.sqrt (dispEps pstar cstar)) * Psi σ :=
    (Psi_le_Psi hqε).trans (Psi_mul_le hε.le hσ.le)
  have h2 : dispEps pstar cstar ≤ Real.sqrt (dispEps pstar cstar) := by
    rw [Real.le_sqrt' hε]
    nlinarith
  have h3 : Real.sqrt (dispEps pstar cstar) ≤ cstar / (4 * harnackConst (dispRadius pstar)) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  rw [max_eq_right h2] at h1
  have h4 : Psi q ≤ cstar / (4 * harnackConst (dispRadius pstar)) * Psi σ :=
    h1.trans (mul_le_mul_of_nonneg_right h3 (Psi_nonneg hσ.le))
  calc 2 * harnackConst (dispRadius pstar) * Psi q
      ≤ 2 * harnackConst (dispRadius pstar) *
        (cstar / (4 * harnackConst (dispRadius pstar)) * Psi σ) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = cstar / 2 * Psi σ := by field_simp; ring

/-! ## The harmonic comparison -/

/-- The function `𝗵_𝒥 - η - (C/σ) 𝖡` of the harmonic comparison. -/
def dispFn (α : ℕ → ℂ) (N j : ℕ) (q σ pstar cstar : ℝ) (𝒥 : Finset Arc) (J₀ : Arc) : ℂ → ℝ :=
  hker 𝒥 - (fun _ => dispEta pstar) - (dispK cstar / σ) • motionFn α N j q J₀

variable {α : ℕ → ℂ} {N j : ℕ} {𝒥 : Finset Arc} {J₀ : Arc} {z : ℂ}

/-- The value of `dispFn` at a point. -/
theorem dispFn_apply (α : ℕ → ℂ) (N j : ℕ) (q σ pstar cstar : ℝ) (𝒥 : Finset Arc) (J₀ : Arc)
    (z : ℂ) : dispFn α N j q σ pstar cstar 𝒥 J₀ z =
      hker 𝒥 z - dispEta pstar - dispK cstar / σ * motionFn α N j q J₀ z := rfl

/-- The root center lies in `Ω` if `𝗵_𝒥(z_{J₀}) > η` and all arcs of `𝒥` are at most half as
long as `J₀`. -/
theorem center_mem_dispRegion {η : ℝ} (hlt : ∀ J ∈ 𝒥, 2 * J.len ≤ J₀.len)
    (h : η < hker 𝒥 J₀.center) : J₀.center ∈ dispRegion 𝒥 η := by
  refine ⟨J₀.norm_center_lt_one, h, fun J hJ => ?_⟩
  have h1 := one_sub_norm_le_norm_sub_mid J J₀.center
  rw [J₀.norm_center, sub_sub_cancel] at h1
  linarith [hlt J hJ, J.len_pos]

/-- Since the test passes at an arc `K` of a chain with `β(z, z_K) ≤ ϱ`, the mismatch is at most
`q` on `dispRegionCl`. -/
theorem Dmis_le_of_mem_dispRegionCl (hp : 0 < pstar) (hp1 : pstar < 1)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar)) : Dmis α N j z ≤ q := by
  obtain ⟨J, hJ, K, hK1, hK2, hK3⟩ := exists_chain_arc_hdist_le hp hp1 hd hle hz
  exact hpass J hJ K hK1 hK2 z (mem_testBall_of_hdist_le' hz.1 hK3)

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- Where the mismatch is at most `q`, `𝖡 ≥ d(𝔭, u_j)`. -/
theorem dd_le_motionFn_of_Dmis_le (hz : ‖z‖ ≤ 1) (h : Dmis α N j z ≤ q) :
    dd (fwd α j J₀.center) (fwd α j z) ≤ motionFn α N j q J₀ z := by
  have h1 := dd_nonneg (norm_bwd_lt_one hα N j J₀.norm_center_lt_one.le)
    (norm_bwd_lt_one hα N j hz)
  simp only [motionFn]
  linarith

/-- On the part `|z - ζ_J| = |J|` of the boundary the response `u_j` is far from its value at
the root: `d(𝔭, u_j(z)) ≥ c² σ`. -/
theorem sq_mul_le_dd_of_dist_eq_len (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1)
    (hc : 0 < cstar) (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hz : z ∈ dispRegionCl 𝒥 (dispEta pstar))
    {J : Arc} (hJ : J ∈ 𝒥) (hzJ : ‖z - J.mid‖ = J.len)
    (hpass : Passes α N (dispRadius pstar) q j J)
    (hfar : cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)) :
    dispCc cstar ^ 2 * σ ≤ dd (fwd α j J₀.center) (fwd α j z) := by
  have hu0 := norm_fwd_lt_one hα j J₀.norm_center_lt_one.le
  have huJ := norm_fwd_lt_one hα j J.norm_center_lt_one.le
  have huz := norm_fwd_lt_one hα j hz.1.le
  have h1 := hdist_le_dispRadius_of_dist_eq_len hp hp1 hd hz hJ hzJ
  have h2 := motion hα hj (dispRadius_nonneg pstar) hq.le hpass hz.1 h1
  have h3 := hdist_nonneg (bwd α N j z) (bwd α N j J.center)
  have h4 := hdist_triangle huJ hu0 huz
  rw [hdist_comm (fwd α j J.center) (fwd α j z), hdist_comm (fwd α j z) (fwd α j J₀.center)] at h4
  have h5 := two_harnackConst_mul_Psi_le hp hc hσ hqε
  have h6 : dispCc cstar * Psi σ ≤ cstar / 2 * Psi σ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Psi_nonneg hσ.le)
  exact dd_ge_of_hdist_ge hu0 huz (dispCc_pos hc) (dispCc_le_one cstar) hσ.le (by linarith)

/-- `𝗵_𝒥 - η - (C/σ) 𝖡` is harmonic in a neighbourhood of the closure of `Ω`. -/
theorem harmonicOnNhd_dispFn (hj : j ≤ N) (hp : 0 < pstar) (q σ cstar : ℝ) (𝒥 : Finset Arc)
    (J₀ : Arc) : HarmonicOnNhd (dispFn α N j q σ pstar cstar 𝒥 J₀)
      (closure (dispRegion 𝒥 (dispEta pstar))) := by
  intro z hz
  have hcl := closure_dispRegion_subset 𝒥 (dispEta_pos hp) hz
  have h1 : HarmonicAt (hker 𝒥) z := harmonicAt_hker fun J _ => ne_mid_of_norm_lt_one hcl.1 J
  have h2 : HarmonicAt (motionFn α N j q J₀) z :=
    harmonicOnNhd_motionFn hα hj q J₀ z (mem_ball_zero_iff.mpr hcl.1)
  exact (h1.sub (harmonicAt_const _)).sub (h2.const_smul (c := dispK cstar / σ))

/-- `𝗵_𝒥 ≤ η + (C/σ) 𝖡` on the boundary of `Ω`. -/
theorem dispFn_frontier_le (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar)
    (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hfar : ∀ J ∈ 𝒥, cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center))
    (hz : z ∈ frontier (dispRegion 𝒥 (dispEta pstar))) :
    dispFn α N j q σ pstar cstar 𝒥 J₀ z ≤ 0 := by
  have hpi := Real.pi_pos
  have hη := dispEta_pos hp
  have hK := dispK_pos hc
  have hcc := dispCc_pos hc
  obtain ⟨hcl, hcase⟩ := frontier_dispRegion_subset 𝒥 hη hz
  have hB := dd_le_motionFn_of_Dmis_le hα (J₀ := J₀) hcl.1.le
    (Dmis_le_of_mem_dispRegionCl hp hp1 hd hle hpass hcl)
  have hdd0 := dd_nonneg (norm_fwd_lt_one hα j J₀.norm_center_lt_one.le)
    (norm_fwd_lt_one hα j hcl.1.le)
  have hKσ : 0 ≤ dispK cstar / σ := by positivity
  rw [dispFn_apply]
  rcases hcase with h | ⟨J, hJ, hzJ⟩
  · rw [h]
    have := mul_nonneg hKσ (hdd0.trans hB)
    linarith
  · have h1 := hker_le_of_dist_eq_len hd hcl hJ hzJ
    have h2 := sq_mul_le_dd_of_dist_eq_len hα hj hp hp1 hc hσ hq hqε hd hcl hJ hzJ
      (hpass J hJ J le_rfl (hle J hJ)) (hfar J hJ)
    have h3 : dispK cstar / σ * (dispCc cstar ^ 2 * σ) = 8 * (1 + Real.pi) := by
      rw [dispK]
      field_simp
    have h4 := mul_le_mul_of_nonneg_left (h2.trans hB) hKσ
    linarith

/-- The maximum principle: `𝗵_𝒥(z_{J₀}) ≤ η + C ε₀`. -/
theorem hker_center_le (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar)
    (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hfar : ∀ J ∈ 𝒥, cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)) :
    hker 𝒥 J₀.center ≤ dispEta pstar + dispK cstar * dispEps pstar cstar := by
  have hK := dispK_pos hc
  have hε := dispEps_pos hp hc
  by_cases h : dispEta pstar < hker 𝒥 J₀.center
  · have hlt : ∀ J ∈ 𝒥, 2 * J.len ≤ J₀.len := fun J hJ => by
      refine Arc.two_mul_len_le_of_lt (lt_of_le_of_ne (hle J hJ) fun hJJ => ?_)
      have h1 := hfar J hJ
      rw [hJJ, hdist_self] at h1
      nlinarith [Psi_pos hσ]
    have h1 := harmonic_le_of_frontier_le (isOpen_dispRegion 𝒥 _) (isBounded_dispRegion 𝒥 _)
      (harmonicOnNhd_dispFn hα hj hp q σ cstar 𝒥 J₀)
      (fun z hz => dispFn_frontier_le hα hj hp hp1 hc hσ hq hqε hd hle hpass hfar hz)
      J₀.center (center_mem_dispRegion hlt h)
    rw [dispFn_apply] at h1
    have h2 := motionFn_center_le hα hj q J₀
    have h3 : dispK cstar / σ * motionFn α N j q J₀ J₀.center ≤
        dispK cstar * dispEps pstar cstar :=
      calc dispK cstar / σ * motionFn α N j q J₀ J₀.center
          ≤ dispK cstar / σ * (dispEps pstar cstar * σ) :=
            mul_le_mul_of_nonneg_left (h2.trans hqε) (by positivity)
        _ = dispK cstar * dispEps pstar cstar := by field_simp
    linarith
  · have := mul_pos hK hε
    linarith [not_lt.mp h]

/-- Lemma 8.1 for a pairwise disjoint family: if the cut `j` passes the test of cost `q ≤ ε₀ σ`
along the chains from `J₀` to the arcs of `𝒥` and `u_j` moves by at least `c_* Ψ(σ)` between
`z_{J₀}` and each `z_J`, then the total length of `𝒥` is at most `p_* |J₀|`. -/
theorem sum_len_le_of_passing (hj : j ≤ N) (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar)
    (hσ : 0 < σ) (hq : 0 < q) (hqε : q ≤ dispEps pstar cstar * σ)
    (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) (hle : ∀ J ∈ 𝒥, J ≤ J₀)
    (hpass : ∀ J ∈ 𝒥, ∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K)
    (hfar : ∀ J ∈ 𝒥, cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)) :
    ∑ J ∈ 𝒥, J.len ≤ pstar * J₀.len := by
  have hpi := Real.pi_pos
  have hK := dispK_pos hc
  have hy0 := J₀.len_pos
  have h1 := hker_center_le hα hj hp hp1 hc hσ hq hqε hd hle hpass hfar
  have h2 : dispEps pstar cstar * (2 * (1 + Real.pi) ^ 2 * dispK cstar) ≤ pstar := by
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have h3 := sq_mul_dispEta pstar
  calc ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi) ^ 2 * J₀.len * hker 𝒥 J₀.center :=
        sum_len_le_hker_center hle
    _ ≤ (1 + Real.pi) ^ 2 * J₀.len * (dispEta pstar + dispK cstar * dispEps pstar cstar) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = J₀.len * ((1 + Real.pi) ^ 2 * dispEta pstar +
          dispEps pstar cstar * (2 * (1 + Real.pi) ^ 2 * dispK cstar) / 2) := by ring
    _ ≤ J₀.len * pstar := mul_le_mul_of_nonneg_left (by linarith) hy0.le
    _ = pstar * J₀.len := mul_comm _ _

end

/-- **Lemma 8.1** (displacement on passing chains). For `0 < p_* < 1` and `c_* > 0` there is
`ε₀ ∈ (0,1]` such that the displacement bound holds with the radius `ϱ = dispRadius p_* ≥ ϱ₀`,
which depends only on `p_*`. -/
theorem displacement {pstar cstar : ℝ} (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ DisplacementBound pstar cstar (dispRadius pstar) ε₀ := by
  refine ⟨dispEps pstar cstar, dispEps_pos hp hc, dispEps_le_one _ _, ?_⟩
  intro α N j hα hj σ q hσ hq hqε J₀ 𝒯 h𝒯
  classical
  let G : Finset Arc := 𝒯.filter fun J =>
    (∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K) ∧
      cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)
  have hG : ∀ J, J ∈ G ↔ J ∈ 𝒯 ∧
      (∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K) ∧
      cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center) := fun J => Finset.mem_filter
  have hmax : ∀ J ∈ maxArcs G, J ∈ 𝒯 ∧
      (∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K) ∧
      cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center) :=
    fun J hJ => (hG J).mp (maxArcs_subset G hJ)
  have hd := pairwiseDisjoint_maxArcs G
  have hsum := sum_len_le_of_passing hα hj hp hp1 hc hσ hq hqε hd
    (fun J hJ => h𝒯 J (hmax J hJ).1) (fun J hJ => (hmax J hJ).2.1) (fun J hJ => (hmax J hJ).2.2)
  have hsub : (⋃ J ∈ {J : Arc | J ∈ 𝒯 ∧
      (∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K) ∧
      cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)}, J.set) ⊆
      ⋃ J ∈ maxArcs G, J.set := by
    refine Set.iUnion₂_subset fun J hJ => ?_
    obtain ⟨K, hK, hJK⟩ := exists_le_mem_maxArcs ((hG J).mpr hJ)
    exact Set.subset_iUnion₂_of_subset K hK (Arc.set_subset_of_le hJK)
  calc mT (⋃ J ∈ {J : Arc | J ∈ 𝒯 ∧
        (∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N (dispRadius pstar) q j K) ∧
        cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)}, J.set)
      ≤ mT (⋃ J ∈ maxArcs G, J.set) := measure_mono hsub
    _ = ENNReal.ofReal (∑ J ∈ maxArcs G, J.len) := Arc.measure_biUnion_set hd
    _ ≤ ENNReal.ofReal (pstar * J₀.len) := ENNReal.ofReal_le_ofReal hsum

end StrongCarleson
