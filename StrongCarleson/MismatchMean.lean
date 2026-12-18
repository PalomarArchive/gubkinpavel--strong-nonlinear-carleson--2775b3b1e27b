module

public import StrongCarleson.MismatchBounds

/-!
# Mean value inequalities for the committed and the revealed entropy

Lemma 4.1 of the manuscript, formula (4.3), in the form of mean value inequalities with
Poisson weights: `F_j` is superharmonic (`superMean_Ffun`) and `R_j` is subharmonic
(`subMean_Rfun`). Instead of computing the Laplacian we write

`F_j = h_j - ‖Υ(u_j)‖²`, `R_j = g - h_{[j,N)} + ‖Υ(-conj s_j)‖²`

in the closed disk; the heights are harmonic, and the squared norm of an `ℓ²`-valued function
with harmonic coordinates satisfies the sub-mean value inequality by Jensen's inequality. The
same argument gives the sub-mean value inequality for the mismatch `𝒟_j = ‖𝖴_j‖²`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric InnerProductSpace

namespace StrongCarleson

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem Ffun_eq_sub_norm_sq (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Ffun α j z = hfwd α j z - ‖Ups (fwd α j z)‖ ^ 2 := by
  rw [Ffun, norm_Ups_fwd_sq hα j hz]

theorem Rfun_eq_add_norm_sq (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Rfun α N j z = gfun α N z - hbwd α N j z + ‖Ups (-conj (bwd α N j z))‖ ^ 2 := by
  rw [Rfun, norm_Ups_neg_conj_bwd_sq hα N j hz]

/-- `F_j` is continuous on the closed disk. -/
theorem continuousOn_Ffun (j : ℕ) : ContinuousOn (Ffun α j) (closedBall 0 1) :=
  ((harmonicOnNhd_hfwd hα j).continuousOn.sub ((continuousOn_Ups_fwd hα j).norm.pow 2)).congr
    fun _ hz => Ffun_eq_sub_norm_sq hα j (mem_closedBall_zero_iff.mp hz)

/-- `R_j` is continuous on the closed disk. -/
theorem continuousOn_Rfun (N j : ℕ) : ContinuousOn (Rfun α N j) (closedBall 0 1) :=
  (((continuousOn_gfun hα N).sub (harmonicOnNhd_hbwd hα N j).continuousOn).add
    ((continuousOn_Ups_neg_conj_bwd hα N j).norm.pow 2)).congr
    fun _ hz => Rfun_eq_add_norm_sq hα N j (mem_closedBall_zero_iff.mp hz)

/-- `𝒟_j` is continuous on the closed disk. -/
theorem continuousOn_Dmis (N j : ℕ) : ContinuousOn (Dmis α N j) (closedBall 0 1) :=
  (continuousOn_Rfun hα N j).sub (continuousOn_Ffun hα j)

/-- The super-mean value inequality for `F_j` on the circles `|z| = r ≤ 1`, stated for
`-F_j`. -/
theorem neg_Ffun_le_circleAverage (j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ} (hw : ‖w‖ < r) :
    -Ffun α j w ≤ Real.circleAverage (poissonKernel 0 w • fun z => -Ffun α j z) 0 r := by
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  have h := norm_sq_sub_le_circleAverage_of_coord (continuousOn_Ups_fwd hα j)
    (harmonicOnNhd_Ups_fwd_apply hα j) (harmonicOnNhd_hfwd hα j) hr hw
  have he : Set.EqOn (poissonKernel 0 w • fun z => -Ffun α j z)
      (poissonKernel 0 w • fun z => ‖Ups (fwd α j z)‖ ^ 2 - hfwd α j z) (sphere 0 |r|) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
      exact hz.le.trans hr
    simp only [Pi.smul_apply', Ffun_eq_sub_norm_sq hα j hz1, neg_sub]
  rw [Real.circleAverage_congr_sphere he, Ffun_eq_sub_norm_sq hα j (hw.le.trans hr), neg_sub]
  exact h

/-- Lemma 4.1, formula (4.3): `F_j` satisfies the super-mean value inequality. -/
theorem superMean_Ffun (j : ℕ) : SuperMean (Ffun α j) := fun _ _ hr hw =>
  neg_Ffun_le_circleAverage hα j hr.le hw

/-- The sub-mean value inequality for `R_j` on the circles `|z| = r ≤ 1`. -/
theorem Rfun_le_circleAverage (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ} (hw : ‖w‖ < r) :
    Rfun α N j w ≤ Real.circleAverage (poissonKernel 0 w • Rfun α N j) 0 r := by
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  have h := norm_sq_sub_le_circleAverage_of_coord (continuousOn_Ups_neg_conj_bwd hα N j)
    (harmonicOnNhd_Ups_neg_conj_bwd_apply hα N j)
    ((harmonicOnNhd_hbwd hα N j).sub (harmonicOnNhd_hfwd hα N)) hr hw
  have he : Set.EqOn (poissonKernel 0 w • Rfun α N j)
      (poissonKernel 0 w • fun z => ‖Ups (-conj (bwd α N j z))‖ ^ 2 -
        (hbwd α N j - hfwd α N) z) (sphere 0 |r|) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
      exact hz.le.trans hr
    simp only [Pi.smul_apply', Rfun_eq_add_norm_sq hα N j hz1, Pi.sub_apply, gfun]
    ring_nf
  rw [Real.circleAverage_congr_sphere he, Rfun_eq_add_norm_sq hα N j (hw.le.trans hr)]
  simp only [Pi.sub_apply, gfun] at h ⊢
  linarith

/-- Lemma 4.1, formula (4.3): `R_j` satisfies the sub-mean value inequality. -/
theorem subMean_Rfun (N j : ℕ) : SubMean (Rfun α N j) := fun _ _ hr hw =>
  Rfun_le_circleAverage hα N j hr.le hw

/-- The sub-mean value inequality for the mismatch `𝒟_j = ‖𝖴_j‖²` on the circles
`|z| = r ≤ 1`. -/
theorem Dmis_le_circleAverage {N j : ℕ} (hj : j ≤ N) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) :
    Dmis α N j w ≤ Real.circleAverage (poissonKernel 0 w • Dmis α N j) 0 r := by
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  have h := norm_sq_le_circleAverage_of_coord (continuousOn_Umis hα N j)
    (harmonicOnNhd_Umis_apply hα N j) hr hw
  have he : Set.EqOn (poissonKernel 0 w • Dmis α N j)
      (poissonKernel 0 w • fun z => ‖Umis α N j z‖ ^ 2) (sphere 0 |r|) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hz
      exact hz.le.trans hr
    simp only [Pi.smul_apply', norm_Umis_sq hα hj hz1]
  rw [Real.circleAverage_congr_sphere he, ← norm_Umis_sq hα hj (hw.le.trans hr)]
  exact h

/-- The mismatch `𝒟_j` satisfies the sub-mean value inequality. -/
theorem subMean_Dmis {N j : ℕ} (hj : j ≤ N) : SubMean (Dmis α N j) := fun _ _ hr hw =>
  Dmis_le_circleAverage hα hj hr.le hw

end

end StrongCarleson
