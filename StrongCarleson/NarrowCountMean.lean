module

public import StrongCarleson.MismatchMean
public import StrongCarleson.EntropyHarmonic
public import StrongCarleson.PoissonCircleHarnack
public import StrongCarleson.PackingGain

/-!
# One observation of the Poisson chain: mean value identities

Section 10.2 of the manuscript, the paragraph "One observation" in the proof of Lemma 10.2.
For a response `v` (`u_j` or `s_j`) and a point `z` inside the circle `|ξ| = r ≤ 1` put
`𝔭 = v(z)`. The function `d(v) - d(𝔭, v)` is harmonic, so the gain of the Poisson average of
`d(v)` at `z` equals the Poisson average of `d(𝔭, v)`:

* `Ffun_sub_circleAverage_eq`: `F_j(z) - ∫ F_j dω_z = ∫ d(u_j(z), u_j) dω_z`;
* `circleAverage_sub_Rfun_eq`: `∫ R_j dω_z - R_j(z) = ∫ d(s_j(z), s_j) dω_z`.

The function `d(𝔭, v)` is nonnegative and satisfies the sub-mean value inequality; Harnack's
inequality for the Poisson kernels with poles `z / r` and `w / r` then gives

* `exp_neg_mul_dd_le_Ffun_sub`, `exp_neg_mul_dd_le_sub_Rfun`:
  the gain is at least `e^{-2β(z/r, w/r)} d(v(z), v(w))` for every pole `w` inside the circle.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric InnerProductSpace

namespace StrongCarleson

/-! ### Poisson averages on a circle -/

/-- Harnack's inequality for the Poisson averages of a nonnegative function on the circle
`|ξ| = r` with two poles inside the circle. -/
theorem exp_neg_mul_circleAverage_le {D : ℂ → ℝ} {r : ℝ} (hr : r ≤ 1)
    (hD0 : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → 0 ≤ D ξ) {z w : ℂ} (hz : ‖z‖ < r) (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) *
        Real.circleAverage (poissonKernel 0 w • D) 0 r ≤
      Real.circleAverage (poissonKernel 0 z • D) 0 r := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  rw [circleAverage_poissonKernel_smul hr0, circleAverage_poissonKernel_smul hr0]
  refine exp_neg_mul_poissonInt_le (norm_div_ofReal_lt_one hz) (norm_div_ofReal_lt_one hw)
    (Filter.Eventually.of_forall fun x => hD0 _ ?_)
  rw [norm_mul_circ, abs_of_pos hr0]
  exact hr

/-- The Poisson average of `H - D` with `H` harmonic. -/
theorem circleAverage_poissonKernel_smul_harmonic_sub {H D Φ : ℂ → ℝ}
    (hH : HarmonicOnNhd H (closedBall 0 1)) (hD : ContinuousOn D (closedBall 0 1))
    (hΦ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → Φ ξ = H ξ - D ξ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Real.circleAverage (poissonKernel 0 z • Φ) 0 r =
      H z - Real.circleAverage (poissonKernel 0 z • D) 0 r := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have h2 := (hH.mono (closedBall_subset_closedBall hr)).circleAverage_poissonKernel_smul
    (show z ∈ ball (0 : ℂ) r by simpa using hz)
  have hci1 : CircleIntegrable (poissonKernel 0 z • H) 0 r :=
    circleIntegrable_poissonKernel_smul hH.continuousOn hr hz
  have hci2 : CircleIntegrable (poissonKernel 0 z • D) 0 r :=
    circleIntegrable_poissonKernel_smul hD hr hz
  have he : Set.EqOn (poissonKernel 0 z • Φ)
      (poissonKernel 0 z • H - poissonKernel 0 z • D) (sphere 0 |r|) := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ ≤ 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hξ
      exact hξ.le.trans hr
    simp only [Pi.smul_apply', Pi.sub_apply, hΦ ξ hξ1, smul_eq_mul, mul_sub, Pi.mul_apply]
  rw [Real.circleAverage_congr_sphere he, Real.circleAverage_sub hci1 hci2, h2]

/-- The Poisson average of `H + D` with `H` harmonic. -/
theorem circleAverage_poissonKernel_smul_harmonic_add {H D Φ : ℂ → ℝ}
    (hH : HarmonicOnNhd H (closedBall 0 1)) (hD : ContinuousOn D (closedBall 0 1))
    (hΦ : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → Φ ξ = H ξ + D ξ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Real.circleAverage (poissonKernel 0 z • Φ) 0 r =
      H z + Real.circleAverage (poissonKernel 0 z • D) 0 r := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have h2 := (hH.mono (closedBall_subset_closedBall hr)).circleAverage_poissonKernel_smul
    (show z ∈ ball (0 : ℂ) r by simpa using hz)
  have hci1 : CircleIntegrable (poissonKernel 0 z • H) 0 r :=
    circleIntegrable_poissonKernel_smul hH.continuousOn hr hz
  have hci2 : CircleIntegrable (poissonKernel 0 z • D) 0 r :=
    circleIntegrable_poissonKernel_smul hD hr hz
  have he : Set.EqOn (poissonKernel 0 z • Φ)
      (poissonKernel 0 z • H + poissonKernel 0 z • D) (sphere 0 |r|) := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ ≤ 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hξ
      exact hξ.le.trans hr
    simp only [Pi.smul_apply', Pi.add_apply, hΦ ξ hξ1, smul_eq_mul, mul_add, Pi.mul_apply]
  rw [Real.circleAverage_congr_sphere he, Real.circleAverage_add hci1 hci2, h2]

/-- A nonnegative function of the form `‖V‖² - h`, with `V` an `ℓ²`-valued function with
harmonic coordinates and `h` harmonic: its Poisson average with pole `z` dominates its value
at any other pole `w` inside the circle, up to the Harnack factor. -/
theorem exp_neg_mul_le_circleAverage_of_coord {V : ℂ → L2}
    (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {h : ℂ → ℝ}
    (hharm : HarmonicOnNhd h (closedBall 0 1)) {D : ℂ → ℝ}
    (hD : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → D ξ = ‖V ξ‖ ^ 2 - h ξ) (hD0 : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → 0 ≤ D ξ)
    {r : ℝ} (hr : r ≤ 1) {z w : ℂ} (hz : ‖z‖ < r) (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) * D w ≤
      Real.circleAverage (poissonKernel 0 z • D) 0 r := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  have h1 := norm_sq_sub_le_circleAverage_of_coord hc hh hharm hr hw
  have he : Set.EqOn (poissonKernel 0 w • D)
      (poissonKernel 0 w • fun ξ => ‖V ξ‖ ^ 2 - h ξ) (sphere 0 |r|) := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ ≤ 1 := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0] at hξ
      exact hξ.le.trans hr
    simp only [Pi.smul_apply', hD ξ hξ1]
  rw [← Real.circleAverage_congr_sphere he, ← hD w (hw.le.trans hr)] at h1
  exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans
    (exp_neg_mul_circleAverage_le hr hD0 hz hw)

/-- Continuity of a function of the form `‖V‖² - h` on the closed disk. -/
theorem continuousOn_of_eq_norm_sq_sub {V : ℂ → L2} (hc : ContinuousOn V (closedBall 0 1))
    {h : ℂ → ℝ} (hharm : HarmonicOnNhd h (closedBall 0 1)) {D : ℂ → ℝ}
    (hD : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → D ξ = ‖V ξ‖ ^ 2 - h ξ) : ContinuousOn D (closedBall 0 1) :=
  ((hc.norm.pow 2).sub hharm.continuousOn).congr fun ξ hξ =>
    hD ξ (mem_closedBall_zero_iff.mp hξ)

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-! ### The forward response -/

/-- `d(u_j) - d(𝔭, u_j)` is harmonic in a neighbourhood of the closed disk. -/
theorem harmonicOnNhd_dH_sub_dd_fwd (j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    HarmonicOnNhd (fun ξ => dH (fwd α j ξ) - dd 𝔭 (fwd α j ξ)) (closedBall 0 1) := by
  intro ξ hξ
  have hξ1 : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp hξ
  have h := (harmonicAt_dd_sub_dH (analyticAt_fwd hα j hξ1) (norm_fwd_lt_one hα j hξ1) h𝔭).neg
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => ?_)).mp h
  simp only [Pi.neg_apply, neg_sub]

/-- `d(𝔭, u_j) = ‖Υ(u_j)‖² - (d(u_j) - d(𝔭, u_j))` in the closed disk. -/
theorem dd_fwd_eq (j : ℕ) (𝔭 : ℂ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    dd 𝔭 (fwd α j ξ) =
      ‖Ups (fwd α j ξ)‖ ^ 2 - (dH (fwd α j ξ) - dd 𝔭 (fwd α j ξ)) := by
  rw [norm_Ups_fwd_sq hα j hξ]
  ring

/-- `ξ ↦ d(𝔭, u_j(ξ))` is continuous on the closed disk. -/
theorem continuousOn_dd_fwd (j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    ContinuousOn (fun ξ => dd 𝔭 (fwd α j ξ)) (closedBall 0 1) :=
  continuousOn_of_eq_norm_sq_sub (continuousOn_Ups_fwd hα j)
    (harmonicOnNhd_dH_sub_dd_fwd hα j h𝔭) fun _ hξ => dd_fwd_eq hα j 𝔭 hξ

/-- The gain of `-F_j` in one step with pole `z` is the Poisson average of
`d(u_j(z), u_j)`. -/
theorem Ffun_sub_circleAverage_eq (j : ℕ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r =
      Real.circleAverage (poissonKernel 0 z • fun ξ => dd (fwd α j z) (fwd α j ξ)) 0 r := by
  have hz1 : ‖z‖ ≤ 1 := hz.le.trans hr
  have h𝔭 := norm_fwd_lt_one hα j hz1
  have hH : HarmonicOnNhd (fun ξ => hfwd α j ξ -
      (dH (fwd α j ξ) - dd (fwd α j z) (fwd α j ξ))) (closedBall 0 1) :=
    (harmonicOnNhd_hfwd hα j).sub (harmonicOnNhd_dH_sub_dd_fwd hα j h𝔭)
  rw [circleAverage_poissonKernel_smul_harmonic_sub hH (continuousOn_dd_fwd hα j h𝔭)
    (fun ξ _ => by simp only [Ffun]; ring) hr hz, Ffun, dd_self]
  ring

/-- Formula (10.3) for the forward response, before the choice of the pole: the gain of
`-F_j` in one step with pole `z` is at least `e^{-2β(z/r, w/r)} d(u_j(z), u_j(w))`. -/
theorem exp_neg_mul_dd_le_Ffun_sub (j : ℕ) {r : ℝ} (hr : r ≤ 1) {z w : ℂ} (hz : ‖z‖ < r)
    (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) * dd (fwd α j z) (fwd α j w) ≤
      Ffun α j z - Real.circleAverage (poissonKernel 0 z • Ffun α j) 0 r := by
  have h𝔭 := norm_fwd_lt_one hα j (hz.le.trans hr)
  rw [Ffun_sub_circleAverage_eq hα j hr hz]
  exact exp_neg_mul_le_circleAverage_of_coord (continuousOn_Ups_fwd hα j)
    (harmonicOnNhd_Ups_fwd_apply hα j) (harmonicOnNhd_dH_sub_dd_fwd hα j h𝔭)
    (D := fun ξ => dd (fwd α j z) (fwd α j ξ)) (fun _ hξ => dd_fwd_eq hα j _ hξ)
    (fun _ hξ => dd_nonneg h𝔭 (norm_fwd_lt_one hα j hξ)) hr hz hw

/-! ### The backward response -/

/-- `d(s_j) - d(𝔭, s_j)` is harmonic in a neighbourhood of the closed disk. -/
theorem harmonicOnNhd_dH_sub_dd_bwd (N j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    HarmonicOnNhd (fun ξ => dH (bwd α N j ξ) - dd 𝔭 (bwd α N j ξ)) (closedBall 0 1) := by
  intro ξ hξ
  have hξ1 : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp hξ
  have h := (harmonicAt_dd_sub_dH (analyticAt_bwd hα N j hξ1) (norm_bwd_lt_one hα N j hξ1)
    h𝔭).neg
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => ?_)).mp h
  simp only [Pi.neg_apply, neg_sub]

/-- `d(𝔭, s_j) = ‖Υ(-conj s_j)‖² - (d(s_j) - d(𝔭, s_j))` in the closed disk. -/
theorem dd_bwd_eq (N j : ℕ) (𝔭 : ℂ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    dd 𝔭 (bwd α N j ξ) =
      ‖Ups (-conj (bwd α N j ξ))‖ ^ 2 - (dH (bwd α N j ξ) - dd 𝔭 (bwd α N j ξ)) := by
  rw [norm_Ups_neg_conj_bwd_sq hα N j hξ]
  ring

/-- `ξ ↦ d(𝔭, s_j(ξ))` is continuous on the closed disk. -/
theorem continuousOn_dd_bwd (N j : ℕ) {𝔭 : ℂ} (h𝔭 : ‖𝔭‖ < 1) :
    ContinuousOn (fun ξ => dd 𝔭 (bwd α N j ξ)) (closedBall 0 1) :=
  continuousOn_of_eq_norm_sq_sub (continuousOn_Ups_neg_conj_bwd hα N j)
    (harmonicOnNhd_dH_sub_dd_bwd hα N j h𝔭) fun _ hξ => dd_bwd_eq hα N j 𝔭 hξ

/-- The gain of `R_j` in one step with pole `z` is the Poisson average of
`d(s_j(z), s_j)`. -/
theorem circleAverage_sub_Rfun_eq (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z =
      Real.circleAverage
        (poissonKernel 0 z • fun ξ => dd (bwd α N j z) (bwd α N j ξ)) 0 r := by
  have hz1 : ‖z‖ ≤ 1 := hz.le.trans hr
  have h𝔭 := norm_bwd_lt_one hα N j hz1
  have hH : HarmonicOnNhd (fun ξ => hfwd α N ξ - hbwd α N j ξ +
      (dH (bwd α N j ξ) - dd (bwd α N j z) (bwd α N j ξ))) (closedBall 0 1) :=
    ((harmonicOnNhd_hfwd hα N).sub (harmonicOnNhd_hbwd hα N j)).add
      (harmonicOnNhd_dH_sub_dd_bwd hα N j h𝔭)
  rw [circleAverage_poissonKernel_smul_harmonic_add hH (continuousOn_dd_bwd hα N j h𝔭)
    (fun ξ _ => by simp only [Rfun, gfun]; ring) hr hz, Rfun, gfun, dd_self]
  ring

/-- Formula (10.3) for the backward response, before the choice of the pole: the gain of
`R_j` in one step with pole `z` is at least `e^{-2β(z/r, w/r)} d(s_j(z), s_j(w))`. -/
theorem exp_neg_mul_dd_le_sub_Rfun (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {z w : ℂ} (hz : ‖z‖ < r)
    (hw : ‖w‖ < r) :
    Real.exp (-(2 * hdist (z / r) (w / r))) * dd (bwd α N j z) (bwd α N j w) ≤
      Real.circleAverage (poissonKernel 0 z • Rfun α N j) 0 r - Rfun α N j z := by
  have h𝔭 := norm_bwd_lt_one hα N j (hz.le.trans hr)
  rw [circleAverage_sub_Rfun_eq hα N j hr hz]
  exact exp_neg_mul_le_circleAverage_of_coord (continuousOn_Ups_neg_conj_bwd hα N j)
    (harmonicOnNhd_Ups_neg_conj_bwd_apply hα N j) (harmonicOnNhd_dH_sub_dd_bwd hα N j h𝔭)
    (D := fun ξ => dd (bwd α N j z) (bwd α N j ξ)) (fun _ hξ => dd_bwd_eq hα N j _ hξ)
    (fun _ hξ => dd_nonneg h𝔭 (norm_bwd_lt_one hα N j hξ)) hr hz hw

end

end StrongCarleson
