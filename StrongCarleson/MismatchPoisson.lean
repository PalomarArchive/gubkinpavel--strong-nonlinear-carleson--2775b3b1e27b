module

public import StrongCarleson.MismatchDefs
public import StrongCarleson.PoissonCircleJensen

/-!
# The Poisson formula for the mismatch vector

Lemma 4.8 (i) of the manuscript. An `ℓ²`-valued function that is continuous on the closed
unit disk and whose coordinates are harmonic in a neighbourhood of it satisfies the Poisson
formula on every circle `|z| = r ≤ 1` (`circleAverage_poissonKernel_smul_of_coord`), and the
square of its norm satisfies the sub-mean value inequality
(`norm_sq_le_circleAverage_of_coord`). This applies to `Υ ∘ u_j` (analytic coordinates), to
`z ↦ Υ(-conj s_j(z))` (anti-analytic coordinates) and to their difference `𝖴_j`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric InnerProductSpace

namespace StrongCarleson

/-! ### `ℓ²`-valued functions with harmonic coordinates -/

/-- The Poisson kernel times a function continuous on the closed unit disk is integrable on
every circle `|z| = r ≤ 1` that has the pole inside. -/
theorem circleIntegrable_poissonKernel_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContinuousOn f (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : CircleIntegrable (poissonKernel 0 w • f) 0 r := by
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  refine ContinuousOn.circleIntegrable' (ContinuousOn.smul ?_ ?_)
  · refine continuousOn_poissonKernel_sphere fun h => ?_
    rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at h
    exact hw.ne h
  · rw [abs_of_pos hr0]
    exact hf.mono (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr))

/-- The Poisson formula for an `ℓ²`-valued function that is continuous on the closed disk
and has harmonic coordinates: the equality is checked coordinatewise. -/
theorem circleAverage_poissonKernel_smul_of_coord {V : ℂ → L2}
    (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • V) 0 r = V w := by
  have hci := circleIntegrable_poissonKernel_smul hc hr hw
  refine lp.ext (funext fun l => ?_)
  have hL := (lp.evalCLM ℝ (fun _ : ℕ => ℂ) 2 l).circleAverage_comp_comm hci
  have he : (lp.evalCLM ℝ (fun _ : ℕ => ℂ) 2 l) ∘ (poissonKernel 0 w • V) =
      poissonKernel 0 w • fun z => V z l := by
    ext z
    rfl
  change lp.evalCLM ℝ (fun _ : ℕ => ℂ) 2 l (Real.circleAverage (poissonKernel 0 w • V) 0 r) = V w l
  rw [← hL, he]
  exact circleAverage_poissonKernel_smul_of_harmonicOnNhd
    ((hh l).mono (closedBall_subset_closedBall hr)) (by simpa using hw)

/-- The Poisson formula in terms of the boundary values on the unit circle. -/
theorem poissonInt_of_coord {V : ℂ → L2} (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => V (circ x)) w = V w := by
  rw [← circleAverage_poissonKernel_smul_one]
  exact circleAverage_poissonKernel_smul_of_coord hc hh le_rfl hw

/-- The squared norm of an `ℓ²`-valued function with harmonic coordinates satisfies the
sub-mean value inequality with Poisson weights (Jensen's inequality). -/
theorem norm_sq_le_circleAverage_of_coord {V : ℂ → L2} (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) :
    ‖V w‖ ^ 2 ≤ Real.circleAverage (poissonKernel 0 w • fun z => ‖V z‖ ^ 2) 0 r := by
  have hr0 : 0 < r := (norm_nonneg w).trans_lt hw
  have h1 := circleAverage_poissonKernel_smul_of_coord hc hh hr hw
  rw [circleAverage_poissonKernel_smul hr0] at h1 ⊢
  rw [← h1]
  have hwr : ‖w / (r : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
    exact hw
  have hcont : Continuous fun x : UnitAddCircle => V (r * circ x) :=
    hc.comp_continuous (continuous_const.mul continuous_circ) fun x => by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, norm_circ, mul_one,
        Real.norm_of_nonneg hr0.le]
      exact hr
  exact norm_poissonInt_sq_le hwr
    (hcont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- A harmonic function minus the squared norm of an `ℓ²`-valued function with harmonic
coordinates: the sub-mean value inequality for `‖V‖² - h`. -/
theorem norm_sq_sub_le_circleAverage_of_coord {V : ℂ → L2}
    (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {h : ℂ → ℝ}
    (hharm : HarmonicOnNhd h (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ} (hw : ‖w‖ < r) :
    ‖V w‖ ^ 2 - h w ≤
      Real.circleAverage (poissonKernel 0 w • fun z => ‖V z‖ ^ 2 - h z) 0 r := by
  have h1 := norm_sq_le_circleAverage_of_coord hc hh hr hw
  have h2 := (hharm.mono (closedBall_subset_closedBall hr)).circleAverage_poissonKernel_smul
    (show w ∈ ball (0 : ℂ) r by simpa using hw)
  have hci1 : CircleIntegrable (poissonKernel 0 w • fun z => ‖V z‖ ^ 2) 0 r :=
    circleIntegrable_poissonKernel_smul (hc.norm.pow 2) hr hw
  have hci2 : CircleIntegrable (poissonKernel 0 w • h) 0 r :=
    circleIntegrable_poissonKernel_smul hharm.continuousOn hr hw
  have he : (poissonKernel 0 w • fun z => ‖V z‖ ^ 2 - h z) =
      (poissonKernel 0 w • fun z => ‖V z‖ ^ 2) - poissonKernel 0 w • h := by
    ext z
    simp [mul_sub]
  rw [he, Real.circleAverage_sub hci1 hci2, h2]
  linarith

/-! ### Coordinates of `Υ ∘ u` and of `Υ(-conj s)` -/

/-- The coordinates of `Υ(-conj v)` are the conjugates of the coordinates of `Υ(-v)`. -/
theorem Ups_neg_conj_apply (v : ℂ) (l : ℕ) : (Ups (-conj v)) l = conj ((Ups (-v)) l) := by
  by_cases hv : ‖v‖ < 1
  · rw [Ups_apply (by simpa using hv), Ups_apply (by simpa using hv)]
    simp [map_div₀, Complex.conj_ofReal]
  · rw [Ups_of_one_le (by simpa using not_lt.mp hv), Ups_of_one_le (by simpa using not_lt.mp hv)]
    simp

/-- `Υ ∘ u` is continuous where `u` is continuous with values in the disk. -/
theorem continuousOn_Ups_comp {u : ℂ → ℂ} {s : Set ℂ} (hu : ContinuousOn u s)
    (h1 : ∀ z ∈ s, ‖u z‖ < 1) : ContinuousOn (fun z => Ups (u z)) s :=
  continuousOn_Ups.comp hu fun z hz => by simpa using h1 z hz

/-- The coordinates of `Υ ∘ u` are harmonic where `u` is analytic with values in the disk. -/
theorem harmonicAt_Ups_comp_apply {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) (h1 : ‖u z‖ < 1)
    (l : ℕ) : HarmonicAt (fun w => (Ups (u w)) l) z :=
  ((analyticOnNhd_Ups_coord l (u z) (by simpa using h1)).comp hu).harmonicAt

/-- The coordinates of `z ↦ Υ(-conj s(z))` are harmonic (anti-analytic) where `s` is analytic
with values in the disk. -/
theorem harmonicAt_Ups_neg_conj_comp_apply {s : ℂ → ℂ} {z : ℂ} (hs : AnalyticAt ℂ s z)
    (h1 : ‖s z‖ < 1) (l : ℕ) : HarmonicAt (fun w => (Ups (-conj (s w))) l) z := by
  have h : AnalyticAt ℂ (fun w => (Ups (-(s w))) l) z :=
    AnalyticAt.comp (g := fun v => (Ups v) l) (f := fun w => -(s w))
      (analyticOnNhd_Ups_coord l (-(s z)) (by simpa using h1)) hs.neg
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => ?_)).mp h.harmonicAt_conj
  simp [Ups_neg_conj_apply]

variable {α : ℕ → ℂ}

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem continuousOn_Ups_fwd (j : ℕ) :
    ContinuousOn (fun z => Ups (fwd α j z)) (closedBall 0 1) :=
  continuousOn_Ups_comp (continuousOn_fwd hα j) fun _ hz =>
    norm_fwd_lt_one hα j (mem_closedBall_zero_iff.mp hz)

theorem continuousOn_Ups_neg_conj_bwd (N j : ℕ) :
    ContinuousOn (fun z => Ups (-conj (bwd α N j z))) (closedBall 0 1) :=
  continuousOn_Ups_comp (Complex.continuous_conj.comp_continuousOn (continuousOn_bwd hα N j)).neg
    fun _ hz => norm_neg_conj_bwd_lt_one hα N j (mem_closedBall_zero_iff.mp hz)

theorem harmonicOnNhd_Ups_fwd_apply (j l : ℕ) :
    HarmonicOnNhd (fun z => (Ups (fwd α j z)) l) (closedBall 0 1) := fun _ hz =>
  harmonicAt_Ups_comp_apply (analyticAt_fwd hα j (mem_closedBall_zero_iff.mp hz))
    (norm_fwd_lt_one hα j (mem_closedBall_zero_iff.mp hz)) l

theorem harmonicOnNhd_Ups_neg_conj_bwd_apply (N j l : ℕ) :
    HarmonicOnNhd (fun z => (Ups (-conj (bwd α N j z))) l) (closedBall 0 1) := fun _ hz =>
  harmonicAt_Ups_neg_conj_comp_apply (analyticAt_bwd hα N j (mem_closedBall_zero_iff.mp hz))
    (norm_bwd_lt_one hα N j (mem_closedBall_zero_iff.mp hz)) l

/-- Lemma 4.8 (i): the mismatch vector is continuous on the closed disk. -/
theorem continuousOn_Umis (N j : ℕ) : ContinuousOn (Umis α N j) (closedBall 0 1) :=
  (continuousOn_Ups_fwd hα j).sub (continuousOn_Ups_neg_conj_bwd hα N j)

/-- Lemma 4.8 (i): the coordinates of the mismatch vector are harmonic in a neighbourhood of
the closed disk. -/
theorem harmonicOnNhd_Umis_apply (N j l : ℕ) :
    HarmonicOnNhd (fun z => (Umis α N j z) l) (closedBall 0 1) :=
  (harmonicOnNhd_Ups_fwd_apply hα j l).sub (harmonicOnNhd_Ups_neg_conj_bwd_apply hα N j l)

/-- The Poisson formula for `Υ ∘ u_j` on the circles `|z| = r ≤ 1`. -/
theorem circleAverage_poissonKernel_smul_Ups_fwd (j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) :
    Real.circleAverage (poissonKernel 0 w • fun z => Ups (fwd α j z)) 0 r = Ups (fwd α j w) :=
  circleAverage_poissonKernel_smul_of_coord (continuousOn_Ups_fwd hα j)
    (harmonicOnNhd_Ups_fwd_apply hα j) hr hw

theorem poissonInt_Ups_fwd (j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => Ups (fwd α j (circ x))) w = Ups (fwd α j w) :=
  poissonInt_of_coord (continuousOn_Ups_fwd hα j) (harmonicOnNhd_Ups_fwd_apply hα j) hw

/-- The Poisson formula for `z ↦ Υ(-conj s_j(z))` on the circles `|z| = r ≤ 1`. -/
theorem circleAverage_poissonKernel_smul_Ups_neg_conj_bwd (N j : ℕ) {r : ℝ} (hr : r ≤ 1)
    {w : ℂ} (hw : ‖w‖ < r) :
    Real.circleAverage (poissonKernel 0 w • fun z => Ups (-conj (bwd α N j z))) 0 r =
      Ups (-conj (bwd α N j w)) :=
  circleAverage_poissonKernel_smul_of_coord (continuousOn_Ups_neg_conj_bwd hα N j)
    (harmonicOnNhd_Ups_neg_conj_bwd_apply hα N j) hr hw

theorem poissonInt_Ups_neg_conj_bwd (N j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => Ups (-conj (bwd α N j (circ x)))) w = Ups (-conj (bwd α N j w)) :=
  poissonInt_of_coord (continuousOn_Ups_neg_conj_bwd hα N j)
    (harmonicOnNhd_Ups_neg_conj_bwd_apply hα N j) hw

/-- Lemma 4.8 (i): the Poisson formula for the mismatch vector on the circles
`|z| = r ≤ 1`. -/
theorem circleAverage_poissonKernel_smul_Umis (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • Umis α N j) 0 r = Umis α N j w :=
  circleAverage_poissonKernel_smul_of_coord (continuousOn_Umis hα N j)
    (harmonicOnNhd_Umis_apply hα N j) hr hw

/-- Lemma 4.8 (i): the mismatch vector is the Poisson integral of its boundary values. -/
theorem poissonInt_Umis (N j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => Umis α N j (circ x)) w = Umis α N j w :=
  poissonInt_of_coord (continuousOn_Umis hα N j) (harmonicOnNhd_Umis_apply hα N j) hw

end

end StrongCarleson
