module

public import StrongCarleson.ProductMatrix
public import StrongCarleson.CircleBridge

/-!
# Analyticity of the responses, harmonicity of the heights, and the entropy identity

Section 3.2 of the manuscript: the responses and the transfer entries are analytic at every
point of the closed disk, the heights are harmonic there, `h_j(0)` is the partial entropy
(3.7), and the mean value theorem gives the Plancherel identity (1.5).
-/

@[expose] public section

noncomputable section

open ComplexConjugate MeasureTheory Metric InnerProductSpace

namespace StrongCarleson

variable {α : ℕ → ℂ}

theorem analyticAt_mob {a : ℂ} {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (h : 1 + conj a * f z ≠ 0) : AnalyticAt ℂ (fun w => mob a (f w)) z :=
  (hf.add analyticAt_const).div (analyticAt_const.add (analyticAt_const.mul hf)) h

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- The forward responses are analytic at every point of the closed disk. -/
theorem analyticAt_fwd (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (fwd α j) z := by
  induction j with
  | zero => exact analyticAt_const
  | succ j ih =>
    have h : 1 + conj (conj (α j)) * fwd α j z ≠ 0 := by
      simpa using one_add_mul_fwd_ne_zero hα j hz
    exact analyticAt_id.mul (analyticAt_mob ih h)

theorem analyticAt_sblock (j len : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (sblock α j len) z := by
  induction len generalizing j with
  | zero => exact analyticAt_const
  | succ len ih =>
    have h : 1 + conj (α j) * (z * sblock α (j + 1) len z) ≠ 0 := by
      refine one_add_conj_mul_ne_zero (hα j) ?_
      rw [norm_mul]
      calc ‖z‖ * ‖sblock α (j + 1) len z‖ ≤ 1 * 1 :=
        mul_le_mul hz (norm_sblock_lt_one hα _ _ hz).le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact analyticAt_mob (f := fun w => w * sblock α (j + 1) len w)
      (analyticAt_id.mul (ih (j + 1))) h

/-- The backward responses are analytic at every point of the closed disk. -/
theorem analyticAt_bwd (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (bwd α N j) z :=
  analyticAt_sblock hα j (N - j) hz

theorem analyticAt_Dfwd (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (Dfwd α j) z := by
  induction j with
  | zero => exact analyticAt_const
  | succ j ih =>
    exact ih.mul (((analyticAt_const.add (analyticAt_const.mul (analyticAt_fwd hα j hz)))).div
      analyticAt_const (rho_ne_zero (hα j)))

theorem analyticAt_Dblock (j len : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (Dblock α j len) z := by
  induction len generalizing j with
  | zero => exact analyticAt_const
  | succ len ih =>
    exact ((analyticAt_const.add (analyticAt_const.mul
      (analyticAt_id.mul (analyticAt_sblock hα (j + 1) len hz)))).div
      analyticAt_const (rho_ne_zero (hα j))).mul (ih (j + 1))

theorem analyticAt_Dbwd (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ (Dbwd α N j) z :=
  analyticAt_Dblock hα j (N - j) hz

omit hα in
theorem harmonicAt_log_norm_sq {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (h0 : f z ≠ 0) :
    HarmonicAt (fun w => Real.log (‖f w‖ ^ 2)) z := by
  have h := (hf.harmonicAt_log_norm h0).const_smul (c := (2 : ℝ))
  refine (harmonicAt_congr_nhds ?_).mp h
  filter_upwards with w
  simp [Real.log_pow]

/-- The heights `h_j` are harmonic at every point of the closed disk. -/
theorem harmonicAt_hfwd (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : HarmonicAt (hfwd α j) z :=
  harmonicAt_log_norm_sq (analyticAt_Dfwd hα j hz) (Dfwd_ne_zero hα j hz)

/-- The heights `h_{[j,N)}` are harmonic at every point of the closed disk. -/
theorem harmonicAt_hbwd (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : HarmonicAt (hbwd α N j) z :=
  harmonicAt_log_norm_sq (analyticAt_Dbwd hα N j hz) (Dbwd_ne_zero hα N j hz)

theorem harmonicOnNhd_hfwd (j : ℕ) : HarmonicOnNhd (hfwd α j) (closedBall 0 1) :=
  fun _ hz => harmonicAt_hfwd hα j (by simpa using hz)

theorem harmonicOnNhd_hbwd (N j : ℕ) : HarmonicOnNhd (hbwd α N j) (closedBall 0 1) :=
  fun _ hz => harmonicAt_hbwd hα N j (by simpa using hz)

/-- Formula (3.7): `h_j(0)` is the entropy of the first `j` coefficients. -/
theorem hfwd_at_zero (j : ℕ) : hfwd α j 0 = entropy α j := by
  induction j with
  | zero => simp [hfwd, entropy]
  | succ j ih =>
    have hD := Dfwd_ne_zero hα j (z := 0) (by simp)
    have hρ := rho_pos (hα j)
    have h1 : hfwd α (j + 1) 0 = hfwd α j 0 - Real.log (rho (α j) ^ 2) := by
      simp only [hfwd, Dfwd_succ, fwd_at_zero, mul_zero, add_zero, norm_mul, norm_div, norm_one,
        Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_pow, div_pow, one_pow]
      rw [Real.log_mul (by positivity) (by positivity), one_div, Real.log_inv]
      ring
    rw [h1, ih, rho_sq (hα j).le, entropy, entropy, Finset.sum_range_succ]
    ring

/-- The mean of `h_j` over the circle is the entropy. -/
theorem integral_hfwd_circ (j : ℕ) : ∫ x, hfwd α j (circ x) ∂mT = entropy α j := by
  rw [← circleAverage_eq_integral_circ, ← hfwd_at_zero hα j]
  exact InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by simpa using harmonicOnNhd_hfwd hα j)

/-- On the circle `H_n = h_n`. -/
theorem height_eq_hfwd (n : ℕ) (x : UnitAddCircle) : height α n x = hfwd α n (circ x) := by
  rw [height, hfwd, norm_nlft_zero_zero hα n (norm_circ x)]

end

/-- Coefficients cut off after the first `N`. -/
def truncCoeff (α : ℕ → ℂ) (N : ℕ) : ℕ → ℂ := fun j => if j < N then α j else 0

theorem norm_truncCoeff_lt_one {N : ℕ} (hα : ∀ j < N, ‖α j‖ < 1) (j : ℕ) :
    ‖truncCoeff α N j‖ < 1 := by
  unfold truncCoeff
  split_ifs with h
  · exact hα j h
  · simp

theorem nlft_truncCoeff {N n : ℕ} (h : n ≤ N) (ζ : ℂ) :
    nlft (truncCoeff α N) n ζ = nlft α n ζ := by
  unfold nlft
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < N := lt_of_lt_of_le (List.mem_range.mp hj) h
  simp [nlftFactor, truncCoeff, hj']

theorem height_truncCoeff {N n : ℕ} (h : n ≤ N) (x : UnitAddCircle) :
    height (truncCoeff α N) n x = height α n x := by
  rw [height, height, nlft_truncCoeff h]

theorem maxHeight_truncCoeff (N : ℕ) (x : UnitAddCircle) :
    maxHeight (truncCoeff α N) N x = maxHeight α N x := by
  unfold maxHeight
  congr 1
  funext n
  exact height_truncCoeff (Nat.lt_succ_iff.mp n.2) x

theorem entropy_truncCoeff {N n : ℕ} (h : n ≤ N) :
    entropy (truncCoeff α N) n = entropy α n := by
  unfold entropy
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) h
  simp [truncCoeff, hj']

/-- The Plancherel identity (1.5). -/
theorem integral_height_eq_entropy' (α : ℕ → ℂ) (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) :
    ∫ x, height α n x ∂mT = entropy α n := by
  have h := norm_truncCoeff_lt_one hα
  rw [← entropy_truncCoeff le_rfl, ← integral_hfwd_circ h n]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change height α n x = hfwd (truncCoeff α n) n (circ x)
  rw [← height_eq_hfwd h n x, height_truncCoeff le_rfl]

end StrongCarleson
