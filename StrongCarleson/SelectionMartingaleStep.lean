module

public import StrongCarleson.PackingDefs
public import StrongCarleson.ChainSubmartingale
public import StrongCarleson.SelectionIncidence

/-!
# The selection lemma: the one-step inequality at a point

Lemma 6.4 of the manuscript, paragraph "Expected number of selections", pointwise part. For a
packing triple `(f, t, g)` and a finite family `S` of intervals of cuts the compensated sum at a
point `z` of the disk is

`selPot f t g k S z = ∑ [s, τ] ∈ S, (t_τ(z) - f_s(z) - e^{-k} g(z))`.

Let `|z| = 1 - 2^{-n}` be a point of the circle that carries `Z_n`, and let `S_n`, `S_{n+1}` be
the states of the deterministic selection process before the steps `n` and `n + 1`. This file
proves, under the hypothesis (I) or (II) of the lemma on the candidates of the step `n`,

`selPot S_n z + κ * #Sel_n ≤ ∑ p ∈ S_{n+1}, stepAvg n (selTerm p) z`,

where `stepAvg n h z` is the Poisson average of `h` from `z` over the next circle
(`selPot_add_le_sum_stepAvg_caseI`, `selPot_add_le_sum_stepAvg_caseII`), and the upper bound
`selPot S_n z ≤ g z` (`selPot_selState_le`).
-/

@[expose] public section

noncomputable section

open Metric

namespace StrongCarleson

variable {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {k n : ℕ} {z : ℂ}

/-- The function attached to the interval `p = [s, τ]` of cuts: `t_τ - f_s - e^{-k} g`. -/
def selTerm (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (p : ℕ × ℕ) (w : ℂ) : ℝ :=
  t p.2 w - f p.1 w - Real.exp (-(k : ℝ)) * g w

/-- The compensated sum of the family `S` of intervals at the point `z`. -/
def selPot (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (S : Finset (ℕ × ℕ)) (z : ℂ) : ℝ :=
  selPhi (fun s => f s z) (fun τ => t τ z) (Real.exp (-(k : ℝ)) * g z) S

theorem selPot_eq_sum (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (S : Finset (ℕ × ℕ)) (z : ℂ) :
    selPot f t g k S z = ∑ p ∈ S, selTerm f t g k p z := rfl

@[simp] theorem selPot_empty (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (z : ℂ) :
    selPot f t g k ∅ z = 0 := by
  simp [selPot_eq_sum]

theorem continuousOn_selTerm (hT : PackingTriple N f t g) (k : ℕ) {p : ℕ × ℕ} (hp1 : p.1 ≤ N)
    (hp2 : p.2 ≤ N) : ContinuousOn (selTerm f t g k p) (ball 0 1) :=
  ((hT.cont_t _ hp2).sub (hT.cont_f _ hp1)).sub (continuousOn_const.mul hT.cont_g)

/-- `g` is nonnegative in the disk. -/
theorem PackingTriple.g_nonneg (hT : PackingTriple N f t g) (hz : ‖z‖ < 1) : 0 ≤ g z :=
  (hT.f_nonneg 0 (Nat.zero_le N) z hz).trans
    ((hT.f_le_t 0 (Nat.zero_le N) z hz).trans (hT.t_le_g 0 (Nat.zero_le N) z hz))

/-! ### The circle of `Z_n` -/

theorem norm_lt_one_of_eq (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) : ‖z‖ < 1 := by
  have : 0 < ((2 : ℝ) ^ n)⁻¹ := by positivity
  linarith

theorem norm_lt_next_of_eq (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) :
    ‖z‖ < 1 - ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have h2 : ((2 : ℝ) ^ (n + 1))⁻¹ < ((2 : ℝ) ^ n)⁻¹ :=
    inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self n))
  linarith

theorem next_radius_lt_one (n : ℕ) : (1 : ℝ) - ((2 : ℝ) ^ (n + 1))⁻¹ < 1 := by
  have : 0 < ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  linarith

/-- Merging two intervals with a gap at least `k 2^n` does not decrease the compensated sum at
a point of the circle `|z| = 1 - 2^{-n}`: property (c) of the packing triple. -/
theorem PackingTriple.merge_le (hT : PackingTriple N f t g) (k : ℕ)
    (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) (τ s' : ℕ) (hs' : s' ≤ N) (h : τ + k * 2 ^ n ≤ s') :
    t τ z - f s' z ≤ Real.exp (-(k : ℝ)) * g z := by
  have hz1 := norm_lt_one_of_eq hz
  refine (hT.decouple τ s' (by omega) hs' z hz1).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hT.g_nonneg hz1))
  have h1 : 1 - ‖z‖ = ((2 : ℝ) ^ n)⁻¹ := by rw [hz]; ring
  have h2 : (k : ℝ) * 2 ^ n ≤ ((s' - τ : ℕ) : ℝ) := by
    have : k * 2 ^ n ≤ s' - τ := by omega
    exact_mod_cast this
  have h3 : (k : ℝ) ≤ ((s' - τ : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h2
  rw [h1]
  linarith

/-! ### Poisson averages over the next circle -/

/-- The Poisson kernel times a function continuous on the open unit disk is integrable on
every circle `|w| = r < 1` that has the pole inside. -/
theorem circleIntegrable_poissonKernel_smul_of_ball {h : ℂ → ℝ}
    (hh : ContinuousOn h (ball 0 1)) {r : ℝ} (hr : r < 1) (hz : ‖z‖ < r) :
    CircleIntegrable (poissonKernel 0 z • h) 0 r := by
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hz
  refine ContinuousOn.circleIntegrable' (ContinuousOn.smul ?_ ?_)
  · refine continuousOn_poissonKernel_sphere fun h => ?_
    rw [abs_of_pos hr0, mem_sphere_zero_iff_norm] at h
    exact hz.ne h
  · rw [abs_of_pos hr0]
    exact hh.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr))

/-- Linearity of the Poisson average over the next circle on functions continuous in the
disk. -/
theorem stepAvg_sub_sub_mul {h₁ h₂ h₃ : ℂ → ℝ} (hh₁ : ContinuousOn h₁ (ball 0 1))
    (hh₂ : ContinuousOn h₂ (ball 0 1)) (hh₃ : ContinuousOn h₃ (ball 0 1)) (c : ℝ)
    (hz : ‖z‖ < 1 - ((2 : ℝ) ^ (n + 1))⁻¹) :
    stepAvg n (fun w => h₁ w - h₂ w - c * h₃ w) z =
      stepAvg n h₁ z - stepAvg n h₂ z - c * stepAvg n h₃ z := by
  have hr := next_radius_lt_one n
  have hci₁ := circleIntegrable_poissonKernel_smul_of_ball hh₁ hr hz
  have hci₂ := circleIntegrable_poissonKernel_smul_of_ball hh₂ hr hz
  have hci₃ := circleIntegrable_poissonKernel_smul_of_ball hh₃ hr hz
  have he : (poissonKernel 0 z • fun w => h₁ w - h₂ w - c * h₃ w) =
      (poissonKernel 0 z • h₁ - poissonKernel 0 z • h₂) - c • (poissonKernel 0 z • h₃) := by
    funext w
    change poissonKernel 0 z w * (h₁ w - h₂ w - c * h₃ w) =
      (poissonKernel 0 z w * h₁ w - poissonKernel 0 z w * h₂ w) -
        c * (poissonKernel 0 z w * h₃ w)
    ring
  simp only [stepAvg]
  rw [he, Real.circleAverage_sub (hci₁.sub hci₂) (hci₃.const_smul),
    Real.circleAverage_sub hci₁ hci₂, Real.circleAverage_smul]
  rfl

/-- The Poisson average of the function of an interval, written through the averages of the
endpoint terms; `g` reproduces itself. -/
theorem stepAvg_selTerm (hT : PackingTriple N f t g) (k : ℕ) {p : ℕ × ℕ} (hp1 : p.1 ≤ N)
    (hp2 : p.2 ≤ N) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) :
    stepAvg n (selTerm f t g k p) z =
      stepAvg n (t p.2) z - stepAvg n (f p.1) z - Real.exp (-(k : ℝ)) * g z := by
  have hg : stepAvg n g z = g z :=
    hT.g_mean _ z (next_radius_lt_one n) (norm_lt_next_of_eq hz)
  have h := stepAvg_sub_sub_mul (hT.cont_t _ hp2) (hT.cont_f _ hp1) hT.cont_g
    (Real.exp (-(k : ℝ))) (norm_lt_next_of_eq hz)
  rw [hg] at h
  exact h

/-- Property (a) for `t_j`: the Poisson average over the next circle does not decrease. -/
theorem PackingTriple.le_stepAvg_t (hT : PackingTriple N f t g) {j : ℕ} (hj : j ≤ N)
    (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) : 0 ≤ stepAvg n (t j) z - t j z :=
  sub_nonneg.mpr (hT.t_sub j hj _ z (next_radius_lt_one n) (norm_lt_next_of_eq hz))

/-- Property (a) for `f_j`: the Poisson average over the next circle does not increase. -/
theorem PackingTriple.stepAvg_f_le (hT : PackingTriple N f t g) {j : ℕ} (hj : j ≤ N)
    (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) : 0 ≤ f j z - stepAvg n (f j) z :=
  sub_nonneg.mpr ((hT.f_super j hj).circleAverage_le (next_radius_lt_one n)
    (norm_lt_next_of_eq hz))

/-! ### The one-step inequality -/

variable {c : ℕ → Finset ℕ} {II : Bool}

/-- The sum of the Poisson averages over the state `S_{n+1}` is the compensated sum of `S_{n+1}`
at `z` plus the increments of the endpoint terms. -/
theorem sum_stepAvg_selTerm (hT : PackingTriple N f t g) (k : ℕ)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) (m : ℕ) :
    ∑ p ∈ selState k II c m, stepAvg n (selTerm f t g k p) z =
      selPot f t g k (selState k II c m) z +
        ∑ p ∈ selState k II c m,
          ((stepAvg n (t p.2) z - t p.2 z) + (f p.1 z - stepAvg n (f p.1) z)) := by
  rw [selPot_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := selState_le_N hc hp
  rw [stepAvg_selTerm hT k hp1 hp2 hz, selTerm]
  ring

/-- **The one-step inequality, case (I).** If every candidate `j` of the step `n` satisfies
`t_j(z) - f_j(z) - e^{-k} g(z) ≥ κ`, then the compensated sum grows in Poisson mean by at least
`κ` times the number of selections. -/
theorem selPot_add_le_sum_stepAvg_caseI (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) {κ : ℝ}
    (hI : ∀ j ∈ c n, κ ≤ t j z - f j z - Real.exp (-(k : ℝ)) * g z) :
    selPot f t g k (selState k false c n) z + κ * (selSel k false c n).card ≤
      ∑ p ∈ selState k false c (n + 1), stepAvg n (selTerm f t g k p) z := by
  rw [sum_stepAvg_selTerm hT k hc hz]
  have h1 : selPot f t g k (selState k false c n) z ≤ selPot f t g k (selMerged k false c n) z :=
    selPhi_selState_le_selMerged hk hc (hT.merge_le k hz)
  have h2 : selPot f t g k (selMerged k false c n) z + κ * (selSel k false c n).card ≤
      selPot f t g k (selState k false c (n + 1)) z :=
    selPhi_selMerged_add_le_caseI hk fun σ hσ => hI σ (selSel_subset k false c n hσ)
  have h3 : 0 ≤ ∑ p ∈ selState k false c (n + 1),
      ((stepAvg n (t p.2) z - t p.2 z) + (f p.1 z - stepAvg n (f p.1) z)) :=
    Finset.sum_nonneg fun p hp =>
      add_nonneg (hT.le_stepAvg_t (selState_le_N hc hp).2 hz)
        (hT.stepAvg_f_le (selState_le_N hc hp).1 hz)
  linarith

/-- **The one-step inequality, case (II).** If at every candidate `j` of the step `n` both
endpoint terms gain at least `2κ` in Poisson mean and `e^{-k} g(z) ≤ κ`, then the compensated
sum grows in Poisson mean by at least `κ` times the number of selections. -/
theorem selPot_add_le_sum_stepAvg_caseII (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hII : ∀ j ∈ c n, Real.exp (-(k : ℝ)) * g z ≤ κ ∧ 2 * κ ≤ f j z - stepAvg n (f j) z ∧
      2 * κ ≤ stepAvg n (t j) z - t j z) :
    selPot f t g k (selState k true c n) z + κ * (selSel k true c n).card ≤
      ∑ p ∈ selState k true c (n + 1), stepAvg n (selTerm f t g k p) z := by
  have hz1 := norm_lt_one_of_eq hz
  rw [sum_stepAvg_selTerm hT k hc hz]
  have h1 : selPot f t g k (selState k true c n) z ≤ selPot f t g k (selMerged k true c n) z :=
    selPhi_selState_le_selMerged hk hc (hT.merge_le k hz)
  have h2 : selPot f t g k (selMerged k true c n) z + -κ * (selSel k true c n).card ≤
      selPot f t g k (selState k true c (n + 1)) z := by
    refine selPhi_selMerged_add_le_of_monotoneOn hk hc (by linarith)
      (fun i _ j hj hij => hT.f_mono i j hij hj z hz1)
      (fun i _ j hj hij => hT.t_mono i j hij hj z hz1) fun σ hσ => ?_
    have hσc := selSel_subset k true c n hσ
    have hσN : σ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hc n hσc))
    have := hT.f_le_t σ hσN z hz1
    have := (hII σ hσc).1
    linarith
  have h3 : 2 * κ * (selSel k true c n).card ≤ ∑ p ∈ selState k true c (n + 1),
      ((stepAvg n (t p.2) z - t p.2 z) + (f p.1 z - stepAvg n (f p.1) z)) :=
    selIncidence hk hc (da := fun j => f j z - stepAvg n (f j) z)
      (db := fun j => stepAvg n (t j) z - t j z) (by linarith)
      (fun j hj => hT.stepAvg_f_le hj hz) (fun j hj => hT.le_stepAvg_t hj hz)
      fun σ hσ => ⟨(hII σ (selSel_subset k true c n hσ)).2.1,
        (hII σ (selSel_subset k true c n hσ)).2.2⟩
  linarith

/-- The compensated sum before the step `n` is at most `g` at a point of the circle
`|z| = 1 - 2^{-n}`. -/
theorem selPot_selState_le (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) (hz : ‖z‖ = 1 - ((2 : ℝ) ^ n)⁻¹) :
    selPot f t g k (selState k II c n) z ≤ g z := by
  have hz1 := norm_lt_one_of_eq hz
  have hg := hT.g_nonneg hz1
  exact selPhi_selState_le hk hc (mul_nonneg (Real.exp_nonneg _) hg) hg
    (fun s hs => hT.f_nonneg s hs z hz1) (fun τ hτ => hT.t_le_g τ hτ z hz1) (hT.merge_le k hz)

end StrongCarleson
