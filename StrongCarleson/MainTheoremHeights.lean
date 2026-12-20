module

public import StrongCarleson.Entropy

/-!
# Elementary properties of the heights and of the maximal function

Preparations for Section 11.5 of the manuscript. For a finite product with coefficients in the
disk the heights `H_n` are continuous and nonnegative on the circle, hence so is the maximal
function `H^* = max_{0 ≤ n ≤ N} H_n`; in particular `H^*` and its powers are integrable and the
terminal moment `E_p` is nonnegative, with `E_1 = E`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

variable {α : ℕ → ℂ} {N n : ℕ}

/-! ### Heights -/

@[simp] theorem height_zero (α : ℕ → ℂ) (x : UnitAddCircle) : height α 0 x = 0 := by
  simp [height, nlft]

/-- The heights are nonnegative on the circle. -/
theorem height_nonneg (hα : ∀ j < n, ‖α j‖ < 1) (x : UnitAddCircle) : 0 ≤ height α n x := by
  have h := norm_truncCoeff_lt_one hα
  rw [← height_truncCoeff le_rfl, height_eq_hfwd h]
  exact hfwd_nonneg h n (norm_circ x).le

/-- The heights are continuous on the circle. -/
theorem continuous_height (hα : ∀ j < n, ‖α j‖ < 1) : Continuous fun x => height α n x := by
  have h := norm_truncCoeff_lt_one hα
  have he : (fun x => height α n x) =
      fun x => Real.log (‖Dfwd (truncCoeff α n) n (circ x)‖ ^ 2) := by
    funext x
    rw [← height_truncCoeff le_rfl, height_eq_hfwd h, hfwd]
  rw [he]
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hz : ‖circ x‖ ≤ 1 := (norm_circ x).le
  have hc : ContinuousAt (fun y => Dfwd (truncCoeff α n) n (circ y)) x :=
    ContinuousAt.comp (g := Dfwd (truncCoeff α n) n) (analyticAt_Dfwd h n hz).continuousAt
      continuous_circ.continuousAt
  exact (hc.norm.pow 2).log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Dfwd_ne_zero h n hz)))

/-! ### The maximal function -/

theorem maxHeight_le_iff {c : ℝ} (x : UnitAddCircle) :
    maxHeight α N x ≤ c ↔ ∀ n ≤ N, height α n x ≤ c := by
  unfold maxHeight
  rw [ciSup_le_iff (Finite.bddAbove_range _)]
  constructor
  · intro h n hn
    exact h ⟨n, Nat.lt_succ_of_le hn⟩
  · intro h n
    exact h n (Nat.lt_succ_iff.mp n.2)

theorem height_le_maxHeight (h : n ≤ N) (x : UnitAddCircle) :
    height α n x ≤ maxHeight α N x :=
  (maxHeight_le_iff x).1 le_rfl n h

theorem maxHeight_nonneg (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) : 0 ≤ maxHeight α N x := by
  simpa using height_le_maxHeight (α := α) (Nat.zero_le N) x

/-- The maximal function increases with the number of factors. -/
theorem maxHeight_mono {N N' : ℕ} (h : N ≤ N') (x : UnitAddCircle) :
    maxHeight α N x ≤ maxHeight α N' x :=
  (maxHeight_le_iff x).2 fun _ hn => height_le_maxHeight (hn.trans h) x

@[simp] theorem maxHeight_zero (α : ℕ → ℂ) (x : UnitAddCircle) : maxHeight α 0 x = 0 := by
  refine le_antisymm ((maxHeight_le_iff x).2 fun n hn => ?_) (maxHeight_nonneg α 0 x)
  simp [Nat.le_zero.mp hn]

theorem maxHeight_succ (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) :
    maxHeight α (N + 1) x = max (maxHeight α N x) (height α (N + 1) x) := by
  refine le_antisymm ((maxHeight_le_iff x).2 fun n hn => ?_)
    (max_le (maxHeight_mono (Nat.le_succ N) x) (height_le_maxHeight le_rfl x))
  rcases Nat.lt_or_ge n (N + 1) with h | h
  · exact (height_le_maxHeight (Nat.lt_succ_iff.mp h) x).trans (le_max_left _ _)
  · rw [le_antisymm hn h]
    exact le_max_right _ _

/-- The maximum is attained. -/
theorem exists_height_eq_maxHeight (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) :
    ∃ n ≤ N, height α n x = maxHeight α N x := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun n : Fin (N + 1) => height α n x)
  exact ⟨i, Nat.lt_succ_iff.mp i.2, hi⟩

/-- The maximal function of a finite product is continuous. -/
theorem continuous_maxHeight (hα : ∀ j < N, ‖α j‖ < 1) : Continuous (maxHeight α N) := by
  induction N with
  | zero =>
    have h : maxHeight α 0 = fun _ => 0 := funext fun x => maxHeight_zero α x
    rw [h]
    exact continuous_const
  | succ N ih =>
    have h : maxHeight α (N + 1) = fun x => max (maxHeight α N x) (height α (N + 1) x) :=
      funext fun x => maxHeight_succ α N x
    rw [h]
    exact (ih fun j hj => hα j (Nat.lt_succ_of_lt hj)).max (continuous_height hα)

theorem measurable_maxHeight (hα : ∀ j < N, ‖α j‖ < 1) : Measurable (maxHeight α N) :=
  (continuous_maxHeight hα).measurable

theorem integrable_maxHeight (hα : ∀ j < N, ‖α j‖ < 1) : Integrable (maxHeight α N) mT :=
  (continuous_maxHeight hα).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_maxHeight_rpow (hα : ∀ j < N, ‖α j‖ < 1) {p : ℝ} (hp : 0 ≤ p) :
    Continuous fun x => maxHeight α N x ^ p :=
  (continuous_maxHeight hα).rpow_const fun _ => Or.inr hp

theorem measurable_maxHeight_rpow (hα : ∀ j < N, ‖α j‖ < 1) (p : ℝ) :
    Measurable fun x => maxHeight α N x ^ p :=
  (measurable_maxHeight hα).pow_const p

theorem integrable_maxHeight_rpow (hα : ∀ j < N, ‖α j‖ < 1) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => maxHeight α N x ^ p) mT :=
  (continuous_maxHeight_rpow hα hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-! ### The terminal moment -/

theorem integrable_height_rpow (hα : ∀ j < N, ‖α j‖ < 1) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x => height α N x ^ p) mT :=
  ((continuous_height hα).rpow_const fun _ => Or.inr hp).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The terminal moment `E_p` is nonnegative. -/
theorem Ep_nonneg (hα : ∀ j < N, ‖α j‖ < 1) (p : ℝ) : 0 ≤ Ep p α N :=
  integral_nonneg fun x => Real.rpow_nonneg (height_nonneg hα x) p

/-- `E_1 = E`, by the Plancherel identity (1.5). -/
theorem Ep_one (hα : ∀ j < N, ‖α j‖ < 1) : Ep 1 α N = entropy α N := by
  rw [← integral_height_eq_entropy' α N hα, Ep]
  simp only [Real.rpow_one]

end StrongCarleson
