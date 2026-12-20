module

public import StrongCarleson.MeshConvergence

/-!
# Heights on the mesh and the entropy of the mesh parameters

Section 12, Steps 1–2 of the proof of estimate (1.2) of Theorem 1.1.

* `hgt y = ENNReal.ofReal (log |y|²)` is the height of a matrix entry as an extended
  nonnegative number. It is continuous in `y` (also at `y = 0`), which makes all limiting
  arguments of Step 3 work without knowing in advance that `|Y₁₁| ≥ 1`.
* On the circle the heights `H_n` of the product (1.5) are continuous and nonnegative, so
  the maximal function `H^*` is continuous and integrable.
* The entropy of the mesh parameters is at most `τ ∫_0^{mτ} |F|²` (Cauchy–Schwarz).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

/-- The height `log |y|²` of a matrix entry, as an extended nonnegative number. -/
def hgt (y : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.log (‖y‖ ^ 2))

theorem hgt_eq (y : ℂ) : hgt y = ENNReal.ofReal (Real.log (max (‖y‖ ^ 2) 1)) := by
  unfold hgt
  rcases le_total 1 (‖y‖ ^ 2) with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, Real.log_one, ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (Real.log_nonpos (sq_nonneg _) h)]

theorem continuous_hgt : Continuous hgt := by
  have h : hgt = fun y : ℂ => ENNReal.ofReal (Real.log (max (‖y‖ ^ 2) 1)) := funext hgt_eq
  rw [h]
  refine ENNReal.continuous_ofReal.comp (Continuous.log (by fun_prop) fun y => ?_)
  exact (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'

theorem hgt_conj (y : ℂ) : hgt (conj y) = hgt y := by
  unfold hgt; rw [RCLike.norm_conj]

theorem hgt_one : hgt 1 = 0 := by simp [hgt]

theorem ofReal_height (α : ℕ → ℂ) (n : ℕ) (x : UnitAddCircle) :
    ENNReal.ofReal (height α n x) = hgt (nlft α n (circ x) 0 0) := rfl

theorem norm_circ' (x : UnitAddCircle) : ‖circ x‖ = 1 := by simp [circ]

theorem continuous_circ' : Continuous circ :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

theorem continuous_nlft_circ (α : ℕ → ℂ) (n : ℕ) :
    Continuous fun x : UnitAddCircle => nlft α n (circ x) := by
  induction n with
  | zero => simp only [nlft_zero']; exact continuous_const
  | succ n ih =>
    simp only [nlft_succ']
    refine ih.mul ?_
    have e : (fun x : UnitAddCircle => nlftFactor α n (circ x)) = fun x =>
        ((rho (α n) : ℂ)⁻¹) • (1 + potMatrix (α n * circ x ^ n)) :=
      funext fun x => nlftFactor_eq α n (norm_circ' x)
    rw [e]
    exact (continuous_const.add (continuous_potMatrix.comp
      (continuous_const.mul (continuous_circ'.pow n)))).const_smul ((rho (α n) : ℂ)⁻¹)

/-- On the circle the height `H_n` is continuous. -/
theorem continuous_height {α : ℕ → ℂ} (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) :
    Continuous (height α n) := by
  unfold height
  refine Continuous.log ((((continuous_nlft_circ α n).matrix_elem 0 0).norm).pow 2) fun x => ?_
  have := one_le_norm_nlft_entry n hα (norm_circ' x)
  positivity

theorem height_zero (α : ℕ → ℂ) (x : UnitAddCircle) : height α 0 x = 0 := by
  simp [height, nlft_zero']

theorem height_le_maxHeight (α : ℕ → ℂ) {n N : ℕ} (hn : n ≤ N) (x : UnitAddCircle) :
    height α n x ≤ maxHeight α N x :=
  le_ciSup (f := fun n : Fin (N + 1) => height α n x) (Set.finite_range _).bddAbove
    ⟨n, Nat.lt_succ_of_le hn⟩

theorem maxHeight_nonneg (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) : 0 ≤ maxHeight α N x := by
  rw [← height_zero α x]
  exact height_le_maxHeight α (Nat.zero_le N) x

/-- On the circle the maximal function `H^*` is continuous. -/
theorem continuous_maxHeight {α : ℕ → ℂ} (N : ℕ) (hα : ∀ j < N, ‖α j‖ < 1) :
    Continuous (maxHeight α N) := by
  have e : maxHeight α N = fun x => Finset.univ.sup' Finset.univ_nonempty
      (fun n : Fin (N + 1) => height α n x) := by
    funext x
    rw [Finset.sup'_univ_eq_ciSup]
    rfl
  rw [e]
  exact Continuous.finset_sup'_apply _ fun n _ =>
    continuous_height n fun j hj => hα j (lt_of_lt_of_le hj (Nat.lt_succ_iff.1 n.2))

theorem integrable_maxHeight {α : ℕ → ℂ} (N : ℕ) (hα : ∀ j < N, ‖α j‖ < 1) :
    Integrable (maxHeight α N) mT :=
  (continuous_maxHeight N hα).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The estimate (1.8) in `ℝ≥0∞`. -/
theorem lintegral_maxHeight_le {C : ℝ} (h : StrongEstimate C) {α : ℕ → ℂ} (N : ℕ)
    (hα : ∀ j < N, ‖α j‖ < 1) :
    ∫⁻ x, ENNReal.ofReal (maxHeight α N x) ∂mT ≤ ENNReal.ofReal (C * entropy α N) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_maxHeight N hα)
    (Eventually.of_forall fun x => maxHeight_nonneg α N x)]
  exact ENNReal.ofReal_le_ofReal (h N α hα)

/-- **Cauchy–Schwarz on one cell:** `|c_j|² ≤ τ ∫_{cell} |F|²`. -/
theorem norm_cellInt_sq_le {F : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (j : ℕ)
    (hF : IntervalIntegrable F volume ((j : ℝ) * τ) (((j : ℝ) + 1) * τ))
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)) :
    ‖cellInt F τ j‖ ^ 2 ≤ τ * ∫ x in (j : ℝ) * τ..((j : ℝ) + 1) * τ, ‖F x‖ ^ 2 := by
  set a := (j : ℝ) * τ
  set b := ((j : ℝ) + 1) * τ
  have hab : a ≤ b := by simp only [a, b]; nlinarith
  have hba : b - a = τ := by simp only [a, b]; ring
  set I1 := ∫ x in a..b, ‖F x‖
  set I2 := ∫ x in a..b, ‖F x‖ ^ 2
  have h1 : ‖cellInt F τ j‖ ≤ I1 := norm_cellInt_le F hτ j
  set m := I1 / τ
  have hmτ : m * τ = I1 := by simp only [m]; field_simp
  have h0 : 0 ≤ ∫ x in a..b, (‖F x‖ ^ 2 - 2 * m * ‖F x‖ + m ^ 2) :=
    intervalIntegral.integral_nonneg hab fun x _ => by nlinarith [sq_nonneg (‖F x‖ - m)]
  rw [intervalIntegral.integral_add (hF2.sub (hF.norm.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hF2 (hF.norm.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, hba] at h0
  have h2 : I1 ^ 2 ≤ τ * I2 := by
    have : 0 ≤ τ * (I2 - 2 * m * I1 + τ * m ^ 2) := mul_nonneg hτ.le h0
    rw [← hmτ] at this ⊢
    nlinarith
  calc ‖cellInt F τ j‖ ^ 2 ≤ I1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ τ * I2 := h2

/-- **The entropy of the mesh parameters:** `E_τ ≤ τ ∫_0^{mτ} |F|²`. -/
theorem entropy_meshSeq_le {F : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (m : ℕ)
    (hF : IntervalIntegrable F volume 0 ((m : ℝ) * τ))
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 ((m : ℝ) * τ)) :
    entropy (meshSeq F τ) m ≤ τ * ∫ x in (0 : ℝ)..(m : ℝ) * τ, ‖F x‖ ^ 2 := by
  unfold entropy
  rw [integral_eq_sum_cells (Φ := fun x => ‖F x‖ ^ 2) m fun i hi =>
    intervalIntegrable_cell hτ hi hF2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  exact (neg_log_one_sub_meshAlpha_le _).trans
    (norm_cellInt_sq_le hτ i (intervalIntegrable_cell hτ hi' hF)
      (intervalIntegrable_cell hτ hi' hF2))

end Sec13

end StrongCarleson
