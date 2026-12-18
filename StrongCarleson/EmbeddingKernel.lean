module

public import StrongCarleson.EmbeddingDefs

/-!
# The embedding `Υ : 𝔻 → ℓ²`: the logarithmic kernel

Lemma 4.7 (i) of the manuscript and the kernel identity behind Lemma 4.7 (ii).

* `inner_Ups`: `⟪Υ(w), Υ(v)⟫ = -log (1 - v * conj w)`, formula (4.12) (principal branch;
  the Mathlib inner product is conjugate-linear in the first argument);
* `norm_Ups_sq`, `norm_Ups_sub_sq`: `‖Υ(v)‖² = d(v)` and `‖Υ(v) - Υ(w)‖² = d(v,w)`;
* `sqrt_dd_triangle`: the triangle inequality (4.13) for `√d`;
* `continuousOn_Ups`, `continuousOn_Ups_closedBall`: continuity of `Υ` in the disk;
* `log_one_sub_mob_mul_conj_mob`: the logarithm of
  `1 - φ_a(v) * conj φ_a(w) = (1 - |a|²)(1 - v w̄) / ((1 + ā v)(1 + a w̄))` splits without a
  `2πi` correction;
* `inner_Ups_mob_sub`: `⟪Υ(φ_a w) - Υ(a), Υ(φ_a v) - Υ(a)⟫ = ⟪Υ(w), Υ(v)⟫`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

theorem conj_upsCoord_mul (v w : ℂ) (l : ℕ) :
    conj (upsCoord w l) * upsCoord v l = (v * conj w) ^ (l + 1) / ((l : ℂ) + 1) := by
  have hpos : (0 : ℝ) ≤ (l : ℝ) + 1 := by positivity
  have hs : ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ) =
      (l : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
    push_cast
    ring
  simp only [upsCoord, map_div₀, map_pow, Complex.conj_ofReal]
  rw [div_mul_div_comm, hs, mul_pow, mul_comm]

/-- Formula (4.12): `⟪Υ(w), Υ(v)⟫ = -log (1 - v * conj w)` with the principal branch. -/
theorem inner_Ups {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ⟪Ups w, Ups v⟫_ℂ = -Complex.log (1 - v * conj w) := by
  have ht : ‖v * conj w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg v, norm_nonneg w]
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (Ups w) (Ups v)
  have h2 := Complex.hasSum_taylorSeries_neg_log' ht
  refine h1.unique (h2.congr_fun fun l => ?_)
  rw [Ups_coe hv, Ups_coe hw, ← conj_upsCoord_mul]
  simp [mul_comm]

theorem ofReal_one_sub_norm_sq' (a : ℂ) : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * conj a := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- `‖Υ(v)‖² = d(v)`. -/
theorem norm_Ups_sq {v : ℂ} (hv : ‖v‖ < 1) : ‖Ups v‖ ^ 2 = dH v := by
  have hpos : 0 ≤ 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have h := inner_Ups hv hv
  rw [← ofReal_one_sub_norm_sq', ← Complex.ofReal_log hpos, inner_self_eq_norm_sq_to_K] at h
  rw [dH]
  have h2 := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.ofReal_re] at h2
  rw [← h2]
  norm_cast

theorem re_inner_Ups {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    (⟪Ups v, Ups w⟫_ℂ).re = -Real.log ‖1 - conj v * w‖ := by
  rw [inner_Ups hw hv, Complex.neg_re, Complex.log_re, mul_comm]

/-- Formula (4.12): `‖Υ(v) - Υ(w)‖² = d(v,w)`. -/
theorem norm_Ups_sub_sq {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ‖Ups v - Ups w‖ ^ 2 = dd v w := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_Ups_sq hv, norm_Ups_sq hw]
  have h := re_inner_Ups hv hw
  simp only [RCLike.re_to_complex] at *
  rw [h, dd]
  ring

theorem norm_Ups_sub {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ‖Ups v - Ups w‖ = Real.sqrt (dd v w) := by
  rw [← norm_Ups_sub_sq hv hw, Real.sqrt_sq (norm_nonneg _)]

/-- The triangle inequality (4.13) for `√d`. -/
theorem sqrt_dd_triangle {p q v : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) (hv : ‖v‖ < 1) :
    Real.sqrt (dd p q) ≤ Real.sqrt (dd p v) + Real.sqrt (dd v q) := by
  rw [← norm_Ups_sub hp hq, ← norm_Ups_sub hp hv, ← norm_Ups_sub hv hq]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- `d(w, v) → 0` as `w → v` inside the disk. -/
theorem tendsto_dd_self {v : ℂ} (hv : ‖v‖ < 1) :
    Filter.Tendsto (fun w => dd w v) (nhds v) (nhds 0) := by
  have h0 : dd v v = 0 := by rw [← norm_Ups_sub_sq hv hv]; simp
  have h1 : (1 : ℝ) - ‖v‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg v]
  have h2 : ‖1 - conj v * v‖ ≠ 0 := norm_ne_zero_iff.2 (one_sub_conj_mul_ne_zero hv hv)
  have hc : ContinuousAt (fun w => dd w v) v := by
    unfold dd dH
    fun_prop (disch := assumption)
  simpa [h0] using hc.tendsto

/-- `Υ` is continuous on the open unit disk. -/
theorem continuousOn_Ups : ContinuousOn Ups (Metric.ball 0 1) := by
  refine Metric.isOpen_ball.continuousOn_iff.2 fun v hv => ?_
  have hv' : ‖v‖ < 1 := by simpa using hv
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Filter.Tendsto (fun w => Real.sqrt (dd w v)) (nhds v) (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp (tendsto_dd_self hv')
  refine hsq.congr' ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
  exact (norm_Ups_sub (by simpa using hw) hv').symm

/-- `Υ` is continuous on every closed disk of radius `ρ < 1`. -/
theorem continuousOn_Ups_closedBall {ρ : ℝ} (hρ : ρ < 1) :
    ContinuousOn Ups (Metric.closedBall 0 ρ) :=
  continuousOn_Ups.mono (Metric.closedBall_subset_ball hρ)

/-! ### Logarithms of numbers with positive real part -/

theorem re_one_sub_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1 - x).re := by
  have := (abs_le.1 (Complex.abs_re_le_norm x)).2
  simp only [Complex.sub_re, Complex.one_re]
  linarith

theorem re_one_add_pos {x : ℂ} (hx : ‖x‖ < 1) : 0 < (1 + x).re := by
  have := (abs_le.1 (Complex.abs_re_le_norm x)).1
  simp only [Complex.add_re, Complex.one_re]
  linarith

theorem ne_zero_of_re_pos {x : ℂ} (hx : 0 < x.re) : x ≠ 0 := by
  rintro rfl
  simp at hx

/-- If `x`, `y`, `z` and `x * y * z` all have positive real part, then the principal logarithm
of the product is the sum of the logarithms (no `2πi` correction). -/
theorem log_mul_mul_of_re_pos {x y z : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) (hz : 0 < z.re)
    (hxyz : 0 < (x * y * z).re) :
    Complex.log (x * y * z) = Complex.log x + Complex.log y + Complex.log z := by
  have hx0 := ne_zero_of_re_pos hx
  have hy0 := ne_zero_of_re_pos hy
  have hz0 := ne_zero_of_re_pos hz
  have hs : Complex.exp (Complex.log x + Complex.log y + Complex.log z) = x * y * z := by
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log hx0, Complex.exp_log hy0,
      Complex.exp_log hz0]
  have hax : |x.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hx)
  have hay : |y.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hy)
  have haz : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
  have him : (Complex.log x + Complex.log y + Complex.log z).im = x.arg + y.arg + z.arg := by
    simp [Complex.log_im]
  have hcos : 0 < Real.cos (x.arg + y.arg + z.arg) := by
    have h := Complex.exp_re (Complex.log x + Complex.log y + Complex.log z)
    rw [hs, him] at h
    rw [h] at hxyz
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hxyz
  have hlt : |x.arg + y.arg + z.arg| < Real.pi / 2 := by
    by_contra hcon
    have h3 : |x.arg + y.arg + z.arg| ≤ Real.pi + Real.pi / 2 := by
      have := abs_add_three x.arg y.arg z.arg
      linarith
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hcon) h3
    rw [Real.cos_abs] at this
    linarith
  have hpi := Real.pi_pos
  rw [← hs, Complex.log_exp (by rw [him]; linarith [(abs_lt.1 hlt).1])
    (by rw [him]; linarith [(abs_lt.1 hlt).2])]

/-! ### The kernel identity -/

theorem conj_mob (a w : ℂ) : conj (mob a w) = (conj w + conj a) / (1 + a * conj w) := by
  simp [mob]

theorem one_add_mul_conj_ne_zero' {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + a * conj w ≠ 0 := by
  have h := one_add_conj_mul_ne_zero ha hw
  intro h0
  apply h
  have := congrArg conj h0
  simpa using this

/-- The algebraic identity
`(1 - φ_a(v) conj φ_a(w)) (1 + ā v)(1 + a w̄) = (1 - |a|²)(1 - v w̄)`. -/
theorem one_sub_mob_mul_conj_mob {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (1 - mob a v * conj (mob a w)) * (1 + conj a * v) * (1 + a * conj w) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - v * conj w) := by
  have hC := one_add_conj_mul_ne_zero ha hv
  have hD := one_add_mul_conj_ne_zero' ha hw
  have hC' : 1 + v * conj a ≠ 0 := by rwa [mul_comm]
  rw [conj_mob, mob, ofReal_one_sub_norm_sq']
  field_simp
  ring

/-- Splitting of the principal logarithm of `1 - φ_a(v) conj φ_a(w)`; all the factors have
positive real part, so there is no `2πi` correction (proof of Lemma 4.7 (ii)). -/
theorem log_one_sub_mob_mul_conj_mob {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    Complex.log (1 - mob a v * conj (mob a w)) =
      (Real.log (1 - ‖a‖ ^ 2) : ℂ) + Complex.log (1 - v * conj w)
        - Complex.log (1 + conj a * v) - Complex.log (1 + a * conj w) := by
  have hr : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hlt : ∀ {x y : ℂ}, ‖x‖ < 1 → ‖y‖ < 1 → ‖x * conj y‖ < 1 := by
    intro x y hx hy
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg x, norm_nonneg y]
  have hA : 0 < (1 - mob a v * conj (mob a w)).re :=
    re_one_sub_pos (hlt (norm_mob_lt_one ha hv) (norm_mob_lt_one ha hw))
  have hB : 0 < (1 - v * conj w).re := re_one_sub_pos (hlt hv hw)
  have hC : 0 < (1 + conj a * v).re :=
    re_one_add_pos (by rw [mul_comm]; exact hlt hv ha)
  have hD : 0 < (1 + a * conj w).re := re_one_add_pos (hlt ha hw)
  have key := one_sub_mob_mul_conj_mob ha hv.le hw.le
  have hprod : 0 < ((1 - mob a v * conj (mob a w)) * (1 + conj a * v) * (1 + a * conj w)).re := by
    rw [key, Complex.re_ofReal_mul]
    exact mul_pos hr hB
  have h1 := log_mul_mul_of_re_pos hA hC hD hprod
  rw [key, Complex.log_ofReal_mul hr (ne_zero_of_re_pos hB)] at h1
  linear_combination -h1

theorem mob_zero_right' (a : ℂ) : mob a 0 = a := by simp [mob]

/-- The kernel identity of Lemma 4.7 (ii):
`⟪Υ(φ_a w) - Υ(a), Υ(φ_a v) - Υ(a)⟫ = ⟪Υ(w), Υ(v)⟫`. -/
theorem inner_Ups_mob_sub {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    ⟪Ups (mob a w) - Ups a, Ups (mob a v) - Ups a⟫_ℂ = ⟪Ups w, Ups v⟫_ℂ := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hmv := norm_mob_lt_one ha hv
  have hmw := norm_mob_lt_one ha hw
  have e1 := log_one_sub_mob_mul_conj_mob ha hv hw
  have e2 := log_one_sub_mob_mul_conj_mob ha hv h0
  have e3 := log_one_sub_mob_mul_conj_mob ha h0 hw
  have e4 := log_one_sub_mob_mul_conj_mob ha h0 h0
  simp only [mob_zero_right', map_zero, mul_zero, zero_mul, sub_zero, add_zero,
    Complex.log_one] at e2 e3 e4
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_Ups hmv hmw, inner_Ups ha hmw,
    inner_Ups hmv ha, inner_Ups ha ha, inner_Ups hv hw, e1, e2, e3, e4]
  ring

end StrongCarleson
