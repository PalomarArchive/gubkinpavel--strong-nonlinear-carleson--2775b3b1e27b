module

public import StrongCarleson.MaximalDefs
public import StrongCarleson.MainTheoremHeights

/-!
# Layer cake estimates for Section 11.5

The proof of (11.11) in Section 11.5 writes `∫ H^* dm = ∫_0^∞ m{H^* > T} dT` and splits the range of `T`.
This file contains the measure theoretic part of the three ranges for a general function `H`
on a finite measure space:

* `lintegral_Ioc_meas_lt_le_small`: the range `(0,1]`, bounded by the dyadic sum over the
  thresholds `4^{-n}`;
* `lintegral_Ioc_meas_lt_le_middle`: the range `(1,A]`;
* `lintegral_meas_lt_mul_le`: the layer cake inequality
  `∫_0^∞ μ{M > ct} dt ≤ c^{-1} ∫ M dμ` for an `ℝ≥0∞`-valued `M`;
* `measurable_dyadMax`: the dyadic maximal function is measurable.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace StrongCarleson

variable {X : Type*} [MeasurableSpace X]

/-- Layer cake inequality with a scale `c`, for an `ℝ≥0∞`-valued measurable function:
`∫_0^∞ μ{M > ct} dt ≤ c^{-1} ∫ M dμ`. -/
theorem lintegral_meas_lt_mul_le (μ : Measure X) {M : X → ℝ≥0∞} (hM : Measurable M) {c : ℝ}
    (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal (c * t) < M x} ≤
      ENNReal.ofReal c⁻¹ * ∫⁻ x, M x ∂μ := by
  by_cases htop : ∫⁻ x, M x ∂μ = ∞
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hc)).ne']
    exact le_top
  have hfin : ∀ᵐ x ∂μ, M x < ∞ := ae_lt_top hM htop
  have key := lintegral_eq_lintegral_meas_lt μ (f := fun x => (M x).toReal / c)
    (Eventually.of_forall fun x => div_nonneg ENNReal.toReal_nonneg hc.le)
    (hM.ennreal_toReal.div_const c).aemeasurable
  have h1 : ∫⁻ x, ENNReal.ofReal ((M x).toReal / c) ∂μ =
      ENNReal.ofReal c⁻¹ * ∫⁻ x, M x ∂μ := by
    rw [← lintegral_const_mul _ hM]
    refine lintegral_congr_ae ?_
    filter_upwards [hfin] with x hx
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hc.le), ENNReal.ofReal_toReal hx.ne]
  have h2 : ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal (c * t) < M x} ≤
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < (M x).toReal / c} := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => measure_mono_ae ?_
    filter_upwards [hfin] with x hx hlt
    have h3 : c * t < (M x).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hc.le (le_of_lt ht)) hx.ne).1 hlt
    change t < (M x).toReal / c
    rw [lt_div_iff₀ hc]
    linarith
  exact h2.trans_eq (by rw [← key, h1])

variable (μ : Measure X) [IsFiniteMeasure μ] {H : X → ℝ}

/-- The contribution of an interval `(a,b]` to the layer cake integral. -/
theorem setLIntegral_Ioc_meas_lt_le {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, μ {x | t < H x} ≤ ENNReal.ofReal ((b - a) * (μ {x | a < H x}).toReal) := by
  calc ∫⁻ t in Ioc a b, μ {x | t < H x}
      ≤ ∫⁻ _ in Ioc a b, μ {x | a < H x} :=
        setLIntegral_mono' measurableSet_Ioc fun t ht =>
          measure_mono fun x hx => lt_trans ht.1 hx
    _ = μ {x | a < H x} * ENNReal.ofReal (b - a) := by
        rw [setLIntegral_const, Real.volume_Ioc]
    _ = ENNReal.ofReal ((b - a) * (μ {x | a < H x}).toReal) := by
        rw [mul_comm, ENNReal.ofReal_mul (by linarith),
          ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- The range `0 < T ≤ 1` of Section 11.5: the layer cake integral is bounded by three times
the dyadic sum over the thresholds `4^{-n}`. -/
theorem lintegral_Ioc_meas_lt_le_small {B : ℝ}
    (h : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      (4 : ℝ)⁻¹ ^ n * (μ {x | (4 : ℝ)⁻¹ ^ n < H x}).toReal ≤ B) :
    ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < H x} ≤ ENNReal.ofReal (3 * B) := by
  set a : ℕ → ℝ := fun n => (4 : ℝ)⁻¹ ^ n * (μ {x | (4 : ℝ)⁻¹ ^ n < H x}).toReal with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have hcover : Ioc (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Ioc ((4 : ℝ)⁻¹ ^ (n + 1)) ((4 : ℝ)⁻¹ ^ n) := by
    intro t ht
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ht.1 ht.2
      (by norm_num : (0 : ℝ) < 4⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)
    exact mem_iUnion.2 ⟨n, hn1, hn2⟩
  have hterm : ∀ n : ℕ, ∫⁻ t in Ioc ((4 : ℝ)⁻¹ ^ (n + 1)) ((4 : ℝ)⁻¹ ^ n),
      μ {x | t < H x} ≤ ENNReal.ofReal (3 * a (n + 1)) := by
    intro n
    refine (setLIntegral_Ioc_meas_lt_le μ
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n))).trans_eq ?_
    have h4 : (4 : ℝ)⁻¹ ^ n - (4 : ℝ)⁻¹ ^ (n + 1) = 3 * (4 : ℝ)⁻¹ ^ (n + 1) := by
      rw [pow_succ]
      ring
    rw [ha, h4, mul_assoc]
  calc ∫⁻ t in Ioc (0 : ℝ) 1, μ {x | t < H x}
      ≤ ∫⁻ t in ⋃ n : ℕ, Ioc ((4 : ℝ)⁻¹ ^ (n + 1)) ((4 : ℝ)⁻¹ ^ n), μ {x | t < H x} :=
        lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ∫⁻ t in Ioc ((4 : ℝ)⁻¹ ^ (n + 1)) ((4 : ℝ)⁻¹ ^ n), μ {x | t < H x} :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (3 * a (n + 1)) := tsum_le_tsum hterm
    _ ≤ ENNReal.ofReal (3 * B) := by
        refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (by norm_num) (ha0 _),
          ← Finset.mul_sum]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        have h5 : ∑ n ∈ Finset.range (M + 1), a n ≤ B := h (M + 1)
        rw [Finset.sum_range_succ'] at h5
        linarith [ha0 0]

/-- The range `1 < T ≤ A` of Section 11.5. -/
theorem lintegral_Ioc_meas_lt_le_middle {A B : ℝ} (hA : 1 ≤ A)
    (h : (μ {x | 1 < H x}).toReal ≤ B) :
    ∫⁻ t in Ioc (1 : ℝ) A, μ {x | t < H x} ≤ ENNReal.ofReal ((A - 1) * B) :=
  (setLIntegral_Ioc_meas_lt_le μ hA).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by linarith)))

/-- `∫_A^∞ t^{-2} dt ≤ 1` for `A ≥ 1`. -/
theorem lintegral_Ioi_rpow_neg_two_le {A : ℝ} (hA : 1 ≤ A) :
    ∫⁻ t in Ioi A, ENNReal.ofReal (t ^ (-2 : ℝ)) ≤ 1 := by
  calc ∫⁻ t in Ioi A, ENNReal.ofReal (t ^ (-2 : ℝ))
      ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        lintegral_mono_set (Ioi_subset_Ioi hA)
    _ = ENNReal.ofReal (∫ t in Ioi (1 : ℝ), t ^ (-2 : ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _
    _ = 1 := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]
        norm_num

/-- The dyadic maximal function is measurable. -/
theorem measurable_dyadMax (h : ℂ → ℝ) : Measurable (dyadMax h) := by
  unfold dyadMax
  refine Measurable.iSup fun n => ENNReal.measurable_ofReal.comp ?_
  exact (measurable_of_finite fun i : Fin (2 ^ n) => h (Arc.mk n i).center).comp
    (WeakCarleson.measurable_dyadicIndex n)

end StrongCarleson
