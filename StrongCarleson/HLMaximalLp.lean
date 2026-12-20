module

public import StrongCarleson.HLMaximal

/-!
# The Hardy–Littlewood maximal function is bounded in `L^q`, `q > 1`

Fact (F7) of Section 2.1 of the manuscript, second part:
`∫ (HLmax φ)^q dm ≤ C_q ∫ |φ|^q dm` with `C_q = HLconst q = 3 · 2^q · q / (q - 1)`.

The proof is the Marcinkiewicz argument. For `t > 0` the function is cut at the level `t/2`,
the weak type estimate gives `m {HLmax φ > t} ≤ (6/t) ∫_{|φ| > t/2} |φ| dm`
(`measure_ofReal_lt_HLmax_le_trunc`), and the layer cake formula with Tonelli's theorem gives
the bound. The layer cake formula of Mathlib is stated for real functions; the version for
`ℝ≥0∞`-valued functions needed here is `lintegral_rpow_le_lintegral_meas_lt_mul`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace StrongCarleson

/-- The constant `C_q = 3 · 2^q · q / (q - 1)` of the `L^q` bound for the maximal function. -/
def HLconst (q : ℝ) : ℝ := 3 * 2 ^ q * q / (q - 1)

theorem HLconst_pos {q : ℝ} (hq : 1 < q) : 0 < HLconst q := by
  unfold HLconst
  have : 0 < q - 1 := by linarith
  positivity

variable {φ : UnitAddCircle → ℝ} {q : ℝ}

/-- The weak type estimate after cutting `φ` at the level `t/2`:
`m {HLmax φ > t} ≤ (6/t) ∫_{|φ| > t/2} |φ| dm`. -/
theorem measure_ofReal_lt_HLmax_le_trunc (φ : UnitAddCircle → ℝ) {t : ℝ} (ht : 0 < t) :
    mT {x | ENNReal.ofReal t < HLmax φ x} ≤
      ENNReal.ofReal (6 / t) * ∫⁻ x, (if t / 2 < |φ x| then ‖φ x‖ₑ else 0) ∂mT := by
  set ψ : UnitAddCircle → ℝ := fun x => if t / 2 < |φ x| then φ x else 0 with hψdef
  have hψ : ∀ x, ‖ψ x‖ₑ = if t / 2 < |φ x| then ‖φ x‖ₑ else 0 := fun x => by
    simp only [hψdef]
    split_ifs <;> simp
  have hle : ∀ x, ‖φ x‖ₑ ≤ ‖ψ x‖ₑ + ENNReal.ofReal (t / 2) := fun x => by
    rw [hψ]
    split_ifs with h
    · exact le_self_add
    · rw [zero_add, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (not_lt.1 h)
  have hsub : {x | ENNReal.ofReal t < HLmax φ x} ⊆
      {x | ENNReal.ofReal (t / 2) < HLmax ψ x} := by
    intro x (hx : ENNReal.ofReal t < HLmax φ x)
    have h1 := hx.trans_le (HLmax_le_add hle x)
    have h2 : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    rw [h2] at h1
    exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h1
  calc mT {x | ENNReal.ofReal t < HLmax φ x}
      ≤ mT {x | ENNReal.ofReal (t / 2) < HLmax ψ x} := measure_mono hsub
    _ ≤ ENNReal.ofReal (3 / (t / 2)) * ∫⁻ x, ‖ψ x‖ₑ ∂mT :=
        measure_ofReal_lt_HLmax_le ψ (by positivity)
    _ = ENNReal.ofReal (6 / t) * ∫⁻ x, (if t / 2 < |φ x| then ‖φ x‖ₑ else 0) ∂mT := by
        simp_rw [hψ]
        congr 2
        field_simp
        norm_num

/-- Layer cake inequality for an `ℝ≥0∞`-valued measurable function (the values may be infinite):
`∫ M^q dμ ≤ q ∫_0^∞ μ {M > t} t^{q-1} dt`. -/
theorem lintegral_rpow_le_lintegral_meas_lt_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {M : α → ℝ≥0∞} (hM : Measurable M) (hq : 0 < q) :
    ∫⁻ x, M x ^ q ∂μ ≤ ENNReal.ofReal q *
      ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < M x} * ENNReal.ofReal (t ^ (q - 1)) := by
  have hsup : ∀ x, M x ^ q = ⨆ n : ℕ, (M x ⊓ (n : ℝ≥0∞)) ^ q := fun x => by
    have h := (ENNReal.orderIsoRpow q hq).map_iSup fun n : ℕ => M x ⊓ (n : ℝ≥0∞)
    simp only [ENNReal.orderIsoRpow_apply] at h
    rw [← h, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  simp_rw [hsup]
  have hmeas : ∀ n : ℕ, Measurable fun x => (M x ⊓ (n : ℝ≥0∞)) ^ q := fun n =>
    (hM.inf measurable_const).pow_const q
  rw [lintegral_iSup hmeas fun m n hmn x =>
    ENNReal.rpow_le_rpow (inf_le_inf le_rfl (Nat.cast_le.2 hmn)) hq.le]
  refine iSup_le fun n => ?_
  have hfin : ∀ x, M x ⊓ (n : ℝ≥0∞) ≠ ∞ := fun x =>
    (inf_le_right.trans_lt (ENNReal.natCast_lt_top n)).ne
  have key := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun x => (M x ⊓ (n : ℝ≥0∞)).toReal)
    (Eventually.of_forall fun x => ENNReal.toReal_nonneg)
    (hM.inf measurable_const).ennreal_toReal.aemeasurable hq
  have h1 : ∀ x, ENNReal.ofReal ((M x ⊓ (n : ℝ≥0∞)).toReal ^ q) = (M x ⊓ (n : ℝ≥0∞)) ^ q :=
    fun x => by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
        ENNReal.ofReal_toReal (hfin x)]
  simp_rw [h1] at key
  rw [key]
  refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht =>
    mul_le_mul' (measure_mono fun x hx => ?_) le_rfl)
  exact ((ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt ht) (hfin x)).2 hx).trans_le inf_le_left

/-- `∫_0^a t^s dt = a^{s+1} / (s+1)` for `s > -1`, as a lower Lebesgue integral. -/
theorem lintegral_Ioo_rpow {s : ℝ} (hs : -1 < s) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ t in Ioo 0 a, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (a ^ (s + 1) / (s + 1)) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
    ← intervalIntegral.integral_of_le ha, integral_rpow (Or.inl hs),
    Real.zero_rpow (by linarith), sub_zero]
  · exact (intervalIntegral.intervalIntegrable_rpow' hs).1
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _

/-- The kernel of the Marcinkiewicz argument: `|φ(x)| t^{q-2}` on the set `t/2 < |φ(x)|`. -/
def HLkernel (φ : UnitAddCircle → ℝ) (q : ℝ) (x : UnitAddCircle) (t : ℝ) : ℝ≥0∞ :=
  if t / 2 < |φ x| then ‖φ x‖ₑ * ENNReal.ofReal (t ^ (q - 2)) else 0

theorem measurable_HLkernel (hφ : Measurable φ) (q : ℝ) :
    Measurable fun p : ℝ × UnitAddCircle => HLkernel φ q p.2 p.1 := by
  unfold HLkernel
  refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
  exact (hφ.comp measurable_snd).eNorm.mul
    (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _))

/-- The level set bound in terms of the kernel:
`m {HLmax φ > t} t^{q-1} ≤ 6 ∫ HLkernel φ q x t dm(x)`. -/
theorem measure_mul_rpow_le_lintegral_HLkernel (φ : UnitAddCircle → ℝ) (q : ℝ) {t : ℝ}
    (ht : 0 < t) :
    mT {x | ENNReal.ofReal t < HLmax φ x} * ENNReal.ofReal (t ^ (q - 1)) ≤
      6 * ∫⁻ x, HLkernel φ q x t ∂mT := by
  have hK : ∀ x, HLkernel φ q x t =
      (if t / 2 < |φ x| then ‖φ x‖ₑ else 0) * ENNReal.ofReal (t ^ (q - 2)) := fun x => by
    unfold HLkernel
    split_ifs <;> simp
  have hpow : ENNReal.ofReal (6 / t) * ENNReal.ofReal (t ^ (q - 1)) =
      6 * ENNReal.ofReal (t ^ (q - 2)) := by
    have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by simp
    rw [h6, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : t ^ (q - 1) = t ^ (q - 2) * t := by
      rw [← Real.rpow_add_one ht.ne']
      congr 1
      ring
    rw [this]
    field_simp
  simp_rw [hK]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  calc mT {x | ENNReal.ofReal t < HLmax φ x} * ENNReal.ofReal (t ^ (q - 1))
      ≤ ENNReal.ofReal (6 / t) * (∫⁻ x, (if t / 2 < |φ x| then ‖φ x‖ₑ else 0) ∂mT) *
        ENNReal.ofReal (t ^ (q - 1)) :=
        mul_le_mul' (measure_ofReal_lt_HLmax_le_trunc φ ht) le_rfl
    _ = 6 * ((∫⁻ x, (if t / 2 < |φ x| then ‖φ x‖ₑ else 0) ∂mT) *
        ENNReal.ofReal (t ^ (q - 2))) := by
        rw [mul_right_comm, hpow]
        ring

/-- The integral of the kernel in `t`:
`∫_0^∞ HLkernel φ q x t dt = 2^{q-1}/(q-1) · |φ(x)|^q`. -/
theorem lintegral_HLkernel (φ : UnitAddCircle → ℝ) (hq : 1 < q) (x : UnitAddCircle) :
    ∫⁻ t in Ioi (0 : ℝ), HLkernel φ q x t =
      ENNReal.ofReal (2 ^ (q - 1) / (q - 1)) * ‖φ x‖ₑ ^ q := by
  have hK : ∀ t, HLkernel φ q x t =
      (Iio (2 * |φ x|)).indicator (fun t => ‖φ x‖ₑ * ENNReal.ofReal (t ^ (q - 2))) t :=
    fun t => by
      have hiff : t / 2 < |φ x| ↔ t ∈ Iio (2 * |φ x|) := by
        rw [mem_Iio]
        constructor <;> intro h <;> linarith
      simp only [HLkernel, indicator, hiff]
  have hset : Iio (2 * |φ x|) ∩ Ioi (0 : ℝ) = Ioo 0 (2 * |φ x|) := by
    ext t
    simp [and_comm]
  simp_rw [hK]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, hset,
    lintegral_const_mul' _ _ eNorm_ne_top, lintegral_Ioo_rpow (by linarith) (by positivity),
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith),
    ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by
      have : 0 < q - 1 := by linarith
      positivity)]
  congr 1
  have h1 : q - 2 + 1 = q - 1 := by ring
  have h2 : |φ x| ^ q = |φ x| ^ (q - 1) * |φ x| := by
    conv_lhs => rw [show q = q - 1 + 1 by ring]
    rw [Real.rpow_add' (abs_nonneg _) (by linarith), Real.rpow_one]
  rw [h1, h2, Real.mul_rpow (by norm_num) (abs_nonneg _)]
  ring

/-- The `L^q` bound for a measurable function. -/
theorem lintegral_HLmax_rpow_le_of_measurable (hφ : Measurable φ) (hq : 1 < q) :
    ∫⁻ x, HLmax φ x ^ q ∂mT ≤ ENNReal.ofReal (HLconst q) * ∫⁻ x, ‖φ x‖ₑ ^ q ∂mT := by
  have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by simp
  have hq1 : 0 < q - 1 := by linarith
  calc ∫⁻ x, HLmax φ x ^ q ∂mT
      ≤ ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ),
          mT {x | ENNReal.ofReal t < HLmax φ x} * ENNReal.ofReal (t ^ (q - 1)) :=
        lintegral_rpow_le_lintegral_meas_lt_mul mT (measurable_HLmax φ) (by linarith)
    _ ≤ ENNReal.ofReal q * ∫⁻ t in Ioi (0 : ℝ), 6 * ∫⁻ x, HLkernel φ q x t ∂mT :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi fun t ht =>
          measure_mul_rpow_le_lintegral_HLkernel φ q ht)
    _ = ENNReal.ofReal q * (6 * ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), HLkernel φ q x t) ∂mT) := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_lintegral_swap]
        exact (measurable_HLkernel hφ q).aemeasurable
    _ = ENNReal.ofReal q *
          (6 * (ENNReal.ofReal (2 ^ (q - 1) / (q - 1)) * ∫⁻ x, ‖φ x‖ₑ ^ q ∂mT)) := by
        simp_rw [lintegral_HLkernel φ hq]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (HLconst q) * ∫⁻ x, ‖φ x‖ₑ ^ q ∂mT := by
        rw [← mul_assoc, ← mul_assoc, h6, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have h2 : (2 : ℝ) ^ q = 2 ^ (q - 1) * 2 := by
          rw [← Real.rpow_add_one (by norm_num)]
          congr 1
          ring
        rw [HLconst, h2]
        field_simp
        ring

/-- **The Hardy–Littlewood maximal theorem** on the circle, fact (F7) of the manuscript: for
`q > 1` and an a.e.-measurable `φ`,
`∫ (HLmax φ)^q dm ≤ C_q ∫ |φ|^q dm` with `C_q = HLconst q = 3 · 2^q · q / (q - 1)`. -/
theorem lintegral_HLmax_rpow_le (hφ : AEMeasurable φ mT) (hq : 1 < q) :
    ∫⁻ x, HLmax φ x ^ q ∂mT ≤ ENNReal.ofReal (HLconst q) * ∫⁻ x, ‖φ x‖ₑ ^ q ∂mT := by
  have h1 : HLmax φ = HLmax (hφ.mk φ) := HLmax_congr_ae hφ.ae_eq_mk
  have h2 : ∫⁻ x, ‖φ x‖ₑ ^ q ∂mT = ∫⁻ x, ‖hφ.mk φ x‖ₑ ^ q ∂mT :=
    lintegral_congr_ae (hφ.ae_eq_mk.mono fun x hx => by simp only [hx])
  rw [h1, h2]
  exact lintegral_HLmax_rpow_le_of_measurable hφ.measurable_mk hq

/-- The maximal theorem with the right-hand side written through `|φ|^q`. -/
theorem lintegral_HLmax_rpow_le_ofReal (hφ : AEMeasurable φ mT) (hq : 1 < q) :
    ∫⁻ x, HLmax φ x ^ q ∂mT ≤
      ENNReal.ofReal (HLconst q) * ∫⁻ x, ENNReal.ofReal (|φ x| ^ q) ∂mT := by
  refine (lintegral_HLmax_rpow_le hφ hq).trans_eq ?_
  congr 2
  funext x
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]

/-- The maximal theorem for real integrals: if `|φ|^q` is integrable, then so is
`(HLmax φ)^q` (taken with `ENNReal.toReal`), and
`∫ (HLmax φ)^q dm ≤ C_q ∫ |φ|^q dm`. -/
theorem integral_HLmax_toReal_rpow_le (hφ : AEMeasurable φ mT) (hq : 1 < q)
    (hint : Integrable (fun x => |φ x| ^ q) mT) :
    Integrable (fun x => (HLmax φ x).toReal ^ q) mT ∧
      ∫ x, (HLmax φ x).toReal ^ q ∂mT ≤ HLconst q * ∫ x, |φ x| ^ q ∂mT := by
  have hq0 : 0 ≤ q := by linarith
  have hnn : ∀ x, 0 ≤ |φ x| ^ q := fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hmeas : Measurable fun x => (HLmax φ x).toReal ^ q :=
    (measurable_HLmax φ).ennreal_toReal.pow_const q
  have hle : ∫⁻ x, ENNReal.ofReal ((HLmax φ x).toReal ^ q) ∂mT ≤
      ENNReal.ofReal (HLconst q * ∫ x, |φ x| ^ q ∂mT) := by
    rw [ENNReal.ofReal_mul (HLconst_pos hq).le,
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    refine le_trans (lintegral_mono fun x => ?_) (lintegral_HLmax_rpow_le_ofReal hφ hq)
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq0]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq0
  have hI : Integrable (fun x => (HLmax φ x).toReal ^ q) mT :=
    ⟨hmeas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
        Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      exact hle.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
    Real.rpow_nonneg ENNReal.toReal_nonneg _) hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (HLconst_pos hq).le (integral_nonneg hnn)) hle

end StrongCarleson
