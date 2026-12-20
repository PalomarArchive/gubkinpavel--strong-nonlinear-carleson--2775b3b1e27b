module

public import StrongCarleson.MeshEvolution

/-!
# Cell averages converge in `L¹`

Section 13, Step 3 of the proof of estimate (1.2) of Theorem 1.1. For a potential integrable on
`[0,𝖱]` and meshes `τ_n → 0` for which `𝖱` is a grid point, the cell averages `c_j/τ` converge to
`f` in `L¹(0,𝖱)`. The proof compares with a compactly supported continuous `g`: on each cell `∫ |avg
f − f| ≤ 2 ∫ |f − g| + τ ω_g(τ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace StrongCarleson

namespace Sec13

/-- The cell average `c_j/τ` of `f` on the cell containing `v`. -/
def cellAvg (f : ℝ → ℂ) (τ : ℝ) (v : ℝ) : ℂ := cellInt f τ ⌊v / τ⌋₊ / (τ : ℂ)

/-- Integrals over a union of consecutive cells. -/
theorem integral_eq_sum_cells {Φ : ℝ → ℝ} {τ : ℝ} (m : ℕ)
    (hΦ : ∀ i < m, IntervalIntegrable Φ volume ((i : ℝ) * τ) (((i : ℝ) + 1) * τ)) :
    ∫ v in (0 : ℝ)..(m : ℝ) * τ, Φ v =
      ∑ i ∈ Finset.range m, ∫ v in (i : ℝ) * τ..((i : ℝ) + 1) * τ, Φ v := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := Φ)
    (a := fun i : ℕ => (i : ℝ) * τ) (n := m) (fun i hi => by
      have := hΦ i hi
      rwa [show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring] at this)
  simp only [Nat.cast_zero, zero_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring]

/-- A function that is integrable on each cell is integrable on their union. -/
theorem intervalIntegrable_of_cells {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {τ : ℝ}
    (m : ℕ) (h : ∀ i < m, IntervalIntegrable φ volume ((i : ℝ) * τ) (((i : ℝ) + 1) * τ)) :
    IntervalIntegrable φ volume 0 ((m : ℝ) * τ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h m (by omega)
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
    exact h1.trans h2

/-- A cell inside `[0, mτ]`. -/
theorem intervalIntegrable_cell {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {τ : ℝ}
    (hτ : 0 < τ) {m i : ℕ} (hi : i < m) (h : IntervalIntegrable φ volume 0 ((m : ℝ) * τ)) :
    IntervalIntegrable φ volume ((i : ℝ) * τ) (((i : ℝ) + 1) * τ) := by
  refine h.mono_set ?_
  have h2 : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ (m : ℝ) * τ := by positivity
  have h1 : (i : ℝ) * τ ≤ ((i : ℝ) + 1) * τ := by nlinarith
  rw [uIcc_of_le h0, uIcc_of_le h1]
  exact Icc_subset_Icc (by positivity) (mul_le_mul_of_nonneg_right h2 hτ.le)

theorem cellAvg_eq {f : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) {j : ℕ} {v : ℝ}
    (hv : v ∈ Ico ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)) :
    cellAvg f τ v = cellInt f τ j / (τ : ℂ) := by
  rw [cellAvg, natFloor_div_eq hτ hv.1 hv.2]

/-- **One cell.** -/
theorem integral_cellAvg_sub_le {f g : ℝ → ℂ} {τ ω : ℝ} (hτ : 0 < τ) (j : ℕ)
    (hf : IntervalIntegrable f volume ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)) (hg : Continuous g)
    (hω : ∀ y v, |y - v| ≤ τ → ‖g y - g v‖ ≤ ω) :
    IntervalIntegrable (fun v => ‖cellAvg f τ v - f v‖) volume ((j : ℝ) * τ)
        (((j : ℝ) + 1) * τ) ∧
      ∫ v in (j : ℝ) * τ..((j : ℝ) + 1) * τ, ‖cellAvg f τ v - f v‖ ≤
        2 * (∫ v in (j : ℝ) * τ..((j : ℝ) + 1) * τ, ‖f v - g v‖) + τ * ω := by
  set a := (j : ℝ) * τ
  set b := ((j : ℝ) + 1) * τ
  have hab : a ≤ b := by simp only [a, b]; nlinarith
  have hba : b - a = τ := by simp only [a, b]; ring
  have hgI : IntervalIntegrable g volume a b := hg.intervalIntegrable _ _
  set c := cellInt f τ j
  set d := ∫ y in a..b, g y
  have hτc : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  -- the average differs from `f` only by a constant on the cell
  have hae : ∀ᵐ v ∂volume, v ∈ Ι a b → ‖cellAvg f τ v - f v‖ = ‖c / (τ : ℂ) - f v‖ := by
    filter_upwards [(countable_singleton b).ae_notMem volume] with v hv hvI
    rw [uIoc_of_le hab] at hvI
    rw [cellAvg_eq hτ ⟨hvI.1.le, lt_of_le_of_ne hvI.2 hv⟩]
  have hint0 : IntervalIntegrable (fun v => ‖c / (τ : ℂ) - f v‖) volume a b :=
    (intervalIntegrable_const.sub hf).norm
  have hint : IntervalIntegrable (fun v => ‖cellAvg f τ v - f v‖) volume a b := by
    refine hint0.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with v hv hvI
    exact (hv hvI).symm
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae]
  -- pointwise bound
  have hgω : ∀ v ∈ Icc a b, ‖d / (τ : ℂ) - g v‖ ≤ ω := by
    intro v hv
    have hd : d / (τ : ℂ) - g v = (∫ y in a..b, (g y - g v)) / (τ : ℂ) := by
      rw [intervalIntegral.integral_sub hgI intervalIntegrable_const,
        intervalIntegral.integral_const, hba]
      field_simp
      simp [d]
    rw [hd, norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    rw [div_le_iff₀ hτ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ω) fun y hy => ?_).trans ?_
    · rw [uIoc_of_le hab] at hy
      refine hω y v ?_
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hv.1, hv.2]
    · rw [abs_of_nonneg (by linarith), hba, mul_comm]
  have hpt : ∀ v ∈ Icc a b, ‖c / (τ : ℂ) - f v‖ ≤
      ‖c - d‖ / τ + ω + ‖f v - g v‖ := by
    intro v hv
    have hid : c / (τ : ℂ) - f v = (c - d) / (τ : ℂ) + (d / (τ : ℂ) - g v) - (f v - g v) := by
      field_simp; ring
    rw [hid]
    have h1 : ‖(c - d) / (τ : ℂ)‖ = ‖c - d‖ / τ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    have := norm_sub_le ((c - d) / (τ : ℂ) + (d / (τ : ℂ) - g v)) (f v - g v)
    have := norm_add_le ((c - d) / (τ : ℂ)) (d / (τ : ℂ) - g v)
    linarith [hgω v hv]
  have hfg : IntervalIntegrable (fun v => ‖f v - g v‖) volume a b := (hf.sub hgI).norm
  have hcd : ‖c - d‖ ≤ ∫ v in a..b, ‖f v - g v‖ := by
    have : c - d = ∫ v in a..b, (f v - g v) := (intervalIntegral.integral_sub hf hgI).symm
    rw [this]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  calc ∫ v in a..b, ‖c / (τ : ℂ) - f v‖
      ≤ ∫ v in a..b, (‖c - d‖ / τ + ω + ‖f v - g v‖) :=
        intervalIntegral.integral_mono_on hab hint0 (intervalIntegrable_const.add hfg) hpt
    _ = (b - a) * (‖c - d‖ / τ + ω) + ∫ v in a..b, ‖f v - g v‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hfg,
          intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 2 * (∫ v in a..b, ‖f v - g v‖) + τ * ω := by
        rw [hba, mul_add, mul_div_cancel₀ _ hτ.ne']
        linarith

/-- **Cell averages converge in `L¹(0,𝖱)`.** -/
theorem tendsto_integral_cellAvg_sub {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume 0 R) {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto τ atTop (𝓝 0)) (hgrid : ∀ n, ∃ m : ℕ, R = (m : ℝ) * τ n) :
    Tendsto (fun n => ∫ v in (0 : ℝ)..R, ‖cellAvg f (τ n) v - f v‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- approximate the truncated potential by a continuous compactly supported function
  have hF₀ : Integrable ((Ioc 0 R).indicator f) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact hf.1
  obtain ⟨g, hgc, hgle, hgcont, -⟩ :=
    hF₀.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  have hguc := hgc.uniformContinuous_of_continuous hgcont
  rw [Metric.uniformContinuous_iff] at hguc
  set ω := ε / (4 * (R + 1)) with hωdef
  have hR1 : 0 < R + 1 := by linarith
  obtain ⟨δ, hδ, hδω⟩ := hguc ω (by positivity)
  have hfgq : ∫ v in (0 : ℝ)..R, ‖f v - g v‖ ≤ ε / 4 := by
    rw [intervalIntegral.integral_of_le hR]
    calc ∫ v in Ioc 0 R, ‖f v - g v‖ = ∫ v in Ioc 0 R, ‖(Ioc 0 R).indicator f v - g v‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
          simp [indicator_of_mem hv]
      _ ≤ ∫ v, ‖(Ioc 0 R).indicator f v - g v‖ :=
          setIntegral_le_integral ((hF₀.sub (hgcont.integrable_of_hasCompactSupport hgc)).norm)
            (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ ε / 4 := hgle
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hτ0) δ hδ
  refine ⟨N₂, fun n hn => ?_⟩
  obtain ⟨m, hq⟩ := hgrid n
  have hτδ : τ n < δ := by
    have := hN₂ n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hτ n)] at this
  have hω' : ∀ y v, |y - v| ≤ τ n → ‖g y - g v‖ ≤ ω := fun y v h => by
    have := hδω (show dist y v < δ by rw [Real.dist_eq]; linarith)
    rw [dist_eq_norm] at this
    exact this.le
  -- the cells inside `[0,𝖱]`
  have hcellf : ∀ i < m, IntervalIntegrable f volume ((i : ℝ) * τ n) (((i : ℝ) + 1) * τ n) :=
    fun i hi => intervalIntegrable_cell (hτ n) hi (by rw [← hq]; exact hf)
  have hcell := fun i (hi : i < m) =>
    integral_cellAvg_sub_le (hτ n) i (hcellf i hi) hgcont hω'
  have hsum1 := integral_eq_sum_cells (Φ := fun v => ‖cellAvg f (τ n) v - f v‖) (τ := τ n) m
    fun i hi => (hcell i hi).1
  have hsum2 := integral_eq_sum_cells (Φ := fun v => ‖f v - g v‖) (τ := τ n) m
    fun i hi => ((hcellf i hi).sub (hgcont.intervalIntegrable _ _)).norm
  have hbound : ∫ v in (0 : ℝ)..R, ‖cellAvg f (τ n) v - f v‖ ≤
      2 * (∫ v in (0 : ℝ)..R, ‖f v - g v‖) + R * ω := by
    rw [hq, hsum1, hsum2, Finset.mul_sum]
    calc ∑ i ∈ Finset.range m, ∫ v in (i : ℝ) * τ n..((i : ℝ) + 1) * τ n,
          ‖cellAvg f (τ n) v - f v‖
        ≤ ∑ i ∈ Finset.range m, (2 * (∫ v in (i : ℝ) * τ n..((i : ℝ) + 1) * τ n,
            ‖f v - g v‖) + τ n * ω) :=
          Finset.sum_le_sum fun i hi => (hcell i (Finset.mem_range.1 hi)).2
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  ring
  have hnn : 0 ≤ ∫ v in (0 : ℝ)..R, ‖cellAvg f (τ n) v - f v‖ :=
    intervalIntegral.integral_nonneg hR fun _ _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hω1 : R * ω ≤ ε / 4 := by
    rw [hωdef, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end Sec13

end StrongCarleson
