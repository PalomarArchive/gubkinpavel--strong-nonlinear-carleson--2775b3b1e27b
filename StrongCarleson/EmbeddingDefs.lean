module

public import StrongCarleson.HypDefs

/-!
# The embedding `Υ : 𝔻 → ℓ²`: definitions

Section 4.2 of the manuscript. The Hilbert space `ℓ²` of the manuscript is
`L2 = lp (fun _ : ℕ => ℂ) 2`; the coordinate `l : ℕ` corresponds to the index `l + 1` of the
manuscript.

* `Ups v` is `Υ(v) = (v^l / √l)_{l ≥ 1}` for `‖v‖ < 1`, and `0` outside the open disk;
* `Ups_apply`, `Ups_zero`: coordinates;
* `L2_hasSum_norm_sq`: `‖c‖² = ∑ ‖c_l‖²` in `L2`;
* `tsum_norm_Ups_tail_le`: an explicit bound of the tails of `‖Υ(v)‖²`, uniform on `‖v‖ ≤ ρ < 1`;
* `analyticOnNhd_Ups_coord`: the coordinates of `Υ` are analytic in the disk.
-/

@[expose] public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

/-- The Hilbert space `ℓ²` of square-summable complex sequences. The coordinate `l : ℕ`
corresponds to the index `l + 1` of the manuscript. -/
abbrev L2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- In `ℓ²`, `‖c‖² = ∑ ‖c_l‖²`. -/
theorem L2_hasSum_norm_sq (c : L2) : HasSum (fun l => ‖c l‖ ^ 2) (‖c‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) c
  simpa using h

theorem L2_norm_sq_eq_tsum (c : L2) : ‖c‖ ^ 2 = ∑' l, ‖c l‖ ^ 2 :=
  (L2_hasSum_norm_sq c).tsum_eq.symm

theorem L2_summable_norm_sq (c : L2) : Summable fun l => ‖c l‖ ^ 2 :=
  (L2_hasSum_norm_sq c).summable

/-- A sequence dominated in squared norm by a summable sequence is in `ℓ²`. -/
theorem memℓp_two_of_le {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g)
    (h : ∀ l, ‖f l‖ ^ 2 ≤ g l) : Memℓp (E := fun _ : ℕ => ℂ) f 2 := by
  apply memℓp_gen
  refine Summable.of_nonneg_of_le (fun l => by positivity) (fun l => ?_) hg
  simpa using h l

/-- The coordinates of `Υ(v)`: `v^(l+1) / √(l+1)`. -/
def upsCoord (v : ℂ) (l : ℕ) : ℂ := v ^ (l + 1) / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ)

theorem norm_upsCoord_sq (v : ℂ) (l : ℕ) :
    ‖upsCoord v l‖ ^ 2 = (‖v‖ ^ 2) ^ (l + 1) / ((l : ℝ) + 1) := by
  rw [upsCoord, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem norm_upsCoord_sq_le (v : ℂ) (l : ℕ) : ‖upsCoord v l‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (l + 1) := by
  rw [norm_upsCoord_sq]
  exact div_le_self (by positivity) (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])

theorem memℓp_upsCoord {v : ℂ} (hv : ‖v‖ < 1) : Memℓp (E := fun _ : ℕ => ℂ) (upsCoord v) 2 := by
  have hs : Summable fun l : ℕ => (‖v‖ ^ 2) ^ (l + 1) :=
    (summable_nat_add_iff 1).2
      (summable_geometric_of_lt_one (by positivity) (by nlinarith [norm_nonneg v]))
  exact memℓp_two_of_le hs (norm_upsCoord_sq_le v)

/-- The embedding `Υ : 𝔻 → ℓ²`, `Υ(v) = (v^l / √l)_{l ≥ 1}` (Section 4.2), extended by `0`
outside the open unit disk. -/
def Ups (v : ℂ) : L2 := if hv : ‖v‖ < 1 then ⟨upsCoord v, memℓp_upsCoord hv⟩ else 0

theorem Ups_coe {v : ℂ} (hv : ‖v‖ < 1) (l : ℕ) : (Ups v) l = upsCoord v l := by
  simp [Ups, hv]

/-- Coordinates of `Υ(v)` in the disk. -/
theorem Ups_apply {v : ℂ} (hv : ‖v‖ < 1) (l : ℕ) :
    (Ups v) l = v ^ (l + 1) / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ) :=
  Ups_coe hv l

theorem Ups_of_one_le {v : ℂ} (hv : 1 ≤ ‖v‖) : Ups v = 0 := by
  simp [Ups, not_lt.2 hv]

@[simp]
theorem Ups_zero : Ups 0 = 0 := by
  ext l
  simp [Ups_apply (v := 0) (by simp)]

theorem norm_Ups_apply_sq_le {v : ℂ} (hv : ‖v‖ < 1) (l : ℕ) :
    ‖(Ups v) l‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (l + 1) := by
  rw [Ups_coe hv]
  exact norm_upsCoord_sq_le v l

/-- Tail estimate for `‖Υ(v)‖²`, uniform on `‖v‖ ≤ ρ < 1`:
`∑_{l ≥ L} ‖Υ(v)_l‖² ≤ ρ^(2(L+1)) / (1 - ρ²)`. -/
theorem tsum_norm_Ups_tail_le {ρ : ℝ} (hρ : ρ < 1) {v : ℂ} (hv : ‖v‖ ≤ ρ) (L : ℕ) :
    ∑' l, ‖(Ups v) (l + L)‖ ^ 2 ≤ ρ ^ (2 * (L + 1)) / (1 - ρ ^ 2) := by
  have h0 : 0 ≤ ρ := (norm_nonneg v).trans hv
  have h1 : ρ ^ 2 < 1 := by nlinarith
  have hgeo := (hasSum_geometric_of_lt_one (sq_nonneg ρ) h1).mul_left (ρ ^ (2 * (L + 1)))
  have hsum : Summable fun l => ‖(Ups v) (l + L)‖ ^ 2 :=
    (summable_nat_add_iff L).2 (L2_summable_norm_sq (Ups v))
  rw [div_eq_mul_inv]
  refine hasSum_le (fun l => ?_) hsum.hasSum hgeo
  calc ‖(Ups v) (l + L)‖ ^ 2 ≤ (‖v‖ ^ 2) ^ (l + L + 1) :=
        norm_Ups_apply_sq_le (hv.trans_lt hρ) _
    _ ≤ (ρ ^ 2) ^ (l + L + 1) := by gcongr
    _ = ρ ^ (2 * (L + 1)) * (ρ ^ 2) ^ l := by ring

/-- The tails of `‖Υ(v)‖²` tend to zero uniformly on `‖v‖ ≤ ρ < 1`. -/
theorem tendsto_Ups_tail_bound {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Filter.Tendsto (fun L : ℕ => ρ ^ (2 * (L + 1)) / (1 - ρ ^ 2)) Filter.atTop (nhds 0) := by
  have h1 : ρ ^ 2 < 1 := by nlinarith
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ) h1).comp
    (Filter.tendsto_add_atTop_nat 1)).div_const (1 - ρ ^ 2)
  simpa [Function.comp_def, pow_mul] using h

/-- Each coordinate of `Υ` is analytic in the open unit disk (it is a monomial there). -/
theorem analyticOnNhd_Ups_coord (l : ℕ) :
    AnalyticOnNhd ℂ (fun v => (Ups v) l) (Metric.ball 0 1) := by
  intro v hv
  have hpoly : AnalyticAt ℂ (fun v : ℂ => v ^ (l + 1) / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ)) v :=
    (analyticAt_id.pow _).div_const
  refine hpoly.congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
  exact (Ups_apply (by simpa using hw) l).symm

end StrongCarleson
