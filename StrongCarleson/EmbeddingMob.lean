module

public import StrongCarleson.EmbeddingKernel
public import StrongCarleson.IsometryExtend

/-!
# The embedding `Υ : 𝔻 → ℓ²`: totality and the isometries `𝖳_a`

Lemma 4.7 (ii) of the manuscript.

* `eq_zero_of_forall_inner_Ups_eq_zero`: a vector of `ℓ²` orthogonal to every `Υ(v)` is zero
  (uniqueness of the coefficients of a power series);
* `span_Ups_topologicalClosure`: the linear span of `{Υ(v)}` is dense in `ℓ²`;
* `Tmob a` is `𝖳_a`, a linear isometry of `ℓ²` with
  `Tmob a (Ups v) = Ups (mob a v) - Ups a`, formula (4.14) (`Tmob_Ups`);
* `Tmob_unique`: `𝖳_a` is determined by (4.14);
* `Tmob_neg_comp`, `Tmob_surjective`: `𝖳_{-a} 𝖳_a = 1`, so `𝖳_a` is unitary.
-/

@[expose] public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

/-! ### Totality of the family `Υ(v)` -/

/-- The inner product `⟪Υ(v), c⟫` as a power series in `conj v`. -/
theorem hasSum_inner_Ups_left (c : L2) {v : ℂ} (hv : ‖v‖ < 1) :
    HasSum (fun l : ℕ => (conj v) ^ (l + 1) * (c l / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ)))
      ⟪Ups v, c⟫_ℂ := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (Ups v) c
  refine h.congr_fun fun l => ?_
  rw [Ups_apply hv]
  simp [div_eq_mul_inv]
  ring

/-- A power series `∑ b_l z^(l+1)` which vanishes identically in the unit disk has zero
coefficients. -/
theorem eq_zero_of_forall_hasSum_pow_succ {b : ℕ → ℂ}
    (h : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun l : ℕ => z ^ (l + 1) * b l) 0) : b = 0 := by
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else b (n - 1)
  have ha : HasFPowerSeriesAt (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
    have hz' : ‖z‖ < 1 := by simpa using hz
    have h1 := h z hz'
    simp only [FormalMultilinearSeries.coeff_ofScalars, Pi.zero_apply, smul_eq_mul]
    rw [← hasSum_nat_add_iff' 1]
    simpa [a] using h1
  have h0 := ha.eq_zero
  rw [FormalMultilinearSeries.ofScalars_series_eq_zero] at h0
  funext l
  have h1 := congrFun h0 (l + 1)
  simpa [a] using h1

/-- If `c ∈ ℓ²` is orthogonal to every `Υ(v)`, `v ∈ 𝔻`, then `c = 0`
(proof of Lemma 4.7 (ii)). -/
theorem eq_zero_of_forall_inner_Ups_eq_zero {c : L2}
    (h : ∀ v : ℂ, ‖v‖ < 1 → ⟪Ups v, c⟫_ℂ = 0) : c = 0 := by
  have hb : (fun l : ℕ => c l / ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ)) = 0 := by
    apply eq_zero_of_forall_hasSum_pow_succ
    intro z hz
    have hz' : ‖conj z‖ < 1 := by simpa using hz
    have h1 := hasSum_inner_Ups_left c hz'
    rw [h _ hz'] at h1
    simpa using h1
  ext l
  have h1 := congrFun hb l
  have hne : ((Real.sqrt ((l : ℝ) + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  simpa [hne] using h1

/-- The family `Υ(v)` is total in `ℓ²` (proof of Lemma 4.7 (ii)). -/
theorem span_Ups_topologicalClosure :
    (Submodule.span ℂ (Set.range Ups)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro c hc
  apply eq_zero_of_forall_inner_Ups_eq_zero
  intro v _
  exact (Submodule.mem_orthogonal _ _).1 hc (Ups v) (Submodule.subset_span ⟨v, rfl⟩)

/-- The same with the family indexed by the points of the open disk. -/
theorem span_Ups_ball_topologicalClosure :
    (Submodule.span ℂ (Ups '' Metric.ball 0 1)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro c hc
  apply eq_zero_of_forall_inner_Ups_eq_zero
  intro v hv
  exact (Submodule.mem_orthogonal _ _).1 hc (Ups v)
    (Submodule.subset_span ⟨v, by simpa using hv, rfl⟩)

/-! ### The isometries `𝖳_a` -/

/-- The prescribed image of `Υ(v)` under `𝖳_a`: `Υ(φ_a(v)) - Υ(a)` in the disk, `0` outside. -/
def mobTarget (a v : ℂ) : L2 := if ‖v‖ < 1 then Ups (mob a v) - Ups a else 0

theorem inner_mobTarget {a : ℂ} (ha : ‖a‖ < 1) (v w : ℂ) :
    ⟪mobTarget a v, mobTarget a w⟫_ℂ = ⟪Ups v, Ups w⟫_ℂ := by
  by_cases hv : ‖v‖ < 1
  · by_cases hw : ‖w‖ < 1
    · simp only [mobTarget, hv, hw, ite_true]
      exact inner_Ups_mob_sub ha hw hv
    · simp [mobTarget, hw, Ups_of_one_le (not_lt.1 hw)]
  · simp [mobTarget, hv, Ups_of_one_le (not_lt.1 hv)]

theorem exists_Tmob {a : ℂ} (ha : ‖a‖ < 1) :
    ∃ T : L2 →ₗᵢ[ℂ] L2, ∀ v, T (Ups v) = mobTarget a v :=
  exists_linearIsometry_of_inner_eq (inner_mobTarget ha) span_Ups_topologicalClosure

/-- The operator `𝖳_a` of Lemma 4.7 (ii): a linear isometry of `ℓ²` with
`𝖳_a Υ(v) = Υ(φ_a(v)) - Υ(a)`. For `‖a‖ ≥ 1` it is the identity. -/
def Tmob (a : ℂ) : L2 →ₗᵢ[ℂ] L2 :=
  if ha : ‖a‖ < 1 then Classical.choose (exists_Tmob ha) else LinearIsometry.id

/-- Formula (4.14): `𝖳_a Υ(v) = Υ(φ_a(v)) - Υ(a)`. -/
theorem Tmob_Ups {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) :
    Tmob a (Ups v) = Ups (mob a v) - Ups a := by
  have h := Classical.choose_spec (exists_Tmob ha) v
  simpa [Tmob, ha, mobTarget, hv] using h

/-- `𝖳_a (Υ(v) - Υ(w)) = Υ(φ_a(v)) - Υ(φ_a(w))`: the translation `Υ(a)` cancels. -/
theorem Tmob_Ups_sub {a v w : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) :
    Tmob a (Ups v - Ups w) = Ups (mob a v) - Ups (mob a w) := by
  rw [map_sub, Tmob_Ups ha hv, Tmob_Ups ha hw]
  abel

theorem norm_Tmob (a : ℂ) (c : L2) : ‖Tmob a c‖ = ‖c‖ := (Tmob a).norm_map c

/-- `𝖳_a` is the only continuous linear map satisfying (4.14). -/
theorem Tmob_unique {a : ℂ} (ha : ‖a‖ < 1) {S : L2 →L[ℂ] L2}
    (hS : ∀ v : ℂ, ‖v‖ < 1 → S (Ups v) = Ups (mob a v) - Ups a) :
    S = (Tmob a).toContinuousLinearMap := by
  refine continuousLinearMap_ext_of_dense_span span_Ups_topologicalClosure fun v => ?_
  by_cases hv : ‖v‖ < 1
  · rw [hS v hv]
    exact (Tmob_Ups ha hv).symm
  · simp [Ups_of_one_le (not_lt.1 hv)]

theorem mob_neg_mob' {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ < 1) : mob (-a) (mob a v) = v := by
  have h1 : 1 + conj a * v ≠ 0 := one_add_conj_mul_ne_zero ha hv.le
  have h2 : (1 : ℂ) - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha
  have e1 : (v + a) / (1 + conj a * v) + -a = v * (1 - conj a * a) / (1 + conj a * v) := by
    rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
    ring
  have e2 : 1 + -conj a * ((v + a) / (1 + conj a * v)) =
      (1 - conj a * a) / (1 + conj a * v) := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  simp only [mob, map_neg]
  rw [e1, e2, div_div_div_cancel_right₀ h1, mul_div_assoc, div_self h2, mul_one]

/-- `𝖳_{-a} 𝖳_a = 1`. -/
theorem Tmob_neg_comp {a : ℂ} (ha : ‖a‖ < 1) :
    (Tmob (-a)).comp (Tmob a) = LinearIsometry.id := by
  have hna : ‖-a‖ < 1 := by simpa using ha
  refine linearIsometry_ext_of_dense_span span_Ups_topologicalClosure fun v => ?_
  by_cases hv : ‖v‖ < 1
  · have h0 : mob (-a) a = 0 := by simp [mob]
    change Tmob (-a) (Tmob a (Ups v)) = Ups v
    rw [Tmob_Ups ha hv, map_sub, Tmob_Ups hna (norm_mob_lt_one ha hv),
      Tmob_Ups hna ha, mob_neg_mob' ha hv, h0]
    simp
  · simp [Ups_of_one_le (not_lt.1 hv)]

/-- `𝖳_a` is surjective, hence unitary (Lemma 4.7 (ii)). -/
theorem Tmob_surjective {a : ℂ} (ha : ‖a‖ < 1) : Function.Surjective (Tmob a) := by
  intro c
  have hna : ‖-a‖ < 1 := by simpa using ha
  have h := Tmob_neg_comp hna
  rw [neg_neg] at h
  exact ⟨Tmob (-a) c, by simpa using congrArg (fun T : L2 →ₗᵢ[ℂ] L2 => T c) h⟩

end StrongCarleson
