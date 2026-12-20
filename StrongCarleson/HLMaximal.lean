module

public import StrongCarleson.Interfaces

/-!
# The Hardy–Littlewood maximal function on the circle

Fact (F7) of Section 2.1 of the manuscript, first part. `HLmax φ x` is the supremum of the
averages of `|φ|` over the arcs containing `x`; an arc is an open ball of the metric of
`UnitAddCircle`. This file contains

* the measure of an arc (`mT_ball`) and the doubling bound (`mT_ball_mul_le`);
* the basic properties of `HLmax`: it dominates every average (`laverage_ball_le_HLmax`), it is
  monotone in `|φ|`, lower semicontinuous and measurable;
* the weak type `(1,1)` estimate with the constant `3` (`measure_lt_HLmax_le`), proved with the
  Vitali covering theorem.

The strong type `(q,q)` estimate is in `StrongCarleson.HLMaximalLp`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace StrongCarleson

/-- The measure `m` is the standard volume of `UnitAddCircle`. -/
theorem mT_eq_volume : mT = (volume : Measure UnitAddCircle) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

/-- The measure of an arc: `m (ball y r) = min 1 (2r)`. -/
theorem mT_ball (y : UnitAddCircle) (r : ℝ) :
    mT (ball y r) = ENNReal.ofReal (min 1 (2 * r)) := by
  rw [mT_eq_volume]
  refine le_antisymm ?_ ?_
  · rw [← AddCircle.volume_closedBall]
    exact measure_mono ball_subset_closedBall
  · have h : Tendsto (fun s : ℝ => ENNReal.ofReal (min 1 (2 * s))) (𝓝[<] r)
        (𝓝 (ENNReal.ofReal (min 1 (2 * r)))) :=
      ((ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto r).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto h (eventually_nhdsWithin_of_forall fun s hs => ?_)
    rw [← AddCircle.volume_closedBall]
    exact measure_mono (closedBall_subset_ball hs)

theorem mT_ball_pos (y : UnitAddCircle) {r : ℝ} (hr : 0 < r) : 0 < mT (ball y r) := by
  rw [mT_ball, ENNReal.ofReal_pos]
  exact lt_min one_pos (by positivity)

theorem mT_ball_ne_zero (y : UnitAddCircle) {r : ℝ} (hr : 0 < r) : mT (ball y r) ≠ 0 :=
  (mT_ball_pos y hr).ne'

theorem mT_ball_ne_top (y : UnitAddCircle) (r : ℝ) : mT (ball y r) ≠ ∞ := by
  rw [mT_ball]
  exact ENNReal.ofReal_ne_top

/-- Doubling: enlarging the radius of an arc `τ` times enlarges its measure at most `τ` times. -/
theorem mT_ball_mul_le (y : UnitAddCircle) {τ : ℝ} (hτ : 1 ≤ τ) (r : ℝ) :
    mT (ball y (τ * r)) ≤ ENNReal.ofReal τ * mT (ball y r) := by
  rw [mT_ball, mT_ball, ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total 1 (2 * r) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

/-- An arc of radius greater than `1` is the whole circle, so the radius can be cut at `1`. -/
theorem ball_eq_ball_min_one (y : UnitAddCircle) (r : ℝ) : ball y r = ball y (min r 1) := by
  rcases le_total r 1 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have huniv : ∀ s : ℝ, 1 ≤ s → ball y s = univ := fun s hs => by
      refine eq_univ_of_forall fun x => ?_
      have h2 : ‖x - y‖ ≤ |(1 : ℝ)| / 2 := AddCircle.norm_le_half_period 1 one_ne_zero
      rw [abs_one] at h2
      rw [mem_ball, dist_eq_norm]
      linarith
    rw [huniv r h, huniv 1 le_rfl]

/-- Hardy–Littlewood maximal function on the circle, fact (F7) of the manuscript: the supremum of
the averages of `|φ|` over the arcs (open balls) containing the point. -/
def HLmax (φ : UnitAddCircle → ℝ) (x : UnitAddCircle) : ℝ≥0∞ :=
  ⨆ (y : UnitAddCircle) (r : ℝ) (_ : 0 < r) (_ : x ∈ ball y r),
    (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT

variable {φ ψ : UnitAddCircle → ℝ} {x y : UnitAddCircle} {r : ℝ} {c : ℝ≥0∞}

/-- The maximal function dominates the average of `|φ|` over every arc containing the point. -/
theorem laverage_ball_le_HLmax (φ : UnitAddCircle → ℝ) (hr : 0 < r) (hx : x ∈ ball y r) :
    (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT ≤ HLmax φ x :=
  le_iSup₂_of_le y r (le_iSup₂_of_le hr hx le_rfl)

theorem lt_HLmax_iff :
    c < HLmax φ x ↔ ∃ (y : UnitAddCircle) (r : ℝ), 0 < r ∧ x ∈ ball y r ∧
      c < (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT := by
  simp only [HLmax, lt_iSup_iff, exists_prop]

theorem HLmax_le_iff :
    HLmax φ x ≤ c ↔ ∀ (y : UnitAddCircle) (r : ℝ), 0 < r → x ∈ ball y r →
      (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT ≤ c := by
  simp only [HLmax, iSup_le_iff]

/-- The superlevel sets of the maximal function are open. -/
theorem isOpen_lt_HLmax (φ : UnitAddCircle → ℝ) (c : ℝ≥0∞) : IsOpen {x | c < HLmax φ x} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨y, r, hr, hxy, h⟩ := lt_HLmax_iff.1 hx
  filter_upwards [isOpen_ball.mem_nhds hxy] with x' hx'
  exact h.trans_le (laverage_ball_le_HLmax φ hr hx')

/-- The maximal function is lower semicontinuous. -/
theorem lowerSemicontinuous_HLmax (φ : UnitAddCircle → ℝ) : LowerSemicontinuous (HLmax φ) :=
  fun _ c hc => (isOpen_lt_HLmax φ c).mem_nhds hc

/-- The maximal function is measurable, for an arbitrary `φ`. -/
theorem measurable_HLmax (φ : UnitAddCircle → ℝ) : Measurable (HLmax φ) :=
  measurable_of_Ioi fun c => (isOpen_lt_HLmax φ c).measurableSet

/-- Monotonicity in `|φ|`, almost everywhere version. -/
theorem HLmax_mono_ae (h : ∀ᵐ t ∂mT, ‖φ t‖ₑ ≤ ‖ψ t‖ₑ) (x : UnitAddCircle) :
    HLmax φ x ≤ HLmax ψ x := by
  refine HLmax_le_iff.2 fun y r hr hx => le_trans ?_ (laverage_ball_le_HLmax ψ hr hx)
  exact mul_le_mul' le_rfl (lintegral_mono_ae (ae_restrict_of_ae h))

/-- Monotonicity in `|φ|`. -/
theorem HLmax_mono (h : ∀ t, ‖φ t‖ₑ ≤ ‖ψ t‖ₑ) (x : UnitAddCircle) : HLmax φ x ≤ HLmax ψ x :=
  HLmax_mono_ae (Eventually.of_forall h) x

/-- The maximal function depends only on the class of `φ` almost everywhere. -/
theorem HLmax_congr_ae (h : φ =ᵐ[mT] ψ) : HLmax φ = HLmax ψ := by
  funext x
  exact le_antisymm (HLmax_mono_ae (h.mono fun t ht => by rw [ht]) x)
    (HLmax_mono_ae (h.mono fun t ht => by rw [ht]) x)

theorem HLmax_abs (φ : UnitAddCircle → ℝ) : HLmax (fun t => |φ t|) = HLmax φ := by
  funext x
  exact le_antisymm (HLmax_mono (fun t => by rw [Real.eNorm_abs]) x)
    (HLmax_mono (fun t => by rw [Real.eNorm_abs]) x)

/-- If `|φ| ≤ |ψ| + c` then `HLmax φ ≤ HLmax ψ + c`. -/
theorem HLmax_le_add (h : ∀ t, ‖φ t‖ₑ ≤ ‖ψ t‖ₑ + c) (x : UnitAddCircle) :
    HLmax φ x ≤ HLmax ψ x + c := by
  refine HLmax_le_iff.2 fun y r hr hx => ?_
  have h0 := mT_ball_ne_zero y hr
  have ht := mT_ball_ne_top y r
  calc (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, ‖φ t‖ₑ ∂mT
      ≤ (mT (ball y r))⁻¹ * ∫⁻ t in ball y r, (‖ψ t‖ₑ + c) ∂mT := by
        gcongr
        exact h _
    _ = (mT (ball y r))⁻¹ * (∫⁻ t in ball y r, ‖ψ t‖ₑ ∂mT) + c := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_add, ← mul_assoc,
          mul_comm _ c, mul_assoc, ENNReal.inv_mul_cancel h0 ht, mul_one]
    _ ≤ HLmax ψ x + c := by
        gcongr
        exact laverage_ball_le_HLmax ψ hr hx

/-- Weak type `(1,1)` with the constant `τ > 3`: the Vitali covering argument. -/
theorem measure_lt_HLmax_le_aux (φ : UnitAddCircle → ℝ) (c : ℝ≥0∞) {τ : ℝ} (hτ : 3 < τ) :
    mT {x | c < HLmax φ x} ≤ ENNReal.ofReal τ * ((∫⁻ x, ‖φ x‖ₑ ∂mT) / c) := by
  let T : Set (UnitAddCircle × ℝ) := {a | 0 < a.2 ∧ a.2 ≤ 1 ∧
    c < (mT (ball a.1 a.2))⁻¹ * ∫⁻ t in ball a.1 a.2, ‖φ t‖ₑ ∂mT}
  obtain ⟨u, hut, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball T
    Prod.fst Prod.snd 1 (fun a ha => ha.2.1) τ hτ
  have hucount : u.Countable := hdisj.countable_of_isOpen (fun a _ => isOpen_ball)
    (fun a ha => nonempty_ball.2 (hut ha).1)
  have hsub : {x | c < HLmax φ x} ⊆ ⋃ b ∈ u, ball b.1 (τ * b.2) := by
    intro x hx
    obtain ⟨y, r, hr, hxy, h⟩ := lt_HLmax_iff.1 hx
    rw [ball_eq_ball_min_one] at hxy h
    obtain ⟨b, hb, hsub⟩ := hcov (y, min r 1) ⟨lt_min hr one_pos, min_le_right _ _, h⟩
    exact mem_iUnion₂.2 ⟨b, hb, hsub hxy⟩
  have hball : ∀ b ∈ u, mT (ball b.1 b.2) ≤ (∫⁻ t in ball b.1 b.2, ‖φ t‖ₑ ∂mT) / c := by
    intro b hb
    obtain ⟨hr, -, h⟩ := hut hb
    have hI : (∫⁻ t in ball b.1 b.2, ‖φ t‖ₑ ∂mT) ≠ 0 := fun h0 => by simp [h0] at h
    rw [ENNReal.le_div_iff_mul_le (Or.inr hI) (Or.inl h.ne_top), mul_comm]
    have := h.le
    rwa [← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl (mT_ball_ne_zero _ hr)) (Or.inl (mT_ball_ne_top _ _))]
      at this
  calc mT {x | c < HLmax φ x} ≤ mT (⋃ b ∈ u, ball b.1 (τ * b.2)) := measure_mono hsub
    _ ≤ ∑' b : u, mT (ball b.1.1 (τ * b.1.2)) := measure_biUnion_le _ hucount _
    _ ≤ ∑' b : u, ENNReal.ofReal τ * ((∫⁻ t in ball b.1.1 b.1.2, ‖φ t‖ₑ ∂mT) / c) :=
        tsum_le_tsum fun b =>
          (mT_ball_mul_le _ (by linarith) _).trans (by gcongr; exact hball b b.2)
    _ = ENNReal.ofReal τ * ((∫⁻ t in ⋃ b ∈ u, ball b.1 b.2, ‖φ t‖ₑ ∂mT) / c) := by
        rw [lintegral_biUnion hucount (fun _ _ => measurableSet_ball) hdisj, ENNReal.tsum_mul_left]
        simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    _ ≤ ENNReal.ofReal τ * ((∫⁻ x, ‖φ x‖ₑ ∂mT) / c) := by
        gcongr
        exact Measure.restrict_le_self

/-- **Weak type `(1,1)`** of the Hardy–Littlewood maximal function, fact (F7) of the manuscript,
with the constant `3`; no measurability of `φ` is needed. -/
theorem measure_lt_HLmax_le (φ : UnitAddCircle → ℝ) (c : ℝ≥0∞) :
    mT {x | c < HLmax φ x} ≤ 3 * ((∫⁻ x, ‖φ x‖ₑ ∂mT) / c) := by
  set A := (∫⁻ x, ‖φ x‖ₑ ∂mT) / c
  have h : Tendsto (fun τ : ℝ => ENNReal.ofReal τ * A) (𝓝[>] 3) (𝓝 (ENNReal.ofReal 3 * A)) :=
    ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto 3).mono_left nhdsWithin_le_nhds) (Or.inl (by simp))
  have h3 : ENNReal.ofReal 3 = 3 := by simp
  rw [h3] at h
  exact ge_of_tendsto h
    (eventually_nhdsWithin_of_forall fun τ hτ => measure_lt_HLmax_le_aux φ c hτ)

/-- Weak type `(1,1)` at a real level `t > 0`:
`m {HLmax φ > t} ≤ (3 / t) ∫ |φ| dm`. -/
theorem measure_ofReal_lt_HLmax_le (φ : UnitAddCircle → ℝ) {t : ℝ} (ht : 0 < t) :
    mT {x | ENNReal.ofReal t < HLmax φ x} ≤ ENNReal.ofReal (3 / t) * ∫⁻ x, ‖φ x‖ₑ ∂mT := by
  refine (measure_lt_HLmax_le φ _).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos ht, div_eq_mul_inv, div_eq_mul_inv]
  simp only [ENNReal.ofReal_ofNat]
  ring

/-- If `φ` has a finite integral, its maximal function is finite almost everywhere. -/
theorem ae_HLmax_lt_top (h : ∫⁻ x, ‖φ x‖ₑ ∂mT ≠ ∞) : ∀ᵐ x ∂mT, HLmax φ x < ∞ := by
  have key : mT {x | HLmax φ x = ∞} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    set I := ∫⁻ x, ‖φ x‖ₑ ∂mT
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top (ENNReal.mul_ne_top
      (by simp : (3 : ℝ≥0∞) ≠ ∞) h) (ENNReal.coe_pos.2 hε).ne').ne
    calc mT {x | HLmax φ x = ∞} ≤ mT {x | (n : ℝ≥0∞) < HLmax φ x} :=
          measure_mono fun x (hx : HLmax φ x = ∞) =>
            show (n : ℝ≥0∞) < HLmax φ x from hx ▸ ENNReal.natCast_lt_top n
      _ ≤ 3 * (I / n) := measure_lt_HLmax_le φ _
      _ ≤ 0 + ε := by
          rw [zero_add, ← mul_div_assoc]
          have hn0 : (n : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt zero_le hn).ne'
          rw [ENNReal.div_le_iff hn0 (ENNReal.natCast_ne_top n)]
          rw [ENNReal.div_lt_iff (Or.inl (ENNReal.coe_pos.2 hε).ne') (Or.inl ENNReal.coe_ne_top)]
            at hn
          exact hn.le.trans_eq (mul_comm _ _)
  rw [ae_iff]
  simpa [not_lt] using key

end StrongCarleson
