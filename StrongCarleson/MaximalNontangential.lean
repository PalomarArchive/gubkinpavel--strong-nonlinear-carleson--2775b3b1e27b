module

public import StrongCarleson.HLMaximalLp
public import StrongCarleson.PoissonCircleJensen
public import StrongCarleson.DyadicGeometry

/-!
# The nontangential estimate for Poisson integrals

Fact (F7) of Section 2.1 of the manuscript, third part: for each `A` there is `C_A` with
`P[|φ|](z) ≤ C_A · 𝖬φ(x)` whenever `|z - x| ≤ A (1 - |z|)`. Here `C_A = 8 (1 + A)²`
(`ntConst A`), and no measurability of `φ` is needed.

The proof splits the circle into the arc `B₀ = ball x (1 - |z|)` and the annuli
`B_{k+1} \ B_k`, `B_k = ball x (2^k (1 - |z|))`. On `B₀` the kernel is at most `2 / (1 - |z|)`,
on `B_{k+1} \ B_k` it is at most `(1 + A)² (1 - |z|) / (8 ρ²)` with `ρ = 2^k (1 - |z|)`, because
a chord is at least four times the distance in `UnitAddCircle`. The average of `|φ|` over each
`B_k` is at most `𝖬φ(x)`, and the resulting series is geometric.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace StrongCarleson

/-- The constant `C_A = 8 (1 + A)²` of the nontangential estimate (F7). -/
def ntConst (A : ℝ) : ℝ := 8 * (1 + A) ^ 2

theorem ntConst_pos {A : ℝ} (hA : 0 ≤ A) : 0 < ntConst A := by
  unfold ntConst
  positivity

/-- The Poisson kernel is at most `2 / (1 - |z|)`. -/
theorem poissonKernel_circ_le_two_div {z : ℂ} (hz : ‖z‖ < 1) (y : UnitAddCircle) :
    poissonKernel 0 z (circ y) ≤ 2 / (1 - ‖z‖) := by
  refine (poissonKernel_circ_le hz y).trans ?_
  have h1 : 0 < 1 - ‖z‖ := by linarith
  gcongr
  linarith

/-- The Poisson kernel away from the base point of a cone: if `|z - x| ≤ A (1 - |z|)` and
`dist x y ≥ ρ > 0`, then `P(z, y) ≤ (1 + A)² (1 - |z|) / (8 ρ²)`. -/
theorem poissonKernel_circ_le_of_cone {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : ‖z‖ < 1)
    {x y : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) {ρ : ℝ} (hρ : 0 < ρ)
    (hxy : ρ ≤ ‖x - y‖) :
    poissonKernel 0 z (circ y) ≤ (1 + A) ^ 2 * (1 - ‖z‖) / (8 * ρ ^ 2) := by
  have hδ : 0 < 1 - ‖z‖ := by linarith
  have hd : 1 - ‖z‖ ≤ ‖circ y - z‖ := one_sub_norm_le_norm_circ_sub z y
  have hchord : 4 * ‖x - y‖ ≤ ‖circ x - circ y‖ := four_mul_norm_sub_le x y
  have htri : ‖circ x - circ y‖ ≤ ‖z - circ x‖ + ‖circ y - z‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (circ x) z (circ y)
    rw [norm_sub_rev (circ x) z, norm_sub_rev z (circ y)] at h
    exact h
  have h4 : 4 * ρ ≤ (1 + A) * ‖circ y - z‖ := by nlinarith
  have hdpos : 0 < ‖circ y - z‖ := lt_of_lt_of_le hδ hd
  have hsq : 16 * ρ ^ 2 ≤ (1 + A) ^ 2 * ‖circ y - z‖ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have hnum : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
  rw [poissonKernel_circ, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (1 - ‖z‖ ^ 2) * (8 * ρ ^ 2) ≤ 2 * (1 - ‖z‖) * (8 * ρ ^ 2) := by gcongr
    _ = (1 - ‖z‖) * (16 * ρ ^ 2) := by ring
    _ ≤ (1 - ‖z‖) * ((1 + A) ^ 2 * ‖circ y - z‖ ^ 2) := by gcongr
    _ = (1 + A) ^ 2 * (1 - ‖z‖) * ‖circ y - z‖ ^ 2 := by ring

/-- A weighted integral of `|φ|` over a part of an arc containing `x` is controlled by the
maximal function at `x`. -/
theorem setLIntegral_mul_enorm_le_HLmax (φ : UnitAddCircle → ℝ) {x : UnitAddCircle} {r : ℝ}
    (hr : 0 < r) {S : Set UnitAddCircle} (hS : MeasurableSet S) (hSB : S ⊆ ball x r)
    {K : UnitAddCircle → ℝ} {c : ℝ} (hK : ∀ y ∈ S, K y ≤ c) :
    ∫⁻ y in S, ENNReal.ofReal (K y) * ‖φ y‖ₑ ∂mT ≤ ENNReal.ofReal (c * (2 * r)) * HLmax φ x := by
  have hB0 := mT_ball_ne_zero x hr
  have hBt := mT_ball_ne_top x r
  have hBle : mT (ball x r) ≤ ENNReal.ofReal (2 * r) := by
    rw [mT_ball]
    exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
  calc ∫⁻ y in S, ENNReal.ofReal (K y) * ‖φ y‖ₑ ∂mT
      ≤ ∫⁻ y in S, ENNReal.ofReal c * ‖φ y‖ₑ ∂mT :=
        setLIntegral_mono' hS fun y hy => by gcongr; exact hK y hy
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal c * ‖φ y‖ₑ ∂mT := lintegral_mono_set hSB
    _ = ENNReal.ofReal c * ∫⁻ y in ball x r, ‖φ y‖ₑ ∂mT :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal c *
          (mT (ball x r) * ((mT (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖φ y‖ₑ ∂mT)) := by
        rw [← mul_assoc (mT (ball x r)), ENNReal.mul_inv_cancel hB0 hBt, one_mul]
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (2 * r) * HLmax φ x) := by
        gcongr
        exact laverage_ball_le_HLmax φ hr (mem_ball_self hr)
    _ = ENNReal.ofReal (c * (2 * r)) * HLmax φ x := by
        rw [ENNReal.ofReal_mul' (p := c) (q := 2 * r) (by positivity), mul_assoc]

/-- The contribution of the `k`th annulus to the nontangential estimate. -/
theorem setLIntegral_annulus_le_HLmax {A : ℝ} (hA : 0 ≤ A) (φ : UnitAddCircle → ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) {x : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) (k : ℕ) :
    ∫⁻ y in disjointed (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) k,
        ENNReal.ofReal (poissonKernel 0 z (circ y)) * ‖φ y‖ₑ ∂mT ≤
      ENNReal.ofReal (ntConst A / 2 * (1 / 2) ^ k) * HLmax φ x := by
  have hδ : 0 < 1 - ‖z‖ := by linarith
  have hmeas : MeasurableSet (disjointed (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) k) :=
    MeasurableSet.disjointed (fun _ => measurableSet_ball) k
  have hsub := disjointed_subset (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) k
  have hA1 : 1 ≤ (1 + A) ^ 2 := one_le_pow₀ (by linarith)
  cases k with
  | zero =>
    refine (setLIntegral_mul_enorm_le_HLmax φ (by positivity) hmeas hsub
      fun y _ => poissonKernel_circ_le_two_div hz y).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h : 2 / (1 - ‖z‖) * (2 * (2 ^ 0 * (1 - ‖z‖))) = 4 := by field_simp; norm_num
    rw [h, ntConst]
    linarith
  | succ k =>
    have hρ : 0 < 2 ^ k * (1 - ‖z‖) := by positivity
    have hK : ∀ y ∈ disjointed (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) (k + 1),
        poissonKernel 0 z (circ y) ≤
          (1 + A) ^ 2 * (1 - ‖z‖) / (8 * (2 ^ k * (1 - ‖z‖)) ^ 2) := fun y hy => by
      rw [disjointed_eq_inter_compl] at hy
      have hy' : y ∉ ball x (2 ^ k * (1 - ‖z‖)) := by
        have h := mem_iInter₂.mp hy.2 k (Nat.lt_succ_self k)
        exact h
      rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hy'
      exact poissonKernel_circ_le_of_cone hA hz hx hρ hy'
    refine (setLIntegral_mul_enorm_le_HLmax φ (by positivity) hmeas hsub hK).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h : (1 + A) ^ 2 * (1 - ‖z‖) / (8 * (2 ^ k * (1 - ‖z‖)) ^ 2) *
        (2 * (2 ^ (k + 1) * (1 - ‖z‖))) = (1 + A) ^ 2 * (1 / 2) ^ (k + 1) := by
      rw [one_div, inv_pow, pow_succ]
      field_simp
      ring
    rw [h, ntConst]
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    nlinarith

/-- The nontangential estimate (F7) in `lintegral` form: if `|z - x| ≤ A (1 - |z|)`, then
`∫ P(z, y) |φ(y)| dm(y) ≤ 8 (1 + A)² · 𝖬φ(x)`. -/
theorem lintegral_poissonKernel_mul_le_HLmax {A : ℝ} (hA : 0 ≤ A) (φ : UnitAddCircle → ℝ)
    {z : ℂ} (hz : ‖z‖ < 1) {x : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) :
    ∫⁻ y, ENNReal.ofReal (poissonKernel 0 z (circ y)) * ‖φ y‖ₑ ∂mT ≤
      ENNReal.ofReal (ntConst A) * HLmax φ x := by
  have hδ : 0 < 1 - ‖z‖ := by linarith
  have hU : ⋃ k, disjointed (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) k = univ := by
    rw [iUnion_disjointed]
    refine eq_univ_of_forall fun y => mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (dist y x / (1 - ‖z‖)) (one_lt_two (α := ℝ))
    exact ⟨k, mem_ball.mpr ((div_lt_iff₀ hδ).mp hk)⟩
  have hsum : ∑' k : ℕ, ENNReal.ofReal (ntConst A / 2 * (1 / 2) ^ k) =
      ENNReal.ofReal (ntConst A) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := ntConst_pos hA; positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
    congr 1
    ring
  calc ∫⁻ y, ENNReal.ofReal (poissonKernel 0 z (circ y)) * ‖φ y‖ₑ ∂mT
      = ∫⁻ y in ⋃ k, disjointed (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) k,
          ENNReal.ofReal (poissonKernel 0 z (circ y)) * ‖φ y‖ₑ ∂mT := by
        rw [hU, Measure.restrict_univ]
    _ = ∑' k, ∫⁻ y in disjointed (fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖))) k,
          ENNReal.ofReal (poissonKernel 0 z (circ y)) * ‖φ y‖ₑ ∂mT :=
        lintegral_iUnion (s := disjointed fun k : ℕ => ball x (2 ^ k * (1 - ‖z‖)))
          (fun k => MeasurableSet.disjointed (fun _ => measurableSet_ball) k)
          (disjoint_disjointed _) _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (ntConst A / 2 * (1 / 2) ^ k) * HLmax φ x :=
        tsum_le_tsum fun k => setLIntegral_annulus_le_HLmax hA φ hz hx k
    _ = ENNReal.ofReal (ntConst A) * HLmax φ x := by rw [ENNReal.tsum_mul_right, hsum]

/-- The nontangential estimate (F7): `P[|φ|](z) ≤ C_A · 𝖬φ(x)` whenever
`|z - x| ≤ A (1 - |z|)`, with `C_A = 8 (1 + A)²`. -/
theorem ofReal_poissonInt_abs_le_HLmax {A : ℝ} (hA : 0 ≤ A) (φ : UnitAddCircle → ℝ) {z : ℂ}
    (hz : ‖z‖ < 1) {x : UnitAddCircle} (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) :
    ENNReal.ofReal (poissonInt (fun y => |φ y|) z) ≤ ENNReal.ofReal (ntConst A) * HLmax φ x := by
  by_cases hint : Integrable (fun y => poissonKernel 0 z (circ y) • |φ y|) mT
  · unfold poissonInt
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun y =>
      mul_nonneg (poissonKernel_circ_nonneg hz y) (abs_nonneg _))]
    refine le_of_eq_of_le (lintegral_congr fun y => ?_)
      (lintegral_poissonKernel_mul_le_HLmax hA φ hz hx)
    rw [smul_eq_mul, ENNReal.ofReal_mul (poissonKernel_circ_nonneg hz y),
      Real.eNorm_eq_ofReal_abs]
  · unfold poissonInt
    rw [integral_undef hint]
    simp

/-- The nontangential estimate (F7) for a nonnegative function. -/
theorem ofReal_poissonInt_le_HLmax {A : ℝ} (hA : 0 ≤ A) {φ : UnitAddCircle → ℝ}
    (h0 : ∀ y, 0 ≤ φ y) {z : ℂ} (hz : ‖z‖ < 1) {x : UnitAddCircle}
    (hx : ‖z - circ x‖ ≤ A * (1 - ‖z‖)) :
    ENNReal.ofReal (poissonInt φ z) ≤ ENNReal.ofReal (ntConst A) * HLmax φ x := by
  have h := ofReal_poissonInt_abs_le_HLmax hA φ hz hx
  have he : (fun y => |φ y|) = φ := funext fun y => abs_of_nonneg (h0 y)
  rwa [he] at h

end StrongCarleson
