module

public import StrongCarleson.Entropy
public import StrongCarleson.HyperbolicRr

/-!
# Propagation of displacements in the degree

Section 7.1 and Section 7.2 of the manuscript. For two inputs `z`, `w` put
`𝘅_i = β(u_i(z), u_i(w))` and `𝘆_i = β(s_i(z), s_i(w))`.

* `propagation_fwd`, `propagation_bwd` are the two halves of Lemma 7.1, inequality (7.1):
  `𝘅_b ≤ 𝘅_a + ϖ` and `𝘆_a ≤ 𝘆_b + ϖ` with `ϖ = 2√2 A (b - a) y √H e^H`;
* `abs_hdist_fwd_sub_hdist_bwd` is (7.2): `|𝘅_i - 𝘆_i| ≤ 𝔯(𝒟_i(z)) + 𝔯(𝒟_i(w))`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

namespace StrongCarleson

variable {α : ℕ → ℂ}

/-- A bound `d(q) ≤ H` on the height gives `e^{-H} ≤ 1 - |q|²`. -/
theorem exp_neg_le_of_dH_le {q : ℂ} {H : ℝ} (hq : ‖q‖ < 1) (h : dH q ≤ H) :
    Real.exp (-H) ≤ 1 - ‖q‖ ^ 2 := by
  have hpos : 0 < 1 - ‖q‖ ^ 2 := one_sub_norm_sq_pos hq
  rw [← Real.le_log_iff_exp_le hpos]
  simp only [dH] at h
  linarith

/-- The cost of changing the multiplier, by (2.2):
`β(zv, wv) ≤ sinh β(zv, wv) ≤ |z - w| |v| / (1 - |v|²)`. -/
theorem hdist_mul_right_le {z w v : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ < 1) :
    hdist (z * v) (w * v) ≤ ‖z - w‖ * ‖v‖ / (1 - ‖v‖ ^ 2) := by
  have hpos : 0 < 1 - ‖v‖ ^ 2 := one_sub_norm_sq_pos hv
  have hmul : ∀ {x : ℂ}, ‖x‖ ≤ 1 → ‖x * v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    intro x hx
    rw [norm_mul, mul_pow]
    have : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [sq_nonneg ‖v‖]
  have hzv : ‖z * v‖ < 1 := by
    have := hmul hz
    nlinarith [norm_nonneg (z * v), norm_nonneg v]
  have hwv : ‖w * v‖ < 1 := by
    have := hmul hw
    nlinarith [norm_nonneg (w * v), norm_nonneg v]
  have h1 : 1 - ‖v‖ ^ 2 ≤ 1 - ‖z * v‖ ^ 2 := by linarith [hmul hz]
  have h2 : 1 - ‖v‖ ^ 2 ≤ 1 - ‖w * v‖ ^ 2 := by linarith [hmul hw]
  have hsqrt : 1 - ‖v‖ ^ 2 ≤ Real.sqrt ((1 - ‖z * v‖ ^ 2) * (1 - ‖w * v‖ ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  calc hdist (z * v) (w * v) ≤ Real.sinh (hdist (z * v) (w * v)) :=
        Real.self_le_sinh_iff.mpr (hdist_nonneg _ _)
    _ = ‖z - w‖ * ‖v‖ / Real.sqrt ((1 - ‖z * v‖ ^ 2) * (1 - ‖w * v‖ ^ 2)) := by
        rw [sinh_hdist hzv hwv, ← sub_mul, norm_mul]
    _ ≤ ‖z - w‖ * ‖v‖ / (1 - ‖v‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hpos hsqrt

/-- The cost of changing the multiplier under the bounds `|v|² ≤ 2H`, `1 - |v|² ≥ e^{-H}/2`. -/
theorem hdist_mul_right_le_cost {z w v : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {A H : ℝ}
    (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖)) (hv2 : ‖v‖ ^ 2 ≤ 2 * H)
    (hv1 : Real.exp (-H) / 2 ≤ 1 - ‖v‖ ^ 2) :
    hdist (z * v) (w * v) ≤ 2 * Real.sqrt 2 * A * (1 - ‖w‖) * Real.sqrt H * Real.exp H := by
  have he : 0 < Real.exp (-H) / 2 := by positivity
  have hv : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
  have hy : 0 ≤ 1 - ‖w‖ := by linarith
  have hvs : ‖v‖ ≤ Real.sqrt 2 * Real.sqrt H := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le hv2
  have hnum : ‖z - w‖ * ‖v‖ ≤ A * (1 - ‖w‖) * (Real.sqrt 2 * Real.sqrt H) :=
    mul_le_mul hzw hvs (norm_nonneg _) (mul_nonneg hA hy)
  calc hdist (z * v) (w * v) ≤ ‖z - w‖ * ‖v‖ / (1 - ‖v‖ ^ 2) := hdist_mul_right_le hz hw hv
    _ ≤ A * (1 - ‖w‖) * (Real.sqrt 2 * Real.sqrt H) / (Real.exp (-H) / 2) :=
        div_le_div₀ (by positivity) hnum he hv1
    _ = 2 * Real.sqrt 2 * A * (1 - ‖w‖) * Real.sqrt H * Real.exp H := by
        rw [Real.exp_neg]
        field_simp

/-- The hypothesis `1 - |w|² ≤ e^{-H}/2` of Lemma 7.1 gives `|w|² ≥ 1/2`. -/
theorem half_le_norm_sq_of_le_exp {w : ℂ} {H : ℝ} (hH : 0 < H)
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) : 1 / 2 ≤ ‖w‖ ^ 2 := by
  have : Real.exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- `1 - e^{-H} ≤ H`. -/
theorem one_sub_exp_neg_le (H : ℝ) : 1 - Real.exp (-H) ≤ H := by
  linarith [Real.add_one_le_exp (-H)]

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- Lemma 7.1, the multiplier `v = v_i(w)`: `|v|² ≤ 2H` and `1 - |v|² ≥ e^{-H}/2`. -/
theorem vfwd_bounds {i : ℕ} {w : ℂ} (hw : ‖w‖ < 1) {H : ℝ} (hH : 0 < H)
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hu : dH (fwd α (i + 1) w) ≤ H) :
    ‖vfwd α i w‖ ^ 2 ≤ 2 * H ∧ Real.exp (-H) / 2 ≤ 1 - ‖vfwd α i w‖ ^ 2 := by
  have hhalf := half_le_norm_sq_of_le_exp hH hwH
  have h1 := exp_neg_le_of_dH_le (norm_fwd_lt_one hα (i + 1) hw.le) hu
  rw [fwd_succ, norm_mul, mul_pow] at h1
  have hH' := one_sub_exp_neg_le H
  have hw1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hv0 : 0 ≤ ‖vfwd α i w‖ ^ 2 := sq_nonneg _
  have hv1 : ‖vfwd α i w‖ ^ 2 ≤ 1 := by
    nlinarith [norm_vfwd_lt_one hα i hw.le, norm_nonneg (vfwd α i w)]
  constructor
  · nlinarith
  · nlinarith

/-- Lemma 7.1, the multiplier `v = s_{i+1}(w)`: `|v|² ≤ 2H` and `1 - |v|² ≥ e^{-H}/2`. -/
theorem bwd_bounds {N i : ℕ} {w : ℂ} (hw : ‖w‖ < 1) {H : ℝ} (hH : 0 < H)
    (hs : dH (bwd α N (i + 1) w) ≤ H) :
    ‖bwd α N (i + 1) w‖ ^ 2 ≤ 2 * H ∧ Real.exp (-H) / 2 ≤ 1 - ‖bwd α N (i + 1) w‖ ^ 2 := by
  have h1 := exp_neg_le_of_dH_le (norm_bwd_lt_one hα N (i + 1) hw.le) hs
  have hH' := one_sub_exp_neg_le H
  have he : 0 < Real.exp (-H) := Real.exp_pos _
  constructor <;> linarith

/-- Lemma 7.1, one forward step: `𝘅_{i+1} ≤ 𝘅_i + 2√2 A y √H e^H`. -/
theorem propagation_fwd_step {i : ℕ} {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) {A H : ℝ}
    (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hu : dH (fwd α (i + 1) w) ≤ H) :
    hdist (fwd α (i + 1) z) (fwd α (i + 1) w) ≤ hdist (fwd α i z) (fwd α i w) +
      2 * Real.sqrt 2 * A * (1 - ‖w‖) * Real.sqrt H * Real.exp H := by
  obtain ⟨hv2, hv1⟩ := vfwd_bounds hα hw hH hwH hu
  have hvz := norm_vfwd_lt_one hα i hz
  have hvw := norm_vfwd_lt_one hα i hw.le
  have hmid : ‖z * vfwd α i w‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖vfwd α i w‖ ≤ 1 * ‖vfwd α i w‖ := by gcongr
      _ < 1 := by simpa using hvw
  have htri := hdist_triangle (norm_fwd_lt_one hα (i + 1) hz) (norm_fwd_lt_one hα (i + 1) hw.le)
    hmid
  have hcontr : hdist (z * vfwd α i z) (z * vfwd α i w) ≤ hdist (fwd α i z) (fwd α i w) := by
    refine (hdist_mul_le hz hvz hvw).trans_eq ?_
    exact hdist_mob (by simpa using hα i) (norm_fwd_lt_one hα i hz) (norm_fwd_lt_one hα i hw.le)
  have hcost := hdist_mul_right_le_cost (v := vfwd α i w) hz hw.le hA hH hzw hv2 hv1
  rw [fwd_succ, fwd_succ] at htri ⊢
  linarith

/-- Lemma 7.1, one backward step: `𝘆_i ≤ 𝘆_{i+1} + 2√2 A y √H e^H`. -/
theorem propagation_bwd_step {N i : ℕ} (hi : i < N) {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hs : dH (bwd α N (i + 1) w) ≤ H) :
    hdist (bwd α N i z) (bwd α N i w) ≤ hdist (bwd α N (i + 1) z) (bwd α N (i + 1) w) +
      2 * Real.sqrt 2 * A * (1 - ‖w‖) * Real.sqrt H * Real.exp H := by
  obtain ⟨hv2, hv1⟩ := bwd_bounds hα hw hH hs
  have hsz := norm_bwd_lt_one hα N (i + 1) hz
  have hsw := norm_bwd_lt_one hα N (i + 1) hw.le
  have hmid : ‖z * bwd α N (i + 1) w‖ < 1 := by
    rw [norm_mul]
    calc ‖z‖ * ‖bwd α N (i + 1) w‖ ≤ 1 * ‖bwd α N (i + 1) w‖ := by gcongr
      _ < 1 := by simpa using hsw
  have htri := hdist_triangle (norm_mul_bwd_lt_one hα N (i + 1) hz)
    (norm_mul_bwd_lt_one hα N (i + 1) hw.le) hmid
  have hcontr := hdist_mul_le hz hsz hsw
  have hcost := hdist_mul_right_le_cost (v := bwd α N (i + 1) w) hz hw.le hA hH hzw hv2 hv1
  rw [bwd_eq hi z, bwd_eq hi w, hdist_mob (hα i) (norm_mul_bwd_lt_one hα N (i + 1) hz)
    (norm_mul_bwd_lt_one hα N (i + 1) hw.le)]
  linarith

/-- Lemma 7.1 (propagation), forward half of (7.1): `𝘅_b ≤ 𝘅_a + ϖ` with
`ϖ = 2√2 A (b - a) y √H e^H`, `y = 1 - |w|`. -/
theorem propagation_fwd {a b : ℕ} (hab : a ≤ b) {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2)
    (hu : ∀ i, a ≤ i → i < b → dH (fwd α (i + 1) w) ≤ H) :
    hdist (fwd α b z) (fwd α b w) ≤ hdist (fwd α a z) (fwd α a w) +
      2 * Real.sqrt 2 * A * (b - a) * (1 - ‖w‖) * Real.sqrt H * Real.exp H := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih fun i hai hib => hu i hai (by omega)
    have h2 := propagation_fwd_step hα (i := b) hw hz hA hH hzw hwH (hu b hab (by omega))
    push_cast
    linarith

set_option linter.unusedVariables false in
/-- Lemma 7.1 (propagation), backward half of (7.1): `𝘆_a ≤ 𝘆_b + ϖ` with
`ϖ = 2√2 A (b - a) y √H e^H`, `y = 1 - |w|`. The hypothesis `hwH` of the lemma is kept for
symmetry with `propagation_fwd`; the backward half does not use it. -/
theorem propagation_bwd {N a b : ℕ} (hab : a ≤ b) {z w : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hb : b ≤ N)
    (hs : ∀ i, a ≤ i → i < b → dH (bwd α N (i + 1) w) ≤ H) :
    hdist (bwd α N a z) (bwd α N a w) ≤ hdist (bwd α N b z) (bwd α N b w) +
      2 * Real.sqrt 2 * A * (b - a) * (1 - ‖w‖) * Real.sqrt H * Real.exp H := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (by omega) fun i hai hib => hs i hai (by omega)
    have h2 := propagation_bwd_step hα (i := b) (by omega) hw hz hA hH hzw (hs b hab (by omega))
    push_cast
    linarith

/-- Formula (7.2): `|𝘅_i - 𝘆_i| ≤ 𝔯(𝒟_i(z)) + 𝔯(𝒟_i(w))`. -/
theorem abs_hdist_fwd_sub_hdist_bwd {N i : ℕ} (hi : i ≤ N) {z w : ℂ} (hz : ‖z‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) :
    |hdist (fwd α i z) (fwd α i w) - hdist (bwd α N i z) (bwd α N i w)| ≤
      rr (Dmis α N i z) + rr (Dmis α N i w) := by
  have huz := norm_fwd_lt_one hα i hz
  have huw := norm_fwd_lt_one hα i hw
  have hsz : ‖-conj (bwd α N i z)‖ < 1 := by simpa using norm_bwd_lt_one hα N i hz
  have hsw : ‖-conj (bwd α N i w)‖ < 1 := by simpa using norm_bwd_lt_one hα N i hw
  have hDz : hdist (fwd α i z) (-conj (bwd α N i z)) = rr (Dmis α N i z) := by
    rw [hdist_eq_rr_dd huz hsz, Dmis_eq_dd hα hi hz]
  have hDw : hdist (fwd α i w) (-conj (bwd α N i w)) = rr (Dmis α N i w) := by
    rw [hdist_eq_rr_dd huw hsw, Dmis_eq_dd hα hi hw]
  have hy := hdist_neg_conj (bwd α N i z) (bwd α N i w)
  have t1 := hdist_triangle huz huw hsz
  have t2 := hdist_triangle hsz huw hsw
  have t3 := hdist_triangle hsz hsw huz
  have t4 := hdist_triangle huz hsw huw
  have c1 := hdist_comm (-conj (bwd α N i z)) (fwd α i z)
  have c2 := hdist_comm (-conj (bwd α N i w)) (fwd α i w)
  rw [abs_le]
  constructor <;> linarith

end

end StrongCarleson
