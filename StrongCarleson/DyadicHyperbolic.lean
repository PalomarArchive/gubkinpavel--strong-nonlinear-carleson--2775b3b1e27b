module

public import StrongCarleson.DyadicGeometry
public import StrongCarleson.HyperbolicDist

/-!
# Dyadic arcs: hyperbolic estimates

Section 5.1 and the end of Section 5.2 of the manuscript.

* (5.1): `β(z_J, w) ≤ ϱ₀` for `w ∈ Γ_J` and `β(z_J, z_{J⁻}) ≤ ϱ₀`, where `ϱ₀ = arsinh π`.
* Comparison of depths: `1 - |z| ≤ e^{2β(z,w)} (1 - |w|)`.
* (5.5): if `β(z, z_J) ≤ ϱ`, then `e^{-2ϱ}|J| ≤ 1 - |z| ≤ e^{2ϱ}|J|` and
  `|z - w| ≤ (2 e^ϱ sinh ϱ + π)|J|` for `w ∈ Γ_J`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

theorem rho0_nonneg : 0 ≤ rho0 := Real.arsinh_nonneg_iff.2 Real.pi_pos.le

theorem sinh_rho0 : Real.sinh rho0 = Real.pi := Real.sinh_arsinh _

/-! ### General bounds for the hyperbolic distance -/

/-- Formula (2.2) with depths in place of `1 - |z|²`:
`sinh β(z,w) ≤ |z - w| / √((1 - |z|)(1 - |w|))`. -/
theorem sinh_hdist_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.sinh (hdist z w) ≤ ‖z - w‖ / Real.sqrt ((1 - ‖z‖) * (1 - ‖w‖)) := by
  rw [sinh_hdist hz hw]
  have h1 : 0 < (1 - ‖z‖) * (1 - ‖w‖) := mul_pos (by linarith) (by linarith)
  have h2 : 1 - ‖z‖ ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h3 : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (Real.sqrt_pos.2 h1) (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul h2 h3 (by linarith) (by nlinarith [norm_nonneg z])

/-- A bound for `β` from a Euclidean bound, by formula (2.2). -/
theorem hdist_le_arsinh {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖p - q‖ ^ 2 ≤ c ^ 2 * ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2))) :
    hdist p q ≤ Real.arsinh c := by
  have hD : 0 < (1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2) :=
    mul_pos (one_sub_norm_sq_pos hp) (one_sub_norm_sq_pos hq)
  rw [← Real.arsinh_sinh (hdist p q), Real.arsinh_le_arsinh, sinh_hdist hp hq,
    div_le_iff₀ (Real.sqrt_pos.2 hD)]
  have h1 : ‖p - q‖ = Real.sqrt (‖p - q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
  have h2 : c * Real.sqrt ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2)) =
      Real.sqrt (c ^ 2 * ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2))) := by
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  rw [h1, h2]
  exact Real.sqrt_le_sqrt h

/-- `e^{2 artanh r} (1 - r) = 1 + r`. -/
theorem exp_two_artanh_mul {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Real.exp (2 * Real.artanh r) * (1 - r) = 1 + r := by
  have h := Real.exp_artanh (x := r) ⟨by linarith, h1⟩
  have hpos : 0 < 1 - r := by linarith
  rw [two_mul, Real.exp_add, h, Real.mul_self_sqrt (div_nonneg (by linarith) hpos.le),
    div_mul_cancel₀ _ hpos.ne']

/-- Comparison of depths: `1 - |z| ≤ e^{2β(z,w)} (1 - |w|)`. -/
theorem one_sub_norm_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - ‖z‖ ≤ Real.exp (2 * hdist z w) * (1 - ‖w‖) := by
  have ht := artanh_norm_le_add_hdist hz hw
  have he : Real.exp (2 * Real.artanh ‖w‖) ≤
      Real.exp (2 * Real.artanh ‖z‖) * Real.exp (2 * hdist z w) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hX := exp_two_artanh_mul (norm_nonneg z) hz
  have hY := exp_two_artanh_mul (norm_nonneg w) hw
  have hE : 1 ≤ Real.exp (2 * hdist z w) :=
    Real.one_le_exp (mul_nonneg zero_le_two (hdist_nonneg z w))
  have hXpos := Real.exp_pos (2 * Real.artanh ‖z‖)
  have hY1 : Real.exp (2 * Real.artanh ‖w‖) + 1 ≤
      Real.exp (2 * hdist z w) * (Real.exp (2 * Real.artanh ‖z‖) + 1) := by nlinarith
  have h2a : (Real.exp (2 * Real.artanh ‖z‖) + 1) * (1 - ‖z‖) = 2 := by linarith
  have h2b : (Real.exp (2 * Real.artanh ‖w‖) + 1) * (1 - ‖w‖) = 2 := by linarith
  have hnn : 0 ≤ (1 - ‖z‖) * (1 - ‖w‖) := mul_nonneg (by linarith) (by linarith)
  have key := mul_le_mul_of_nonneg_left hY1 hnn
  have e1 : (1 - ‖z‖) * (1 - ‖w‖) * (Real.exp (2 * Real.artanh ‖w‖) + 1) = 2 * (1 - ‖z‖) := by
    linear_combination (1 - ‖z‖) * h2b
  have e2 : (1 - ‖z‖) * (1 - ‖w‖) *
      (Real.exp (2 * hdist z w) * (Real.exp (2 * Real.artanh ‖z‖) + 1)) =
      2 * (Real.exp (2 * hdist z w) * (1 - ‖w‖)) := by
    linear_combination (Real.exp (2 * hdist z w) * (1 - ‖w‖)) * h2a
  rw [e1, e2] at key
  linarith

namespace Arc

variable {J : Arc} {z w : ℂ} {ϱ : ℝ}

/-! ### Estimate (5.1) -/

/-- Estimate (5.1), first part: `β(z_J, w) ≤ ϱ₀` for `w ∈ Γ_J`. -/
theorem hdist_center_le_of_mem_cone (hw : w ∈ J.cone) : hdist J.center w ≤ rho0 := by
  have hl := J.len_pos
  have hl1 := J.len_le_one
  refine hdist_le_arsinh J.norm_center_lt_one (norm_lt_one_of_mem_cone hw) Real.pi_pos.le ?_
  rw [J.norm_center, norm_of_mem_cone hw]
  have h := norm_sub_center_le_of_mem_cone hw
  rw [norm_sub_rev] at h
  have h1 : J.len ≤ 1 - (1 - J.len) ^ 2 := by nlinarith
  have h2 : ‖J.center - w‖ ^ 2 ≤ (Real.pi * J.len) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  have h3 : J.len ^ 2 ≤ (1 - (1 - J.len) ^ 2) * (1 - (1 - J.len) ^ 2) := by nlinarith
  calc ‖J.center - w‖ ^ 2 ≤ (Real.pi * J.len) ^ 2 := h2
    _ = Real.pi ^ 2 * J.len ^ 2 := by ring
    _ ≤ Real.pi ^ 2 * ((1 - (1 - J.len) ^ 2) * (1 - (1 - J.len) ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- Estimate (5.1), second part: `β(z_J, z_{J⁻}) ≤ ϱ₀`. -/
theorem hdist_center_parent_center_le (h : 1 ≤ J.gen) :
    hdist J.center J.parent.center ≤ rho0 := by
  have hl := J.len_pos
  have hl1 := len_le_half h
  have hpi := Real.pi_gt_three
  refine hdist_le_arsinh J.norm_center_lt_one J.parent.norm_center_lt_one Real.pi_pos.le ?_
  rw [J.norm_center, J.parent.norm_center, parent_len h]
  have hd := norm_center_sub_parent_center_le h
  have h1 : J.len ≤ 1 - (1 - J.len) ^ 2 := by nlinarith
  have h1' : 2 * J.len ≤ 1 - (1 - 2 * J.len) ^ 2 := by nlinarith
  have h2 : ‖J.center - J.parent.center‖ ^ 2 ≤ ((1 + Real.pi) * J.len) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 2
  have h3 : J.len * (2 * J.len) ≤ (1 - (1 - J.len) ^ 2) * (1 - (1 - 2 * J.len) ^ 2) :=
    mul_le_mul h1 h1' (by positivity) (hl.le.trans h1)
  have h4 : (1 + Real.pi) ^ 2 ≤ 2 * Real.pi ^ 2 := by nlinarith
  calc ‖J.center - J.parent.center‖ ^ 2 ≤ ((1 + Real.pi) * J.len) ^ 2 := h2
    _ = (1 + Real.pi) ^ 2 * J.len ^ 2 := by ring
    _ ≤ 2 * Real.pi ^ 2 * J.len ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = Real.pi ^ 2 * (J.len * (2 * J.len)) := by ring
    _ ≤ Real.pi ^ 2 * ((1 - (1 - J.len) ^ 2) * (1 - (1 - 2 * J.len) ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- Estimate (5.1) along the branch of a point: consecutive centers are within `ϱ₀`. -/
theorem _root_.StrongCarleson.hdist_center_arcOf_succ_le (n : ℕ) (x : UnitAddCircle) :
    hdist (arcOf (n + 1) x).center (arcOf n x).center ≤ rho0 := by
  have h := hdist_center_parent_center_le (J := arcOf (n + 1) x) (Nat.le_add_left 1 n)
  rwa [parent_arcOf_succ] at h

/-! ### Estimate (5.5) -/

/-- Estimate (5.5), lower bound for the depth: `e^{-2ϱ}|J| ≤ 1 - |z|` if `β(z, z_J) ≤ ϱ`. -/
theorem exp_neg_mul_len_le (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) :
    Real.exp (-2 * ϱ) * J.len ≤ 1 - ‖z‖ := by
  have h1 := one_sub_norm_le_exp_mul J.norm_center_lt_one hz
  rw [J.norm_center, sub_sub_cancel, hdist_comm] at h1
  have h2 : Real.exp (2 * hdist z J.center) ≤ Real.exp (2 * ϱ) :=
    Real.exp_le_exp.2 (by linarith)
  have h3 : J.len ≤ Real.exp (2 * ϱ) * (1 - ‖z‖) :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
  have h4 : Real.exp (-2 * ϱ) * Real.exp (2 * ϱ) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-2 * ϱ) * J.len ≤ Real.exp (-2 * ϱ) * (Real.exp (2 * ϱ) * (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = 1 - ‖z‖ := by rw [← mul_assoc, h4, one_mul]

/-- Estimate (5.5), upper bound for the depth: `1 - |z| ≤ e^{2ϱ}|J|` if `β(z, z_J) ≤ ϱ`. -/
theorem one_sub_norm_le_exp_mul_len (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) :
    1 - ‖z‖ ≤ Real.exp (2 * ϱ) * J.len := by
  have h1 := one_sub_norm_le_exp_mul hz J.norm_center_lt_one
  rw [J.norm_center, sub_sub_cancel] at h1
  have h2 : Real.exp (2 * hdist z J.center) ≤ Real.exp (2 * ϱ) :=
    Real.exp_le_exp.2 (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 J.len_pos.le)

/-- Estimate (5.5): `|z - z_J| ≤ 2 e^ϱ sinh ϱ |J|` if `β(z, z_J) ≤ ϱ`. -/
theorem norm_sub_center_le_of_hdist_le (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) :
    ‖z - J.center‖ ≤ 2 * Real.exp ϱ * Real.sinh ϱ * J.len := by
  have hl := J.len_pos
  have hl1 := J.len_le_one
  have hϱ : 0 ≤ ϱ := (hdist_nonneg z J.center).trans h
  have hD : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖J.center‖ ^ 2) :=
    mul_pos (one_sub_norm_sq_pos hz) (one_sub_norm_sq_pos J.norm_center_lt_one)
  have hs := sinh_hdist hz J.norm_center_lt_one
  rw [eq_div_iff (Real.sqrt_pos.2 hD).ne'] at hs
  have hdepth := one_sub_norm_le_exp_mul_len hz h
  have hexp : Real.exp (2 * ϱ) = Real.exp ϱ ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hepos := Real.exp_pos ϱ
  have hsqrt : Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖J.center‖ ^ 2)) ≤ 2 * Real.exp ϱ * J.len := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [J.norm_center]
    have h1 : 1 - ‖z‖ ^ 2 ≤ 2 * (Real.exp ϱ ^ 2 * J.len) := by
      rw [← hexp]; nlinarith [norm_nonneg z]
    have h2 : 1 - (1 - J.len) ^ 2 ≤ 2 * J.len := by nlinarith
    have h3 := mul_le_mul h1 h2 (by nlinarith) (by positivity)
    calc (1 - ‖z‖ ^ 2) * (1 - (1 - J.len) ^ 2) ≤ 2 * (Real.exp ϱ ^ 2 * J.len) * (2 * J.len) := h3
      _ = (2 * Real.exp ϱ * J.len) ^ 2 := by ring
  have hsinh : Real.sinh (hdist z J.center) ≤ Real.sinh ϱ := Real.sinh_le_sinh.2 h
  have hsinh0 : 0 ≤ Real.sinh (hdist z J.center) := Real.sinh_nonneg_iff.2 (hdist_nonneg _ _)
  calc ‖z - J.center‖ = Real.sinh (hdist z J.center) *
        Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖J.center‖ ^ 2)) := hs.symm
    _ ≤ Real.sinh ϱ * (2 * Real.exp ϱ * J.len) :=
        mul_le_mul hsinh hsqrt (Real.sqrt_nonneg _) (hsinh0.trans hsinh)
    _ = 2 * Real.exp ϱ * Real.sinh ϱ * J.len := by ring

/-- Estimate (5.5): `|z - w| ≤ A(ϱ)|J|` for `w ∈ Γ_J` if `β(z, z_J) ≤ ϱ`, with
`A(ϱ) = 2 e^ϱ sinh ϱ + π`. -/
theorem norm_sub_le_of_hdist_le (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) (hw : w ∈ J.cone) :
    ‖z - w‖ ≤ (2 * Real.exp ϱ * Real.sinh ϱ + Real.pi) * J.len := by
  have h1 := norm_sub_center_le_of_hdist_le hz h
  have h2 := norm_sub_center_le_of_mem_cone hw
  rw [norm_sub_rev] at h2
  have h3 := norm_sub_le_norm_sub_add_norm_sub z J.center w
  linarith

end Arc

end StrongCarleson
