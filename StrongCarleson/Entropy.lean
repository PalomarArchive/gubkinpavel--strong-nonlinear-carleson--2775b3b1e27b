module

public import StrongCarleson.ProductAnalytic
public import StrongCarleson.HyperbolicDist

/-!
# Entropy identities

Section 4.1 of the manuscript. `Ffun α j = F_j` is the entropy committed at the cut `j`,
`Rfun α N j = R_j` the entropy revealed there and `Dmis α N j = 𝒟_j = R_j - F_j` the
mismatch. This file proves the increment formulas (4.1), the identity (4.2)
`𝒟_j = d(u_j, -conj s_j)` and the pointwise order `0 ≤ F_j ≤ R_j ≤ g`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

namespace StrongCarleson

/-- `F_j = h_j - d(u_j)`. -/
def Ffun (α : ℕ → ℂ) (j : ℕ) (z : ℂ) : ℝ := hfwd α j z - dH (fwd α j z)

/-- `R_j = g - h_{[j,N)} + d(s_j)`. -/
def Rfun (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℝ := gfun α N z - hbwd α N j z + dH (bwd α N j z)

/-- The mismatch `𝒟_j = R_j - F_j`. -/
def Dmis (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℝ := Rfun α N j z - Ffun α j z

variable {α : ℕ → ℂ}

theorem log_norm_sq_mul_div {D x : ℂ} {ρ : ℝ} (hD : D ≠ 0) (hx : x ≠ 0) (hρ : 0 < ρ) :
    Real.log (‖D * (x / (ρ : ℂ))‖ ^ 2) = Real.log (‖D‖ ^ 2) + 2 * Real.log ‖x‖ - Real.log (ρ ^ 2) := by
  have h1 : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have h2 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_pow, div_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow ‖x‖]
  push_cast
  ring

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

theorem hfwd_succ_sub (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    hfwd α (j + 1) z - hfwd α j z =
      2 * Real.log ‖1 + α j * fwd α j z‖ - Real.log (1 - ‖α j‖ ^ 2) := by
  rw [hfwd, hfwd, Dfwd_succ, log_norm_sq_mul_div (Dfwd_ne_zero hα j hz)
    (one_add_mul_fwd_ne_zero hα j hz) (rho_pos (hα j)), rho_sq (hα j).le]
  ring

/-- The first formula in (4.1). -/
theorem Ffun_succ_sub (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Ffun α (j + 1) z - Ffun α j z = dH (vfwd α j z) - dH (z * vfwd α j z) := by
  have h := dH_mob (a := conj (α j)) (by simpa using hα j) (norm_fwd_lt_one hα j hz)
  simp only [Complex.conj_conj, RCLike.norm_conj] at h
  have h2 := hfwd_succ_sub hα j hz
  simp only [Ffun, fwd_succ, vfwd]
  linarith

theorem Ffun_le_succ (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : Ffun α j z ≤ Ffun α (j + 1) z := by
  have h := Ffun_succ_sub hα j hz
  have hv := norm_vfwd_lt_one hα j hz
  have h1 := dH_mul_le hz hv
  have h2 := dH_nonneg hv
  have h3 : ‖z‖ ^ 2 * dH (vfwd α j z) ≤ 1 * dH (vfwd α j z) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) h2
  linarith

theorem Ffun_mono {i j : ℕ} (h : i ≤ j) {z : ℂ} (hz : ‖z‖ ≤ 1) : Ffun α i z ≤ Ffun α j z := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Ffun_le_succ hα _ hz)

omit hα in
@[simp] theorem Ffun_zero (z : ℂ) : Ffun α 0 z = 0 := by simp [Ffun, hfwd, dH]

theorem Ffun_nonneg (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ Ffun α j z := by
  simpa using Ffun_mono hα (Nat.zero_le j) hz

theorem hbwd_sub_succ {N j : ℕ} (h : j < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    hbwd α N j z - hbwd α N (j + 1) z =
      2 * Real.log ‖1 + conj (α j) * (z * bwd α N (j + 1) z)‖ - Real.log (1 - ‖α j‖ ^ 2) := by
  have hne : 1 + conj (α j) * (z * bwd α N (j + 1) z) ≠ 0 :=
    one_add_conj_mul_ne_zero (hα j) (norm_mul_bwd_lt_one hα N (j + 1) hz).le
  rw [hbwd, hbwd, Dbwd_eq h, mul_comm, log_norm_sq_mul_div (Dbwd_ne_zero hα N (j + 1) hz) hne
    (rho_pos (hα j)), rho_sq (hα j).le]
  ring

/-- The second formula in (4.1). -/
theorem Rfun_succ_sub {N j : ℕ} (h : j < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Rfun α N (j + 1) z - Rfun α N j z =
      dH (bwd α N (j + 1) z) - dH (z * bwd α N (j + 1) z) := by
  have h1 := dH_mob (hα j) (norm_mul_bwd_lt_one hα N (j + 1) hz)
  have h2 := hbwd_sub_succ hα h hz
  simp only [Rfun, bwd_eq h z]
  linarith

theorem Rfun_le_succ {N j : ℕ} (h : j < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Rfun α N j z ≤ Rfun α N (j + 1) z := by
  have h0 := Rfun_succ_sub hα h hz
  have hv := norm_bwd_lt_one hα N (j + 1) hz
  have h1 := dH_mul_le hz hv
  have h2 := dH_nonneg hv
  have h3 : ‖z‖ ^ 2 * dH (bwd α N (j + 1) z) ≤ 1 * dH (bwd α N (j + 1) z) :=
    mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) h2
  linarith

theorem Rfun_mono {N i j : ℕ} (h : i ≤ j) (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Rfun α N i z ≤ Rfun α N j z := by
  induction h with
  | refl => exact le_rfl
  | step hm ih => exact (ih (by omega)).trans (Rfun_le_succ hα (by omega) hz)

omit hα in
@[simp] theorem Rfun_self (N : ℕ) (z : ℂ) : Rfun α N N z = gfun α N z := by
  simp [Rfun, hbwd, dH]

theorem Rfun_le_gfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Rfun α N j z ≤ gfun α N z := by
  simpa using Rfun_mono hα hj le_rfl hz

theorem one_add_fwd_mul_bwd_ne_zero (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + fwd α j z * bwd α N j z ≠ 0 := by
  have h := one_add_conj_mul_ne_zero (a := conj (fwd α j z)) (v := bwd α N j z)
    (by simpa using norm_fwd_lt_one hα j hz) (norm_bwd_lt_one hα N j hz).le
  simpa using h

/-- The mismatch in terms of the two responses. -/
theorem Dmis_eq_log {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Dmis α N j z = dH (fwd α j z) + dH (bwd α N j z) +
      2 * Real.log ‖1 + fwd α j z * bwd α N j z‖ := by
  have h1 : 0 < ‖Dfwd α j z‖ := norm_pos_iff.mpr (Dfwd_ne_zero hα j hz)
  have h2 : 0 < ‖Dbwd α N j z‖ := norm_pos_iff.mpr (Dbwd_ne_zero hα N j hz)
  have h3 : 0 < ‖1 + fwd α j z * bwd α N j z‖ :=
    norm_pos_iff.mpr (one_add_fwd_mul_bwd_ne_zero hα N j hz)
  have hg : gfun α N z = hfwd α j z + hbwd α N j z +
      2 * Real.log ‖1 + fwd α j z * bwd α N j z‖ := by
    rw [gfun, hfwd, hfwd, hbwd, Dfwd_factor hα hj hz, norm_mul, norm_mul, mul_pow, mul_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow ‖1 + fwd α j z * bwd α N j z‖]
    push_cast
    ring
  simp only [Dmis, Rfun, Ffun]
  linarith

/-- Identity (4.2): `𝒟_j = d(u_j, -conj s_j)`. -/
theorem Dmis_eq_dd {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Dmis α N j z = dd (fwd α j z) (-conj (bwd α N j z)) := by
  have h : 1 - conj (fwd α j z) * -conj (bwd α N j z) = conj (1 + fwd α j z * bwd α N j z) := by
    simp only [map_add, map_mul, map_one]
    ring
  rw [Dmis_eq_log hα hj hz, dd, dH_neg_conj, h, RCLike.norm_conj]

theorem Dmis_nonneg {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ Dmis α N j z := by
  rw [Dmis_eq_dd hα hj hz]
  exact dd_nonneg (norm_fwd_lt_one hα j hz) (by simpa using norm_bwd_lt_one hα N j hz)

theorem Ffun_le_Rfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Ffun α j z ≤ Rfun α N j z := by
  have := Dmis_nonneg hα hj hz
  simp only [Dmis] at this
  linarith

/-- The heights are nonnegative in the closed disk. -/
theorem hfwd_nonneg (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ hfwd α j z := by
  have h1 := Ffun_nonneg hα j hz
  have h2 := dH_nonneg (norm_fwd_lt_one hα j hz)
  simp only [Ffun] at h1
  linarith

theorem gfun_nonneg (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ gfun α N z := hfwd_nonneg hα N hz

theorem hbwd_nonneg {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ hbwd α N j z := by
  have h1 := Rfun_le_gfun hα hj hz
  have h2 := dH_nonneg (norm_bwd_lt_one hα N j hz)
  simp only [Rfun] at h1
  linarith

/-- On the circle `F_j = 0`, by (3.4). -/
theorem Ffun_circle (j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : Ffun α j ζ = 0 := by
  rw [Ffun, hfwd_eq_dH hα j hζ, sub_self]

/-- On the circle `R_j = g`, by (3.8). -/
theorem Rfun_circle (N j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : Rfun α N j ζ = gfun α N ζ := by
  rw [Rfun, hbwd_eq_dH hα N j hζ]
  ring

/-- On the circle `𝒟_j = g`. -/
theorem Dmis_circle (N j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) : Dmis α N j ζ = gfun α N ζ := by
  rw [Dmis, Ffun_circle hα j hζ, Rfun_circle hα N j hζ, sub_zero]

end

end StrongCarleson
