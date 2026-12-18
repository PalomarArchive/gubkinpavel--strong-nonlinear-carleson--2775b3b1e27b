module

public import StrongCarleson.Product

/-!
# The product on the circle and the transfer matrices

Links between the recursive definitions of `StrongCarleson.Product` and the matrix product
`nlft` of the statement:

* `Dfwd_factor`: `D_{[0,N)} = D_{[0,j)} D_{[j,N)} (1 + u_j s_j)` (the lower right entry of
  `W_{[0,N)} = W_{[0,j)} W_{[j,N)}`);
* `nlft_entries`: on the circle the lower row of `G_n` is `(D u ζ^{-n}, D)` and the upper row is
  its conjugate, formulas (3.2) and (3.3);
* `norm_Dfwd_sq_mul`, `norm_Dbwd_sq_mul`: the circle identities (3.4) and (3.8).
-/

@[expose] public section

noncomputable section

open ComplexConjugate Matrix

namespace StrongCarleson

variable {α : ℕ → ℂ}

private theorem alg_step (D E u s z a ac ρ : ℂ) (h1 : 1 + a * u ≠ 0)
    (h2 : 1 + ac * (z * s) ≠ 0) (h3 : ρ ≠ 0) :
    D * ((1 + a * u) / ρ) * E * (1 + z * ((u + ac) / (1 + a * u)) * s) =
      D * ((1 + ac * (z * s)) / ρ * E) * (1 + u * ((z * s + a) / (1 + ac * (z * s)))) := by
  generalize ht : 1 + a * u = t at h1 ⊢
  generalize hr : 1 + ac * (z * s) = r at h2 ⊢
  field_simp
  rw [← ht, ← hr]
  ring

/-- One step of the factorization identity. -/
theorem Dfwd_factor_step (hα : ∀ j, ‖α j‖ < 1) {N j : ℕ} (h : j < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Dfwd α (j + 1) z * Dbwd α N (j + 1) z * (1 + fwd α (j + 1) z * bwd α N (j + 1) z) =
      Dfwd α j z * Dbwd α N j z * (1 + fwd α j z * bwd α N j z) := by
  have h1 := one_add_mul_fwd_ne_zero hα j hz
  have h2 : 1 + conj (α j) * (z * bwd α N (j + 1) z) ≠ 0 :=
    one_add_conj_mul_ne_zero (hα j) (norm_mul_bwd_lt_one hα N (j + 1) hz).le
  have h3 := rho_ne_zero (hα j)
  rw [Dfwd_succ, Dbwd_eq h, fwd_succ, vfwd, bwd_eq h, mob, mob, Complex.conj_conj]
  exact alg_step _ _ _ _ _ _ _ _ h1 h2 h3

/-- `D_{[0,N)} = D_{[0,j)} D_{[j,N)} (1 + u_j s_j)`. -/
theorem Dfwd_factor (hα : ∀ j, ‖α j‖ < 1) {N j : ℕ} (h : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Dfwd α N z = Dfwd α j z * Dbwd α N j z * (1 + fwd α j z * bwd α N j z) := by
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih => rw [ih, Dfwd_factor_step hα hj hz]

theorem nlft_succ (α : ℕ → ℂ) (n : ℕ) (ζ : ℂ) :
    nlft α (n + 1) ζ = nlft α n ζ * nlftFactor α n ζ := by
  simp [nlft, List.range_succ]

@[simp] theorem nlft_zero (α : ℕ → ℂ) (ζ : ℂ) : nlft α 0 ζ = 1 := by simp [nlft]

theorem nlftFactor_apply (α : ℕ → ℂ) (n : ℕ) (ζ : ℂ) :
    nlftFactor α n ζ 0 0 = (rho (α n) : ℂ)⁻¹ ∧
      nlftFactor α n ζ 0 1 = (rho (α n) : ℂ)⁻¹ * (α n * ζ ^ n) ∧
      nlftFactor α n ζ 1 0 = (rho (α n) : ℂ)⁻¹ * (conj (α n) * (ζ ^ n)⁻¹) ∧
      nlftFactor α n ζ 1 1 = (rho (α n) : ℂ)⁻¹ := by
  simp [nlftFactor]

private theorem alg_e10 (D u a ac ρ w ζ : ℂ) (h1 : 1 + a * u ≠ 0) (h3 : ρ ≠ 0) (hw : w ≠ 0)
    (hζ : ζ ≠ 0) :
    D * u * w⁻¹ * ρ⁻¹ + D * (ρ⁻¹ * (ac * w⁻¹)) =
      D * ((1 + a * u) / ρ) * (ζ * ((u + ac) / (1 + a * u))) * (w * ζ)⁻¹ := by
  generalize ht : 1 + a * u = t at h1 ⊢
  field_simp

/-- Formulas (3.2), (3.3): the entries of `G_n` on the circle. -/
theorem nlft_entries (hα : ∀ j, ‖α j‖ < 1) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    nlft α n ζ 1 1 = Dfwd α n ζ ∧ nlft α n ζ 1 0 = Dfwd α n ζ * fwd α n ζ * (ζ ^ n)⁻¹ ∧
      nlft α n ζ 0 0 = conj (nlft α n ζ 1 1) ∧ nlft α n ζ 0 1 = conj (nlft α n ζ 1 0) := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hconj : conj ζ = ζ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hζ]; simp
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h11, h10, h00, h01⟩ := ih
    obtain ⟨f00, f01, f10, f11⟩ := nlftFactor_apply α n ζ
    have h1 := one_add_mul_fwd_ne_zero hα n hζ.le
    have h3 := rho_ne_zero (hα n)
    have hw : ζ ^ n ≠ 0 := pow_ne_zero n hζ0
    have e11 : nlft α (n + 1) ζ 1 1 = Dfwd α (n + 1) ζ := by
      rw [nlft_succ, Matrix.mul_apply, Fin.sum_univ_two, h10, h11, Dfwd_succ, f01, f11]
      field_simp
      ring
    have e10 : nlft α (n + 1) ζ 1 0 = Dfwd α (n + 1) ζ * fwd α (n + 1) ζ * (ζ ^ (n + 1))⁻¹ := by
      rw [nlft_succ, Matrix.mul_apply, Fin.sum_univ_two, h10, h11, Dfwd_succ, fwd_succ, vfwd, mob,
        f00, f10, Complex.conj_conj, pow_succ]
      exact alg_e10 _ _ _ _ _ _ _ h1 h3 hw hζ0
    have hcw : conj (ζ ^ n) = (ζ ^ n)⁻¹ := by rw [map_pow, hconj, inv_pow]
    refine ⟨e11, e10, ?_, ?_⟩
    · rw [nlft_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        h00, h01, f00, f01, f10, f11]
      simp only [map_add, map_mul, map_inv₀, Complex.conj_ofReal, hcw]
      ring
    · rw [nlft_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        h00, h01, f00, f01, f10, f11]
      simp only [map_add, map_mul, map_inv₀, Complex.conj_ofReal, hcw, Complex.conj_conj, inv_inv]
      ring

/-- On the circle `|a_n| = |D_{[0,n)}|`. -/
theorem norm_nlft_zero_zero (hα : ∀ j, ‖α j‖ < 1) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖nlft α n ζ 0 0‖ = ‖Dfwd α n ζ‖ := by
  obtain ⟨h11, -, h00, -⟩ := nlft_entries hα n hζ
  rw [h00, h11, RCLike.norm_conj]

/-- Identity (3.4) on the circle: `|D_{[0,j)}|² (1 - |u_j|²) = 1`. -/
theorem norm_Dfwd_sq_mul (hα : ∀ j, ‖α j‖ < 1) (j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖Dfwd α j ζ‖ ^ 2 * (1 - ‖fwd α j ζ‖ ^ 2) = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hu := norm_fwd_lt_one hα j hζ.le
    have h1 := one_add_mul_fwd_ne_zero hα j hζ.le
    have h2 := one_sub_norm_mob_sq (a := conj (α j)) (v := fwd α j ζ) (by simpa using hα j) hu.le
    simp only [Complex.conj_conj, RCLike.norm_conj] at h2
    have hρ := rho_sq (hα j).le
    have hρ0 := (rho_pos (hα j)).ne'
    have hn : ‖1 + α j * fwd α j ζ‖ ≠ 0 := norm_ne_zero_iff.mpr h1
    rw [Dfwd_succ, fwd_succ, vfwd, norm_mul, norm_mul, hζ, one_mul, norm_div, mul_pow, div_pow,
      Complex.norm_real, Real.norm_of_nonneg (rho_pos (hα j)).le, h2, ← hρ]
    refine Eq.trans ?_ ih
    generalize ‖Dfwd α j ζ‖ = X
    generalize ‖fwd α j ζ‖ = Y
    field_simp

theorem norm_Dblock_sq_mul (hα : ∀ j, ‖α j‖ < 1) (j len : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖Dblock α j len ζ‖ ^ 2 * (1 - ‖sblock α j len ζ‖ ^ 2) = 1 := by
  induction len generalizing j with
  | zero => simp
  | succ len ih =>
    have hs : ‖ζ * sblock α (j + 1) len ζ‖ ≤ 1 := by
      rw [norm_mul, hζ, one_mul]; exact (norm_sblock_lt_one hα _ _ hζ.le).le
    have h1 : 1 + conj (α j) * (ζ * sblock α (j + 1) len ζ) ≠ 0 :=
      one_add_conj_mul_ne_zero (hα j) hs
    have h2 := one_sub_norm_mob_sq (hα j) hs
    have hρ := rho_sq (hα j).le
    have hρ0 := (rho_pos (hα j)).ne'
    have hn : ‖1 + conj (α j) * (ζ * sblock α (j + 1) len ζ)‖ ≠ 0 := norm_ne_zero_iff.mpr h1
    have hsn : ‖ζ * sblock α (j + 1) len ζ‖ = ‖sblock α (j + 1) len ζ‖ := by
      rw [norm_mul, hζ, one_mul]
    rw [Dblock_succ, sblock_succ, norm_mul, norm_div, mul_pow, div_pow,
      Complex.norm_real, Real.norm_of_nonneg (rho_pos (hα j)).le, h2, ← hρ, hsn]
    refine Eq.trans ?_ (ih (j + 1))
    generalize ‖1 + conj (α j) * (ζ * sblock α (j + 1) len ζ)‖ = n at hn ⊢
    generalize ‖Dblock α (j + 1) len ζ‖ = X
    generalize ‖sblock α (j + 1) len ζ‖ = Y
    field_simp

/-- Identity (3.8) on the circle: `|D_{[j,N)}|² (1 - |s_j|²) = 1`. -/
theorem norm_Dbwd_sq_mul (hα : ∀ j, ‖α j‖ < 1) (N j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖Dbwd α N j ζ‖ ^ 2 * (1 - ‖bwd α N j ζ‖ ^ 2) = 1 :=
  norm_Dblock_sq_mul hα j (N - j) hζ

/-- On the circle `h_j = d(u_j)`. -/
theorem hfwd_eq_dH (hα : ∀ j, ‖α j‖ < 1) (j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    hfwd α j ζ = dH (fwd α j ζ) := by
  have h := norm_Dfwd_sq_mul hα j hζ
  have hu := norm_fwd_lt_one hα j hζ.le
  have hpos : 0 < 1 - ‖fwd α j ζ‖ ^ 2 := by nlinarith [norm_nonneg (fwd α j ζ)]
  rw [hfwd, dH, eq_div_of_mul_eq hpos.ne' h, one_div, Real.log_inv]

/-- On the circle `h_{[j,N)} = d(s_j)`. -/
theorem hbwd_eq_dH (hα : ∀ j, ‖α j‖ < 1) (N j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    hbwd α N j ζ = dH (bwd α N j ζ) := by
  have h := norm_Dbwd_sq_mul hα N j hζ
  have hu := norm_bwd_lt_one hα N j hζ.le
  have hpos : 0 < 1 - ‖bwd α N j ζ‖ ^ 2 := by nlinarith [norm_nonneg (bwd α N j ζ)]
  rw [hbwd, dH, eq_div_of_mul_eq hpos.ne' h, one_div, Real.log_inv]

end StrongCarleson
