module

public import StrongCarleson.MeshCell

/-!
# From cell integrals to the parameters of the one-sided product

Section 12, Steps 1–2 of the proof of estimate (12.1). A cell with integral `c` gets
the parameter `α = (c/|c|) tanh |c|` (`meshAlpha c`). Then `ρ⁻¹ = cosh |c|`, the entropy of the cell
is `−log(1 − |α|²) = 2 log cosh |c| ≤ |c|²`, and the cell matrix `exp(τ X((c/τ) ζ^j))` is the `j`th
factor of the one-sided product. On the circle the factors are Hermitian and preserve the form
`J = diag(1, −1)`; hence `|a_n| ≥ 1`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace StrongCarleson

namespace Sec13

/-- The parameter `(c/|c|) tanh |c|` of a cell with integral `c`. -/
def meshAlpha (c : ℂ) : ℂ := if c = 0 then 0 else (c / (‖c‖ : ℂ)) * (Real.tanh ‖c‖ : ℂ)

theorem norm_meshAlpha (c : ℂ) : ‖meshAlpha c‖ = Real.tanh ‖c‖ := by
  by_cases hc : c = 0
  · simp [meshAlpha, hc]
  · simp only [meshAlpha, hc, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_norm]
    have ht : 0 ≤ Real.tanh ‖c‖ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 (norm_nonneg _)) (Real.cosh_pos _).le
    rw [div_self (norm_ne_zero_iff.2 hc), one_mul, abs_of_nonneg ht]

theorem meshAlpha_in_disk (c : ℂ) : ‖meshAlpha c‖ < 1 := by
  rw [norm_meshAlpha]; exact Real.tanh_lt_one _

theorem one_sub_norm_meshAlpha_sq (c : ℂ) :
    1 - ‖meshAlpha c‖ ^ 2 = ((Real.cosh ‖c‖)⁻¹) ^ 2 := by
  rw [norm_meshAlpha, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos ‖c‖
  field_simp
  linarith [Real.cosh_sq_sub_sinh_sq ‖c‖]

theorem rho_meshAlpha (c : ℂ) : rho (meshAlpha c) = (Real.cosh ‖c‖)⁻¹ := by
  unfold rho
  rw [one_sub_norm_meshAlpha_sq, Real.sqrt_sq (inv_nonneg.2 (Real.cosh_pos _).le)]

/-- The entropy of one cell: `−log(1 − |α|²) = 2 log cosh |c| ≤ |c|²`. -/
theorem neg_log_one_sub_meshAlpha_le (c : ℂ) :
    -Real.log (1 - ‖meshAlpha c‖ ^ 2) ≤ ‖c‖ ^ 2 := by
  rw [one_sub_norm_meshAlpha_sq, Real.log_pow, Real.log_inv]
  have h := Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq ‖c‖)
  rw [Real.log_exp] at h
  push_cast
  linarith

theorem potMatrix_real_mul (r : ℝ) (a : ℂ) :
    potMatrix ((r : ℂ) * a) = (r : ℂ) • potMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix]

theorem conjTranspose_potMatrix (a : ℂ) : (potMatrix a)ᴴ = potMatrix a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix, Matrix.conjTranspose_apply]

/-- On the circle the factor of the one-sided product is `ρ⁻¹ (1 + X(α ζ^j))`. -/
theorem nlftFactor_eq (α : ℕ → ℂ) (j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    nlftFactor α j ζ =
      ((rho (α j) : ℂ)⁻¹) • (1 + potMatrix (α j * ζ ^ j)) := by
  have hconj : conj (ζ ^ j) = (ζ ^ j)⁻¹ := by
    rw [map_pow, ← Complex.inv_eq_conj hζ, inv_pow]
  unfold nlftFactor
  congr 1
  ext i k
  fin_cases i <;> fin_cases k <;> simp [potMatrix, hconj]

/-- **The cell matrix is the factor of the one-sided product.** -/
theorem cellMatrix_eq_nlftFactor {α : ℕ → ℂ} {c ζ : ℂ} (hζ : ‖ζ‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    {j : ℕ} (hα : α j = meshAlpha c) :
    cellMatrix ((c / (τ : ℂ)) * ζ ^ j) τ = nlftFactor α j ζ := by
  have hzj : ‖ζ ^ j‖ = 1 := by rw [norm_pow, hζ, one_pow]
  have hw : ‖(c / (τ : ℂ)) * ζ ^ j‖ = ‖c‖ / τ := by
    rw [norm_mul, hzj, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hwτ : ‖(c / (τ : ℂ)) * ζ ^ j‖ * τ = ‖c‖ := by
    rw [hw]; field_simp
  have hch : (Real.cosh ‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  rw [nlftFactor_eq α j hζ, hα, rho_meshAlpha, cellMatrix, hwτ]
  by_cases hc : c = 0
  · simp [hc, meshAlpha, sinhDiv, potMatrix_zero]
  have ha : 0 < ‖c‖ := norm_pos_iff.2 hc
  have ha' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hs : sinhDiv ‖(c / (τ : ℂ)) * ζ ^ j‖ τ = Real.sinh ‖c‖ * τ / ‖c‖ := by
    have hne : ‖(c / (τ : ℂ)) * ζ ^ j‖ ≠ 0 := by rw [hw]; positivity
    simp only [sinhDiv, hne, ↓reduceIte]
    rw [hwτ, hw]
    field_simp
  have e1 : meshAlpha c * ζ ^ j =
      ((Real.tanh ‖c‖ / ‖c‖ : ℝ) : ℂ) * (c * ζ ^ j) := by
    simp only [meshAlpha, hc, ↓reduceIte]
    push_cast
    field_simp
  have e2 : (c / (τ : ℂ)) * ζ ^ j = ((1 / τ : ℝ) : ℂ) * (c * ζ ^ j) := by
    push_cast
    field_simp
  rw [hs, e1, e2, potMatrix_real_mul, potMatrix_real_mul, smul_add, smul_smul, smul_smul]
  congr 1
  · push_cast; simp
  · congr 1
    have hch' : Complex.cosh (‖c‖ : ℂ) ≠ 0 := by rw [← Complex.ofReal_cosh]; exact hch
    rw [Real.tanh_eq_sinh_div_cosh]
    push_cast
    field_simp

/-- On the circle the factors of the one-sided product are Hermitian. -/
theorem conjTranspose_nlftFactor (α : ℕ → ℂ) (j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nlftFactor α j ζ)ᴴ = nlftFactor α j ζ := by
  rw [nlftFactor_eq α j hζ, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, conjTranspose_potMatrix]
  congr 1
  rw [star_inv₀]
  congr 1
  exact Complex.conj_ofReal _

theorem nlft_zero' (α : ℕ → ℂ) (ζ : ℂ) : nlft α 0 ζ = 1 := by
  simp [nlft]

theorem nlft_succ' (α : ℕ → ℂ) (n : ℕ) (ζ : ℂ) :
    nlft α (n + 1) ζ = nlft α n ζ * nlftFactor α n ζ := by
  simp [nlft, List.range_succ]

/-- The solution of the mesh equation at a grid point is the adjoint of the product. -/
theorem conjTranspose_nlft_succ (α : ℕ → ℂ) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nlft α (n + 1) ζ)ᴴ = nlftFactor α n ζ * (nlft α n ζ)ᴴ := by
  rw [nlft_succ', Matrix.conjTranspose_mul, conjTranspose_nlftFactor α n hζ]

/-- The matrix `J = diag(1, −1)`. -/
def signJ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- A factor of the one-sided product with a parameter in the disk preserves `J` on the circle. -/
theorem nlftFactor_signJ {α : ℕ → ℂ} {j : ℕ} (hα : ‖α j‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nlftFactor α j ζ)ᴴ * signJ * nlftFactor α j ζ = signJ := by
  have hρ : (0 : ℝ) < 1 - ‖α j‖ ^ 2 := by nlinarith [norm_nonneg (α j)]
  have hρ2 : ((rho (α j) : ℂ)) ^ 2 = ((1 - ‖α j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, rho, Real.sq_sqrt hρ.le]
  have hρ0 : (rho (α j) : ℂ) ≠ 0 := by
    intro h; rw [h] at hρ2
    have : ((1 - ‖α j‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    exact this (by rw [← hρ2]; ring)
  set a := α j * ζ ^ j with ha
  have hna : ‖a‖ = ‖α j‖ := by rw [ha, norm_mul, norm_pow, hζ, one_pow, mul_one]
  have haa : a * conj a = ((‖α j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', hna]; push_cast; ring
  have key : (1 + potMatrix a) * signJ * (1 + potMatrix a) =
      ((1 - ‖α j‖ ^ 2 : ℝ) : ℂ) • signJ := by
    have haa' : conj a * a = ((‖α j‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, haa]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [potMatrix, signJ, Matrix.mul_apply, Fin.sum_univ_two, haa, haa'] <;> ring
  rw [conjTranspose_nlftFactor α j hζ, nlftFactor_eq α j hζ, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, key, smul_smul, smul_smul, ← hρ2]
  have : ((rho (α j) : ℂ))⁻¹ * ((rho (α j) : ℂ))⁻¹ * (rho (α j) : ℂ) ^ 2 = 1 := by
    field_simp
  rw [this, one_smul]

/-- The products (1.5) preserve `J` on the circle. -/
theorem nlft_signJ {α : ℕ → ℂ} (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nlft α n ζ)ᴴ * signJ * nlft α n ζ = signJ := by
  induction n with
  | zero => simp [nlft_zero']
  | succ n ih =>
    rw [nlft_succ', Matrix.conjTranspose_mul]
    calc (nlftFactor α n ζ)ᴴ * (nlft α n ζ)ᴴ * signJ * (nlft α n ζ * nlftFactor α n ζ)
        = (nlftFactor α n ζ)ᴴ * ((nlft α n ζ)ᴴ * signJ * nlft α n ζ) * nlftFactor α n ζ := by
          simp only [Matrix.mul_assoc]
      _ = signJ := by
          rw [ih fun j hj => hα j (by omega), nlftFactor_signJ (hα n (by omega)) hζ]

/-- A matrix preserving `J` has `|T₀₀|² − |T₁₀|² = 1`, hence `|T₀₀| ≥ 1`. -/
theorem one_le_norm_entry_of_signJ {T : Matrix (Fin 2) (Fin 2) ℂ}
    (hT : Tᴴ * signJ * T = signJ) : 1 ≤ ‖T 0 0‖ := by
  have e := congrFun (congrFun hT 0) 0
  simp [signJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e
  rw [Complex.conj_mul', Complex.conj_mul'] at e
  have e' : ‖T 0 0‖ ^ 2 - ‖T 1 0‖ ^ 2 = 1 := by exact_mod_cast e
  nlinarith [norm_nonneg (T 0 0), sq_nonneg ‖T 1 0‖]

/-- `|a_n| ≥ 1` on the circle. -/
theorem one_le_norm_nlft_entry {α : ℕ → ℂ} (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : 1 ≤ ‖nlft α n ζ 0 0‖ :=
  one_le_norm_entry_of_signJ (nlft_signJ n hα hζ)

end Sec13

end StrongCarleson
