module

public import StrongCarleson.EmbeddingDefs

/-!
# The diagonal operators `𝖲(ζ)` on `ℓ²`

Section 4.5 of the manuscript: `𝖲(ζ)` multiplies the coordinate with index `l` of the
manuscript by `ζ^l`. With the shifted indexing of `L2` this is `(Sdiag ζ c) l = ζ^(l+1) * c l`.

* `Sdiag ζ : L2 →L[ℂ] L2` is `𝖲(ζ)` for `‖ζ‖ ≤ 1` and `0` for `‖ζ‖ > 1`;
* `Sdiag_apply`: coordinates; `norm_Sdiag_le`: `‖𝖲(ζ) c‖ ≤ ‖ζ‖ ‖c‖`;
* `norm_Sdiag_of_norm_eq_one`, `SdiagIso`: `𝖲(ζ)` is an isometry for `‖ζ‖ = 1`;
* `Sdiag_Ups`: `𝖲(ζ) Υ(v) = Υ(ζ v)`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate
open scoped InnerProductSpace

namespace StrongCarleson

theorem norm_pow_succ_mul_sq_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (x : ℂ) (l : ℕ) :
    ‖ζ ^ (l + 1) * x‖ ^ 2 ≤ ‖ζ‖ ^ 2 * ‖x‖ ^ 2 := by
  have h1 : ‖ζ‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg ζ) hζ
  have h2 : ‖ζ ^ (l + 1) * x‖ = ‖ζ‖ ^ l * (‖ζ‖ * ‖x‖) := by
    rw [norm_mul, norm_pow, pow_succ, mul_assoc]
  rw [h2, ← mul_pow]
  have h3 : 0 ≤ ‖ζ‖ * ‖x‖ := by positivity
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left h3 h1) 2

theorem memℓp_sdiag {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (c : L2) :
    Memℓp (E := fun _ : ℕ => ℂ) (fun l => ζ ^ (l + 1) * c l) 2 :=
  memℓp_two_of_le ((L2_summable_norm_sq c).mul_left (‖ζ‖ ^ 2))
    (fun l => norm_pow_succ_mul_sq_le hζ (c l) l)

/-- The diagonal operator `c ↦ (ζ^(l+1) c_l)_l` as a linear map, for `‖ζ‖ ≤ 1`. -/
def SdiagLin (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : L2 →ₗ[ℂ] L2 where
  toFun c := ⟨fun l => ζ ^ (l + 1) * c l, memℓp_sdiag hζ c⟩
  map_add' c d := by
    ext l
    change ζ ^ (l + 1) * (c + d : L2) l = ζ ^ (l + 1) * c l + ζ ^ (l + 1) * d l
    rw [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' t c := by
    ext l
    simp [mul_left_comm]

theorem SdiagLin_apply (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (c : L2) (l : ℕ) :
    (SdiagLin ζ hζ c) l = ζ ^ (l + 1) * c l := rfl

theorem norm_SdiagLin_le (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (c : L2) : ‖SdiagLin ζ hζ c‖ ≤ ‖ζ‖ * ‖c‖ := by
  have h1 := L2_hasSum_norm_sq (SdiagLin ζ hζ c)
  have h2 := (L2_hasSum_norm_sq c).mul_left (‖ζ‖ ^ 2)
  have h3 : ‖SdiagLin ζ hζ c‖ ^ 2 ≤ (‖ζ‖ * ‖c‖) ^ 2 := by
    rw [mul_pow]
    exact hasSum_le (fun l => norm_pow_succ_mul_sq_le hζ (c l) l) h1 h2
  exact le_of_sq_le_sq h3 (by positivity)

/-- The operator `𝖲(ζ)` of Section 4.5: `(𝖲(ζ) c)_l = ζ^(l+1) c_l` for `‖ζ‖ ≤ 1`
(shifted indexing). For `‖ζ‖ > 1` it is `0`. -/
def Sdiag (ζ : ℂ) : L2 →L[ℂ] L2 :=
  if hζ : ‖ζ‖ ≤ 1 then (SdiagLin ζ hζ).mkContinuous ‖ζ‖ (norm_SdiagLin_le ζ hζ) else 0

theorem Sdiag_apply {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (c : L2) (l : ℕ) :
    (Sdiag ζ c) l = ζ ^ (l + 1) * c l := by
  simp [Sdiag, hζ, SdiagLin_apply]

/-- `‖𝖲(ζ) c‖ ≤ ‖ζ‖ ‖c‖` for `‖ζ‖ ≤ 1`. -/
theorem norm_Sdiag_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (c : L2) : ‖Sdiag ζ c‖ ≤ ‖ζ‖ * ‖c‖ := by
  simpa [Sdiag, hζ] using norm_SdiagLin_le ζ hζ c

theorem norm_Sdiag_le_norm (ζ : ℂ) (c : L2) : ‖Sdiag ζ c‖ ≤ ‖c‖ := by
  by_cases hζ : ‖ζ‖ ≤ 1
  · exact (norm_Sdiag_le hζ c).trans (mul_le_of_le_one_left (norm_nonneg c) hζ)
  · simp [Sdiag, hζ]

/-- `𝖲(ζ)` is an isometry for `‖ζ‖ = 1`. -/
theorem norm_Sdiag_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (c : L2) : ‖Sdiag ζ c‖ = ‖c‖ := by
  have h1 := L2_hasSum_norm_sq (Sdiag ζ c)
  have h2 : (fun l => ‖(Sdiag ζ c) l‖ ^ 2) = fun l => ‖c l‖ ^ 2 := by
    funext l
    rw [Sdiag_apply hζ.le, norm_mul, norm_pow, hζ, one_pow, one_mul]
  rw [h2] at h1
  have h3 := h1.unique (L2_hasSum_norm_sq c)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3

/-- `𝖲(ζ)` as a linear isometry of `ℓ²`, for `‖ζ‖ = 1`. -/
def SdiagIso (ζ : ℂ) (hζ : ‖ζ‖ = 1) : L2 →ₗᵢ[ℂ] L2 where
  toLinearMap := (Sdiag ζ).toLinearMap
  norm_map' := norm_Sdiag_of_norm_eq_one hζ

@[simp]
theorem SdiagIso_apply (ζ : ℂ) (hζ : ‖ζ‖ = 1) (c : L2) : SdiagIso ζ hζ c = Sdiag ζ c := rfl

theorem SdiagIso_toContinuousLinearMap (ζ : ℂ) (hζ : ‖ζ‖ = 1) :
    (SdiagIso ζ hζ).toContinuousLinearMap = Sdiag ζ := rfl

/-- `𝖲(ζ) Υ(v) = Υ(ζ v)` for `‖ζ‖ ≤ 1` and `v ∈ 𝔻`. -/
theorem Sdiag_Ups {ζ v : ℂ} (hζ : ‖ζ‖ ≤ 1) (hv : ‖v‖ < 1) : Sdiag ζ (Ups v) = Ups (ζ * v) := by
  have hζv : ‖ζ * v‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg v) hζ).trans_lt hv
  ext l
  rw [Sdiag_apply hζ, Ups_apply hv, Ups_apply hζv, mul_pow, mul_div_assoc]

theorem Sdiag_one (c : L2) : Sdiag 1 c = c := by
  ext l
  simp [Sdiag_apply (ζ := 1) (by simp)]

/-- `𝖲(ζ) 𝖲(ξ) = 𝖲(ζ ξ)` on the closed disk. -/
theorem Sdiag_mul {ζ ξ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hξ : ‖ξ‖ ≤ 1) (c : L2) :
    Sdiag ζ (Sdiag ξ c) = Sdiag (ζ * ξ) c := by
  have h : ‖ζ * ξ‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖ζ‖ * ‖ξ‖ ≤ 1 * 1 := mul_le_mul hζ hξ (norm_nonneg ξ) zero_le_one
      _ = 1 := one_mul 1
  ext l
  rw [Sdiag_apply hζ, Sdiag_apply hξ, Sdiag_apply h, mul_pow, mul_assoc]

end StrongCarleson
