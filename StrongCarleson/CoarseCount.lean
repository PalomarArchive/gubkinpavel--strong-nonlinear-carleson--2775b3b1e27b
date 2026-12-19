module

public import StrongCarleson.CoarseCountCross

/-!
# Lemma 10.1: the coarse count

Lemma 10.1 of the manuscript, derived from the recursion `RecursionStep pstar ϱ C M0` of
Proposition 9.2. Every listed pair `(b, J)` with `d(u_b(z_J)) ≥ σ/4 = σ₀` lies within `Θ₀ Λ_J`
of a pair accepted at level zero at `J` or above. If `2Θ₀ ≤ C₆(1 + log σ)`, distinct listed
pairs give distinct accepted pairs, so `#𝓛(x) ≤ 𝒩₀(x)`, and the integral is bounded by `L₀`
and by (9.7).
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

/-- `∫ 𝒩_ℓ dm ≤ L_ℓ` for the accepted pairs of generation at most `n₁`. -/
theorem lintegral_accCount_le (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ)
    (ℓ n₁ : ℕ) :
    ∫⁻ x, (accCount (crossSet α N 𝒯 (sigL σ ℓ)) (ThetaL ϱ M0 σ B ℓ) n₁ x : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (Lcount α N 𝒯 ϱ M0 σ B ℓ) := by
  have h := lintegral_branchCount
    (fun J => (accAt (crossSet α N 𝒯 (sigL σ ℓ)) (ThetaL ϱ M0 σ B ℓ) J).card) n₁
  have h2 : ∑ J ∈ arcsUpTo n₁,
      (((accAt (crossSet α N 𝒯 (sigL σ ℓ)) (ThetaL ϱ M0 σ B ℓ) J).card : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal J.len =
      ENNReal.ofReal (∑ J ∈ arcsUpTo n₁, ((accL α N 𝒯 ϱ M0 σ B ℓ J).card : ℝ) * J.len) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun J _ => mul_nonneg (Nat.cast_nonneg _) J.len_pos.le]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rfl
  refine (le_of_eq (h.trans h2)).trans ?_
  exact ENNReal.ofReal_le_ofReal (sum_arcsUpTo_le_Lcount n₁)

/-- **Lemma 10.1** (coarse count), from the recursion of Proposition 9.2. -/
theorem coarseCount_of {p pstar ϱ C : ℝ} {M0 : ℕ} (hp : 1 ≤ p) (hpstar : 0 < pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hC : 0 < C) (hM0 : 1 ≤ M0) (hϱ : rho0 ≤ ϱ)
    (hR : RecursionStep pstar ϱ C M0) :
    ∃ C₆ C', 0 < C₆ ∧ 0 < C' ∧ CoarseCount p C₆ C' := by
  have hϱ0 : 0 ≤ ϱ := (Real.arsinh_nonneg_iff.2 Real.pi_pos.le).trans hϱ
  obtain ⟨C₂, hC₂, hΘ⟩ := ThetaL_zero_le hϱ0 hM0
  have hlc : 0 ≤ lcConst p ϱ C M0 := lcConst_nonneg hC.le hM0
  refine ⟨4 * C₂, lcConst p ϱ C M0 + 1, by positivity, by linarith, ?_⟩
  intro α N hα σ hσ 𝒯 h𝒯 n₁ 𝓛 hL hcross hsep
  have hσ0 : 0 < σ := by linarith
  have hB : σ ^ 2 = max σ (σ ^ 2) := (max_eq_right (by nlinarith)).symm
  have hΘ0 := ThetaL_nonneg ϱ M0 σ (σ ^ 2) 0
  have hD : 2 * ThetaL ϱ M0 σ (σ ^ 2) 0 ≤ 4 * C₂ * (1 + Real.log σ) := by
    have h1 := hΘ σ (σ ^ 2) hσ0 (sq_nonneg σ)
    have h2 : Real.log (1 + σ ^ 2) ≤ Real.log 2 + 2 * Real.log σ := by
      have h : 1 + σ ^ 2 ≤ 2 * σ ^ 2 := by nlinarith
      refine (Real.log_le_log (by positivity) h).trans (le_of_eq ?_)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    have h3 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h4 := mul_le_mul_of_nonneg_left (add_le_add_left h2 1) hC₂.le
    nlinarith
  have hsig : sigL σ 0 = σ / 4 := by
    unfold sigL
    ring
  have hpt : ∀ x, (𝓛 x).card ≤
      accCount (crossSet α N 𝒯 (sigL σ 0)) (ThetaL ϱ M0 σ (σ ^ 2) 0) n₁ x := fun x =>
    card_le_accCount_of_separated hΘ0 hD h𝒯.anc (hL.mem x)
      (fun q hq => by rw [hsig]; exact hcross x q hq) (hsep x)
  have hE : 0 ≤ Ep p α N := Ep_nonneg (fun j _ => hα j) p
  have hfin := Lcount_zero_le hp hpstar.le hps hC.le hM0 hR hα hσ0 hB h𝒯
  calc ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT
      ≤ ∫⁻ x, (accCount (crossSet α N 𝒯 (sigL σ 0)) (ThetaL ϱ M0 σ (σ ^ 2) 0) n₁ x : ℝ≥0∞)
          ∂mT := lintegral_mono fun x => by exact_mod_cast hpt x
    _ ≤ ENNReal.ofReal (Lcount α N 𝒯 ϱ M0 σ (σ ^ 2) 0) := lintegral_accCount_le _ _ _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal ((lcConst p ϱ C M0 + 1) * σ ^ (-p) * (1 + σ ^ 2) ^ (2 * p + 3) *
          Ep p α N) := by
        refine ENNReal.ofReal_le_ofReal (hfin.trans ?_)
        have h0 : 0 ≤ σ ^ (-p) * (1 + σ ^ 2) ^ (2 * p + 3) * Ep p α N := by positivity
        nlinarith

end StrongCarleson
