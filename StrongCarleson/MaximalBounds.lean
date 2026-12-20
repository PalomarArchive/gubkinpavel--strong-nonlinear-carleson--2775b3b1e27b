module

public import StrongCarleson.MaximalPositive
public import StrongCarleson.MismatchBounds
public import StrongCarleson.MainTheoremLayer

/-!
# Lemma 5.3: the maximal functions `g^*` and `𝖦^*`

Estimates (5.11) and (5.12) of the manuscript, in the form of the interfaces `WeakMaxBound` and
`StrongMaxBound` of `StrongCarleson.MaximalDefs`:

* (5.11) `m{g^* > λ} ≤ C₅ λ^{-1} 𝓔` (`weakMaxBound_arcConst`): `g = P[H_N]` with
  `g(0) = 𝓔`, and Lemma 5.2 is applied at `I = 𝕋` with the threshold `λ`;
* (5.12) `∫ 𝖦^* dm ≤ C 𝓔` (`strongMaxBound_strongMaxConst`): for `x ∈ J` the nontangential
  estimate (F7) gives `𝖦(z_J) ≤ (C 𝖬[H_N^{3/4}](x))^{4/3}`, and the maximal theorem is applied
  at the exponent `4/3 > 1`.

Only the coefficients `α_j`, `j < N`, enter `g` and `𝖦`; this is the first part of the file
(`gfun_truncCoeff`, `Gfun_truncCoeff`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ}

/-! ### Truncation of the coefficients -/

theorem fwd_truncCoeff {n : ℕ} (h : n ≤ N) (z : ℂ) :
    fwd (truncCoeff α N) n z = fwd α n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < N := h
    rw [fwd_succ, fwd_succ, vfwd, vfwd, ih hn.le]
    simp [truncCoeff, hn]

theorem Dfwd_truncCoeff {n : ℕ} (h : n ≤ N) (z : ℂ) :
    Dfwd (truncCoeff α N) n z = Dfwd α n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : n < N := h
    rw [Dfwd_succ, Dfwd_succ, ih hn.le, fwd_truncCoeff hn.le]
    simp [truncCoeff, hn]

/-- The terminal height `g` depends only on the first `N` coefficients. -/
theorem gfun_truncCoeff (α : ℕ → ℂ) (N : ℕ) : gfun (truncCoeff α N) N = gfun α N := by
  funext z
  simp only [gfun, hfwd, Dfwd_truncCoeff le_rfl]

/-- The function `𝖦` depends only on the first `N` coefficients. -/
theorem Gfun_truncCoeff (α : ℕ → ℂ) (N : ℕ) : Gfun (truncCoeff α N) N = Gfun α N := by
  funext z
  simp only [Gfun, gfun_truncCoeff]

/-! ### The terminal height -/

section

variable (hα : ∀ j < N, ‖α j‖ < 1)
include hα

/-- On the circle `g = H_N`. -/
theorem gfun_circ_eq_height (x : UnitAddCircle) : gfun α N (circ x) = height α N x := by
  rw [← gfun_truncCoeff α N, ← height_truncCoeff (α := α) le_rfl]
  exact (height_eq_hfwd (norm_truncCoeff_lt_one hα) N x).symm

/-- `g` is nonnegative in the closed disk. -/
theorem gfun_nonneg_of_lt {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ gfun α N z := by
  rw [← gfun_truncCoeff α N]
  exact gfun_nonneg (norm_truncCoeff_lt_one hα) N hz

/-- `g` is the Poisson integral of `H_N`. -/
theorem poissonInt_height {z : ℂ} (hz : ‖z‖ < 1) :
    poissonInt (fun x => height α N x) z = gfun α N z := by
  have h1 := poissonInt_gfun (norm_truncCoeff_lt_one hα) N hz
  rw [gfun_truncCoeff] at h1
  rw [← h1]
  congr 1
  funext x
  exact (gfun_circ_eq_height hα x).symm

theorem continuous_height_rpow {s : ℝ} (hs : 0 ≤ s) : Continuous fun x => height α N x ^ s :=
  (continuous_height hα).rpow_const fun _ => Or.inr hs

/-- `𝖦` at the center of an arc is controlled by the maximal function of `H_N^{3/4}` at the
points of the arc. -/
theorem ofReal_Gfun_center_le {J : Arc} {x : UnitAddCircle} (hx : x ∈ J.set) :
    ENNReal.ofReal (Gfun α N J.center) ≤
      (ENNReal.ofReal (ntConst (1 + Real.pi)) *
        HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x) ^ (4 / 3 : ℝ) := by
  have hφ0 : ∀ y, 0 ≤ height α N y ^ (3 / 4 : ℝ) := fun y =>
    Real.rpow_nonneg (height_nonneg hα y) _
  have hcone : ‖J.center - circ x‖ ≤ (1 + Real.pi) * (1 - ‖J.center‖) := by
    rw [Arc.norm_center, sub_sub_cancel]
    exact Arc.norm_center_sub_circ_le hx
  have hnt := ofReal_poissonInt_le_HLmax (A := 1 + Real.pi) (by positivity) hφ0
    J.norm_center_lt_one hcone
  have hG : Gfun α N J.center =
      poissonInt (fun y => height α N y ^ (3 / 4 : ℝ)) J.center ^ (4 / 3 : ℝ) := by
    simp only [Gfun, gfun_circ_eq_height hα]
  rw [hG, ← ENNReal.ofReal_rpow_of_nonneg (poissonInt_nonneg J.norm_center_lt_one
    (Filter.Eventually.of_forall hφ0)) (by norm_num)]
  exact ENNReal.rpow_le_rpow hnt (by norm_num)

/-- `𝖦^*(x) ≤ (C 𝖬[H_N^{3/4}](x))^{4/3}`. -/
theorem dyadMax_Gfun_le (x : UnitAddCircle) :
    dyadMax (Gfun α N) x ≤
      (ENNReal.ofReal (ntConst (1 + Real.pi)) *
        HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x) ^ (4 / 3 : ℝ) :=
  iSup_le fun n => ofReal_Gfun_center_le hα (mem_arcOf_set n x)

end

/-! ### Estimate (5.11) -/

/-- Estimate (5.11) of Lemma 5.3: `m{g^* > λ} ≤ C₅ λ^{-1} 𝓔`, with the constant
`C₅ = arcConst` of Lemma 5.2. -/
theorem weakMaxBound_arcConst : WeakMaxBound arcConst := by
  intro N α hα lam hlam
  have hsub : {x | ENNReal.ofReal lam < dyadMax (gfun α N) x} ⊆
      ⋃ Q ∈ {Q : Arc | lam ≤ poissonInt (fun x => height α N x) Q.center}, Q.set := by
    intro x hx
    have hx' : ENNReal.ofReal lam < ⨆ n : ℕ, ENNReal.ofReal (gfun α N (arcOf n x).center) := hx
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hx'
    have hlt : lam < gfun α N (arcOf n x).center := by
      by_contra hcon
      exact absurd hn (not_lt.mpr (ENNReal.ofReal_le_ofReal (not_lt.mp hcon)))
    refine mem_iUnion₂.mpr ⟨arcOf n x, ?_, mem_arcOf_set n x⟩
    change lam ≤ poissonInt (fun x => height α N x) (arcOf n x).center
    rw [poissonInt_height hα (Arc.norm_center_lt_one _)]
    exact hlt.le
  have hm := (measure_mono hsub).trans (measure_biUnion_arc_le (continuous_height hα)
    (height_nonneg hα) Arc.root hlam _ fun Q hQ => ⟨Q.le_root, hQ⟩)
  rw [Arc.root_len, Arc.root_center, poissonInt_zero_center, mul_one,
    integral_height_eq_entropy' α N hα] at hm
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg arcConst_pos.le (entropy_nonneg hα)) hlam.le) hm

/-- Estimate (5.11) of Lemma 5.3. -/
theorem weakMaxBound : ∃ C : ℝ, 0 < C ∧ WeakMaxBound C :=
  ⟨arcConst, arcConst_pos, weakMaxBound_arcConst⟩

/-! ### Estimate (5.12) -/

/-- The constant of (5.12): `C_A^{4/3} C_{4/3}`, with `C_A` the constant of the nontangential
estimate at `A = 1 + π` and `C_q` the constant of the maximal theorem. -/
def strongMaxConst : ℝ :=
  ntConst (1 + Real.pi) ^ (4 / 3 : ℝ) * HLconst (4 / 3)

theorem strongMaxConst_pos : 0 < strongMaxConst :=
  mul_pos (Real.rpow_pos_of_pos (ntConst_pos (by positivity)) _) (HLconst_pos (by norm_num))

/-- Estimate (5.12) of Lemma 5.3: `∫ 𝖦^* dm ≤ C 𝓔`. -/
theorem strongMaxBound_strongMaxConst : StrongMaxBound strongMaxConst := by
  intro N α hα
  have hq : (1 : ℝ) < 4 / 3 := by norm_num
  have hC := ntConst_pos (A := 1 + Real.pi) (by positivity)
  have hH := height_nonneg hα
  have hφm : AEMeasurable (fun y => height α N y ^ (3 / 4 : ℝ)) mT :=
    (continuous_height_rpow hα (by norm_num)).aemeasurable
  have hpt : ∀ x, dyadMax (Gfun α N) x ≤
      ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 : ℝ)) *
        HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x ^ (4 / 3 : ℝ) := fun x => by
    refine (dyadMax_Gfun_le hα x).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hC.le (by positivity)]
  have hE : ∫⁻ x, ‖height α N x ^ (3 / 4 : ℝ)‖ₑ ^ (4 / 3 : ℝ) ∂mT =
      ENNReal.ofReal (entropy α N) := by
    rw [← integral_height_eq_entropy' α N hα,
      ofReal_integral_eq_lintegral_ofReal (integrable_height hα)
        (Filter.Eventually.of_forall hH)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (hH x) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hH x) _) (by positivity),
      ← Real.rpow_mul (hH x)]
    norm_num
  calc ∫⁻ x, dyadMax (Gfun α N) x ∂mT
      ≤ ∫⁻ x, ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 : ℝ)) *
          HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x ^ (4 / 3 : ℝ) ∂mT := lintegral_mono hpt
    _ = ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 : ℝ)) *
          ∫⁻ x, HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x ^ (4 / 3 : ℝ) ∂mT :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 : ℝ)) *
          (ENNReal.ofReal (HLconst (4 / 3)) *
            ∫⁻ x, ‖height α N x ^ (3 / 4 : ℝ)‖ₑ ^ (4 / 3 : ℝ) ∂mT) :=
        mul_le_mul' le_rfl (lintegral_HLmax_rpow_le hφm hq)
    _ = ENNReal.ofReal (strongMaxConst * entropy α N) := by
        rw [hE, ← ENNReal.ofReal_mul (HLconst_pos hq).le,
          ← ENNReal.ofReal_mul (by positivity), strongMaxConst, mul_assoc]

/-- Estimate (5.12) of Lemma 5.3. -/
theorem strongMaxBound : ∃ C : ℝ, 0 < C ∧ StrongMaxBound C :=
  ⟨strongMaxConst, strongMaxConst_pos, strongMaxBound_strongMaxConst⟩

end StrongCarleson
