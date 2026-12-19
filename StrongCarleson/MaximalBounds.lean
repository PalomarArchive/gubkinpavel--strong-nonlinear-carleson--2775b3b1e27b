module

public import StrongCarleson.MaximalPositive
public import StrongCarleson.MismatchBounds
public import StrongCarleson.MainTheoremLayer

/-!
# Lemma 5.3: the maximal functions `g^*` and `𝖦^*`

Estimates (5.11) and (5.12) of the manuscript, in the form of the interfaces `WeakMaxBound` and
`StrongMaxBound` of `StrongCarleson.MaximalDefs`:

* (5.11) `m{g^* > λ} ≤ C₅ λ^{-p} E_p` (`weakMaxBound_arcConst`): Jensen's inequality gives
  `g^p ≤ P[H_N^p]`, and Lemma 5.2 is applied at `I = 𝕋` with the threshold `λ^p`;
* (5.12) `∫ (𝖦^*)^p dm ≤ C E_p` (`strongMaxBound_strongMaxConst`): for `x ∈ J` the nontangential
  estimate (F8) gives `𝖦(z_J) ≤ (C 𝖬[H_N^{3/4}](x))^{4/3}`, and the maximal theorem is applied
  at the exponent `4p/3 > 1`.

Only the coefficients `α_j`, `j < N`, enter `g`, `𝖦` and `E_p`; this is the first part of the
file (`gfun_truncCoeff`, `Gfun_truncCoeff`, `Ep_truncCoeff`).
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

/-- The terminal moment `E_p` depends only on the first `N` coefficients. -/
theorem Ep_truncCoeff (p : ℝ) (α : ℕ → ℂ) (N : ℕ) : Ep p (truncCoeff α N) N = Ep p α N := by
  simp only [Ep, height_truncCoeff le_rfl]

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

theorem continuous_height_rpow {p : ℝ} (hp : 0 ≤ p) : Continuous fun x => height α N x ^ p :=
  (continuous_height hα).rpow_const fun _ => Or.inr hp

/-- Jensen's inequality: `g^p ≤ P[H_N^p]` in the open disk, for `p ≥ 1`. -/
theorem gfun_rpow_le_poissonInt {p : ℝ} (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ < 1) :
    gfun α N z ^ p ≤ poissonInt (fun x => height α N x ^ p) z := by
  rw [← poissonInt_height hα hz]
  exact rpow_poissonInt_le_of_continuous hz hp (continuous_height hα) (height_nonneg hα)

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

/-- Estimate (5.11) of Lemma 5.3: `m{g^* > λ} ≤ C₅ λ^{-p} E_p` for `p ≥ 1`, with the constant
`C₅ = arcConst` of Lemma 5.2. -/
theorem weakMaxBound_arcConst {p : ℝ} (hp : 1 ≤ p) : WeakMaxBound p arcConst := by
  intro N α hα lam hlam
  have hp0 : 0 ≤ p := by linarith
  have hc := continuous_height_rpow hα hp0
  have h0 : ∀ x, 0 ≤ height α N x ^ p := fun x => Real.rpow_nonneg (height_nonneg hα x) p
  have hlp : 0 < lam ^ p := Real.rpow_pos_of_pos hlam p
  have hsub : {x | ENNReal.ofReal lam < dyadMax (gfun α N) x} ⊆
      ⋃ Q ∈ {Q : Arc | lam ^ p ≤ poissonInt (fun x => height α N x ^ p) Q.center}, Q.set := by
    intro x hx
    have hx' : ENNReal.ofReal lam < ⨆ n : ℕ, ENNReal.ofReal (gfun α N (arcOf n x).center) := hx
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hx'
    have hlt : lam < gfun α N (arcOf n x).center := by
      by_contra hcon
      exact absurd hn (not_lt.mpr (ENNReal.ofReal_le_ofReal (not_lt.mp hcon)))
    refine mem_iUnion₂.mpr ⟨arcOf n x, ?_, mem_arcOf_set n x⟩
    exact (Real.rpow_le_rpow hlam.le hlt.le hp0).trans
      (gfun_rpow_le_poissonInt hα hp (Arc.norm_center_lt_one _))
  have hm := (measure_mono hsub).trans
    (measure_biUnion_arc_le hc h0 Arc.root hlp _ fun Q hQ => ⟨Q.le_root, hQ⟩)
  rw [Arc.root_len, Arc.root_center, poissonInt_zero_center, mul_one] at hm
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg arcConst_pos.le (Ep_nonneg hα p)) hlp.le) hm

/-- Estimate (5.11) of Lemma 5.3. -/
theorem weakMaxBound {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ WeakMaxBound p C :=
  ⟨arcConst, arcConst_pos, weakMaxBound_arcConst hp⟩

/-! ### Estimate (5.12) -/

/-- The constant of (5.12): `C_A^{4p/3} C_{4p/3}`, with `C_A` the constant of the
nontangential estimate at `A = 1 + π` and `C_q` the constant of the maximal theorem. -/
def strongMaxConst (p : ℝ) : ℝ :=
  ntConst (1 + Real.pi) ^ (4 / 3 * p) * HLconst (4 / 3 * p)

theorem strongMaxConst_pos {p : ℝ} (hp : 1 ≤ p) : 0 < strongMaxConst p :=
  mul_pos (Real.rpow_pos_of_pos (ntConst_pos (by positivity)) _) (HLconst_pos (by linarith))

/-- Estimate (5.12) of Lemma 5.3: `∫ (𝖦^*)^p dm ≤ C E_p` for `p ≥ 1`. -/
theorem strongMaxBound_strongMaxConst {p : ℝ} (hp : 1 ≤ p) :
    StrongMaxBound p (strongMaxConst p) := by
  intro N α hα
  have hq : 1 < 4 / 3 * p := by linarith
  have hC := ntConst_pos (A := 1 + Real.pi) (by positivity)
  have hH := height_nonneg hα
  have hφm : AEMeasurable (fun y => height α N y ^ (3 / 4 : ℝ)) mT :=
    (continuous_height_rpow hα (by norm_num)).aemeasurable
  have hpt : ∀ x, dyadMax (Gfun α N) x ^ p ≤ ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 * p)) *
      HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x ^ (4 / 3 * p) := fun x => by
    refine (ENNReal.rpow_le_rpow (dyadMax_Gfun_le hα x) (by linarith)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hC.le (by positivity)]
  have hE : ∫⁻ x, ‖height α N x ^ (3 / 4 : ℝ)‖ₑ ^ (4 / 3 * p) ∂mT =
      ENNReal.ofReal (Ep p α N) := by
    rw [Ep, ofReal_integral_eq_lintegral_ofReal (integrable_height_rpow hα (by linarith))
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hH x) p)]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (hH x) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hH x) _) (by positivity),
      ← Real.rpow_mul (hH x)]
    congr 2
    ring
  calc ∫⁻ x, dyadMax (Gfun α N) x ^ p ∂mT
      ≤ ∫⁻ x, ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 * p)) *
          HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x ^ (4 / 3 * p) ∂mT := lintegral_mono hpt
    _ = ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 * p)) *
          ∫⁻ x, HLmax (fun y => height α N y ^ (3 / 4 : ℝ)) x ^ (4 / 3 * p) ∂mT :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (ntConst (1 + Real.pi) ^ (4 / 3 * p)) *
          (ENNReal.ofReal (HLconst (4 / 3 * p)) *
            ∫⁻ x, ‖height α N x ^ (3 / 4 : ℝ)‖ₑ ^ (4 / 3 * p) ∂mT) :=
        mul_le_mul' le_rfl (lintegral_HLmax_rpow_le hφm hq)
    _ = ENNReal.ofReal (strongMaxConst p * Ep p α N) := by
        rw [hE, ← ENNReal.ofReal_mul (HLconst_pos hq).le,
          ← ENNReal.ofReal_mul (by positivity), strongMaxConst, mul_assoc]

/-- Estimate (5.12) of Lemma 5.3. -/
theorem strongMaxBound {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ StrongMaxBound p C :=
  ⟨strongMaxConst p, strongMaxConst_pos hp, strongMaxBound_strongMaxConst hp⟩

end StrongCarleson
