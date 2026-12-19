module

public import StrongCarleson.TailBirthsCount
public import StrongCarleson.TailBirthsConst
public import StrongCarleson.TailTree
public import StrongCarleson.MaximalBounds

/-!
# Proposition 11.1 (the tail)

Section 11.4 of the manuscript.

* `tail_set_subset`: an arc `Q` of the tree with a forward height above `K₁σ` lies in the set
  of Lemma 11.2 for the birth `(j, I)` of the representative `j` of that cut, with
  `t = (K₁ - 10C₉)σ` (by (G1), (G3) and Lemma 11.3);
* `measure_tail_le_sum`: hence the measure of the union of these arcs is at most
  `C₈e^{(1+δ)σ-t}` times the total length of the births;
* `measure_tail_capTree_le`: (11.10) on the trees `capTree α N δ σ n₁`, uniformly in `n₁`;
* `tailBound_of_norm_lt_one`, `tailBound_of`: Proposition 11.1 (`TailBound`), from Lemma 10.2
  (`NarrowCount`) and Lemma 5.2 (`ArcWeakType`), with `σ_* = tailSigma p C₀ C₅`,
  `K₁ = tailK1 p C₀` and `C = 8C₅e^{2ϱ₀}C_{10.2}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ} {p δ σ C₀ C C₅ : ℝ} {𝒯 : Finset Arc}

section

variable (hα : ∀ j, ‖α j‖ < 1)

include hα

/-- The covering behind (11.10): if `Q ∈ 𝒯` has a forward height above `K₁σ` at a cut `i`,
then `i` is covered after `Q`, its representative `j` was born at an arc `I ⊇ Q` of the tree,
and `d(u_j(z_Q)) > (K₁ - 10C₉)σ` by Lemma 11.3. -/
theorem tail_set_subset (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hσ : 1 ≤ σ) (hT : CappedTree α N δ σ 𝒯)
    {K₁ : ℝ} (hK₁ : 1 ≤ K₁) :
    (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set) ⊆
      ⋃ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯,
        ⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ a.2 ∧
          K₁ * σ - groupC9 * (10 * σ) ≤ dH (fwd α a.1 Q.center)}, Q.set := by
  intro x hx
  obtain ⟨Q, ⟨hQ, i, hi, hlt⟩, hxQ⟩ := Set.mem_iUnion₂.mp hx
  have hσi : σ ≤ fwdHt α Q i := by
    have h1 : σ ≤ K₁ * σ := by nlinarith
    exact h1.trans hlt.le
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp
    (grpRep_isSome (L := 10 * σ) (θ := tailTheta σ) hi hσi)
  obtain ⟨I, hQI, hjI⟩ := exists_grpBirth hj
  have h113 : fwdHt α Q i ≤ fwdHt α Q j + groupC9 * (10 * σ) :=
    fwdHt_le_of_grpRep hα hδ hδ1 hσ hT hj hQ le_rfl
  have hlt' : K₁ * σ < fwdHt α Q i := hlt
  refine Set.mem_iUnion₂.mpr ⟨(j, I), mem_grpBirths.mpr ⟨hT.anc Q hQ I hQI, hjI⟩,
    Set.mem_iUnion₂.mpr ⟨Q, ⟨hQ, hQI, ?_⟩, hxQ⟩⟩
  change K₁ * σ - groupC9 * (10 * σ) ≤ fwdHt α Q j
  linarith

/-- The first inequality of (11.10): the measure of the arcs of the tree with a forward
height above `K₁σ` is at most `C₈e^{(1+δ)σ-t}∑_{births}|I|`, `t = (K₁ - 10C₉)σ`,
`C₈ = 4C₅e^{2ϱ₀}`. Only births are summed, regardless of the number of cuts they cover. -/
theorem measure_tail_le_sum (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hσ : 1 ≤ σ) (hT : CappedTree α N δ σ 𝒯) {K₁ : ℝ} (hK₁ : 1 ≤ K₁) :
    mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set) ≤
      ENNReal.ofReal (4 * C₅ * Real.exp (2 * rho0) *
        Real.exp ((1 + δ) * σ - (K₁ * σ - groupC9 * (10 * σ))) *
          ∑ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) 𝒯, a.2.len) := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  refine (measure_mono (tail_set_subset hα hδ hδ1 hσ hT hK₁)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun a _ =>
    mul_nonneg (by positivity) a.2.len_pos.le]
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨haT, haB⟩ := mem_grpBirths.mp ha
  exact rare_growth hα hC₅ h5 hδ hσ0 hT (mem_grpBirth.mp haB).1 haT
    (fwdHt_le_of_mem_grpBirth hα hσ0.le haB) _

/-- Estimate (11.10) on the trees `capTree α N δ σ n₁`, uniformly in the depth `n₁`:
`m(⋃{Q ∈ 𝒯 : max_i d(u_i(z_Q)) > K₁σ}) ≤ 8C₅e^{2ϱ₀}C e^{-σ}E_p/σ^p` for `σ ≥ σ_*`. -/
theorem measure_tail_capTree_le (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hN : NarrowCount p δ C₀ C) (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅)
    (hσ : tailSigma p C₀ C₅ ≤ σ) (n₁ : ℕ) :
    mT (⋃ Q ∈ {Q : Arc | Q ∈ capTree α N δ σ n₁ ∧
      ∃ i ≤ N, tailK1 p C₀ * σ < dH (fwd α i Q.center)}, Q.set) ≤
        ENNReal.ofReal (8 * C₅ * Real.exp (2 * rho0) * C * Real.exp (-σ) * Ep p α N / σ ^ p) := by
  have hσ1 : 1 ≤ σ := (one_le_tailSigma hp hC₀ C₅).trans hσ
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hT := cappedTree_capTree α N δ σ n₁
  have hsmall := children_factor_le hδ1 hC₅ hσ0 ((le_max_right _ _).trans hσ)
  have hB := sum_len_grpBirths_le_of_narrowCount hα hC.le hN hC₅ h5 hδ hσ1 hT
    (fun J hJ => gen_le_of_mem_capTree hJ) hsmall
  have hF := narrow_factor_le hp hC₀ hσ1
  have hK : (1 : ℝ) ≤ tailK1 p C₀ := by linarith [three_le_tailK1 hp hC₀]
  refine (measure_tail_le_sum hα hC₅ h5 hδ hδ1 hσ1 hT hK).trans (ENNReal.ofReal_le_ofReal ?_)
  have hE : 0 ≤ Ep p α N := Ep_nonneg (fun j _ => hα j) p
  have hs : 0 ≤ σ ^ (-p) := Real.rpow_nonneg hσ0 _
  have hX : 0 ≤ 4 * C₅ * Real.exp (2 * rho0) := by positivity
  have hS : ∑ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) (capTree α N δ σ n₁), a.2.len ≤
      2 * (C * σ ^ (-p) * Real.exp (tailC11 p C₀ * σ) * Ep p α N) :=
    hB.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hF (mul_nonneg hC.le hs)) hE) (by norm_num))
  have hexp := tail_exponent_le (p := p) (C₀ := C₀) hδ1 hσ0
  have he1 := Real.exp_pos ((1 + δ) * σ - (tailK1 p C₀ * σ - groupC9 * (10 * σ)))
  calc 4 * C₅ * Real.exp (2 * rho0) *
        Real.exp ((1 + δ) * σ - (tailK1 p C₀ * σ - groupC9 * (10 * σ))) *
          ∑ a ∈ grpBirths N (fwdHt α) σ (10 * σ) (tailTheta σ) (capTree α N δ σ n₁), a.2.len
      ≤ 4 * C₅ * Real.exp (2 * rho0) *
        Real.exp ((1 + δ) * σ - (tailK1 p C₀ * σ - groupC9 * (10 * σ))) *
          (2 * (C * σ ^ (-p) * Real.exp (tailC11 p C₀ * σ) * Ep p α N)) :=
        mul_le_mul_of_nonneg_left hS (mul_nonneg hX he1.le)
    _ = 2 * (4 * C₅ * Real.exp (2 * rho0)) * C * σ ^ (-p) * Ep p α N *
        (Real.exp ((1 + δ) * σ - (tailK1 p C₀ * σ - groupC9 * (10 * σ))) *
          Real.exp (tailC11 p C₀ * σ)) := by ring
    _ ≤ 2 * (4 * C₅ * Real.exp (2 * rho0)) * C * σ ^ (-p) * Ep p α N * Real.exp (-σ) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) hX) hC.le) hs) hE)
    _ = 8 * C₅ * Real.exp (2 * rho0) * C * Real.exp (-σ) * Ep p α N / σ ^ p := by
        rw [Real.rpow_neg hσ0]
        ring

/-- Proposition 11.1 for coefficients in the open disk, with explicit constants. -/
theorem tailBound_of_norm_lt_one (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hN : NarrowCount p δ C₀ C) (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅)
    (hσ : tailSigma p C₀ C₅ ≤ σ) :
    (mT {x | tailK1 p C₀ * σ < maxHeight α N x}).toReal ≤
      (mT {x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x}).toReal +
        (mT {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}).toReal +
          8 * C₅ * Real.exp (2 * rho0) * C * Real.exp (-σ) * Ep p α N / σ ^ p := by
  have hσ1 : 1 ≤ σ := (one_le_tailSigma hp hC₀ C₅).trans hσ
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hK₁ := three_le_tailK1 hp hC₀
  have hlt : tailK1 p C₀ < σ := (tailK1_lt_tailSigma p C₀ C₅).trans_le hσ
  have hK : tailK1 p C₀ * σ < σ ^ 2 := by
    rw [sq]
    exact mul_lt_mul_of_pos_right hlt hσ0
  have hE : 0 ≤ Ep p α N := Ep_nonneg (fun j _ => hα j) p
  have hB : 0 ≤ 8 * C₅ * Real.exp (2 * rho0) * C * Real.exp (-σ) * Ep p α N / σ ^ p :=
    div_nonneg (mul_nonneg (by positivity) hE) (Real.rpow_nonneg hσ0.le _)
  exact measure_lt_maxHeight_le hα hδ hσ0 hK (by linarith) hB fun n₁ =>
    measure_tail_capTree_le hα hp hδ hδ1 hC₀ hC hN hC₅ h5 hσ n₁

end

/-- Proposition 11.1 (Tail), estimate (11.2): from Lemma 10.2 with the constants `δ`, `C₀`,
`C` and Lemma 5.2 with the constant `C₅` there are `σ_* ≥ 1` and `K₁ > 0` such that
`m{H^* > K₁σ} ≤ m{𝖦^* > δσ} + m{g^* > σ²} + C' e^{-σ} E_p / σ^p` for `σ ≥ σ_*`. The witnesses
are `σ_* = tailSigma p C₀ C₅`, `K₁ = tailK1 p C₀` and `C' = 8C₅e^{2ϱ₀}C`. -/
theorem tailBound_of {p δ C₀ C C₅ : ℝ} (hp : 1 ≤ p) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC₀ : 0 < C₀)
    (hC : 0 < C) (hN : NarrowCount p δ C₀ C) (hC₅ : 0 < C₅) (h5 : ArcWeakType C₅) :
    ∃ σs K₁ C' : ℝ, 1 ≤ σs ∧ 0 < K₁ ∧ TailBound p δ σs K₁ C' := by
  refine ⟨tailSigma p C₀ C₅, tailK1 p C₀, 8 * C₅ * Real.exp (2 * rho0) * C,
    one_le_tailSigma hp hC₀ C₅, by linarith [three_le_tailK1 hp hC₀], ?_⟩
  intro N α hα σ hσ
  have h := tailBound_of_norm_lt_one (α := truncCoeff α N) (N := N)
    (norm_truncCoeff_lt_one hα) hp hδ hδ1 hC₀ hC hN hC₅ h5 hσ
  simp only [maxHeight_truncCoeff, Gfun_truncCoeff, gfun_truncCoeff, Ep_truncCoeff] at h
  exact h

end StrongCarleson
