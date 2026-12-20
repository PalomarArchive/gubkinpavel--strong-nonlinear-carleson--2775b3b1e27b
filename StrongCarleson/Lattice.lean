module

public import StrongCarleson.LatticeBridge
public import StrongCarleson.Final

/-!
# Theorem 1.2 and identity (1.5)

The statements of `Challenge.lean` for the lattice, derived from the one-sided estimates of
`StrongCarleson.Final` by the conventions of `StrongCarleson.LatticeBridge`.

* `integral_log_oscProd'`: identity (1.5), from the Plancherel identity (3.7) for the one-sided
  sequence `β_j = α_{s+j}`.
* `latticeMaximalEstimate'`: estimate (1.6). For `0 ≤ n ≤ N` the height `2 log |a_n|` is a
  height of the one-sided sequence `j ↦ α_j`; for `−M ≤ n ≤ 0` it is, by Lemma 11.5, a height
  of the reflected sequence `l ↦ α_{−1−l}` at the point `−x`. So the maximum over `[−M,N]` is at
  most the sum of the two one-sided maxima (proof of Theorem 1.2 in Section 11.6). The energy
  splits as `𝓔_{[−M,N)} = 𝓔_{[−M,0)} + 𝓔_{[0,N)}`, and `x ↦ −x` preserves `m`. The constant is
  half the constant of the one-sided estimate, because the one-sided heights are `log |a|²`.
* `latticeMomentEstimate'`: estimate (1.7), from `max(a,b)^p ≤ a^p + b^p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace StrongCarleson

namespace TwoSided

open Sec13

/-! ### Pointwise comparison with the one-sided maxima -/

theorem log_le_max {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {M N : ℕ} {n : ℤ}
    (hn : n ∈ Set.Icc (-(M : ℤ)) N) (x : UnitAddCircle) :
    Real.log ‖latticeEvolution α n (circ x) 0 0‖ ≤
      max (maxHeight (seqR α) N x / 2) (maxHeight (seqL α) M (-x) / 2) := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [log_latticeEvolution_nat]
    have hk : k ≤ N := by have := hn.2; omega
    exact le_max_of_le_left (by gcongr; exact Sec13.height_le_maxHeight _ hk x)
  · rw [log_latticeEvolution_neg α hα]
    have hk : k ≤ M := by have := hn.1; omega
    exact le_max_of_le_right (by gcongr; exact Sec13.height_le_maxHeight _ hk (-x))

theorem iSup_log_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (M N : ℕ) (x : UnitAddCircle) :
    (⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖) ≤
      max (maxHeight (seqR α) N x / 2) (maxHeight (seqL α) M (-x) / 2) := by
  have : Nonempty (Set.Icc (-(M : ℤ)) N) := ⟨⟨0, by simp, by simp⟩⟩
  exact ciSup_le fun n => log_le_max hα n.2 x

theorem iSup_log_nonneg (α : ℤ → ℂ) (M N : ℕ) (x : UnitAddCircle) :
    0 ≤ ⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖ := by
  have hb : BddAbove (Set.range fun n : Set.Icc (-(M : ℤ)) N =>
      Real.log ‖latticeEvolution α n (circ x) 0 0‖) := (Set.finite_range _).bddAbove
  refine le_trans ?_ (le_ciSup hb ⟨0, by simp, by simp⟩)
  simp [latticeEvolution, oscProd_self]

theorem half_maxHeight_nonneg (γ : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) :
    0 ≤ maxHeight γ N x / 2 :=
  div_nonneg (maxHeight_nonneg γ N x) zero_le_two

theorem continuous_half_maxHeight {γ : ℕ → ℂ} (hγ : ∀ j, ‖γ j‖ < 1) (N : ℕ) :
    Continuous fun x => maxHeight γ N x / 2 :=
  (Sec13.continuous_maxHeight N fun j _ => hγ j).div_const 2

theorem continuous_half_maxHeight_neg {γ : ℕ → ℂ} (hγ : ∀ j, ‖γ j‖ < 1) (N : ℕ) :
    Continuous fun x : UnitAddCircle => maxHeight γ N (-x) / 2 :=
  ((Sec13.continuous_maxHeight N fun j _ => hγ j).comp continuous_neg).div_const 2

theorem integrable_of_continuous {f : UnitAddCircle → ℝ} (hf : Continuous f) :
    Integrable f mT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ### Energies -/

theorem energy_split (α : ℤ → ℂ) (M N : ℕ) :
    energy α (-(M : ℤ)) N = energy α (-(M : ℤ)) 0 + energy α 0 N := by
  simp only [energy]
  rw [← mul_add, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
    Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]

theorem energy_pos_eq_entropy (α : ℤ → ℂ) (N : ℕ) (hα : ∀ k, ‖α k‖ < 1) :
    energy α 0 N = entropy (seqR α) N := by
  have h := energy_eq_entropy α 0 N fun i _ => hα _
  simp only [zero_add] at h
  exact h

/-! ### Estimate (1.6) -/

theorem latticeMaximal_finite {C₀ : ℝ} (h : StrongEstimate C₀) (M N : ℕ) {α : ℤ → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) :
    ∫ x, (⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖) ∂mT ≤
      C₀ / 2 * energy α (-(M : ℤ)) N := by
  have hR : ∀ j, ‖seqR α j‖ < 1 := fun j => hα _
  have hL : ∀ j, ‖seqL α j‖ < 1 := fun j => hα _
  have iP := integrable_of_continuous (continuous_half_maxHeight hR N)
  have iM := integrable_of_continuous (continuous_half_maxHeight_neg hL M)
  calc ∫ x, (⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖) ∂mT
      ≤ ∫ x, (maxHeight (seqR α) N x / 2 + maxHeight (seqL α) M (-x) / 2) ∂mT :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => iSup_log_nonneg α M N x)
          (iP.add iM) (Filter.Eventually.of_forall fun x => (iSup_log_le hα M N x).trans
            (max_le_add_of_nonneg (half_maxHeight_nonneg _ _ _) (half_maxHeight_nonneg _ _ _)))
    _ = (∫ x, maxHeight (seqR α) N x ∂mT) / 2 + (∫ x, maxHeight (seqL α) M x ∂mT) / 2 := by
        rw [integral_add iP iM, integral_div, integral_div,
          integral_neg_eq_self (fun x => maxHeight (seqL α) M x) mT]
    _ ≤ C₀ * entropy (seqR α) N / 2 + C₀ * entropy (seqL α) M / 2 := by
        gcongr
        · exact h N _ fun j _ => hR j
        · exact h M _ fun j _ => hL j
    _ = C₀ / 2 * energy α (-(M : ℤ)) N := by
        rw [energy_split, energy_neg_eq_entropy α M hα, energy_pos_eq_entropy α N hα]
        ring

theorem ofReal_half_mul (y : ℝ) :
    ENNReal.ofReal (y / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal y := by
  rw [← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

theorem latticeMaximal_infinite {C₀ : ℝ}
    (h : ∀ α : ℕ → ℂ, (∀ j, ‖α j‖ < 1) →
      ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (height α n x) ∂mT ≤
        ENNReal.ofReal C₀ * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖α j‖ ^ 2)))
    {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) :
    ∫⁻ x, ⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖) ∂mT ≤
      ENNReal.ofReal (C₀ / 2) * ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k))) := by
  have hR : ∀ j, ‖seqR α j‖ < 1 := fun j => hα _
  have hL : ∀ j, ‖seqL α j‖ < 1 := fun j => hα _
  set A : UnitAddCircle → ℝ≥0∞ := fun x => ⨆ n : ℕ, ENNReal.ofReal (height (seqR α) n x)
  set B : UnitAddCircle → ℝ≥0∞ := fun x => ⨆ n : ℕ, ENNReal.ofReal (height (seqL α) n x)
  have hA : Measurable A := Measurable.iSup fun n =>
    (Sec13.continuous_height n fun j _ => hR j).measurable.ennreal_ofReal
  have hpt : ∀ x, (⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖)) ≤
      ENNReal.ofReal (1 / 2) * (A x + B (-x)) := by
    intro x
    refine iSup_le fun n => ?_
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · rw [log_latticeEvolution_nat, ofReal_half_mul]
      gcongr
      exact (le_iSup (fun n : ℕ => ENNReal.ofReal (height (seqR α) n x)) k).trans le_self_add
    · rw [log_latticeEvolution_neg α hα, ofReal_half_mul]
      gcongr
      exact (le_iSup (fun n : ℕ => ENNReal.ofReal (height (seqL α) n (-x))) k).trans le_add_self
  have hsum : ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k))) =
      ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖seqR α j‖ ^ 2)) +
        ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖seqL α j‖ ^ 2)) := by
    rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
    simp only [neg_two_mul_log_rho (hα _)]
    rfl
  calc ∫⁻ x, ⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖) ∂mT
      ≤ ∫⁻ x, ENNReal.ofReal (1 / 2) * (A x + B (-x)) ∂mT := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / 2) * (∫⁻ x, A x ∂mT + ∫⁻ x, B x ∂mT) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hA,
          lintegral_neg_eq_self B]
    _ ≤ ENNReal.ofReal (1 / 2) *
        (ENNReal.ofReal C₀ * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖seqR α j‖ ^ 2)) +
          ENNReal.ofReal C₀ * ∑' j : ℕ, ENNReal.ofReal (-Real.log (1 - ‖seqL α j‖ ^ 2))) := by
        gcongr
        · exact h _ hR
        · exact h _ hL
    _ = ENNReal.ofReal (C₀ / 2) * ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k))) := by
        rw [hsum, ← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        ring_nf

/-! ### Estimate (1.7) -/

theorem rpow_max_le {a b : ℝ} (p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ^ p ≤ a ^ p + b ^ p := by
  rcases max_choice a b with h | h <;> rw [h]
  · exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
  · exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)

theorem integral_half_rpow {f : UnitAddCircle → ℝ} (hf : ∀ x, 0 ≤ f x) (p : ℝ) :
    ∫ x, (f x / 2) ^ p ∂mT = (∫ x, f x ^ p ∂mT) / 2 ^ p := by
  rw [← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    Real.div_rpow (hf x) zero_le_two p)

theorem latticeMoment {p : ℝ} (hp : 1 ≤ p) {C₀ : ℝ}
    (h : ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
      ∫ x, maxHeight α N x ^ p ∂mT ≤ C₀ * ∫ x, height α N x ^ p ∂mT)
    (M N : ℕ) {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) :
    ∫ x, (⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖) ^ p ∂mT ≤
      C₀ * ∫ x, (Real.log ‖latticeEvolution α N (circ x) 0 0‖ ^ p +
          Real.log ‖latticeEvolution α (-(M : ℤ)) (circ x) 0 0‖ ^ p) ∂mT := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hR : ∀ j, ‖seqR α j‖ < 1 := fun j => hα _
  have hL : ∀ j, ‖seqL α j‖ < 1 := fun j => hα _
  have hR' : ∀ j < N, ‖seqR α j‖ < 1 := fun j _ => hR j
  have hL' : ∀ j < M, ‖seqL α j‖ < 1 := fun j _ => hL j
  have cpow : ∀ {f : UnitAddCircle → ℝ}, Continuous f → Continuous fun x => f x ^ p :=
    fun hf => hf.rpow_const fun _ => Or.inr hp0
  have iP := integrable_of_continuous (cpow (continuous_half_maxHeight hR N))
  have iM := integrable_of_continuous (cpow (continuous_half_maxHeight_neg hL M))
  have hNeq : ∀ x, Real.log ‖latticeEvolution α N (circ x) 0 0‖ = height (seqR α) N x / 2 :=
    log_latticeEvolution_nat α N
  have hMeq : ∀ x, Real.log ‖latticeEvolution α (-(M : ℤ)) (circ x) 0 0‖ =
      height (seqL α) M (-x) / 2 := log_latticeEvolution_neg α hα M
  have iN := integrable_of_continuous
    (cpow ((Sec13.continuous_height N hR').div_const 2))
  have iM' : Integrable (fun x => (height (seqL α) M (-x) / 2) ^ p) mT :=
    integrable_of_continuous
      (cpow (((Sec13.continuous_height M hL').comp continuous_neg).div_const 2))
  calc ∫ x, (⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖) ^ p ∂mT
      ≤ ∫ x, ((maxHeight (seqR α) N x / 2) ^ p + (maxHeight (seqL α) M (-x) / 2) ^ p) ∂mT := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
          Real.rpow_nonneg (iSup_log_nonneg α M N x) p) (iP.add iM)
          (Filter.Eventually.of_forall fun x => ?_)
        exact (Real.rpow_le_rpow (iSup_log_nonneg α M N x) (iSup_log_le hα M N x) hp0).trans
          (rpow_max_le p (half_maxHeight_nonneg _ _ _) (half_maxHeight_nonneg _ _ _))
    _ = (∫ x, maxHeight (seqR α) N x ^ p ∂mT) / 2 ^ p +
          (∫ x, maxHeight (seqL α) M x ^ p ∂mT) / 2 ^ p := by
        rw [integral_add iP iM,
          integral_neg_eq_self (fun x => (maxHeight (seqL α) M x / 2) ^ p) mT,
          integral_half_rpow (maxHeight_nonneg _ _) p,
          integral_half_rpow (maxHeight_nonneg _ _) p]
    _ ≤ C₀ * (∫ x, height (seqR α) N x ^ p ∂mT) / 2 ^ p +
          C₀ * (∫ x, height (seqL α) M x ^ p ∂mT) / 2 ^ p := by
        gcongr
        · exact h N _ hR'
        · exact h M _ hL'
    _ = C₀ * ∫ x, (Real.log ‖latticeEvolution α N (circ x) 0 0‖ ^ p +
          Real.log ‖latticeEvolution α (-(M : ℤ)) (circ x) 0 0‖ ^ p) ∂mT := by
        simp only [hNeq, hMeq]
        rw [integral_add iN iM',
          integral_neg_eq_self (fun x => (height (seqL α) M x / 2) ^ p) mT,
          integral_half_rpow (height_nonneg hR') p, integral_half_rpow (height_nonneg hL') p]
        ring

end TwoSided

open TwoSided

/-- **Identity (1.5)**, the discrete Plancherel identity. -/
theorem integral_log_oscProd' (α : ℤ → ℂ) (s t : ℤ) (hst : s ≤ t)
    (hα : ∀ k ∈ Finset.Ico s t, ‖α k‖ < 1) :
    ∫ x, Real.log ‖oscProd α s t (circ x) 0 0‖
        ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) = energy α s t / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  have hβ : ∀ i < n, ‖α (s + i)‖ < 1 := fun i hi =>
    hα _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
  simp only [log_oscProd]
  rw [integral_div, integral_height_eq_entropy' _ n hβ, energy_eq_entropy α s n hβ]

/-- **Theorem 1.2, estimate (1.6)**, for finite two-sided sequences and for sequences of finite
energy. -/
theorem latticeMaximalEstimate' :
    ∃ C : ℝ, 0 < C ∧
      (∀ (M N : ℕ) (α : ℤ → ℂ), (∀ k, ‖α k‖ < 1) →
        (∀ k, k ∉ Finset.Ico (-(M : ℤ)) N → α k = 0) →
        ∫ x, ⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          C * energy α (-(M : ℤ)) N) ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) →
        ∫⁻ x, ⨆ n : ℤ, ENNReal.ofReal (Real.log ‖latticeEvolution α n (circ x) 0 0‖)
            ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
          ENNReal.ofReal C * ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k))) := by
  obtain ⟨C₀, hC₀, hfin, hinf⟩ := strongMaximalEstimate'
  exact ⟨C₀ / 2, by positivity, fun M N α hα _ => latticeMaximal_finite hfin M N hα,
    fun α hα => latticeMaximal_infinite hinf hα⟩

/-- **Theorem 1.2, estimate (1.7).** -/
theorem latticeMomentEstimate' (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N : ℕ) (α : ℤ → ℂ), (∀ k, ‖α k‖ < 1) →
      (∀ k, k ∉ Finset.Ico (-(M : ℤ)) N → α k = 0) →
      ∫ x, (⨆ n : Set.Icc (-(M : ℤ)) N, Real.log ‖latticeEvolution α n (circ x) 0 0‖) ^ p
          ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) ≤
        C * ∫ x, (Real.log ‖latticeEvolution α N (circ x) 0 0‖ ^ p +
            Real.log ‖latticeEvolution α (-(M : ℤ)) (circ x) 0 0‖ ^ p)
          ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  obtain ⟨C₀, hC₀, h⟩ := momentMaximalEstimate' p hp
  exact ⟨C₀, hC₀, fun M N α hα _ => latticeMoment hp h M N hα⟩

end StrongCarleson
