module

public import StrongCarleson.NarrowCountActive
public import StrongCarleson.NarrowCountCoarse
public import StrongCarleson.NarrowCountParams

/-!
# Lemma 10.2: the narrow count

Section 10.2 of the manuscript. On a tree as in (10.1) with `δ = 2^{-10}` let the listed
pairs `(b, J)` satisfy `d(u_b(z_J)) ≥ σ` and the separation (10.2) with `0 < θ ≤ 1`. With
`k = ⌈C₀(1 + log σ + log(1/θ))⌉` and an integer `l` such that `1024k/θ ≤ 2^l ≤ 2048k/θ` the
list splits into

* the coarse pairs, `d(u_b(z_U)) ≥ σ/4` at the ancestor `U` of `J` that is `l` generations
  above: Lemma 10.1 for the pairs `(b, U)` (`narrow_coarse_count`);
* the active pairs: Lemma 6.4 (II) for the data restricted to `{H_N ≥ a/4}`
  (`narrow_active_count`).

The result is `narrowCount_of`: Lemma 10.1 with the constants `C₆`, `C'` implies Lemma 10.2
with `δ = 2^{-10}`, `C₀ = max(80, C₆/1024)` and `C = C' + 52 (1 + 2π)² 838860800^p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

/-- Lemma 10.2 with explicit constants, from Lemma 10.1. -/
theorem narrowCount_narrowC0 {p C₆ C' : ℝ} (hp : 1 ≤ p) (hC' : 0 < C')
    (h : CoarseCount p C₆ C') :
    NarrowCount p ((2⁻¹ : ℝ) ^ 10) (narrowC0 C₆) (narrowConst p C') := by
  classical
  intro α N hα σ hσ θ hθ hθ1 𝒯 h𝒯 n₁ 𝓛 h𝓛 hmem hsep
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos hσ
  have hC0 := narrowC0_pos C₆
  have hk80 : (80 : ℝ) ≤ narrowK (narrowC0 C₆) σ θ :=
    (narrowC0_ge C₆).trans (narrowK_ge hC0.le hσ hθ hθ1)
  have hk1 : 1 ≤ narrowK (narrowC0 C₆) σ θ := by
    have : (1 : ℝ) ≤ narrowK (narrowC0 C₆) σ θ := by linarith
    exact_mod_cast this
  have hx : 1 ≤ 1024 * (narrowK (narrowC0 C₆) σ θ : ℝ) / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  obtain ⟨l, hl1, hl2⟩ := exists_two_pow_between hx
  have hl2' : (2 : ℝ) ^ l ≤ 2048 * (narrowK (narrowC0 C₆) σ θ : ℝ) / θ := by
    have : 2 * (1024 * (narrowK (narrowC0 C₆) σ θ : ℝ) / θ) =
        2048 * (narrowK (narrowC0 C₆) σ θ : ℝ) / θ := by ring
    linarith
  -- the coarse and the active pairs
  let Q : ℕ × Arc → Prop := fun q => σ / 4 ≤ dH (fwd α q.1 (q.2.anc l).center)
  let 𝓒 : UnitAddCircle → Finset (ℕ × Arc) := fun x => (𝓛 x).filter Q
  let 𝓐 : UnitAddCircle → Finset (ℕ × Arc) := fun x => (𝓛 x).filter fun q => ¬Q q
  have h𝓒 : BranchLists N n₁ 𝓒 :=
    ⟨fun x q hq => h𝓛.mem x q (Finset.mem_filter.1 hq).1,
      fun x y hxy => by simp only [𝓒, h𝓛.const x y hxy]⟩
  have h𝓐 : BranchLists N n₁ 𝓐 :=
    ⟨fun x q hq => h𝓛.mem x q (Finset.mem_filter.1 hq).1,
      fun x y hxy => by simp only [𝓐, h𝓛.const x y hxy]⟩
  have hsep𝓒 : Separated θ 𝓒 := fun x q hq q' hq' hne =>
    hsep x q (Finset.mem_filter.1 hq).1 q' (Finset.mem_filter.1 hq').1 hne
  have hsep𝓐 : Separated θ 𝓐 := fun x q hq q' hq' hne =>
    hsep x q (Finset.mem_filter.1 hq).1 q' (Finset.mem_filter.1 hq').1 hne
  have hcoarse := narrow_coarse_count h hα hσ hθ h𝒯 h𝓒
    (fun x q hq => ⟨(hmem x q (Finset.mem_filter.1 hq).1).1, (Finset.mem_filter.1 hq).2⟩)
    hsep𝓒 (narrowK_sep hC0.le (le_max_right _ _) hσ hθ hθ1 hl1)
  have hactive := narrow_active_count hα hσ0 hθ h𝒯 h𝓐 hk1
    (fun x q hq => ⟨(hmem x q (Finset.mem_filter.1 hq).1).1,
      not_le.1 (Finset.mem_filter.1 hq).2, (hmem x q (Finset.mem_filter.1 hq).1).2⟩)
    hsep𝓐 (narrow_small hσ0 hθ hk80
      (div_le_exp_narrowK (by linarith [narrowC0_ge C₆]) hσ hθ hθ1) hl2') hp
  have hE : 0 ≤ Ep p α N := Ep_nonneg (fun j _ => hα j) p
  have hbound := narrow_active_bound hσ0 hθ hθ1 hp hk1 hl2' hE
  -- the two counts add up
  have hcard : ∀ x, ((𝓛 x).card : ℝ≥0∞) = ((𝓒 x).card : ℝ≥0∞) + ((𝓐 x).card : ℝ≥0∞) :=
    fun x => by
      rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have hmeas : Measurable fun x => ((𝓒 x).card : ℝ≥0∞) :=
    measurable_of_arcOf_const (n := n₁) fun x y hxy => by simp only [𝓒, h𝓛.const x y hxy]
  have hS : 0 ≤ σ ^ (-p) := Real.rpow_nonneg hσ0.le _
  have hX : 0 ≤ (1 + σ ^ 2) ^ (2 * p + 3) := Real.rpow_nonneg (by positivity) _
  have hY : 0 ≤ ((narrowK (narrowC0 C₆) σ θ : ℝ) / θ) ^ (p + 1) :=
    Real.rpow_nonneg (by positivity) _
  have hD : 0 ≤ 52 * chainConst⁻¹ * (838860800 : ℝ) ^ p := by
    have := chainConst_pos
    positivity
  have h1 : 0 ≤ C' * σ ^ (-p) * (1 + σ ^ 2) ^ (2 * p + 3) * Ep p α N :=
    mul_nonneg (mul_nonneg (mul_nonneg hC'.le hS) hX) hE
  have h2 : 0 ≤ 52 * chainConst⁻¹ * (838860800 : ℝ) ^ p * σ ^ (-p) *
      ((narrowK (narrowC0 C₆) σ θ : ℝ) / θ) ^ (p + 1) * Ep p α N :=
    mul_nonneg (mul_nonneg (mul_nonneg hD hS) hY) hE
  have h3 : 0 ≤ C' * σ ^ (-p) * ((narrowK (narrowC0 C₆) σ θ : ℝ) / θ) ^ (p + 1) * Ep p α N :=
    mul_nonneg (mul_nonneg (mul_nonneg hC'.le hS) hY) hE
  have h4 : 0 ≤ 52 * chainConst⁻¹ * (838860800 : ℝ) ^ p * σ ^ (-p) *
      (1 + σ ^ 2) ^ (2 * p + 3) * Ep p α N :=
    mul_nonneg (mul_nonneg (mul_nonneg hD hS) hX) hE
  rw [lintegral_congr hcard, lintegral_add_left hmeas]
  refine (add_le_add hcoarse (hactive.trans (ENNReal.ofReal_le_ofReal hbound))).trans ?_
  rw [← ENNReal.ofReal_add h1 h2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [narrowConst]
  linarith

set_option linter.unusedVariables false in
/-- **Lemma 10.2** (narrow count): Lemma 10.1 implies the narrow count with `δ = 2^{-10}`.
The hypothesis `hC₆` is not used (`C₀ = max(80, C₆/1024)` is positive for every `C₆`). -/
theorem narrowCount_of {p C₆ C' : ℝ} (hp : 1 ≤ p) (hC₆ : 0 < C₆) (hC' : 0 < C')
    (h : CoarseCount p C₆ C') :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ NarrowCount p ((2⁻¹ : ℝ) ^ 10) C₀ C :=
  ⟨narrowC0 C₆, narrowConst p C', narrowC0_pos C₆, narrowConst_pos hC',
    narrowCount_narrowC0 hp hC' h⟩

end StrongCarleson
