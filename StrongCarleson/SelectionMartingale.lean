module

public import StrongCarleson.SelectionMartingaleExp
public import StrongCarleson.SelectionCount
public import StrongCarleson.SelectionCountII

/-!
# The selection lemma

Lemma 6.4 of the manuscript: `selection_caseI` and `selection_caseII`, estimate (6.4) under the
hypotheses (I) and (II).

The Poisson chain has depth `nstar + 1`; the steps `0 ≤ n ≤ nstar` are used. The lists `𝓛 x`
consist of pairs (cut, generation). The hypothesis "for almost every `x` each listed cut is a
candidate at the step `n(J) + d` with probability at least `η` given `X = x`" is stated in the
integrated form `hobs`: `η m{x | p ∈ 𝓛 x} ≤ P(p ∈ 𝓛(X), p.1 ∈ cand (p.2 + d))`.

The proof combines the bound `κ E ∑ M_n ≤ g(0)` for the expected number of selections
(`mul_integral_sum_selCount_le`) with the deterministic counting of the listed pairs on every
path (`card_filter_le_caseI`, `card_filter_le_caseII`) and with the observation hypothesis
(`ofReal_mul_lintegral_card_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace StrongCarleson

/-! ### Counting the list on a path -/

section Counting

variable {k nstar d : ℕ}

theorem selShift_injective (d : ℕ) : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + d) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

theorem two_pow_mul_max (d a b : ℕ) :
    (2 : ℝ) ^ d * max ((2 : ℝ) ^ a) ((2 : ℝ) ^ b) =
      max ((2 : ℝ) ^ (a + d)) ((2 : ℝ) ^ (b + d)) := by
  rw [pow_add, pow_add, ← max_mul_of_nonneg _ _ (by positivity), mul_comm]

/-- Counting in case (I): the listed pairs whose cuts are candidates at their steps are not
more numerous than the selections. -/
theorem card_filter_le_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) (Lx : Finset (ℕ × ℕ))
    (hL : ∀ p ∈ Lx, p.2 + d ≤ nstar)
    (hsep : ∀ p ∈ Lx, ∀ p' ∈ Lx, p ≠ p' →
      12 * k * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    (Lx.filter fun p => p.1 ∈ c (p.2 + d)).card ≤
      ∑ i ∈ Finset.range (nstar + 1), (selSel k false c i).card := by
  rw [← Finset.card_image_of_injective _ (selShift_injective d)]
  refine card_le_sum_card_selSel_caseI hk c _ (fun x hx => ?_) fun x hx y hy hxy => ?_
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hp
    exact ⟨hL p hp.1, hp.2⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hp hq
    have h := hsep p hp.1 q hq.1 fun h => hxy (by rw [h])
    have hM : 12 * k * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ q.2) =
        ((12 * k * max (2 ^ (p.2 + d)) (2 ^ (q.2 + d)) : ℕ) : ℝ) := by
      push_cast
      rw [← two_pow_mul_max]
      ring
    rw [hM] at h
    dsimp only
    rcases lt_abs.mp h with h | h
    · right
      have h' : ((q.1 + 12 * k * max (2 ^ (p.2 + d)) (2 ^ (q.2 + d)) : ℕ) : ℝ) < (p.1 : ℕ) := by
        rw [Nat.cast_add]
        linarith
      exact_mod_cast h'
    · left
      have h' : ((p.1 + 12 * k * max (2 ^ (p.2 + d)) (2 ^ (q.2 + d)) : ℕ) : ℝ) < (q.1 : ℕ) := by
        rw [Nat.cast_add]
        linarith
      exact_mod_cast h'

/-- Counting in case (II): the listed pairs whose cuts are candidates at their steps are at
most `2 (1 + 12 k / λ)` times the selections. -/
theorem card_filter_le_caseII (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {lam : ℝ} (hlam : 0 < lam)
    (Lx : Finset (ℕ × ℕ)) (hL : ∀ p ∈ Lx, p.2 + d ≤ nstar)
    (hsep : ∀ p ∈ Lx, ∀ p' ∈ Lx, p ≠ p' →
      lam * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ((Lx.filter fun p => p.1 ∈ c (p.2 + d)).card : ℝ) ≤
      2 * (1 + 12 * k / lam) *
        ∑ i ∈ Finset.range (nstar + 1), ((selSel k true c i).card : ℝ) := by
  rw [← Finset.card_image_of_injective _ (selShift_injective d)]
  refine card_le_sum_card_selSel_caseII hk c hlam _ (fun x hx => ?_) fun x hx y hy hxy => ?_
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter] at hp
    exact ⟨hL p hp.1, hp.2⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hp hq
    have h := hsep p hp.1 q hq.1 fun h => hxy (by rw [h])
    rw [mul_assoc, two_pow_mul_max] at h
    exact h

end Counting

/-! ### The observation hypothesis -/

section Observation

variable {α ι : Type*} [DecidableEq ι] {m0 : MeasurableSpace α} {μ : Measure α} {U : Finset ι}
  {A : α → Finset ι}

theorem natCast_card_eq_sum_indicator (hAU : ∀ x, A x ⊆ U) (x : α) :
    ((A x).card : ℝ≥0∞) = ∑ p ∈ U, Set.indicator {x | p ∈ A x} (1 : α → ℝ≥0∞) x := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hAU x), Finset.sum_const, nsmul_one]

/-- The integral of the cardinality of a random finite set is the sum of the probabilities of
its possible elements. -/
theorem lintegral_card_eq_sum (hAU : ∀ x, A x ⊆ U) (hA : ∀ p ∈ U, MeasurableSet {x | p ∈ A x}) :
    ∫⁻ x, ((A x).card : ℝ≥0∞) ∂μ = ∑ p ∈ U, μ {x | p ∈ A x} := by
  simp_rw [natCast_card_eq_sum_indicator hAU]
  rw [lintegral_finsetSum U fun p hp => measurable_one.indicator (hA p hp)]
  exact Finset.sum_congr rfl fun p hp => lintegral_indicator_one (hA p hp)

/-- An integrable real majorant of a counting function bounds its integral. -/
theorem lintegral_natCast_le_ofReal {W : α → ℕ} {M : α → ℝ} (hM : Integrable M μ) {C B : ℝ}
    (hC : 0 ≤ C) (hW : ∀ x, (W x : ℝ) ≤ C * M x) (hB : ∫ x, M x ∂μ ≤ B) :
    ∫⁻ x, (W x : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal (C * B) := by
  calc ∫⁻ x, (W x : ℝ≥0∞) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (C * M x) ∂μ :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (hW x)
    _ = ENNReal.ofReal (∫ x, C * M x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hM.const_mul C)
          (Filter.Eventually.of_forall fun x => (Nat.cast_nonneg _).trans (hW x))).symm
    _ ≤ ENNReal.ofReal (C * B) := by
        rw [integral_const_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB hC)

end Observation

variable {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {k nstar d : ℕ}
  {cand : ℕ → (ℕ → ℝ) → Finset ℕ} {𝓛 : UnitAddCircle → Finset (ℕ × ℕ)}

/-- The pairs of the list at `X` whose cuts are candidates at their steps `p.2 + d`. -/
def selSeen (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (nstar d : ℕ)
    (𝓛 : UnitAddCircle → Finset (ℕ × ℕ)) (θ : ℕ → ℝ) : Finset (ℕ × ℕ) :=
  (𝓛 (chainEnd (nstar + 1) θ)).filter fun p => p.1 ∈ cand (p.2 + d) θ

theorem mem_selSeen {p : ℕ × ℕ} {θ : ℕ → ℝ} :
    p ∈ selSeen cand nstar d 𝓛 θ ↔
      p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ :=
  Finset.mem_filter

theorem measurableSet_mem_selSeen
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar) (p : ℕ × ℕ) :
    MeasurableSet {θ | p ∈ selSeen cand nstar d 𝓛 θ} := by
  by_cases h : p.2 + d ≤ nstar
  · have he : {θ | p ∈ selSeen cand nstar d 𝓛 θ} =
        chainEnd (nstar + 1) ⁻¹' {x | p ∈ 𝓛 x} ∩ {θ | p.1 ∈ cand (p.2 + d) θ} := by
      ext θ
      exact mem_selSeen
    rw [he]
    exact (measurableSet_preimage (measurable_chainEnd _) (h𝓛m p)).inter
      (chainFiltration.le _ _ (hcm _ h p.1))
  · have he : {θ | p ∈ selSeen cand nstar d 𝓛 θ} = ∅ := by
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, mem_selSeen, not_and]
      exact fun hp => absurd (h𝓛 _ p hp).2 h
    rw [he]
    exact MeasurableSet.empty

/-- Conditioning on `X`: the expected number of the listed pairs seen on the path is at least
`η ∫ #𝓛 dm`. -/
theorem ofReal_mul_lintegral_card_le
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {η : ℝ}
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar)
    (hobs : ∀ p : ℕ × ℕ, ENNReal.ofReal η * mT {x | p ∈ 𝓛 x} ≤
      chainMeasure (nstar + 1)
        {θ | p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ}) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
      ∫⁻ θ, ((selSeen cand nstar d 𝓛 θ).card : ℝ≥0∞) ∂chainMeasure (nstar + 1) := by
  have hU : ∀ x, 𝓛 x ⊆ Finset.range (N + 1) ×ˢ Finset.range (nstar + 1) := fun x p hp => by
    obtain ⟨h1, h2⟩ := h𝓛 x p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  rw [lintegral_card_eq_sum hU fun p _ => h𝓛m p,
    lintegral_card_eq_sum (A := selSeen cand nstar d 𝓛)
      (fun θ => (Finset.filter_subset _ _).trans (hU _))
      fun p _ => measurableSet_mem_selSeen hcm h𝓛m h𝓛 p, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => (hobs p).trans (le_of_eq ?_)
  congr 1
  ext θ
  exact mem_selSeen.symm

/-! ### Lemma 6.4 -/

set_option linter.unusedVariables false in
/-- **Lemma 6.4 (selection), case (I).** Every candidate `j` of the step `n` satisfies
`t_j(Z_n) - f_j(Z_n) - e^{-k} g(Z_n) ≥ κ`; the listed pairs are `12k 2^d`-separated. Then
`η ∫ #𝓛 dm ≤ g(0) / κ`, estimate (6.4). -/
theorem selection_caseI {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hT : PackingTriple N f t g)
    {k : ℕ} (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hI : ∀ n ≤ nstar, ∀ θ, ∀ j ∈ cand n θ,
      κ ≤ t j (chainPt (nstar + 1) n θ) - f j (chainPt (nstar + 1) n θ) -
        Real.exp (-(k : ℝ)) * g (chainPt (nstar + 1) n θ))
    (d : ℕ) {η : ℝ} (hη : 0 < η) (𝓛 : UnitAddCircle → Finset (ℕ × ℕ))
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar)
    (hobs : ∀ p : ℕ × ℕ, ENNReal.ofReal η * mT {x | p ∈ 𝓛 x} ≤
      chainMeasure (nstar + 1)
        {θ | p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ})
    (hsep : ∀ x, ∀ p ∈ 𝓛 x, ∀ p' ∈ 𝓛 x, p ≠ p' →
      12 * k * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤ ENNReal.ofReal (g 0 / κ) := by
  have hstep : SelStep f t g k false nstar cand κ := fun n hn θ =>
    selPot_add_le_sum_stepAvg_caseI hT hk (fun i => hcN i θ)
      (norm_chainPt_eq (Nat.le_succ_of_le hn) θ) (hI n hn θ)
  have hE := mul_integral_sum_selCount_le hT hk hcN hcm hstep
  refine (ofReal_mul_lintegral_card_le hcm h𝓛m h𝓛 hobs).trans ?_
  rw [← one_mul (g 0 / κ)]
  refine lintegral_natCast_le_ofReal (integrable_sum_selCount (k := k) (II := false) hcN hcm)
    zero_le_one (fun θ => ?_) ((le_div_iff₀' hκ).mpr hE)
  have h := card_filter_le_caseI hk (fun i => cand i θ) (𝓛 (chainEnd (nstar + 1) θ))
    (fun p hp => (h𝓛 _ p hp).2) (hsep _)
  rw [one_mul]
  simp only [selCount]
  exact_mod_cast h

set_option linter.unusedVariables false in
/-- **Lemma 6.4 (selection), case (II).** At every candidate `j` of the step `n` one has
`e^{-k} g(Z_n) ≤ κ`, `Δ_n(-f_j) ≥ 2κ` and `Δ_n t_j ≥ 2κ`; the listed pairs are
`λ 2^d`-separated for some `λ > 0`. Then `η ∫ #𝓛 dm ≤ 2 (1 + 12k/λ) g(0) / κ`,
estimate (6.4). -/
theorem selection_caseII {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hT : PackingTriple N f t g)
    {k : ℕ} (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hII : ∀ n ≤ nstar, ∀ θ, ∀ j ∈ cand n θ,
      Real.exp (-(k : ℝ)) * g (chainPt (nstar + 1) n θ) ≤ κ ∧
      2 * κ ≤ f j (chainPt (nstar + 1) n θ) - stepAvg n (f j) (chainPt (nstar + 1) n θ) ∧
      2 * κ ≤ stepAvg n (t j) (chainPt (nstar + 1) n θ) - t j (chainPt (nstar + 1) n θ))
    (d : ℕ) {η : ℝ} (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam)
    (𝓛 : UnitAddCircle → Finset (ℕ × ℕ))
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar)
    (hobs : ∀ p : ℕ × ℕ, ENNReal.ofReal η * mT {x | p ∈ 𝓛 x} ≤
      chainMeasure (nstar + 1)
        {θ | p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ})
    (hsep : ∀ x, ∀ p ∈ 𝓛 x, ∀ p' ∈ 𝓛 x, p ≠ p' →
      lam * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (2 * (1 + 12 * k / lam) * (g 0 / κ)) := by
  have hstep : SelStep f t g k true nstar cand κ := fun n hn θ =>
    selPot_add_le_sum_stepAvg_caseII hT hk (fun i => hcN i θ)
      (norm_chainPt_eq (Nat.le_succ_of_le hn) θ) hκ.le (hII n hn θ)
  have hE := mul_integral_sum_selCount_le hT hk hcN hcm hstep
  refine (ofReal_mul_lintegral_card_le hcm h𝓛m h𝓛 hobs).trans ?_
  refine lintegral_natCast_le_ofReal (integrable_sum_selCount (k := k) (II := true) hcN hcm)
    (by positivity) (fun θ => ?_) ((le_div_iff₀' hκ).mpr hE)
  exact card_filter_le_caseII hk (fun i => cand i θ) hlam (𝓛 (chainEnd (nstar + 1) θ))
    (fun p hp => (h𝓛 _ p hp).2) (hsep _)

end StrongCarleson
