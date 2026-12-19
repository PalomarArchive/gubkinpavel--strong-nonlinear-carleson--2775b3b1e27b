module

public import StrongCarleson.RecursionPointwise
public import StrongCarleson.RecursionCount
public import StrongCarleson.MainTheoremHeights

/-!
# Proposition 9.2: the recursion (9.6)

Section 9.1 of the manuscript. For a sufficiently large `𝖬₀`, on every stopped tree (9.2)
`L_ℓ ≤ C (Ξ_ℓ / q_ℓ) ∫_{Bd_{ℓ,σ}} g dm + p_* L_{ℓ+1}` (`recursionStep_of`), given Lemma 6.6
(`PackingFailures`) and Lemma 8.1 (`DisplacementBound` with `c_* = 3/64`).

The accepted pairs of level `ℓ` are split into the pairs with a failure (`HasFailure`: a test
of cost `q_ℓ` fails at an arc `K ⊇ J` for a cut `i` with `|i - b| ≤ Λ_J`) and the others. The
first are counted by Lemma 6.6 (`sum_len_failures_le`), the second by the partners of
`exists_partner` and Lemma 8.1 (`sum_len_passing_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

/-- `r = (i, K)` is a failure record of the pair `p = (b, J)`: `K ⊇ J`, `i ≤ N`,
`|i - b| ≤ Λ_J` and the test of `i` of cost `q` fails at `K`. -/
def FailsAt (α : ℕ → ℂ) (N : ℕ) (ϱ q : ℝ) (p r : ℕ × Arc) : Prop :=
  p.2 ≤ r.2 ∧ r.1 ≤ N ∧ |(r.1 : ℝ) - p.1| ≤ 2 ^ p.2.gen ∧ ¬Passes α N ϱ q r.1 r.2

/-- The pair `p` has a failure record. -/
def HasFailure (α : ℕ → ℂ) (N : ℕ) (ϱ q : ℝ) (p : ℕ × Arc) : Prop :=
  ∃ r : ℕ × Arc, FailsAt α N ϱ q p r

variable {α : ℕ → ℂ} {N : ℕ} {𝒯 : Finset Arc} {pstar ϱ ε₀ C σ B : ℝ} {M0 ℓ n₁ : ℕ}

theorem mem_tree_of_mem_accL {J : Arc} {b : ℕ} (hb : b ∈ accL α N 𝒯 ϱ M0 σ B ℓ J) : J ∈ 𝒯 :=
  (mem_crossSet_iff.1 (accAt_subset hb)).1

/-- Two distinct pairs accepted at level `ℓ` at arcs with a common point, (A1). -/
theorem accL_sep {x : UnitAddCircle} {p p' : ℕ × Arc}
    (hp : p ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁)
    (hp' : p' ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁) (hx : x ∈ p.2.set) (hx' : x ∈ p'.2.set)
    (hne : p ≠ p') :
    ThetaL ϱ M0 σ B ℓ * max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) < |(p.1 : ℝ) - p'.1| := by
  refine accAt_sep_of_mem hx hx' (mem_pairsUpTo.1 hp).2 (mem_pairsUpTo.1 hp').2 ?_
  by_contra h
  exact hne (Prod.ext (not_not.1 (not_or.1 h).2) (not_not.1 (not_or.1 h).1))

section

variable (hα : ∀ j, ‖α j‖ < 1)

include hα

/-- Counting failures in the proof of Proposition 9.2: by Lemma 6.6 the accepted pairs of level
`ℓ` with a failure have total length at most `C (Ξ_ℓ/q_ℓ) ∫_{Bd_{ℓ,σ}} g dm`. -/
theorem sum_len_failures_le [DecidablePred (HasFailure α N ϱ (qL M0 σ B ℓ))] (hϱ : 0 ≤ ϱ)
    (hM : 1 ≤ M0) (hF : PackingFailures ϱ C) (hσ : 0 < σ) (hT : StoppedTree α N σ B 𝒯) :
    ∑ p ∈ (pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁).filter (HasFailure α N ϱ (qL M0 σ B ℓ)),
        ENNReal.ofReal p.2.len ≤
      ENNReal.ofReal (C * (XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ∂mT) := by
  have hex : ∀ p : ℕ × Arc, ∃ r : ℕ × Arc, HasFailure α N ϱ (qL M0 σ B ℓ) p →
      FailsAt α N ϱ (qL M0 σ B ℓ) p r := by
    intro p
    by_cases h : HasFailure α N ϱ (qL M0 σ B ℓ) p
    · exact h.imp fun r hr _ => hr
    · exact ⟨p, fun h' => absurd h' h⟩
  choose rec hrec using hex
  have hD0 : (0 : ℝ) ≤ 12 * 2 ^ dRho ϱ * (kL ϱ M0 σ B ℓ : ℝ) := by positivity
  have hmemP : ∀ p ∈ (pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁).filter
      (HasFailure α N ϱ (qL M0 σ B ℓ)), p ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁ ∧
        FailsAt α N ϱ (qL M0 σ B ℓ) p (rec p) := fun p hp =>
    ⟨(Finset.mem_filter.1 hp).1, hrec p (Finset.mem_filter.1 hp).2⟩
  obtain ⟨𝓛, hBL, hSep, hfrom, hint⟩ := exists_records (N := N) (n₁ := n₁) (rec := rec) hD0
    (fun p hp => (mem_pairsUpTo.1 (hmemP p hp).1).1)
    (fun p hp => ⟨(hmemP p hp).2.1, (hmemP p hp).2.2.1⟩)
    (fun x p hp p' hp' hx hx' hne =>
      lt_abs_sub_of_near hD0 (ThetaL_sub_two hϱ hM hσ B ℓ)
        (accL_sep (hmemP p hp).1 (hmemP p' hp').1 hx hx' hne)
        (hmemP p hp).2.2.2.1 (hmemP p' hp').2.2.2.1
        (pow_le_pow_right₀ one_le_two (Arc.gen_le_of_le (hmemP p hp).2.1))
        (pow_le_pow_right₀ one_le_two (Arc.gen_le_of_le (hmemP p' hp').2.1)))
  rw [← hint]
  refine hF α N hα (qL M0 σ B ℓ) σ (qL_pos_of_one_le hM hσ B ℓ)
    ((qL_le_sigL hM hσ B ℓ).trans (sigL_le hσ.le ℓ)) (kL ϱ M0 σ B ℓ) (le_kL ϱ M0 σ B ℓ) n₁ 𝓛 hBL
    (fun x r hr => ?_) hSep
  obtain ⟨p, hp, rfl⟩ := hfrom x r hr
  obtain ⟨hpP, hle, -, -, hnp⟩ := hmemP p hp
  exact ⟨hT.G_le _ (hT.anc _ (mem_tree_of_mem_accL (mem_pairsUpTo.1 hpP).2) _ hle), hnp⟩

/-- The partner of an accepted pair without failures, as a pair of the family of level
`ℓ + 1`: the arc of the pair lies in the set of Lemma 8.1 of the partner. -/
theorem exists_partner_pair (hϱ : rho0 ≤ ϱ) (hM : LargeM0 ϱ ε₀ M0) (hσ : 0 < σ)
    (hB : B = max σ (σ ^ 2)) (hT : StoppedTree α N σ B 𝒯) (hn : ∀ J ∈ 𝒯, J.gen ≤ n₁)
    {p : ℕ × Arc} (hp : p ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁)
    (hnf : ¬HasFailure α N ϱ (qL M0 σ B ℓ) p) [∀ I : Arc, DecidablePred fun J : Arc => J ≤ I] :
    ∃ r : ℕ × Arc, r ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B (ℓ + 1)) n₁ ∧
      p.2.set ⊆ (⋃ J ∈ {J : Arc | J ∈ 𝒯.filter (fun J => J ≤ r.2) ∧
        (∀ K : Arc, J ≤ K → K ≤ r.2 → Passes α N ϱ (qL M0 σ B ℓ) r.1 K) ∧
        3 / 64 * Psi (sigL σ ℓ) ≤ hdist (fwd α r.1 J.center) (fwd α r.1 r.2.center)}, J.set) ∧
      |(p.1 : ℝ) - r.1| ≤ 2 ^ p.2.gen := by
  subst hB
  have hb := (mem_pairsUpTo.1 hp).2
  have hNF : ∀ K, p.2 ≤ K → ∀ i ≤ N, |(i : ℝ) - p.1| ≤ 2 ^ p.2.gen →
      Passes α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) i K := by
    intro K hK i hi hl
    by_contra hnp
    exact hnf ⟨(i, K), hK, hi, hl, hnp⟩
  obtain ⟨I, j, Q, hj, hJQ, hQI, hl, hpass, hdisp⟩ := exists_partner hα hϱ hM hσ hT hb hNF
  refine ⟨(j, I), mem_pairsUpTo.2 ⟨hn I (mem_tree_of_mem_accL hj), hj⟩, fun x hx => ?_, hl⟩
  exact Set.mem_biUnion (x := Q)
    ⟨Finset.mem_filter.2 ⟨hT.anc _ (mem_tree_of_mem_accL hb) Q hJQ, hQI⟩, hpass, hdisp⟩
    (Arc.set_subset_of_le hJQ hx)

/-- Counting the passing pairs in the proof of Proposition 9.2: by Lemma 8.1 the accepted pairs
of level `ℓ` without failures have total length at most `p_* L_{ℓ+1}`. -/
theorem sum_len_passing_le [DecidablePred (HasFailure α N ϱ (qL M0 σ B ℓ))] (hp : 0 < pstar)
    (hϱ : rho0 ≤ ϱ) (hM : LargeM0 ϱ ε₀ M0) (hD : DisplacementBound pstar (3 / 64) ϱ ε₀)
    (hσ : 0 < σ) (hB : B = max σ (σ ^ 2)) (hT : StoppedTree α N σ B 𝒯)
    (hn : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    ∑ p ∈ (pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁).filter
        (fun p => ¬HasFailure α N ϱ (qL M0 σ B ℓ) p), ENNReal.ofReal p.2.len ≤
      ENNReal.ofReal (pstar * Lcount α N 𝒯 ϱ M0 σ B (ℓ + 1)) := by
  classical
  have hϱ0 : 0 ≤ ϱ := rho0_nonneg.trans hϱ
  have hex : ∀ p : ℕ × Arc, ∃ r : ℕ × Arc,
      p ∈ (pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁).filter
        (fun p => ¬HasFailure α N ϱ (qL M0 σ B ℓ) p) →
      r ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B (ℓ + 1)) n₁ ∧
      p.2.set ⊆ (⋃ J ∈ {J : Arc | J ∈ 𝒯.filter (fun J => J ≤ r.2) ∧
        (∀ K : Arc, J ≤ K → K ≤ r.2 → Passes α N ϱ (qL M0 σ B ℓ) r.1 K) ∧
        3 / 64 * Psi (sigL σ ℓ) ≤ hdist (fwd α r.1 J.center) (fwd α r.1 r.2.center)}, J.set) ∧
      |(p.1 : ℝ) - r.1| ≤ 2 ^ p.2.gen := by
    intro p
    by_cases hpP : p ∈ (pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁).filter
        (fun p => ¬HasFailure α N ϱ (qL M0 σ B ℓ) p)
    · obtain ⟨r, hr⟩ := exists_partner_pair hα hϱ hM hσ hB hT hn (Finset.mem_filter.1 hpP).1
        (Finset.mem_filter.1 hpP).2
      exact ⟨r, fun _ => hr⟩
    · exact ⟨p, fun h => absurd h hpP⟩
  choose par hpar using hex
  have hS : ∀ r ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B (ℓ + 1)) n₁,
      MeasurableSet (⋃ J ∈ {J : Arc | J ∈ 𝒯.filter (fun J => J ≤ r.2) ∧
        (∀ K : Arc, J ≤ K → K ≤ r.2 → Passes α N ϱ (qL M0 σ B ℓ) r.1 K) ∧
        3 / 64 * Psi (sigL σ ℓ) ≤ hdist (fwd α r.1 J.center) (fwd α r.1 r.2.center)},
          J.set) := by
    intro r _
    refine MeasurableSet.biUnion (Set.Finite.countable ?_) fun J _ => J.measurableSet_set
    exact (𝒯.filter fun J => J ≤ r.2).finite_toSet.subset fun J hJ => hJ.1
  refine (sum_len_le_of_partner hS (fun p hp => ⟨(hpar p hp).1, (hpar p hp).2.1⟩)
    fun x p hpP p' hpP' hx hx' heq => ?_).trans ?_
  · by_contra hne
    have hsep := accL_sep (Finset.mem_filter.1 hpP).1 (Finset.mem_filter.1 hpP').1 hx hx' hne
    have h1 := (hpar p hpP).2.2
    have h2 := (hpar p' hpP').2.2
    rw [heq] at h1
    have h3 := abs_sub_le (p.1 : ℝ) (par p').1 p'.1
    rw [abs_sub_comm ((par p').1 : ℝ) p'.1] at h3
    have hΘ := two_le_ThetaL hϱ0 hM.one_le hσ B ℓ
    have hL := le_max_left ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen)
    have hL' := le_max_right ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen)
    have hmax0 : (0 : ℝ) ≤ max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) :=
      le_trans (by positivity) hL
    have := mul_le_mul_of_nonneg_right hΘ hmax0
    linarith
  · calc _ ≤ ∑ r ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B (ℓ + 1)) n₁,
            ENNReal.ofReal (pstar * r.2.len) :=
          Finset.sum_le_sum fun r hr =>
            hD α N r.1 hα (mem_crossSet_iff.1 (accAt_subset (mem_pairsUpTo.1 hr).2)).2.1 (sigL σ ℓ)
              (qL M0 σ B ℓ) (sigL_pos hσ ℓ) (qL_pos_of_one_le hM.one_le hσ B ℓ)
              (qL_le_eps hM.one_le hM.eps hσ B ℓ) r.2 (𝒯.filter fun J => J ≤ r.2)
              fun J hJ => (Finset.mem_filter.1 hJ).2
      _ = ENNReal.ofReal pstar *
            ∑ r ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B (ℓ + 1)) n₁, ENNReal.ofReal r.2.len := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => ENNReal.ofReal_mul hp.le
      _ = ENNReal.ofReal (pstar * Lcount α N 𝒯 ϱ M0 σ B (ℓ + 1)) := by
          rw [ENNReal.ofReal_mul hp.le, ofReal_Lcount_eq hn]

end

/-- The recursion (9.6) for an integer `𝖬₀` satisfying the requirements `LargeM0`. -/
theorem recursionStep_of_largeM0 (hp : 0 < pstar) (hϱ : rho0 ≤ ϱ) (hC : 0 < C)
    (hD : DisplacementBound pstar (3 / 64) ϱ ε₀) (hF : PackingFailures ϱ C)
    (hM : LargeM0 ϱ ε₀ M0) : RecursionStep pstar ϱ C M0 := by
  classical
  intro α N hα σ hσ 𝒯 hT ℓ
  have hϱ0 : 0 ≤ ϱ := rho0_nonneg.trans hϱ
  have hn : ∀ J ∈ 𝒯, J.gen ≤ 𝒯.sup Arc.gen := fun J hJ => Finset.le_sup (f := Arc.gen) hJ
  have hfail := sum_len_failures_le (ℓ := ℓ) (n₁ := 𝒯.sup Arc.gen) hα hϱ0 hM.one_le hF hσ hT
  have hpass := sum_len_passing_le (ℓ := ℓ) hα hp hϱ hM hD hσ rfl hT hn
  have hq := qL_pos_of_one_le hM.one_le hσ (max σ (σ ^ 2)) ℓ
  have hΞ := one_le_XiL hϱ0 hM.one_le hσ (max σ (σ ^ 2)) ℓ
  have hint : 0 ≤ ∫ x in band α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) σ, height α N x ∂mT :=
    integral_nonneg fun x => height_nonneg (fun j _ => hα j) x
  have hnn1 : 0 ≤ C * (XiL ϱ M0 σ (max σ (σ ^ 2)) ℓ / qL M0 σ (max σ (σ ^ 2)) ℓ) *
      ∫ x in band α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) σ, height α N x ∂mT :=
    mul_nonneg (mul_nonneg hC.le (div_nonneg (by linarith) hq.le)) hint
  have hnn2 : 0 ≤ pstar * Lcount α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1) :=
    mul_nonneg hp.le (zero_le_Lcount _ _ _ _ _ _ _ _)
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnn1 hnn2)).1 ?_
  rw [ENNReal.ofReal_add hnn1 hnn2, ofReal_Lcount_eq hn,
    ← Finset.sum_filter_add_sum_filter_not _
      (HasFailure α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ))]
  exact add_le_add hfail hpass

/-- **Proposition 9.2**, the recursion (9.6): given Lemma 8.1 with `c_* = 3/64` and Lemma 6.6,
for every sufficiently large `𝖬₀` every stopped tree (9.2) obeys
`L_ℓ ≤ C (Ξ_ℓ/q_ℓ) ∫_{Bd_{ℓ,σ}} g dm + p_* L_{ℓ+1}` for all `ℓ ≥ 0`. -/
theorem recursionStep_of {pstar ϱ ε₀ C : ℝ} (hp : 0 < pstar) (hϱ : rho0 ≤ ϱ) (hε : 0 < ε₀)
    (hC : 0 < C) (hD : DisplacementBound pstar (3 / 64) ϱ ε₀) (hF : PackingFailures ϱ C) :
    ∃ M₁ : ℕ, ∀ M0 : ℕ, M₁ ≤ M0 → RecursionStep pstar ϱ C M0 := by
  obtain ⟨M₁, hM₁⟩ := exists_largeM0 (rho0_nonneg.trans hϱ) hε
  exact ⟨M₁, fun M0 hM0 => recursionStep_of_largeM0 hp hϱ hC hD hF (hM₁ M0 hM0)⟩

end StrongCarleson
