module

public import StrongCarleson.StoppedDefs
public import StrongCarleson.TreeCount

/-!
# Proposition 9.2: counting lemmas

Section 9.1 of the manuscript, the combinatorial part of the two counts in the proof of
Proposition 9.2, for finite families of pairs (cut, arc).

* `ofReal_Lcount_eq`: `L_ℓ` is the sum of `|J|` over the accepted pairs `(b, J)`.
* `lt_abs_sub_of_near`: records `(i, K)`, `(i', K')` of two separated pairs are separated.
* `exists_records`: the lists of records of the pairs of a family along the branches form
  branch lists; if the records of distinct pairs on one branch are separated, the integral of
  the list sizes is the sum of `|J|` over the family.
* `sum_len_le_of_partner`: if a map `par` into a second family is injective on every branch
  and `J ⊆ S(par (b, J))`, then `∑ |J| ≤ ∑ m(S(j, I))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ} {𝒯 : Finset Arc} {ϱ σ B : ℝ} {M0 ℓ n₁ : ℕ}

/-- `∑_{(b,J)} |J| = ∑_J #A(J) |J|` for the pairs `(b, J)`, `b ∈ A(J)`. -/
theorem sum_pairsUpTo_ofReal_len (A : Arc → Finset ℕ) (n₁ : ℕ) :
    ∑ p ∈ pairsUpTo A n₁, ENNReal.ofReal p.2.len =
      ∑ J ∈ arcsUpTo n₁, ((A J).card : ℝ≥0∞) * ENNReal.ofReal J.len := by
  classical
  calc ∑ p ∈ pairsUpTo A n₁, ENNReal.ofReal p.2.len
      = ∫⁻ x, ((((pairsUpTo A n₁).filter fun p => x ∈ p.2.set).card : ℕ) : ℝ≥0∞) ∂mT :=
        (lintegral_card_filter_arc _).symm
    _ = ∫⁻ x, (branchCount (fun J => (A J).card) n₁ x : ℝ≥0∞) ∂mT :=
        lintegral_congr fun x => by rw [branchCount_card_eq]
    _ = ∑ J ∈ arcsUpTo n₁, ((A J).card : ℝ≥0∞) * ENNReal.ofReal J.len :=
        lintegral_branchCount _ _

/-- No cut is accepted at an arc outside the tree. -/
theorem accL_eq_empty {J : Arc} (hJ : J ∉ 𝒯) : accL α N 𝒯 ϱ M0 σ B ℓ J = ∅ := by
  have h : accL α N 𝒯 ϱ M0 σ B ℓ J ⊆ crossSet α N 𝒯 (sigL σ ℓ) J := accAt_subset
  unfold crossSet at h
  simp only [hJ, ↓reduceIte] at h
  exact Finset.subset_empty.1 h

theorem zero_le_Lcount (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) :
    0 ≤ Lcount α N 𝒯 ϱ M0 σ B ℓ :=
  Finset.sum_nonneg fun J _ => mul_nonneg (Nat.cast_nonneg _) J.len_pos.le

/-- `L_ℓ` is the sum of `|J|` over the pairs `(b, J)` accepted at level `ℓ`. -/
theorem ofReal_Lcount_eq (hn : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    ENNReal.ofReal (Lcount α N 𝒯 ϱ M0 σ B ℓ) =
      ∑ p ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁, ENNReal.ofReal p.2.len := by
  have hsub : 𝒯 ⊆ arcsUpTo n₁ := fun J hJ => mem_arcsUpTo.2 (hn J hJ)
  have h1 : Lcount α N 𝒯 ϱ M0 σ B ℓ =
      ∑ J ∈ arcsUpTo n₁, ((accL α N 𝒯 ϱ M0 σ B ℓ J).card : ℝ) * J.len := by
    unfold Lcount
    refine Finset.sum_subset hsub fun J _ hJ => ?_
    rw [accL_eq_empty hJ]
    simp
  rw [h1, sum_pairsUpTo_ofReal_len,
    ENNReal.ofReal_sum_of_nonneg fun J _ => mul_nonneg (Nat.cast_nonneg _) J.len_pos.le]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- If `|a - a'| > Θ max(L, L')`, `|c - a| ≤ L`, `|c' - a'| ≤ L'` and `D ≤ Θ - 2`, then
`|c - c'| > D max(R, R')` for `R ≤ L`, `R' ≤ L'`. -/
theorem lt_abs_sub_of_near {Θ D a a' c c' L L' R R' : ℝ} (hD : 0 ≤ D) (hDΘ : D ≤ Θ - 2)
    (hsep : Θ * max L L' < |a - a'|) (h : |c - a| ≤ L) (h' : |c' - a'| ≤ L') (hR : R ≤ L)
    (hR' : R' ≤ L') : D * max R R' < |c - c'| := by
  have hL := le_max_left L L'
  have hL' := le_max_right L L'
  have hmax : max R R' ≤ max L L' := max_le_max hR hR'
  have h1 := abs_sub_le a c a'
  have h2 := abs_sub_le c c' a'
  rw [abs_sub_comm a c] at h1
  have hmax0 : 0 ≤ max L L' := (abs_nonneg _).trans (h.trans hL)
  have e1 := mul_le_mul_of_nonneg_left hmax hD
  have e2 := mul_le_mul_of_nonneg_right hDΘ hmax0
  linarith

/-- The lists of records along the branches. Each pair `p` of the family `P` has a record
`rec p` at an arc containing the arc of `p`; if the records of distinct pairs at arcs with a
common point are `D`-separated, the lists `𝓛(x)` of the records of the pairs at arcs containing
`x` are separated branch lists and `∫ #𝓛 dm = ∑_{(b,J) ∈ P} |J|`. -/
theorem exists_records {P : Finset (ℕ × Arc)} {rec : ℕ × Arc → ℕ × Arc} {D : ℝ} (hD : 0 ≤ D)
    (hgen : ∀ p ∈ P, p.2.gen ≤ n₁) (hrec : ∀ p ∈ P, p.2 ≤ (rec p).2 ∧ (rec p).1 ≤ N)
    (hsep : ∀ x : UnitAddCircle, ∀ p ∈ P, ∀ p' ∈ P, x ∈ p.2.set → x ∈ p'.2.set → p ≠ p' →
      D * max ((2 : ℝ) ^ (rec p).2.gen) ((2 : ℝ) ^ (rec p').2.gen) <
        |((rec p).1 : ℝ) - (rec p').1|) :
    ∃ 𝓛 : UnitAddCircle → Finset (ℕ × Arc), BranchLists N n₁ 𝓛 ∧ Separated D 𝓛 ∧
      (∀ x, ∀ r ∈ 𝓛 x, ∃ p ∈ P, rec p = r) ∧
      ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT = ∑ p ∈ P, ENNReal.ofReal p.2.len := by
  classical
  have hmem : ∀ {x : UnitAddCircle} {r : ℕ × Arc},
      r ∈ (P.filter fun p => x ∈ p.2.set).image rec ↔ ∃ p ∈ P, x ∈ p.2.set ∧ rec p = r := by
    intro x r
    simp only [Finset.mem_image, Finset.mem_filter, and_assoc]
  have hinj : ∀ x : UnitAddCircle, Set.InjOn rec ↑(P.filter fun p => x ∈ p.2.set) := by
    intro x p hp p' hp' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
    by_contra hne
    have h := hsep x p hp.1 p' hp'.1 hp.2 hp'.2 hne
    rw [heq, sub_self, abs_zero] at h
    have : 0 ≤ D * max ((2 : ℝ) ^ (rec p').2.gen) ((2 : ℝ) ^ (rec p').2.gen) := by positivity
    linarith
  refine ⟨fun x => (P.filter fun p => x ∈ p.2.set).image rec, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x r hr
    obtain ⟨p, hp, hx, rfl⟩ := hmem.1 hr
    exact ⟨Arc.set_subset_of_le (hrec p hp).1 hx,
      (Arc.gen_le_of_le (hrec p hp).1).trans (hgen p hp), (hrec p hp).2⟩
  · intro x y hxy
    have : (P.filter fun p => x ∈ p.2.set) = P.filter fun p => y ∈ p.2.set := by
      refine Finset.filter_congr fun p hp => ?_
      rw [Arc.mem_set_iff_arcOf, Arc.mem_set_iff_arcOf, arcOf_eq_of_le (hgen p hp) hxy]
    simp only [this]
  · intro x r hr r' hr' hne
    obtain ⟨p, hp, hx, rfl⟩ := hmem.1 hr
    obtain ⟨p', hp', hx', rfl⟩ := hmem.1 hr'
    exact hsep x p hp p' hp' hx hx' fun h => hne (by rw [h])
  · intro x r hr
    obtain ⟨p, hp, -, rfl⟩ := hmem.1 hr
    exact ⟨p, hp, rfl⟩
  · rw [← lintegral_card_filter_arc P]
    refine lintegral_congr fun x => ?_
    rw [Finset.card_image_of_injOn (hinj x)]

/-- If `par` maps the family `P` into the family `P'`, injectively on the pairs at arcs with a
common point, and the arc of `p` lies in the set `S (par p)`, then
`∑_{(b,J) ∈ P} |J| ≤ ∑_{r ∈ P'} m(S r)`. -/
theorem sum_len_le_of_partner {P P' : Finset (ℕ × Arc)} {par : ℕ × Arc → ℕ × Arc}
    {S : ℕ × Arc → Set UnitAddCircle} (hS : ∀ r ∈ P', MeasurableSet (S r))
    (hpar : ∀ p ∈ P, par p ∈ P' ∧ p.2.set ⊆ S (par p))
    (hinj : ∀ x : UnitAddCircle, ∀ p ∈ P, ∀ p' ∈ P, x ∈ p.2.set → x ∈ p'.2.set →
      par p = par p' → p = p') :
    ∑ p ∈ P, ENNReal.ofReal p.2.len ≤ ∑ r ∈ P', mT (S r) := by
  classical
  rw [← lintegral_card_filter_arc P, ← lintegral_card_filter_mem P' S hS]
  refine lintegral_mono fun x => ?_
  have hle : (P.filter fun p => x ∈ p.2.set).card ≤ (P'.filter fun r => x ∈ S r).card := by
    refine Finset.card_le_card_of_injOn par (fun p hp => ?_) fun p hp p' hp' heq => ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨(hpar p hp.1).1, (hpar p hp.1).2 hp.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
      exact hinj x p hp.1 p' hp'.1 hp.2 hp'.2 heq
  exact_mod_cast hle

end StrongCarleson
