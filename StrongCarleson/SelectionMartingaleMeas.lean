module

public import StrongCarleson.ChainMartingale
public import StrongCarleson.SelectionInvariants

/-!
# The selection lemma: measurability of the selection process along the chain

Lemma 6.4 of the manuscript: "the intervals after the updates are known at step `n`". If the
candidate sets `cand n` are measurable with respect to the `n`-th σ-algebra of a filtration, then
the state `S_{n+1}` of the selection process and the set `Sel_n` of the cuts selected at the step
`n` are measurable with respect to the same σ-algebra (`measurableSet_mem_selState_succ`,
`measurableSet_mem_selSel`).

The file also contains the integration of sums over a random finite set
(`integral_sum_mem`) and the Markov identity of the Poisson chain for such sums
(`integral_sum_chainPt_succ`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

/-! ### Maps that are measurable for the discrete σ-algebra on the target -/

section Discrete

variable {Ω β γ : Type*} {m m' : MeasurableSpace Ω} {F : Ω → β} {G : Ω → γ}

/-- Every preimage under `F` is `m`-measurable: `F` is measurable for the discrete σ-algebra on
the target. -/
def DiscreteMeas (m : MeasurableSpace Ω) (F : Ω → β) : Prop :=
  ∀ B : Set β, MeasurableSet[m] (F ⁻¹' B)

theorem DiscreteMeas.of_singleton [Countable β]
    (h : ∀ b, MeasurableSet[m] (F ⁻¹' {b})) : DiscreteMeas m F := by
  intro B
  have hB : F ⁻¹' B = ⋃ b ∈ B, F ⁻¹' {b} := by
    ext ω
    simp
  rw [hB]
  exact MeasurableSet.biUnion (Set.to_countable B) fun b _ => h b

theorem DiscreteMeas.comp (h : DiscreteMeas m F) (φ : β → γ) :
    DiscreteMeas m fun ω => φ (F ω) :=
  fun B => h (φ ⁻¹' B)

theorem DiscreteMeas.prodMk [Countable β] [Countable γ] (hF : DiscreteMeas m F)
    (hG : DiscreteMeas m G) : DiscreteMeas m fun ω => (F ω, G ω) := by
  refine DiscreteMeas.of_singleton fun b => ?_
  have hb : (fun ω => (F ω, G ω)) ⁻¹' {b} = F ⁻¹' {b.1} ∩ G ⁻¹' {b.2} := by
    ext ω
    simp [Prod.ext_iff]
  rw [hb]
  exact (hF _).inter (hG _)

theorem DiscreteMeas.mono (h : DiscreteMeas m F) (hm : m ≤ m') : DiscreteMeas m' F :=
  fun B => hm _ (h B)

theorem discreteMeas_const (m : MeasurableSpace Ω) (b : β) : DiscreteMeas m fun _ : Ω => b :=
  fun B => @MeasurableSet.const _ m (b ∈ B)

/-- A finite-set-valued map is measurable for the discrete σ-algebra as soon as the membership
of every element is measurable. -/
theorem discreteMeas_finset_of_mem {C : Ω → Finset ℕ}
    (h : ∀ j, MeasurableSet[m] {ω | j ∈ C ω}) : DiscreteMeas m C := by
  refine DiscreteMeas.of_singleton fun b => ?_
  have hb : C ⁻¹' {b} = ⋂ j : ℕ, {ω | j ∈ C ω ↔ j ∈ b} := by
    ext ω
    simp [Finset.ext_iff]
  rw [hb]
  refine MeasurableSet.iInter fun j => ?_
  by_cases hj : j ∈ b
  · have he : {ω | j ∈ C ω ↔ j ∈ b} = {ω | j ∈ C ω} := by
      ext ω
      simp [hj]
    rw [he]
    exact h j
  · have he : {ω | j ∈ C ω ↔ j ∈ b} = {ω | j ∈ C ω}ᶜ := by
      ext ω
      simp [hj]
    rw [he]
    exact (h j).compl

end Discrete

/-! ### The selection process along a filtration -/

section Selection

variable {Ω : Type*} {m0 m : MeasurableSpace Ω} {k : ℕ} {II : Bool} {cand : ℕ → Ω → Finset ℕ}
  {n nstar : ℕ}

theorem DiscreteMeas.selStateL_succ
    (hS : DiscreteMeas m fun ω => selStateL k II (fun i => cand i ω) n)
    (hc : DiscreteMeas m (cand n)) :
    DiscreteMeas m fun ω => selStateL k II (fun i => cand i ω) (n + 1) :=
  (hS.prodMk hc).comp fun q => selNextOf k II n q.1 q.2

theorem DiscreteMeas.selSel
    (hS : DiscreteMeas m fun ω => selStateL k II (fun i => cand i ω) n)
    (hc : DiscreteMeas m (cand n)) :
    DiscreteMeas m fun ω => selSel k II (fun i => cand i ω) n :=
  (hS.prodMk hc).comp fun q => (selSelOf k II n q.1 q.2).toFinset

/-- The state before the step `n` is known at the step `n` (in fact at the step `n - 1`). -/
theorem discreteMeas_selStateL (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) :
    ∀ n ≤ nstar, DiscreteMeas (ℱ n) fun ω => selStateL k II (fun i => cand i ω) n
  | 0, _ => discreteMeas_const _ _
  | n + 1, h =>
    ((discreteMeas_selStateL ℱ hcm n (by omega)).selStateL_succ
      (discreteMeas_finset_of_mem (hcm n (by omega)))).mono (ℱ.mono (Nat.le_succ n))

/-- The state after the step `n` is known at the step `n`. -/
theorem measurableSet_mem_selState_succ (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) (hn : n ≤ nstar)
    (p : ℕ × ℕ) : MeasurableSet[ℱ n] {ω | p ∈ selState k II (fun i => cand i ω) (n + 1)} :=
  ((discreteMeas_selStateL ℱ hcm n hn).selStateL_succ
    (discreteMeas_finset_of_mem (hcm n hn))).comp List.toFinset {S | p ∈ S}

/-- The set of the cuts selected at the step `n` is known at the step `n`. -/
theorem measurableSet_mem_selSel (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) (hn : n ≤ nstar)
    (σ : ℕ) : MeasurableSet[ℱ n] {ω | σ ∈ selSel k II (fun i => cand i ω) n} :=
  ((discreteMeas_selStateL ℱ hcm n hn).selSel
    (discreteMeas_finset_of_mem (hcm n hn))) {S | σ ∈ S}

/-- All the states up to the one after the last step are measurable. -/
theorem measurableSet_mem_selState (ℱ : Filtration ℕ m0)
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[ℱ n] {ω | j ∈ cand n ω}) (hn : n ≤ nstar + 1)
    (p : ℕ × ℕ) : MeasurableSet[m0] {ω | p ∈ selState k II (fun i => cand i ω) n} := by
  cases n with
  | zero => simp
  | succ n => exact ℱ.le n _ (measurableSet_mem_selState_succ ℱ hcm (by omega) p)

end Selection

/-! ### Sums over a random finite set -/

section Sums

variable {Ω ι : Type*} [DecidableEq ι] {m0 : MeasurableSpace Ω} {μ : Measure Ω} {U : Finset ι}
  {A : Ω → Finset ι} {F : ι → Ω → ℝ}

theorem sum_mem_eq_sum_indicator (hAU : ∀ ω, A ω ⊆ U) (F : ι → Ω → ℝ) (ω : Ω) :
    ∑ p ∈ A ω, F p ω = ∑ p ∈ U, Set.indicator {ω | p ∈ A ω} (F p) ω := by
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hAU ω)]

theorem integrable_sum_mem (hAU : ∀ ω, A ω ⊆ U) (hA : ∀ p ∈ U, MeasurableSet {ω | p ∈ A ω})
    (hF : ∀ p ∈ U, Integrable (F p) μ) : Integrable (fun ω => ∑ p ∈ A ω, F p ω) μ := by
  simp_rw [sum_mem_eq_sum_indicator hAU F]
  exact integrable_finsetSum U fun p hp => (hF p hp).indicator (hA p hp)

theorem integral_sum_mem (hAU : ∀ ω, A ω ⊆ U) (hA : ∀ p ∈ U, MeasurableSet {ω | p ∈ A ω})
    (hF : ∀ p ∈ U, Integrable (F p) μ) :
    ∫ ω, ∑ p ∈ A ω, F p ω ∂μ = ∑ p ∈ U, ∫ ω in {ω | p ∈ A ω}, F p ω ∂μ := by
  simp_rw [sum_mem_eq_sum_indicator hAU F]
  rw [integral_finsetSum U fun p hp => (hF p hp).indicator (hA p hp)]
  exact Finset.sum_congr rfl fun p hp => integral_indicator (hA p hp)

/-- The Poisson average from `Z_m` over the next circle is integrable along the chain. -/
theorem integrable_stepAvg_chainPt {n m : ℕ} (hm : m < n) {h : ℂ → ℝ}
    (hh : ContinuousOn h (Metric.ball 0 1)) :
    Integrable (fun θ => stepAvg m h (chainPt n m θ)) (chainMeasure n) :=
  integrable_condExp.congr (condExp_chainPt_succ hm hh)

/-- The Markov identity for a sum over a random finite set known at the step `m`:
`E ∑ p ∈ A, h_p(Z_{m+1}) = E ∑ p ∈ A, stepAvg m h_p (Z_m)`. -/
theorem integral_sum_chainPt_succ {n m : ℕ} (hm : m < n) {A : (ℕ → ℝ) → Finset ι}
    (hAU : ∀ θ, A θ ⊆ U) (hA : ∀ p ∈ U, MeasurableSet[chainFiltration m] {θ | p ∈ A θ})
    {h : ι → ℂ → ℝ} (hh : ∀ p ∈ U, ContinuousOn (h p) (Metric.ball 0 1)) :
    ∫ θ, ∑ p ∈ A θ, h p (chainPt n (m + 1) θ) ∂chainMeasure n =
      ∫ θ, ∑ p ∈ A θ, stepAvg m (h p) (chainPt n m θ) ∂chainMeasure n := by
  have hA' : ∀ p ∈ U, MeasurableSet {θ | p ∈ A θ} := fun p hp =>
    chainFiltration.le m _ (hA p hp)
  rw [integral_sum_mem hAU hA' fun p hp =>
      integrable_comp_chainPt (Nat.succ_le_of_lt hm) (hh p hp),
    integral_sum_mem hAU hA' fun p hp => integrable_stepAvg_chainPt hm (hh p hp)]
  exact Finset.sum_congr rfl fun p hp => setIntegral_chainPt_succ hm (hh p hp) (hA p hp)

end Sums

end StrongCarleson
