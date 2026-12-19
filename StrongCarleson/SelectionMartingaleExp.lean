module

public import StrongCarleson.SelectionMartingaleStep
public import StrongCarleson.SelectionMartingaleMeas

/-!
# The selection lemma: the expected number of selections

Lemma 6.4 of the manuscript, paragraph "Expected number of selections". Run the selection
process along the Poisson chain of depth `nstar + 1` with the candidate sets `cand n θ`.
`selPotAt … n θ` is the compensated sum `Φ⁻_n` just before the step `n`, evaluated at `Z_n`, and
`selCount … n θ` is the number `M_n` of the cuts selected at the step `n`.

If the one-step inequality `Φ⁻_n + κ M_n ≤ ∑ p ∈ S_{n+1}, stepAvg n h_p (Z_n)` holds on every
path for `n ≤ nstar` (it is proved in `SelectionMartingaleStep` under each of the hypotheses (I)
and (II)), then `E Φ⁻_{n+1} ≥ E Φ⁻_n + κ E M_n`, and since `Φ⁻_0 = 0` and
`Φ⁻_{nstar+1} ≤ g(Z_{nstar+1})`,

`κ * E ∑ n ≤ nstar, M_n ≤ g 0` (`mul_integral_sum_selCount_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric

namespace StrongCarleson

variable {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {k nstar n : ℕ} {II : Bool}
  {cand : ℕ → (ℕ → ℝ) → Finset ℕ}

/-- The compensated sum `Φ⁻_n` along the chain of depth `nstar + 1`: the sum over the state
before the step `n`, evaluated at `Z_n`. -/
def selPotAt (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (II : Bool) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (n : ℕ) (θ : ℕ → ℝ) : ℝ :=
  selPot f t g k (selState k II (fun i => cand i θ) n) (chainPt (nstar + 1) n θ)

/-- The number `M_n` of the cuts selected at the step `n` on the path `θ`. -/
def selCount (k : ℕ) (II : Bool) (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (n : ℕ) (θ : ℕ → ℝ) : ℝ :=
  ((selSel k II (fun i => cand i θ) n).card : ℝ)

theorem selCount_nonneg (k : ℕ) (II : Bool) (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (n : ℕ)
    (θ : ℕ → ℝ) : 0 ≤ selCount k II cand n θ :=
  Nat.cast_nonneg _

/-- `|Z_m| = 1 - 2^{-m}` for all `0 ≤ m ≤ n`, including the root. -/
theorem norm_chainPt_eq {n m : ℕ} (hm : m ≤ n) (θ : ℕ → ℝ) :
    ‖chainPt n m θ‖ = 1 - ((2 : ℝ) ^ m)⁻¹ := by
  cases m with
  | zero => simp
  | succ m => exact norm_chainPt (Nat.succ_le_succ (Nat.zero_le m)) hm θ

theorem selState_subset_product (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1)) (θ : ℕ → ℝ) :
    selState k II (fun i => cand i θ) n ⊆ Finset.range (N + 1) ×ˢ Finset.range (N + 1) := by
  intro p hp
  obtain ⟨h1, h2⟩ := selState_le_N (fun i => hcN i θ) hp
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

theorem continuousOn_selTerm_of_mem (hT : PackingTriple N f t g) (k : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1)) :
    ContinuousOn (selTerm f t g k p) (ball 0 1) := by
  obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
  exact continuousOn_selTerm hT k (Nat.lt_succ_iff.mp (Finset.mem_range.mp h1))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp h2))

/-- The compensated sum at each of the points `Z_0, …, Z_{nstar+1}` is integrable. -/
theorem integrable_selPotAt (hT : PackingTriple N f t g)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hn : n ≤ nstar + 1) :
    Integrable (selPotAt f t g k II nstar cand n) (chainMeasure (nstar + 1)) :=
  integrable_sum_mem (F := fun p θ => selTerm f t g k p (chainPt (nstar + 1) n θ))
    (selState_subset_product hcN)
    (fun p _ => measurableSet_mem_selState chainFiltration hcm hn p)
    fun _ hp => integrable_comp_chainPt hn (continuousOn_selTerm_of_mem hT k hp)

/-- The number of selections at a step `n ≤ nstar` is integrable. -/
theorem integrable_selCount (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hn : n ≤ nstar) : Integrable (selCount k II cand n) (chainMeasure (nstar + 1)) := by
  have h := integrable_sum_mem (μ := chainMeasure (nstar + 1)) (U := Finset.range (N + 1))
    (A := fun θ => selSel k II (fun i => cand i θ) n) (F := fun _ _ => (1 : ℝ))
    (fun θ => (selSel_subset k II _ n).trans (hcN n θ))
    (fun σ _ => chainFiltration.le n _ (measurableSet_mem_selSel chainFiltration hcm hn σ))
    fun _ _ => integrable_const 1
  refine h.congr (Filter.Eventually.of_forall fun θ => ?_)
  simp [selCount]

/-- The number of all selections along the chain is integrable. -/
theorem integrable_sum_selCount (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) :
    Integrable (fun θ => ∑ n ∈ Finset.range (nstar + 1), selCount k II cand n θ)
      (chainMeasure (nstar + 1)) :=
  integrable_finsetSum _ fun _ hn =>
    integrable_selCount hcN hcm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

/-- The one-step inequality of the selection process on every path of the chain, the common
form of the hypotheses (I) and (II). -/
def SelStep (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) (k : ℕ) (II : Bool) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ) (κ : ℝ) : Prop :=
  ∀ n ≤ nstar, ∀ θ, selPotAt f t g k II nstar cand n θ + κ * selCount k II cand n θ ≤
    ∑ p ∈ selState k II (fun i => cand i θ) (n + 1),
      stepAvg n (selTerm f t g k p) (chainPt (nstar + 1) n θ)

/-- `E Φ⁻_{n+1} ≥ E Φ⁻_n + κ E M_n` for `n ≤ nstar`. -/
theorem integral_selPotAt_add_le (hT : PackingTriple N f t g)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {κ : ℝ}
    (hstep : SelStep f t g k II nstar cand κ) (hn : n ≤ nstar) :
    ∫ θ, selPotAt f t g k II nstar cand n θ ∂chainMeasure (nstar + 1) +
        κ * ∫ θ, selCount k II cand n θ ∂chainMeasure (nstar + 1) ≤
      ∫ θ, selPotAt f t g k II nstar cand (n + 1) θ ∂chainMeasure (nstar + 1) := by
  have hΦ := integrable_selPotAt (k := k) (II := II) hT hcN hcm (Nat.le_succ_of_le hn)
  have hM := integrable_selCount (k := k) (II := II) hcN hcm hn
  have hA : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
      MeasurableSet[chainFiltration n] {θ | p ∈ selState k II (fun i => cand i θ) (n + 1)} :=
    fun p _ => measurableSet_mem_selState_succ chainFiltration hcm hn p
  have e := integral_sum_chainPt_succ (n := nstar + 1) (m := n) (Nat.lt_succ_of_le hn)
    (A := fun θ => selState k II (fun i => cand i θ) (n + 1)) (selState_subset_product hcN) hA
    (h := selTerm f t g k) fun p hp => continuousOn_selTerm_of_mem hT k hp
  have hR : Integrable (fun θ => ∑ p ∈ selState k II (fun i => cand i θ) (n + 1),
      stepAvg n (selTerm f t g k p) (chainPt (nstar + 1) n θ)) (chainMeasure (nstar + 1)) :=
    integrable_sum_mem (F := fun p θ => stepAvg n (selTerm f t g k p) (chainPt (nstar + 1) n θ))
      (selState_subset_product hcN) (fun p hp => chainFiltration.le n _ (hA p hp))
      fun p hp => integrable_stepAvg_chainPt (Nat.lt_succ_of_le hn)
        (continuousOn_selTerm_of_mem hT k hp)
  calc ∫ θ, selPotAt f t g k II nstar cand n θ ∂chainMeasure (nstar + 1) +
        κ * ∫ θ, selCount k II cand n θ ∂chainMeasure (nstar + 1)
      = ∫ θ, (selPotAt f t g k II nstar cand n θ + κ * selCount k II cand n θ)
          ∂chainMeasure (nstar + 1) := by
        rw [integral_add hΦ (hM.const_mul κ), integral_const_mul]
    _ ≤ ∫ θ, ∑ p ∈ selState k II (fun i => cand i θ) (n + 1),
          stepAvg n (selTerm f t g k p) (chainPt (nstar + 1) n θ) ∂chainMeasure (nstar + 1) :=
        integral_mono (hΦ.add (hM.const_mul κ)) hR (hstep n hn)
    _ = ∫ θ, selPotAt f t g k II nstar cand (n + 1) θ ∂chainMeasure (nstar + 1) := e.symm

/-- Telescoping: `κ ∑ n < m, E M_n ≤ E Φ⁻_m` for `m ≤ nstar + 1`. -/
theorem mul_sum_integral_selCount_le (hT : PackingTriple N f t g)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {κ : ℝ}
    (hstep : SelStep f t g k II nstar cand κ) :
    ∀ m ≤ nstar + 1,
      κ * ∑ n ∈ Finset.range m, ∫ θ, selCount k II cand n θ ∂chainMeasure (nstar + 1) ≤
        ∫ θ, selPotAt f t g k II nstar cand m θ ∂chainMeasure (nstar + 1)
  | 0, _ => by simp [selPotAt]
  | m + 1, hm => by
    have h1 := mul_sum_integral_selCount_le hT hcN hcm hstep m (Nat.le_of_succ_le hm)
    have h2 := integral_selPotAt_add_le hT hcN hcm hstep (Nat.le_of_succ_le_succ hm)
    rw [Finset.sum_range_succ, mul_add]
    linarith

/-- `E Φ⁻_{nstar+1} ≤ g(0)`: the compensated sum is at most `g(Z_n)`, and `g` is harmonic. -/
theorem integral_selPotAt_le (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) :
    ∫ θ, selPotAt f t g k II nstar cand (nstar + 1) θ ∂chainMeasure (nstar + 1) ≤ g 0 := by
  have hg : ∫ θ, g (chainPt (nstar + 1) (nstar + 1) θ) ∂chainMeasure (nstar + 1) = g 0 :=
    integral_chainPt_of_mean le_rfl hT.cont_g fun r hr0 hr1 => by
      rw [← circleAverage_poissonKernel_zero_smul g hr0.ne']
      exact hT.g_mean r 0 hr1 (by simpa using hr0)
  rw [← hg]
  exact integral_mono (integrable_selPotAt hT hcN hcm le_rfl)
    (integrable_comp_chainPt le_rfl hT.cont_g)
    fun θ => selPot_selState_le hT hk (fun i => hcN i θ) (norm_chainPt_eq le_rfl θ)

/-- **The expected number of selections.** `κ E ∑ n ≤ nstar, M_n ≤ g(0)`. -/
theorem mul_integral_sum_selCount_le (hT : PackingTriple N f t g) (hk : 1 ≤ k)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ}) {κ : ℝ}
    (hstep : SelStep f t g k II nstar cand κ) :
    κ * ∫ θ, ∑ n ∈ Finset.range (nstar + 1), selCount k II cand n θ
      ∂chainMeasure (nstar + 1) ≤ g 0 := by
  rw [integral_finsetSum _ fun n hn =>
    integrable_selCount hcN hcm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  exact (mul_sum_integral_selCount_le hT hcN hcm hstep (nstar + 1) le_rfl).trans
    (integral_selPotAt_le hT hk hcN hcm)

end StrongCarleson
