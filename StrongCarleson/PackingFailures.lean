module

public import StrongCarleson.PackingFailuresObs
public import StrongCarleson.SelectionMartingale
public import StrongCarleson.TreeCount

/-!
# Packing of failures

Lemma 6.6 of the manuscript (Section 6.4): `packingFailures`, the interface `PackingFailures ϱ C`
of `StrongCarleson.CountDefs` with the absolute constant `K = 4` and `C = 32 / c_ϱ`.

Step 3 of the proof. The packing triple is the triple of Lemma 6.2 for the truncated data
`𝟙_𝖡𝖽 𝖴_0|_𝕋` (`Ucut`); the candidates at the step `i` are the cuts `j ≤ N` with
`𝒟♭_j(Z_i) ≥ q/16` (`failCand`); the lists of pairs (cut, generation) are the images of the
lists of pairs (cut, arc) (`genList`). Hypothesis (I) of Lemma 6.4 holds with `κ = q/32`, the
observation hypothesis is estimate (6.10) (`ofReal_mul_measure_le_chainMeasure`), and
`selection_caseI` gives (6.8).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric
open scoped ENNReal

namespace StrongCarleson

/-! ### The constant `K = 4` -/

/-- `e^{-k} Ξ² ≤ 1/32` for `k ≥ 4 (1 + log Ξ)` and `Ξ ≥ 64`. -/
theorem exp_neg_mul_sq_le {Ξ k : ℝ} (hΞ : 64 ≤ Ξ) (hk : 4 * (1 + Real.log Ξ) ≤ k) :
    Real.exp (-k) * Ξ ^ 2 ≤ 1 / 32 := by
  have hΞ0 : 0 < Ξ := by linarith
  have h4 : Real.exp (4 * Real.log Ξ) = Ξ ^ 4 := by
    rw [show (4 : ℝ) * Real.log Ξ = ((4 : ℕ) : ℝ) * Real.log Ξ by norm_num,
      Real.exp_natCast_mul, Real.exp_log hΞ0]
  have h1 : Real.exp (-k) ≤ (Ξ ^ 4)⁻¹ := by
    rw [← h4, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : (Ξ ^ 4)⁻¹ * Ξ ^ 2 = (Ξ ^ 2)⁻¹ := by
    field_simp
  have h3 : (Ξ ^ 2)⁻¹ ≤ 1 / 32 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  calc Real.exp (-k) * Ξ ^ 2 ≤ (Ξ ^ 4)⁻¹ * Ξ ^ 2 := by gcongr
    _ = (Ξ ^ 2)⁻¹ := h2
    _ ≤ 1 / 32 := h3

/-! ### The candidates -/

/-- The candidates of Step 3 of Lemma 6.6 at the step `i` of the chain of depth `nstar + 1`: the
cuts `j ≤ N` with `𝒟♭_j(Z_i) ≥ q/16`. -/
def failCand (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (nstar i : ℕ) (θ : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun j => q / 16 ≤ Dflat α N ϱ q T j (chainPt (nstar + 1) i θ)

theorem mem_failCand {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} {nstar i j : ℕ} {θ : ℕ → ℝ} :
    j ∈ failCand α N ϱ q T nstar i θ ↔
      j ≤ N ∧ q / 16 ≤ Dflat α N ϱ q T j (chainPt (nstar + 1) i θ) := by
  simp [failCand]

theorem failCand_subset (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (nstar i : ℕ) (θ : ℕ → ℝ) :
    failCand α N ϱ q T nstar i θ ⊆ Finset.range (N + 1) :=
  Finset.filter_subset _ _

/-- The candidates at the step `i` are known at the step `i`. -/
theorem measurableSet_mem_failCand (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) {nstar i : ℕ}
    (hi : i ≤ nstar + 1) (j : ℕ) :
    MeasurableSet[chainFiltration i] {θ | j ∈ failCand α N ϱ q T nstar i θ} := by
  by_cases hj : j ≤ N
  · have hopen : IsOpen (ball (0 : ℂ) 1 ∩ Dflat α N ϱ q T j ⁻¹' Set.Iio (q / 16)) :=
      (continuousOn_Dflat α N ϱ q T j).isOpen_inter_preimage isOpen_ball isOpen_Iio
    have hW : MeasurableSet
        (ball (0 : ℂ) 1 \ (ball (0 : ℂ) 1 ∩ Dflat α N ϱ q T j ⁻¹' Set.Iio (q / 16))) :=
      measurableSet_ball.diff hopen.measurableSet
    have he : {θ | j ∈ failCand α N ϱ q T nstar i θ} = chainPt (nstar + 1) i ⁻¹'
        (ball (0 : ℂ) 1 \ (ball (0 : ℂ) 1 ∩ Dflat α N ϱ q T j ⁻¹' Set.Iio (q / 16))) := by
      ext θ
      have hz : chainPt (nstar + 1) i θ ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 (norm_chainPt_lt_one hi θ)
      simp [mem_failCand, hj, hz]
    rw [he]
    exact measurable_chainPt_chainFiltration (nstar + 1) le_rfl hW
  · have he : {θ | j ∈ failCand α N ϱ q T nstar i θ} = ∅ := by
      ext θ
      simp [mem_failCand, hj]
    rw [he]
    exact @MeasurableSet.empty _ (chainFiltration i)

/-- Hypothesis (I) of Lemma 6.4 with `κ = q/32` for the truncated data. -/
theorem failCand_caseI {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} (hα : ∀ j, ‖α j‖ < 1) (hϱ : 0 ≤ ϱ)
    (hq : 0 < q) (hqT : q ≤ T) {k : ℕ} (hk : 4 * (1 + Real.log (Xi ϱ q T)) ≤ k) {nstar i : ℕ}
    (hi : i ≤ nstar + 1) (θ : ℕ → ℝ) {j : ℕ} (hj : j ∈ failCand α N ϱ q T nstar i θ) :
    q / 32 ≤ tV α (Ucut α N (band α N ϱ q T) (measurableSet_band_of_norm_lt hα)) j
        (chainPt (nstar + 1) i θ) -
      fV α (Ucut α N (band α N ϱ q T) (measurableSet_band_of_norm_lt hα)) j
        (chainPt (nstar + 1) i θ) -
      Real.exp (-(k : ℝ)) *
        gV (Ucut α N (band α N ϱ q T) (measurableSet_band_of_norm_lt hα))
          (chainPt (nstar + 1) i θ) := by
  have hB : MeasurableSet (band α N ϱ q T) := measurableSet_band_of_norm_lt hα
  have hz : ‖chainPt (nstar + 1) i θ‖ < 1 := norm_chainPt_lt_one hi θ
  obtain ⟨hjN, hD⟩ := mem_failCand.1 hj
  have hΞ := Xi_ge hϱ hq hqT
  have hg : gV (Ucut α N (band α N ϱ q T) hB) (chainPt (nstar + 1) i θ) ≤
      Xi ϱ q T ^ 2 * q := by
    rw [gV_Ucut hα N hB]
    refine poissonInt_le_const hz
      ((integrable_of_continuous (continuous_height (n := N) fun j _ => hα j)).indicator hB)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ band α N ϱ q T
    · rw [Set.indicator_of_mem hx]
      exact hx.2
    · rw [Set.indicator_of_notMem hx]
      positivity
  have he := exp_neg_mul_sq_le hΞ hk
  have h1 : Real.exp (-(k : ℝ)) *
      gV (Ucut α N (band α N ϱ q T) hB) (chainPt (nstar + 1) i θ) ≤ q / 32 :=
    calc Real.exp (-(k : ℝ)) * gV (Ucut α N (band α N ϱ q T) hB) (chainPt (nstar + 1) i θ)
        ≤ Real.exp (-(k : ℝ)) * (Xi ϱ q T ^ 2 * q) :=
          mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
      _ = Real.exp (-(k : ℝ)) * Xi ϱ q T ^ 2 * q := by ring
      _ ≤ 1 / 32 * q := mul_le_mul_of_nonneg_right he hq.le
      _ = q / 32 := by ring
  rw [tV_sub_fV_Ucut hα hjN hB hz]
  have hD' : q / 16 ≤ ‖poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x))
      (chainPt (nstar + 1) i θ)‖ ^ 2 := hD
  linarith

/-! ### Lists of pairs (cut, generation) -/

/-- The list of pairs (cut, generation) of a list of pairs (cut, arc). -/
def genList (𝓛 : UnitAddCircle → Finset (ℕ × Arc)) (x : UnitAddCircle) : Finset (ℕ × ℕ) :=
  (𝓛 x).image fun p => (p.1, p.2.gen)

section

variable {N n₁ : ℕ} {𝓛 : UnitAddCircle → Finset (ℕ × Arc)} (hBL : BranchLists N n₁ 𝓛)
include hBL

theorem mem_genList {x : UnitAddCircle} {p : ℕ × ℕ} :
    p ∈ genList 𝓛 x ↔ (p.1, arcOf p.2 x) ∈ 𝓛 x := by
  constructor
  · intro h
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 h
    have := Arc.eq_arcOf_of_mem (hBL.mem x P hP).1
    rw [← this]
    exact hP
  · intro h
    exact Finset.mem_image.2 ⟨_, h, rfl⟩

theorem card_genList (x : UnitAddCircle) : (genList 𝓛 x).card = (𝓛 x).card := by
  refine Finset.card_image_of_injOn fun P hP P' hP' h => ?_
  obtain ⟨h1, h2⟩ := Prod.mk.inj (h : (P.1, P.2.gen) = (P'.1, P'.2.gen))
  have e := Arc.eq_arcOf_of_mem (hBL.mem x P hP).1
  have e' := Arc.eq_arcOf_of_mem (hBL.mem x P' hP').1
  exact Prod.ext h1 (by rw [e, e', h2])

theorem measurableSet_mem_genList (p : ℕ × ℕ) : MeasurableSet {x | p ∈ genList 𝓛 x} := by
  have h : Measurable fun x => p ∈ genList 𝓛 x :=
    measurable_of_arcOf_const (n := n₁) fun x y hxy => by
      simp only [genList, hBL.const x y hxy]
  exact measurableSet_setOfPred.2 h

theorem genList_bounds {d : ℕ} (x : UnitAddCircle) {p : ℕ × ℕ} (hp : p ∈ genList 𝓛 x) :
    p.1 ≤ N ∧ p.2 + d ≤ n₁ + d := by
  have h := hBL.mem x _ ((mem_genList hBL).1 hp)
  exact ⟨h.2.2, Nat.add_le_add_right h.2.1 d⟩

theorem genList_sep {d k : ℕ} (hsep : Separated (12 * 2 ^ d * k) 𝓛) (x : UnitAddCircle)
    {p : ℕ × ℕ} (hp : p ∈ genList 𝓛 x) {p' : ℕ × ℕ} (hp' : p' ∈ genList 𝓛 x) (hne : p ≠ p') :
    12 * (k : ℝ) * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1| := by
  have h := hsep x _ ((mem_genList hBL).1 hp) _ ((mem_genList hBL).1 hp') (by
    intro e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    have h3 : p.2 = p'.2 := congrArg Arc.gen h2
    exact hne (Prod.ext h1 h3))
  simp only [arcOf_gen] at h
  calc 12 * (k : ℝ) * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2)
      = 12 * 2 ^ d * k * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) := by ring
    _ < _ := h

end

/-! ### Lemma 6.6 -/

/-- The observation hypothesis of Lemma 6.4 for the lists of failures, from (6.10). -/
theorem failCand_obs {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} (hα : ∀ j, ‖α j‖ < 1) (hϱ : 0 ≤ ϱ)
    (hq : 0 < q) (hqT : q ≤ T) {n₁ : ℕ} {𝓛 : UnitAddCircle → Finset (ℕ × Arc)}
    (hBL : BranchLists N n₁ 𝓛)
    (hfail : ∀ x, ∀ p ∈ 𝓛 x, Gfun α N p.2.center ≤ T ∧ ¬Passes α N ϱ q p.1 p.2)
    (p : ℕ × ℕ) :
    ENNReal.ofReal (cRho ϱ / Xi ϱ q T) * mT {x | p ∈ genList 𝓛 x} ≤
      chainMeasure (n₁ + dRho ϱ + 1) {θ | p ∈ genList 𝓛 (chainEnd (n₁ + dRho ϱ + 1) θ) ∧
        p.1 ∈ failCand α N ϱ q T (n₁ + dRho ϱ) (p.2 + dRho ϱ) θ} := by
  rcases Set.eq_empty_or_nonempty {x | p ∈ genList 𝓛 x} with he | ⟨x₀, hx₀⟩
  · rw [he]
    simp
  · have hb := genList_bounds hBL (d := dRho ϱ) x₀ hx₀
    have h1 := ofReal_mul_measure_le_chainMeasure hα hϱ hq hqT hb.1 (ν := p.2)
      (nstar := n₁ + dRho ϱ) hb.2 (measurableSet_mem_genList hBL p) fun x hx =>
        ⟨arcOf p.2 x, arcOf_gen p.2 x, mem_arcOf_set p.2 x,
          hfail x (p.1, arcOf p.2 x) ((mem_genList hBL).1 hx)⟩
    refine h1.trans (measure_mono ?_)
    intro θ hθ
    exact ⟨hθ.1, mem_failCand.2 ⟨hb.1, hθ.2⟩⟩

/-- Lemma 6.6 with the constants `K = 4` and `C = 32 / c_ϱ`. -/
theorem packingFailures_cRho {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : PackingFailures ϱ (32 / cRho ϱ) := by
  intro α N hα q T hq hqT k hk n₁ 𝓛 hBL hfail hsep
  have hB : MeasurableSet (band α N ϱ q T) := measurableSet_band_of_norm_lt hα
  have hΞ64 := Xi_ge hϱ hq hqT
  have hΞ : 0 < Xi ϱ q T := Xi_pos hϱ hq hqT
  have hc := cRho_pos ϱ
  have hη : 0 < cRho ϱ / Xi ϱ q T := div_pos hc hΞ
  have hk1 : 1 ≤ k := by
    have h0 : 0 ≤ Real.log (Xi ϱ q T) := Real.log_nonneg (by linarith)
    have h4 : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast h4
  have hsel := selection_caseI
    (packingTriple_fV α (Ucut α N (band α N ϱ q T) hB) N) hk1 (κ := q / 32) (by positivity)
    (n₁ + dRho ϱ) (failCand α N ϱ q T (n₁ + dRho ϱ))
    (fun n θ => failCand_subset α N ϱ q T (n₁ + dRho ϱ) n θ)
    (fun n hn j => measurableSet_mem_failCand α N ϱ q T (hn.trans (Nat.le_succ _)) j)
    (fun n hn θ j hj => failCand_caseI hα hϱ hq hqT hk (hn.trans (Nat.le_succ _)) θ hj)
    (dRho ϱ) hη (genList 𝓛) (measurableSet_mem_genList hBL)
    (fun x p hp => genList_bounds hBL x hp) (failCand_obs hα hϱ hq hqT hBL hfail)
    (fun x p hp p' hp' hne => genList_sep hBL hsep x hp hp' hne)
  simp only [card_genList hBL] at hsel
  rw [gV_Ucut_zero hα N hB] at hsel
  set I : ℝ≥0∞ := ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT with hI
  set G : ℝ := ∫ x in band α N ϱ q T, height α N x ∂mT with hG
  have e1 : ENNReal.ofReal (cRho ϱ / Xi ϱ q T)⁻¹ * ENNReal.ofReal (cRho ϱ / Xi ϱ q T) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one]
  have e2 : 32 / cRho ϱ * (Xi ϱ q T / q) * G = (cRho ϱ / Xi ϱ q T)⁻¹ * (G / (q / 32)) := by
    field_simp
  calc I = ENNReal.ofReal (cRho ϱ / Xi ϱ q T)⁻¹ * (ENNReal.ofReal (cRho ϱ / Xi ϱ q T) * I) := by
        rw [← mul_assoc, e1, one_mul]
    _ ≤ ENNReal.ofReal (cRho ϱ / Xi ϱ q T)⁻¹ * ENNReal.ofReal (G / (q / 32)) := by gcongr
    _ = ENNReal.ofReal (32 / cRho ϱ * (Xi ϱ q T / q) * G) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.2 hη.le), e2]

/-- **Lemma 6.6** (packing of failures): for `ϱ ≥ ϱ₀` there is a constant `C_ϱ` such that
(6.8) holds with the absolute constant `K = 4`. -/
theorem packingFailures {ϱ : ℝ} (hϱ : rho0 ≤ ϱ) : ∃ C : ℝ, 0 < C ∧ PackingFailures ϱ C :=
  ⟨32 / cRho ϱ, div_pos (by norm_num) (cRho_pos ϱ),
    packingFailures_cRho (rho0_nonneg.trans hϱ)⟩

end StrongCarleson
