module

public import StrongCarleson.NarrowCountObs
public import StrongCarleson.NarrowCountCut
public import StrongCarleson.NarrowCountChain
public import StrongCarleson.SelectionMartingale
public import StrongCarleson.PackingTriple

/-!
# Counting the active pairs in Lemma 10.2

Section 10.2 of the manuscript, the paragraphs "Restricting the data" and "Selecting active
cuts" in the proof of Lemma 10.2. On a tree as in (10.1) with `δ = 2^{-10}` let every listed
pair `(b, J)` be active (`NarrowActive α σ l b J`), with separation `θ`. With the gain
`a = obsGain l σ` of (10.3) and the data restricted to `{H_N ≥ a/4}`, Lemma 6.4 (II) applies
with `κ = a/8`, `d = 0`, `λ = θ`, `η = (1 + 2π)^{-2}` and `n_* = n₁`, provided
`e^{-k} e^{2ϱ₀} σ² ≤ a/8` (condition (10.4)):

`∫ #𝓛 dm ≤ (1 + 2π)² · 2 (1 + 12k/θ) · (a/4)^{1-p} E_p / (a/8)` (`narrow_active_count`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric

open scoped ENNReal

namespace StrongCarleson

variable {α : ℕ → ℂ} {N : ℕ}

/-- The set `{H_N ≥ a/4}` to which the boundary data are restricted. -/
def highSet (α : ℕ → ℂ) (N : ℕ) (a : ℝ) : Set UnitAddCircle := {x | a / 4 ≤ height α N x}

theorem measurableSet_highSet (hα : ∀ j, ‖α j‖ < 1) (N : ℕ) (a : ℝ) :
    MeasurableSet (highSet α N a) :=
  measurableSet_le measurable_const (continuous_height fun j _ => hα j).measurable

/-- Harnack's inequality (5.3) on a lifted arc: `g ≤ e^{2ϱ₀} g(z_J)` on `Γ_J`. -/
theorem gfun_le_exp_mul_of_mem_cone (hα : ∀ j, ‖α j‖ < 1) (N : ℕ) {J : Arc} {z : ℂ}
    (hz : z ∈ J.cone) : gfun α N z ≤ Real.exp (2 * rho0) * gfun α N J.center := by
  have hz1 := Arc.norm_lt_one_of_mem_cone hz
  have hJ1 := J.norm_center_lt_one
  have h1 := poissonInt_le_exp_mul hz1 hJ1 (φ := fun x => gfun α N (circ x))
    (Filter.Eventually.of_forall fun x => gfun_circ_nonneg hα N x)
  rw [poissonInt_gfun hα N hz1, poissonInt_gfun hα N hJ1] at h1
  have h2 : hdist z J.center ≤ rho0 := by
    rw [hdist_comm]
    exact Arc.hdist_center_le_of_mem_cone hz
  have h3 : Real.exp (2 * hdist z J.center) ≤ Real.exp (2 * rho0) :=
    Real.exp_le_exp.2 (by linarith)
  exact h1.trans (mul_le_mul_of_nonneg_right h3 (gfun_nonneg hα N hJ1.le))

/-- From `η X ≤ B` to `X ≤ η⁻¹ B` in `ℝ≥0∞`. -/
theorem le_ofReal_inv_mul_of_ofReal_mul_le {η B : ℝ} (hη : 0 < η) {X : ℝ≥0∞}
    (h : ENNReal.ofReal η * X ≤ ENNReal.ofReal B) : X ≤ ENNReal.ofReal (η⁻¹ * B) := by
  have h1 : ENNReal.ofReal η⁻¹ * ENNReal.ofReal η = 1 := by
    rw [← ENNReal.ofReal_mul (inv_pos.2 hη).le, inv_mul_cancel₀ hη.ne', ENNReal.ofReal_one]
  calc X = ENNReal.ofReal η⁻¹ * (ENNReal.ofReal η * X) := by rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal η⁻¹ * ENNReal.ofReal B := by gcongr
    _ = ENNReal.ofReal (η⁻¹ * B) := (ENNReal.ofReal_mul (inv_pos.2 hη).le).symm

section

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- The hypotheses of Lemma 6.4 (II) at a candidate: on the observed arc `J ∈ 𝒯` with an
active cut `b`, at every point of `Γ_J`, the triple of the data restricted to `{H_N ≥ a/4}`
satisfies `e^{-k} 𝗀 ≤ a/8` and both conditional gains are at least `a/4`. -/
theorem narrow_candidate {σ : ℝ} (hσ : 0 < σ) {𝒯 : Finset Arc}
    (h𝒯 : CappedTree α N ((2⁻¹ : ℝ) ^ 10) σ 𝒯) {l k b : ℕ} {J : Arc} (hb : b ≤ N)
    (hJ : J ∈ 𝒯) (hact : NarrowActive α σ l b J)
    (hsmall : Real.exp (-(k : ℝ)) * (Real.exp (2 * rho0) * σ ^ 2) ≤ obsGain l σ / 8)
    {z : ℂ} (hz : z ∈ J.cone) :
    let V := Ucut α N (highSet α N (obsGain l σ)) (measurableSet_highSet hα N _)
    Real.exp (-(k : ℝ)) * gV V z ≤ obsGain l σ / 8 ∧
      2 * (obsGain l σ / 8) ≤ fV α V b z - stepAvg J.gen (fV α V b) z ∧
      2 * (obsGain l σ / 8) ≤ stepAvg J.gen (tV α V b) z - tV α V b z := by
  intro V
  have ha := obsGain_pos l hσ
  have hB := measurableSet_highSet hα N (obsGain l σ)
  have hz1 := Arc.norm_lt_one_of_mem_cone hz
  have hzn : ‖z‖ = 1 - ((2 : ℝ) ^ J.gen)⁻¹ := Arc.norm_of_mem_cone hz
  have hzr := norm_lt_next_of_eq hzn
  have hr := next_radius_lt_one J.gen
  have hU : J.anc l ∈ 𝒯 := h𝒯.anc J hJ _ (J.le_anc l)
  have hDJ : Dmis α N b J.center ≤ (2⁻¹ : ℝ) ^ 10 * σ :=
    (Dmis_le_Gfun hα hb J.norm_center_lt_one).trans (h𝒯.G_le J hJ)
  have hDU : Dmis α N b (J.anc l).center ≤ (2⁻¹ : ℝ) ^ 10 * σ :=
    (Dmis_le_Gfun hα hb (J.anc l).norm_center_lt_one).trans (h𝒯.G_le _ hU)
  have hout : ∀ x ∉ highSet α N (obsGain l σ), height α N x ≤ obsGain l σ / 4 :=
    fun x hx => (not_le.1 hx).le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : gV V z ≤ Real.exp (2 * rho0) * σ ^ 2 :=
      (gV_Ucut_le hα N hB hz1).trans ((gfun_le_exp_mul_of_mem_cone hα N hz).trans
        (mul_le_mul_of_nonneg_left (h𝒯.g_le J hJ) (Real.exp_pos _).le))
    exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hsmall
  · have h1 := gainF_Ucut_ge hα hB (by positivity) hout hb hr hzr
      (hact.gain_fwd hα hσ.le hz)
    have h2 : fV α V b z - stepAvg J.gen (fV α V b) z =
        gainF α V b (1 - ((2 : ℝ) ^ (J.gen + 1))⁻¹) z := rfl
    rw [h2]
    linarith
  · have h1 := gainT_Ucut_ge hα hB (by positivity) hout hb hr hzr
      (hact.gain_bwd hα hb hσ.le hDU hDJ hz)
    have h2 : stepAvg J.gen (tV α V b) z - tV α V b z =
        gainT α V b (1 - ((2 : ℝ) ^ (J.gen + 1))⁻¹) z := rfl
    rw [h2]
    linarith

/-- Lemma 10.2, the count of the active pairs: on a tree as in (10.1) with `δ = 2^{-10}`, if
every listed pair is active, the pairs are `θ`-separated and (10.4) holds for the integer
`k ≥ 1`, then Lemma 6.4 (II) bounds the integrated number of listed pairs. -/
theorem narrow_active_count {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) {𝒯 : Finset Arc}
    (h𝒯 : CappedTree α N ((2⁻¹ : ℝ) ^ 10) σ 𝒯) {n₁ : ℕ}
    {𝓐 : UnitAddCircle → Finset (ℕ × Arc)} (h𝓐 : BranchLists N n₁ 𝓐) {l k : ℕ} (hk : 1 ≤ k)
    (hact : ∀ x, ∀ q ∈ 𝓐 x, q.2 ∈ 𝒯 ∧ NarrowActive α σ l q.1 q.2)
    (hsep : Separated θ 𝓐)
    (hsmall : Real.exp (-(k : ℝ)) * (Real.exp (2 * rho0) * σ ^ 2) ≤ obsGain l σ / 8)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ x, ((𝓐 x).card : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (chainConst⁻¹ * (2 * (1 + 12 * k / θ) *
        ((obsGain l σ / 4) ^ (1 - p) * Ep p α N / (obsGain l σ / 8)))) := by
  have ha := obsGain_pos l hσ
  have hB := measurableSet_highSet hα N (obsGain l σ)
  set V := Ucut α N (highSet α N (obsGain l σ)) hB with hV
  let P : ℕ → Arc → Prop := fun b J => J ∈ 𝒯 ∧ NarrowActive α σ l b J
  have hP : ∀ x, ∀ q ∈ 𝓐 x, P q.1 q.2 ∧ 1 ≤ q.2.gen := fun x q hq =>
    ⟨hact x q hq, (hact x q hq).2.one_le_gen hσ⟩
  have hII : ∀ n ≤ n₁, ∀ ϑ : ℕ → ℝ, ∀ j ∈ arcCand N n₁ P n ϑ,
      Real.exp (-(k : ℝ)) * gV V (chainPt (n₁ + 1) n ϑ) ≤ obsGain l σ / 8 ∧
      2 * (obsGain l σ / 8) ≤ fV α V j (chainPt (n₁ + 1) n ϑ) -
        stepAvg n (fV α V j) (chainPt (n₁ + 1) n ϑ) ∧
      2 * (obsGain l σ / 8) ≤ stepAvg n (tV α V j) (chainPt (n₁ + 1) n ϑ) -
        tV α V j (chainPt (n₁ + 1) n ϑ) := by
    intro n _ ϑ j hj
    obtain ⟨hn, hjN, hJ, hactj⟩ := mem_arcCand.1 hj
    have hz : chainPt (n₁ + 1) n ϑ ∈ (arcOf n (chainDir n ϑ)).cone :=
      (chainPt_mem_cone_iff (J := arcOf n (chainDir n ϑ)) hn.1 (hn.2.trans (Nat.le_succ _))
        ϑ).2 (mem_arcOf_set n _)
    exact narrow_candidate hα hσ h𝒯 hjN hJ hactj hsmall hz
  have hsel := selection_caseII (packingTriple_fV α V N) hk (by positivity : 0 < obsGain l σ / 8)
    n₁ (arcCand N n₁ P) (arcCand_subset N n₁ P)
    (fun n _ j => measurableSet_mem_arcCand N n₁ P n j) hII 0 chainConst_pos hθ (narrowGenList 𝓐)
    (measurableSet_mem_narrowGenList h𝓐) (narrowGenList_bounds h𝓐)
    (chainConst_mul_measure_narrowGenList_le h𝓐 hP) (narrowGenList_separated hsep)
  simp only [card_narrowGenList h𝓐] at hsel
  refine (le_ofReal_inv_mul_of_ofReal_mul_le chainConst_pos hsel).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hg0 : gV V 0 ≤ (obsGain l σ / 4) ^ (1 - p) * Ep p α N :=
    gV_Ucut_zero_le hα hB (by positivity) (fun x hx => hx) hp
  have hkθ : (0 : ℝ) ≤ 2 * (1 + 12 * k / θ) := by positivity
  gcongr
  exact inv_nonneg.2 chainConst_pos.le

end

end StrongCarleson
