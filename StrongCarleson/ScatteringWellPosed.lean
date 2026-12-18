module

public import StrongCarleson.ScatteringExist

/-!
# Well-posedness of the equation of Section 13

On an interval `S ∋ x₀`, for a potential integrable on every bounded subinterval, the equation
`∂ₓY = 𝒲(x,k) Y`, `Y(x₀) = I` in integral form has exactly one solution on `S`
(`scattering_wellPosed'`). To the right of `x₀` the solution `fwdSol` is glued from the
solutions on the intervals `[x₀, b]`, which agree by uniqueness (Grönwall). To the left of `x₀`
the solution is obtained by reflection.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Interval
open MeasureTheory Set Filter Topology

namespace StrongCarleson

namespace Sec13

open AveragedCuts (IsEvolution)

/-- The solution to the right of `x₀`: the value at `x` of a solution on `[x₀, x]` (the
identity when no solution exists). -/
def fwdSol (F : ℝ → ℂ) (k x₀ : ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  open Classical in
  if h : ∃ G, IsEvolution (scatGen F k) x₀ x G then Classical.choose h x else 1

theorem fwdSol_eq {F : ℝ → ℂ} {k x₀ b : ℝ} (hF : IntervalIntegrable F volume x₀ b)
    {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsEvolution (scatGen F k) x₀ b G) {x : ℝ}
    (hx : x ∈ Icc x₀ b) : fwdSol F k x₀ x = G x := by
  have h : ∃ G, IsEvolution (scatGen F k) x₀ x G := ⟨G, hG.mono hx.2⟩
  have hFx : IntervalIntegrable F volume x₀ x :=
    AveragedCuts.intervalIntegrable_of_le (hx.1.trans hx.2) hF le_rfl hx.1 hx.2
  unfold fwdSol
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).unique (intervalIntegrable_scatGen hFx k) (hG.mono hx.2) x
    ⟨hx.1, le_rfl⟩

/-- `fwdSol` is the solution on every `[x₀, b]` on which the potential is integrable. -/
theorem isEvolution_fwdSol {F : ℝ → ℂ} {k x₀ b : ℝ} (hb : x₀ ≤ b)
    (hF : IntervalIntegrable F volume x₀ b) :
    IsEvolution (scatGen F k) x₀ b (fwdSol F k x₀) := by
  obtain ⟨G, hG⟩ := exists_isEvolution_scatGen hb hF k
  refine ⟨hG.1.congr fun x hx => fwdSol_eq hF hG hx, fun u hu => ?_⟩
  rw [fwdSol_eq hF hG hu, hG.2 u hu]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hu.1] at ht
  simp only [fwdSol_eq hF hG ⟨ht.1, ht.2.trans hu.2⟩]

theorem fwdSol_self (F : ℝ → ℂ) (k x₀ : ℝ) : fwdSol F k x₀ x₀ = 1 :=
  (isEvolution_fwdSol le_rfl IntervalIntegrable.refl).self le_rfl

/-- `fwdSol` solves the equation on the part of `S` to the right of `x₀`. -/
theorem isScattering_fwdSol {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    IsScattering F k x₀ (S ∩ Ici x₀) (fwdSol F k x₀) := by
  refine ⟨fun x hx => ?_, fun x hx => (isEvolution_fwdSol hx.2 (hF x hx.1)).2 x ⟨hx.2, le_rfl⟩⟩
  by_cases hb : ∃ b ∈ S, x < b
  · obtain ⟨b, hbS, hxb⟩ := hb
    have hc := (isEvolution_fwdSol (k := k) (hx.2.trans hxb.le) (hF b hbS)).1 x ⟨hx.2, hxb.le⟩
    refine hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hxb, ?_⟩)
    exact fun y hy => ⟨hy.2.2, hy.1.le⟩
  · have hc := (isEvolution_fwdSol (k := k) hx.2 (hF x hx.1)).1 x ⟨hx.2, le_rfl⟩
    refine hc.mono fun y hy => ⟨hy.2, ?_⟩
    by_contra hxy
    exact hb ⟨y, hy.1, not_le.1 hxy⟩

/-- The solution on an interval around `x₀`. -/
def fullSol (F : ℝ → ℂ) (k x₀ : ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x₀ ≤ x then fwdSol F k x₀ x else fwdSol (fun s => -F (-s)) (-k) (-x₀) (-x)

theorem fullSol_of_le {F : ℝ → ℂ} {k x₀ x : ℝ} (h : x ≤ x₀) :
    fullSol F k x₀ x = fwdSol (fun s => -F (-s)) (-k) (-x₀) (-x) := by
  unfold fullSol
  split_ifs with h'
  · have : x = x₀ := le_antisymm h h'
    rw [this, fwdSol_self, fwdSol_self]
  · rfl

theorem _root_.StrongCarleson.IsScattering.congr {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    {Y Y' : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsScattering F k x₀ S Y) (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hYY : ∀ x ∈ S, Y' x = Y x) : IsScattering F k x₀ S Y' := by
  refine ⟨h.1.congr hYY, fun x hx => ?_⟩
  rw [hYY x hx, h.2 x hx]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  simp only [hYY t (hS.uIcc_subset h₀ hx ht)]

/-- A function continuous on both sides of `x₀` in `S` is continuous on `S`. -/
theorem continuousOn_of_halves {E : Type*} [TopologicalSpace E] {f : ℝ → E} {S : Set ℝ}
    {x₀ : ℝ} (h1 : ContinuousOn f (S ∩ Iic x₀)) (h2 : ContinuousOn f (S ∩ Ici x₀)) :
    ContinuousOn f S := by
  intro x hx
  have hS : S = (S ∩ Iic x₀) ∪ (S ∩ Ici x₀) := by
    ext y; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ici]
    constructor
    · intro hy; rcases le_total y x₀ with h | h
      · exact Or.inl ⟨hy, h⟩
      · exact Or.inr ⟨hy, h⟩
    · rintro (h | h) <;> exact h.1
  rw [hS]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases h : x ≤ x₀
    · exact h1 x ⟨hx, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        h (closure_minimal inter_subset_right isClosed_Iic hc)
  · by_cases h : x₀ ≤ x
    · exact h2 x ⟨hx, h⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        h (closure_minimal inter_subset_right isClosed_Ici hc)

theorem isScattering_of_halves {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h1 : IsScattering F k x₀ (S ∩ Iic x₀) Y)
    (h2 : IsScattering F k x₀ (S ∩ Ici x₀) Y) : IsScattering F k x₀ S Y := by
  refine ⟨continuousOn_of_halves h1.1 h2.1, fun x hx => ?_⟩
  rcases le_total x x₀ with h | h
  · exact h1.2 x ⟨hx, h⟩
  · exact h2.2 x ⟨hx, h⟩

theorem ordConnected_neg_preimage {S : Set ℝ} (hS : S.OrdConnected) :
    (Neg.neg ⁻¹' S).OrdConnected :=
  hS.preimage_anti fun _ _ h => neg_le_neg h

/-- **Existence.** `fullSol` solves the equation on `S`. -/
theorem isScattering_fullSol {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    IsScattering F k x₀ S (fullSol F k x₀) := by
  have hR : IsScattering F k x₀ (S ∩ Ici x₀) (fullSol F k x₀) :=
    (isScattering_fwdSol hF).congr (hS.inter ordConnected_Ici) ⟨h₀, le_rfl⟩
      fun x hx => by simp [fullSol, show x₀ ≤ x from hx.2]
  have hF' : ∀ x ∈ Neg.neg ⁻¹' S, IntervalIntegrable (fun s => -F (-s)) volume (-x₀) x := by
    intro x hx
    have := intervalIntegrable_reflect (hF (-x) hx)
    rwa [neg_neg] at this
  have hL := (isScattering_fwdSol (k := -k) hF').reflect
  have e1 : (fun s => -(fun s => -F (-s)) (-s)) = F := by funext s; simp
  have e2 : Neg.neg ⁻¹' (Neg.neg ⁻¹' S ∩ Ici (-x₀)) = S ∩ Iic x₀ := by
    ext s; simp
  rw [e1, neg_neg, neg_neg, e2] at hL
  exact isScattering_of_halves
    (hL.congr (hS.inter ordConnected_Iic) ⟨h₀, le_rfl⟩ fun x hx => fullSol_of_le hx.2) hR

/-- **Uniqueness.** Two solutions on `S` coincide on `S`. -/
theorem _root_.StrongCarleson.IsScattering.unique {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    (hS : S.OrdConnected) (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x)
    {Y Z : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : IsScattering F k x₀ S Y)
    (hZ : IsScattering F k x₀ S Z) : ∀ x ∈ S, Z x = Y x := by
  -- the case `x₀ ≤ x`, for arbitrary data
  have key : ∀ {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}, S.OrdConnected → x₀ ∈ S →
      (∀ x ∈ S, IntervalIntegrable F volume x₀ x) → ∀ {Y Z : ℝ → Matrix (Fin 2) (Fin 2) ℂ},
      IsScattering F k x₀ S Y → IsScattering F k x₀ S Z → ∀ x ∈ S, x₀ ≤ x → Z x = Y x := by
    intro F k x₀ S hS h₀ hF Y Z hY hZ x hx hle
    have hsub : Icc x₀ x ⊆ S := hS.out h₀ hx
    exact (hZ.isEvolution hsub).unique (intervalIntegrable_scatGen (hF x hx) k)
      (hY.isEvolution hsub) x ⟨hle, le_rfl⟩
  intro x hx
  rcases le_total x₀ x with hle | hle
  · exact key hS h₀ hF hY hZ x hx hle
  · have hF' : ∀ x ∈ Neg.neg ⁻¹' S, IntervalIntegrable (fun s => -F (-s)) volume (-x₀) x := by
      intro x hx
      have := intervalIntegrable_reflect (hF (-x) hx)
      rwa [neg_neg] at this
    have := key (ordConnected_neg_preimage hS) (by simpa using h₀) hF' hY.reflect hZ.reflect
      (-x) (by simpa using hx) (neg_le_neg hle)
    simpa using this

end Sec13

open Sec13 in
/-- Well-posedness of the equation of Section 13 in integral form: on an interval `S`
containing the initial point `x₀`, for a potential that is integrable on every bounded
subinterval, the solution exists and is unique on `S`. This is the statement of
`scattering_wellPosed` in `Challenge.lean`. -/
theorem scattering_wellPosed' (F : ℝ → ℂ) (k x₀ : ℝ) (S : Set ℝ) (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    ∃ Y, IsScattering F k x₀ S Y ∧ ∀ Z, IsScattering F k x₀ S Z → ∀ x ∈ S, Z x = Y x :=
  ⟨fullSol F k x₀, isScattering_fullSol hS h₀ hF,
    fun _ hZ => IsScattering.unique hS h₀ hF (isScattering_fullSol hS h₀ hF) hZ⟩

end StrongCarleson
