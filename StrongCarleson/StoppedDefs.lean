module

public import StrongCarleson.CountDefs
public import StrongCarleson.TreeGreedy

/-!
# The stopped tree of Section 9: parameters, offers, acceptances

Definitions of Section 9.1 of the manuscript: the parameters (9.4), the offers (first
crossings) and the accepted pairs of level `ℓ`, the counts `L_ℓ`, and the statement of the
recursion (9.6) as a proposition depending on its constants.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace StrongCarleson

/-- The offers at height `ς` on the tree `𝒯`: the cuts `b ≤ N` with `d(u_b(z_J)) ≥ ς` and
`d(u_b(z_K)) < ς` at every strict ancestor `K` of `J` (first crossings); empty off the tree. -/
def crossSet (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ς : ℝ) (J : Arc) : Finset ℕ :=
  open Classical in
  if J ∈ 𝒯 then
    (Finset.range (N + 1)).filter fun b =>
      ς ≤ dH (fwd α b J.center) ∧ ∀ K : Arc, J ≤ K → K ≠ J → dH (fwd α b K.center) < ς
  else ∅

/-- The threshold `σ_ℓ = σ 4^{-ℓ-1}` of (9.4). -/
def sigL (σ : ℝ) (ℓ : ℕ) : ℝ := σ * (4 : ℝ)⁻¹ ^ (ℓ + 1)

/-- The waiting time `𝗺_ℓ = 𝖬₀ + ⌈20 max(1, B)⌉ + 2ℓ` of (9.4). -/
def waitL (M0 : ℕ) (B : ℝ) (ℓ : ℕ) : ℕ := M0 + ⌈20 * max 1 B⌉₊ + 2 * ℓ

/-- The test cost `q_ℓ = σ_ℓ / (𝖬₀² (𝗺_ℓ + 1)²)` of (9.4). -/
def qL (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : ℝ :=
  sigL σ ℓ / ((M0 : ℝ) ^ 2 * ((waitL M0 B ℓ : ℝ) + 1) ^ 2)

/-- `Ξ_ℓ = 64 e^{4(ϱ+2)} (σ/q_ℓ)^{3/2}` of (9.4). -/
def XiL (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : ℝ := Xi ϱ (qL M0 σ B ℓ) σ

/-- `k_ℓ = ⌈K(1 + log Ξ_ℓ)⌉` of (9.4), with `K = 4`. -/
def kL (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : ℕ := ⌈4 * (1 + Real.log (XiL ϱ M0 σ B ℓ))⌉₊

/-- `Θ_ℓ = 100 · 2^{d_*} k_ℓ` of (9.4). -/
def ThetaL (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : ℝ := 100 * 2 ^ dRho ϱ * kL ϱ M0 σ B ℓ

/-- The cuts accepted at level `ℓ` at the arc `J`, by the rule (9.5). -/
def accL (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) (J : Arc) :
    Finset ℕ :=
  accAt (crossSet α N 𝒯 (sigL σ ℓ)) (ThetaL ϱ M0 σ B ℓ) J

/-- `L_ℓ = ∑ |J|` over the pairs accepted at level `ℓ`. -/
def Lcount (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ J ∈ 𝒯, ((accL α N 𝒯 ϱ M0 σ B ℓ J).card : ℝ) * J.len

/-- The recursion (9.6) of Proposition 9.2 with the constants `p_*`, `ϱ`, `C` and `𝖬₀`. -/
def RecursionStep (pstar ϱ C : ℝ) (M0 : ℕ) : Prop :=
  ∀ (α : ℕ → ℂ) (N : ℕ), (∀ j, ‖α j‖ < 1) → ∀ σ : ℝ, 0 < σ →
    ∀ 𝒯 : Finset Arc, StoppedTree α N σ (max σ (σ ^ 2)) 𝒯 → ∀ ℓ : ℕ,
      Lcount α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) ℓ ≤
        C * (XiL ϱ M0 σ (max σ (σ ^ 2)) ℓ / qL M0 σ (max σ (σ ^ 2)) ℓ) *
            ∫ x in band α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) σ, height α N x ∂mT +
          pstar * Lcount α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1)

end StrongCarleson
