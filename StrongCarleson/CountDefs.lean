module

public import StrongCarleson.MaximalDefs
public import StrongCarleson.TestDefs
public import StrongCarleson.Interfaces

/-!
# Interfaces for the counting lemmas

Statements of Lemma 5.2, Lemma 6.6, Lemma 8.1, Lemma 10.1 and Lemma 10.2 of the manuscript as
propositions depending on their constants, so that the sections that use them can be developed
independently of their proofs. Lists of pairs (cut, arc) along the branches of the dyadic tree
are functions `𝓛 : UnitAddCircle → Finset (ℕ × Arc)`; `Λ_J = 2 ^ J.gen`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace StrongCarleson

/-- Lists of pairs (cut, arc): every listed arc contains the point, has generation at most
`n₁`, every cut is at most `N`, and the list is constant on dyadic arcs of generation `n₁`. -/
structure BranchLists (N n₁ : ℕ) (𝓛 : UnitAddCircle → Finset (ℕ × Arc)) : Prop where
  mem : ∀ x, ∀ p ∈ 𝓛 x, x ∈ p.2.set ∧ p.2.gen ≤ n₁ ∧ p.1 ≤ N
  const : ∀ x y, arcOf n₁ x = arcOf n₁ y → 𝓛 x = 𝓛 y

/-- Distinct pairs of every list satisfy `|b − b'| > D max(Λ_J, Λ_{J'})`. -/
def Separated (D : ℝ) (𝓛 : UnitAddCircle → Finset (ℕ × Arc)) : Prop :=
  ∀ x, ∀ p ∈ 𝓛 x, ∀ p' ∈ 𝓛 x, p ≠ p' →
    D * max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) < |(p.1 : ℝ) - p'.1|

/-- Lemma 5.2 with the constant `C`, for Poisson integrals of continuous nonnegative
functions. -/
def ArcWeakType (C : ℝ) : Prop :=
  ∀ φ : UnitAddCircle → ℝ, Continuous φ → (∀ x, 0 ≤ φ x) → ∀ (I : Arc) (lam : ℝ), 0 < lam →
    ∀ 𝒬 : Finset Arc, (∀ Q ∈ 𝒬, Q ≤ I ∧ lam ≤ poissonInt φ Q.center) →
      mT (⋃ Q ∈ 𝒬, Q.set) ≤ ENNReal.ofReal (C * I.len * poissonInt φ I.center / lam)

/-- The amplitude ratio `Ξ = 64 e^{4(ϱ+2)} (T/q)^{3/2}` of (6.6). -/
def Xi (ϱ q T : ℝ) : ℝ := 64 * Real.exp (4 * (ϱ + 2)) * (T / q) ^ (3 / 2 : ℝ)

/-- The band `{q/64 ≤ g ≤ Ξ² q}` of the pair `(q, T)`, (6.6). -/
def band (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) : Set UnitAddCircle :=
  {x | q / 64 ≤ height α N x ∧ height α N x ≤ Xi ϱ q T ^ 2 * q}

/-- The delay `d_ϱ = ⌈1 + 2(ϱ+2)/log 2⌉` of (6.6). -/
def dRho (ϱ : ℝ) : ℕ := ⌈1 + 2 * (ϱ + 2) / Real.log 2⌉₊

/-- Lemma 6.6 with the constants `K = 4` and `C`. -/
def PackingFailures (ϱ C : ℝ) : Prop :=
  ∀ (α : ℕ → ℂ) (N : ℕ), (∀ j, ‖α j‖ < 1) → ∀ q T : ℝ, 0 < q → q ≤ T →
    ∀ k : ℕ, 4 * (1 + Real.log (Xi ϱ q T)) ≤ k →
    ∀ (n₁ : ℕ) (𝓛 : UnitAddCircle → Finset (ℕ × Arc)), BranchLists N n₁ 𝓛 →
      (∀ x, ∀ p ∈ 𝓛 x, Gfun α N p.2.center ≤ T ∧ ¬Passes α N ϱ q p.1 p.2) →
      Separated (12 * 2 ^ dRho ϱ * k) 𝓛 →
      ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
        ENNReal.ofReal (C * (Xi ϱ q T / q) * ∫ x in band α N ϱ q T, height α N x ∂mT)

/-- Lemma 8.1 with the constants `p_*`, `c_*`, `ϱ`, `ε₀`. -/
def DisplacementBound (pstar cstar ϱ ε₀ : ℝ) : Prop :=
  ∀ (α : ℕ → ℂ) (N j : ℕ), (∀ i, ‖α i‖ < 1) → j ≤ N →
    ∀ σ q : ℝ, 0 < σ → 0 < q → q ≤ ε₀ * σ →
    ∀ (J₀ : Arc) (𝒯 : Finset Arc), (∀ J ∈ 𝒯, J ≤ J₀) →
      mT (⋃ J ∈ {J : Arc | J ∈ 𝒯 ∧ (∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N ϱ q j K) ∧
          cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)}, J.set) ≤
        ENNReal.ofReal (pstar * J₀.len)

/-- The stopped tree (9.2): a finite set of arcs closed under ancestors with `𝖦(z_J) ≤ σ` on
the tree and all forward heights below `B` at the strict ancestors of its arcs. -/
structure StoppedTree (α : ℕ → ℂ) (N : ℕ) (σ B : ℝ) (𝒯 : Finset Arc) : Prop where
  anc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯
  G_le : ∀ J ∈ 𝒯, Gfun α N J.center ≤ σ
  d_lt : ∀ J ∈ 𝒯, ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < B

/-- The tree of (10.1): closed under ancestors, `𝖦(z_J) ≤ δσ` and `g(z_J) ≤ σ²` on the tree,
all forward heights below `σ²` at the strict ancestors of its arcs. -/
structure CappedTree (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (𝒯 : Finset Arc) : Prop where
  anc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯
  G_le : ∀ J ∈ 𝒯, Gfun α N J.center ≤ δ * σ
  g_le : ∀ J ∈ 𝒯, gfun α N J.center ≤ σ ^ 2
  d_lt : ∀ J ∈ 𝒯, ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < σ ^ 2

/-- Lemma 10.1 with the constants `C₆` and `C`, stated on the stopped tree (9.2) with
`B = σ²` (every tree as in (10.1) with `δ ≤ 1` is such a tree). -/
def CoarseCount (p C₆ C : ℝ) : Prop :=
  ∀ (α : ℕ → ℂ) (N : ℕ), (∀ j, ‖α j‖ < 1) → ∀ σ : ℝ, 1 ≤ σ →
    ∀ 𝒯 : Finset Arc, StoppedTree α N σ (σ ^ 2) 𝒯 →
    ∀ (n₁ : ℕ) (𝓛 : UnitAddCircle → Finset (ℕ × Arc)), BranchLists N n₁ 𝓛 →
      (∀ x, ∀ p ∈ 𝓛 x, p.2 ∈ 𝒯 ∧ σ / 4 ≤ dH (fwd α p.1 p.2.center)) →
      Separated (C₆ * (1 + Real.log σ)) 𝓛 →
      ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
        ENNReal.ofReal (C * σ ^ (-p) * (1 + σ ^ 2) ^ (2 * p + 3) * Ep p α N)

/-- The integer `k = ⌈C₀(1 + log σ + log(1/θ))⌉` of Lemma 10.2. -/
def narrowK (C₀ σ θ : ℝ) : ℕ := ⌈C₀ * (1 + Real.log σ + Real.log (1 / θ))⌉₊

/-- Lemma 10.2 with the constants `δ`, `C₀` and `C`. -/
def NarrowCount (p δ C₀ C : ℝ) : Prop :=
  ∀ (α : ℕ → ℂ) (N : ℕ), (∀ j, ‖α j‖ < 1) → ∀ σ : ℝ, 1 ≤ σ → ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ 𝒯 : Finset Arc, CappedTree α N δ σ 𝒯 →
    ∀ (n₁ : ℕ) (𝓛 : UnitAddCircle → Finset (ℕ × Arc)), BranchLists N n₁ 𝓛 →
      (∀ x, ∀ p ∈ 𝓛 x, p.2 ∈ 𝒯 ∧ σ ≤ dH (fwd α p.1 p.2.center)) →
      Separated θ 𝓛 →
      ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
        ENNReal.ofReal (C * σ ^ (-p) *
          ((1 + σ ^ 2) ^ (2 * p + 3) + (narrowK C₀ σ θ / θ) ^ (p + 1)) * Ep p α N)

end StrongCarleson
