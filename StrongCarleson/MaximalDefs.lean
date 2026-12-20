module

public import StrongCarleson.Product
public import StrongCarleson.PoissonDefs
public import StrongCarleson.ArcDefs

/-!
# Dyadic maximal functions and the interfaces of the main argument

* `dyadMax h` is the dyadic maximal function `h^*(x) = sup_{J ∋ x} h(z_J)` of Section 5.4;
* `Gfun α N` is the function `𝖦 = (P[g^{3/4}])^{4/3}` of (4.13);
* `SmallHeights`, `TailBound`, `WeakMaxBound`, `StrongMaxBound` are the statements of
  Proposition 9.1, Proposition 11.1 and of (5.11), (5.12) in Lemma 5.3, with explicit
  constants. The energy `𝓔 = ∫ H_N dm` is `entropy α N`. Theorem 1.2 is derived from them in
  Section 11.5.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace StrongCarleson

/-- The dyadic maximal function `h^*(x) = sup_{J ∋ x} h(z_J)`. -/
def dyadMax (h : ℂ → ℝ) (x : UnitAddCircle) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (h (arcOf n x).center)

/-- The function `𝖦 = (P[g^{3/4}])^{4/3}` of (4.13). -/
def Gfun (α : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℝ :=
  (poissonInt (fun x => gfun α N (circ x) ^ (3 / 4 : ℝ)) z) ^ (4 / 3 : ℝ)

/-- Proposition 9.1 with the constant `C`: the sum over the thresholds `T = 4^{-n}`. -/
def SmallHeights (C : ℝ) : Prop :=
  ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) → ∀ M : ℕ,
    ∑ n ∈ Finset.range M,
      (4 : ℝ)⁻¹ ^ n * (mT {x | (4 : ℝ)⁻¹ ^ n < maxHeight α N x}).toReal ≤ C * entropy α N

/-- Proposition 11.1 with the constants `δ`, `σ_*`, `K₁`, `C`. -/
def TailBound (δ σs K₁ C : ℝ) : Prop :=
  ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) → ∀ σ : ℝ, σs ≤ σ →
    (mT {x | K₁ * σ < maxHeight α N x}).toReal ≤
      (mT {x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x}).toReal +
        (mT {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}).toReal +
          C * Real.exp (-σ) * entropy α N / σ

/-- Estimate (5.11) with the constant `C`. -/
def WeakMaxBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) → ∀ lam : ℝ, 0 < lam →
    (mT {x | ENNReal.ofReal lam < dyadMax (gfun α N) x}).toReal ≤ C * entropy α N / lam

/-- Estimate (5.12) with the constant `C`. -/
def StrongMaxBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (α : ℕ → ℂ), (∀ j < N, ‖α j‖ < 1) →
    ∫⁻ x, dyadMax (Gfun α N) x ∂mT ≤ ENNReal.ofReal (C * entropy α N)

end StrongCarleson
