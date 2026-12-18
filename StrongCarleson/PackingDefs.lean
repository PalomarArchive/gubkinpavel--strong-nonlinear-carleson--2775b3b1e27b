module

public import StrongCarleson.PoissonDefs

/-!
# Packing triples

Definition 6.1 of the manuscript. Harmonicity of `g` and sub- and superharmonicity of `t_i`
and `f_i` are stated as mean value (in)equalities with Poisson weights on the circles
`|z| = r < 1`, see `StrongCarleson.PoissonDefs`.
-/

@[expose] public section

noncomputable section

open Metric

namespace StrongCarleson

/-- A packing triple `(f_i, t_i, g)`, `0 ≤ i ≤ N`, in the unit disk (Definition 6.1). -/
structure PackingTriple (N : ℕ) (f t : ℕ → ℂ → ℝ) (g : ℂ → ℝ) : Prop where
  cont_g : ContinuousOn g (ball 0 1)
  cont_f : ∀ i ≤ N, ContinuousOn (f i) (ball 0 1)
  cont_t : ∀ i ≤ N, ContinuousOn (t i) (ball 0 1)
  /-- `g` satisfies the Poisson formula on every circle `|z| = r < 1`. -/
  g_mean : ∀ (r : ℝ) (w : ℂ), r < 1 → ‖w‖ < r →
    Real.circleAverage (poissonKernel 0 w • g) 0 r = g w
  /-- Property (a). -/
  f_super : ∀ i ≤ N, SuperMean (f i)
  t_sub : ∀ i ≤ N, SubMean (t i)
  /-- Property (b). -/
  f_mono : ∀ i j, i ≤ j → j ≤ N → ∀ z : ℂ, ‖z‖ < 1 → f i z ≤ f j z
  t_mono : ∀ i j, i ≤ j → j ≤ N → ∀ z : ℂ, ‖z‖ < 1 → t i z ≤ t j z
  f_nonneg : ∀ i ≤ N, ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ f i z
  f_le_t : ∀ i ≤ N, ∀ z : ℂ, ‖z‖ < 1 → f i z ≤ t i z
  t_le_g : ∀ i ≤ N, ∀ z : ℂ, ‖z‖ < 1 → t i z ≤ g z
  /-- Property (c). -/
  decouple : ∀ a b, a ≤ b → b ≤ N → ∀ z : ℂ, ‖z‖ < 1 →
    t a z - f b z ≤ Real.exp (-((b - a : ℕ) : ℝ) * (1 - ‖z‖)) * g z

end StrongCarleson
