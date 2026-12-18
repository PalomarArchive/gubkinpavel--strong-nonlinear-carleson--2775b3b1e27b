module

public import StrongCarleson.CircleBridge

/-!
# Poisson integrals and mean value inequalities: definitions

* `poissonInt φ w` is the Poisson integral `P[φ](w) = ∫ φ dω_w` of a boundary function
  `φ : UnitAddCircle → E`;
* `SubMean V` is the sub-mean value inequality on all circles `|z| = r < 1`, with Poisson
  weights. It replaces subharmonicity in the manuscript; `SuperMean V` is `SubMean (-V)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace StrongCarleson

/-- The Poisson integral `P[φ](w) = ∫ φ dω_w` of a boundary function. -/
def poissonInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : UnitAddCircle → E)
    (w : ℂ) : E :=
  ∫ x, poissonKernel 0 w (circ x) • φ x ∂mT

/-- The sub-mean value inequality with Poisson weights on the circles `|z| = r < 1`. -/
def SubMean (V : ℂ → ℝ) : Prop :=
  ∀ (r : ℝ) (w : ℂ), r < 1 → ‖w‖ < r → V w ≤ Real.circleAverage (poissonKernel 0 w • V) 0 r

/-- The super-mean value inequality with Poisson weights on the circles `|z| = r < 1`. -/
def SuperMean (V : ℂ → ℝ) : Prop := SubMean fun z => -V z

end StrongCarleson
