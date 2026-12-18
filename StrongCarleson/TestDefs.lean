module

public import StrongCarleson.Entropy
public import StrongCarleson.ArcDefs

/-!
# Tests

Definition 6.5 of the manuscript. `testBall ϱ J` is the closed hyperbolic ball `𝔹_J` of radius
`ϱ + 2` about the center of `J`, and the cut `j` passes the test of cost `q` at `J` if the
mismatch `𝒟_j` is at most `q` on this ball.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

/-- The closed hyperbolic ball `𝔹_J` of radius `ϱ + 2` about `z_J`. -/
def testBall (ϱ : ℝ) (J : Arc) : Set ℂ := {ξ | ‖ξ‖ < 1 ∧ hdist ξ J.center ≤ ϱ + 2}

/-- The cut `j` passes the test of cost `q` at the arc `J` (Definition 6.5). -/
def Passes (α : ℕ → ℂ) (N : ℕ) (ϱ q : ℝ) (j : ℕ) (J : Arc) : Prop :=
  ∀ ξ ∈ testBall ϱ J, Dmis α N j ξ ≤ q

end StrongCarleson
