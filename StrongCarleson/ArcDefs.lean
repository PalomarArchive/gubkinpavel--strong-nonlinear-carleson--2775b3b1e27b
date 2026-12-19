module

public import StrongCarleson.CircleBridge
public import WeakCarleson.DyadicCells

/-!
# Dyadic arcs: definitions

Section 2.1 and Section 5.1 of the manuscript. A dyadic arc `J` of generation `n` is the cell
`[idx / 2^n, (idx + 1) / 2^n)` of `UnitAddCircle`; `|J| = 2^{-n}`, `ζ_J` is its midpoint on the
circle and `z_J = (1 - |J|) ζ_J` its center in the disk. The root arc is the whole circle and its
center is `0`.
-/

@[expose] public section

noncomputable section

open WeakCarleson

namespace StrongCarleson

/-- A dyadic arc of the circle. -/
structure Arc where
  /-- The generation `n`; the arc has normalized length `2^{-n}`. -/
  gen : ℕ
  /-- The position of the arc among the `2^n` arcs of its generation. -/
  idx : Fin (2 ^ gen)

namespace Arc

/-- The normalized length `|J| = 2^{-n}`. -/
def len (J : Arc) : ℝ := ((2 : ℝ) ^ J.gen)⁻¹

/-- The arc as a subset of the circle. -/
def set (J : Arc) : Set UnitAddCircle := dyadicCell J.idx

/-- The midpoint `ζ_J` of the arc. -/
def mid (J : Arc) : ℂ := circ ((((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen : ℝ)

/-- The center `z_J = (1 - |J|) ζ_J`. -/
def center (J : Arc) : ℂ := ((1 - J.len : ℝ) : ℂ) * J.mid

/-- The ancestor `k` generations above `J` (the root if `k` exceeds the generation). -/
def anc (J : Arc) (k : ℕ) : Arc := ⟨J.gen - k, dyadicAncestor (Nat.sub_le _ _) J.idx⟩

/-- The parent `J⁻`. -/
def parent (J : Arc) : Arc := J.anc 1

/-- `J ≤ K` means that `K` is `J` or an ancestor of `J`. -/
instance : LE Arc := ⟨fun J K => K.gen ≤ J.gen ∧ J.anc (J.gen - K.gen) = K⟩

theorem le_def {J K : Arc} : J ≤ K ↔ K.gen ≤ J.gen ∧ J.anc (J.gen - K.gen) = K := Iff.rfl

/-- The lifted arc `Γ_J = {(1 - |J|) x : x ∈ J}`. -/
def cone (J : Arc) : Set ℂ := (fun x => ((1 - J.len : ℝ) : ℂ) * circ x) '' J.set

end Arc

/-- The arc of generation `n` containing `x`. -/
def arcOf (n : ℕ) (x : UnitAddCircle) : Arc := ⟨n, dyadicIndex n x⟩

/-- The root arc, the whole circle. -/
def Arc.root : Arc := ⟨0, 0⟩

/-- The constant `ϱ₀ = arsinh π` of (5.1). -/
def rho0 : ℝ := Real.arsinh Real.pi

end StrongCarleson
