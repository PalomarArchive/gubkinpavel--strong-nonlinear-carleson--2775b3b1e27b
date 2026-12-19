module

public import StrongCarleson.StoppedDefs
public import StrongCarleson.Motion
public import StrongCarleson.DyadicHyperbolic

/-!
# Proposition 9.2: the first crossing and Phase 1

Section 9.1 of the manuscript, the beginning of the proof of Proposition 9.2. For a cut `b`
with `d(u_b(z_J)) ≥ ς` the ancestors of `J` are indexed as `J.anc k`, `0 ≤ k ≤ J.gen`.

* `exists_first_crossing_anc`: the first arc `J' = J.anc k₀` from the root where the height is at
  least `t`; it is not the root.
* `hdist_fwd_ge_of_cross`: inequality (9.8).
* `hdist_fwd_anc_le`: the total motion along a chain of passing arcs, by Lemma 7.2.
* `phase_one`: if the tests of `b` pass on the chain, then `J'` is more than `m` generations
  above `J` and (9.9) holds at `M = J.anc (k₀ - m)`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {α : ℕ → ℂ}

/-- The ancestor of `J` of generation `0` is the root, and its center is `0`. -/
theorem Arc.center_anc_gen (J : Arc) : (J.anc J.gen).center = 0 := by
  have h : J.anc J.gen = Arc.root := Arc.eq_root_of_gen_eq_zero (by simp)
  rw [h, Arc.root_center]

/-- The parent of the `k`th ancestor is the `(k+1)`st ancestor. -/
theorem Arc.parent_anc (J : Arc) (k : ℕ) : (J.anc k).parent = J.anc (k + 1) :=
  J.anc_anc k 1

/-- The first arc on the way from the root to `J` where the forward height of the cut `b` is
at least `t > 0`: it is `J.anc k₀` with `k₀ < J.gen` (the root is excluded since
`u_b(0) = 0`). -/
theorem exists_first_crossing_anc {b : ℕ} {J : Arc} {t : ℝ} (ht : 0 < t)
    (hJ : t ≤ dH (fwd α b J.center)) :
    ∃ k₀, k₀ < J.gen ∧ t ≤ dH (fwd α b (J.anc k₀).center) ∧
      ∀ k, k₀ < k → k ≤ J.gen → dH (fwd α b (J.anc k).center) < t := by
  classical
  set P : ℕ → Prop := fun k => t ≤ dH (fwd α b (J.anc k).center) with hP
  have h0 : P 0 := by simpa [hP] using hJ
  have hspec : P (Nat.findGreatest P J.gen) := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hroot : ¬P J.gen := by
    simp only [hP, Arc.center_anc_gen, fwd_at_zero, dH_zero, not_le]
    exact ht
  refine ⟨Nat.findGreatest P J.gen, ?_, hspec, fun k hk hkJ => ?_⟩
  · refine lt_of_le_of_ne (Nat.findGreatest_le _) fun h => hroot ?_
    rw [h] at hspec
    exact hspec
  · exact not_le.1 (Nat.findGreatest_is_greatest hk hkJ)

section

variable (hα : ∀ j, ‖α j‖ < 1)

include hα

/-- Inequality (9.8): if `d(u_b(z)) ≥ ς` and `d(u_b(w)) ≤ ς/4`, then
`β(u_b(z), u_b(w)) ≥ 𝔯(ς) - 𝔯(ς/4) ≥ (3/16) Ψ(ς)`. -/
theorem hdist_fwd_ge_of_cross {b : ℕ} {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {ς : ℝ}
    (hς : 0 ≤ ς) (h1 : ς ≤ dH (fwd α b z)) (h2 : dH (fwd α b w) ≤ ς / 4) :
    3 / 16 * Psi ς ≤ hdist (fwd α b z) (fwd α b w) := by
  have hp := norm_fwd_lt_one hα b hz
  have hq := norm_fwd_lt_one hα b hw
  have htri := hdist_triangle (p := 0) (by simp) hp hq
  rw [hdist_zero_left_eq_rr hp, hdist_zero_left_eq_rr hq, hdist_comm (fwd α b w)] at htri
  have := rr_sub_rr_quarter hς
  linarith [rr_le_rr h1, rr_le_rr h2]

/-- The total motion of `u_b` along a chain of `n` arcs where the test of `b` passes: by
Lemma 7.2 each step from an arc to its parent costs at most `C'_ϱ Ψ(q)`, `C'_ϱ = 2 𝖧_ϱ`. -/
theorem hdist_fwd_anc_le {N b : ℕ} (hb : b ≤ N) {ϱ q : ℝ} (hϱ : rho0 ≤ ϱ) (hq : 0 ≤ q)
    (J : Arc) (k n : ℕ) (hk : k + n ≤ J.gen)
    (hpass : ∀ i < n, Passes α N ϱ q b (J.anc (k + i))) :
    hdist (fwd α b (J.anc (k + n)).center) (fwd α b (J.anc k).center) ≤
      n * (2 * harnackConst ϱ * Psi q) := by
  induction n with
  | zero => simp [hdist_self]
  | succ n ih =>
    have ih' := ih (by omega) fun i hi => hpass i (by omega)
    have hgen : 1 ≤ (J.anc (k + n)).gen := by rw [Arc.anc_gen]; omega
    have hpar : hdist (J.anc (k + n)).parent.center (J.anc (k + n)).center ≤ ϱ := by
      rw [hdist_comm]
      exact (Arc.hdist_center_parent_center_le hgen).trans hϱ
    have hm := motion hα hb (rho0_nonneg.trans hϱ) hq (hpass n (Nat.lt_succ_self n))
      (Arc.norm_center_lt_one _) hpar
    rw [Arc.parent_anc] at hm
    have hnn : 0 ≤ hdist (bwd α N b (J.anc (k + n + 1)).center)
        (bwd α N b (J.anc (k + n)).center) := hdist_nonneg _ _
    have htri := hdist_triangle (p := fwd α b (J.anc (k + n + 1)).center)
      (q := fwd α b (J.anc k).center) (v := fwd α b (J.anc (k + n)).center)
      (norm_fwd_lt_one hα b (Arc.norm_center_lt_one _).le)
      (norm_fwd_lt_one hα b (Arc.norm_center_lt_one _).le)
      (norm_fwd_lt_one hα b (Arc.norm_center_lt_one _).le)
    rw [show k + (n + 1) = k + n + 1 by ring]
    push_cast
    linarith

/-- Phase 1 of the proof of Proposition 9.2. Let `d(u_b(z_J)) ≥ ς` and let the tests of `b`
of cost `q` pass at all ancestors of `J`, where `(m + 1) C'_ϱ Ψ(q) ≤ (c/4) Ψ(ς)`, `c = 3/16`.
Then the first crossing `J' = J.anc k₀` of the height `ς/4` is more than `m` generations above
`J`, and at `M = J.anc (k₀ - m)` inequality (9.9) holds:
`β(u_b(z_J), u_b(z_M)) ≥ (3/4) c Ψ(ς)`. -/
theorem phase_one {N b : ℕ} (hb : b ≤ N) {ϱ ς q : ℝ} (hϱ : rho0 ≤ ϱ) (hς : 0 < ς)
    (hq : 0 ≤ q) {m : ℕ}
    (hsmall : ((m : ℝ) + 1) * (2 * harnackConst ϱ * Psi q) ≤ 3 / 64 * Psi ς) {J : Arc}
    (hJ : ς ≤ dH (fwd α b J.center)) (hpass : ∀ K, J ≤ K → Passes α N ϱ q b K) :
    ∃ k₀, m < k₀ ∧ k₀ < J.gen ∧ ς / 4 ≤ dH (fwd α b (J.anc k₀).center) ∧
      (∀ k, k₀ < k → k ≤ J.gen → dH (fwd α b (J.anc k).center) < ς / 4) ∧
      9 / 64 * Psi ς ≤ hdist (fwd α b J.center) (fwd α b (J.anc (k₀ - m)).center) := by
  obtain ⟨k₀, hk₀, hcross, hbelow⟩ :=
    exists_first_crossing_anc (α := α) (b := b) (J := J) (t := ς / 4) (by linarith) (by linarith)
  have hC : 0 ≤ 2 * harnackConst ϱ * Psi q :=
    mul_nonneg (mul_nonneg zero_le_two (harnackConst_pos ϱ).le) (Psi_nonneg hq)
  have hΨ : 0 < Psi ς := by
    have := Real.sqrt_nonneg ς
    unfold Psi
    linarith
  -- (9.8) between `J` and the parent `P` of `J'`
  have h98 := hdist_fwd_ge_of_cross hα (b := b) (Arc.norm_center_lt_one J).le
    (Arc.norm_center_lt_one (J.anc (k₀ + 1))).le hς.le hJ
    (hbelow (k₀ + 1) (Nat.lt_succ_self _) hk₀).le
  -- the motion from `P` to `M`
  have hchain := hdist_fwd_anc_le hα hb hϱ hq J (k₀ - m) (k₀ + 1 - (k₀ - m)) (by omega)
    fun i _ => hpass _ (J.le_anc _)
  rw [show k₀ - m + (k₀ + 1 - (k₀ - m)) = k₀ + 1 by omega] at hchain
  have hn : ((k₀ + 1 - (k₀ - m) : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
    have : k₀ + 1 - (k₀ - m) ≤ m + 1 := by omega
    exact_mod_cast this
  have hchain' : hdist (fwd α b (J.anc (k₀ + 1)).center) (fwd α b (J.anc (k₀ - m)).center) ≤
      3 / 64 * Psi ς :=
    hchain.trans ((mul_le_mul_of_nonneg_right hn hC).trans hsmall)
  have htri := hdist_triangle (p := fwd α b J.center) (q := fwd α b (J.anc (k₀ + 1)).center)
    (v := fwd α b (J.anc (k₀ - m)).center)
    (norm_fwd_lt_one hα b (Arc.norm_center_lt_one _).le)
    (norm_fwd_lt_one hα b (Arc.norm_center_lt_one _).le)
    (norm_fwd_lt_one hα b (Arc.norm_center_lt_one _).le)
  rw [hdist_comm (fwd α b (J.anc (k₀ - m)).center)] at htri
  have h99 : 9 / 64 * Psi ς ≤ hdist (fwd α b J.center) (fwd α b (J.anc (k₀ - m)).center) := by
    linarith
  refine ⟨k₀, ?_, hk₀, hcross, hbelow, h99⟩
  by_contra hle
  rw [Nat.sub_eq_zero_of_le (not_lt.1 hle), Arc.anc_zero, hdist_self] at h99
  linarith

end

end StrongCarleson
