module

public import StrongCarleson.StoppedDefs
public import StrongCarleson.Motion
public import StrongCarleson.Propagation
public import StrongCarleson.MismatchBounds
public import StrongCarleson.DyadicHyperbolic

/-!
# Proposition 9.2: transfer of the displacement between two cuts

Section 9.1 of the manuscript, the paragraph "Transfer of the displacement" of the proof of
Proposition 9.2.

* `hdist_fwd_transfer`: Lemma 7.1 and formula (7.2) combined. If the mismatches of the cuts
  `a` and `b` at `z` and `w` are at most `q`, then
  `𝘅_b ≤ 𝘅_a + ϖ + 4 𝔯(q)`, where `𝘅_i = β(u_i(z), u_i(w))` and `ϖ` is the error of Lemma 7.1;
  the order of `a` and `b` is arbitrary.
* `StoppedTree.dH_bwd_le`: the second bound of (9.3).
* `hdist_fwd_transfer_arc`: the same at `z = z_J`, `w = z_M` for a strict ancestor `M` of an
  arc `J` of a stopped tree, with `H = 4B` and `A = 1 + π`.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {α : ℕ → ℂ} (hα : ∀ j, ‖α j‖ < 1)

include hα

/-- Lemma 7.1 and (7.2) combined: the displacement `𝘅_b = β(u_b(z), u_b(w))` is controlled by
the displacement `𝘅_a` at another cut, whatever the order of the cuts, if the mismatches of both
cuts at `z` and `w` are at most `q`. -/
theorem hdist_fwd_transfer {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) {A H q : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hu : ∀ i ≤ N, dH (fwd α i w) ≤ H)
    (hs : ∀ i ≤ N, dH (bwd α N i w) ≤ H) (haz : Dmis α N a z ≤ q) (haw : Dmis α N a w ≤ q)
    (hbz : Dmis α N b z ≤ q) (hbw : Dmis α N b w ≤ q) :
    hdist (fwd α b z) (fwd α b w) ≤ hdist (fwd α a z) (fwd α a w) +
      2 * Real.sqrt 2 * A * |(b : ℝ) - a| * (1 - ‖w‖) * Real.sqrt H * Real.exp H +
        4 * rr q := by
  have hq : 0 ≤ q := (Dmis_nonneg hα ha hz.le).trans haz
  have hrq : 0 ≤ rr q := rr_nonneg hq
  rcases le_total a b with hab | hab
  · have h := propagation_fwd hα hab hw hz.le hA hH hzw hwH
      fun i _ hi => hu (i + 1) (by omega)
    have habs : |(b : ℝ) - a| = (b : ℝ) - a := abs_of_nonneg (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      linarith)
    rw [habs]
    linarith
  · have h := propagation_bwd hα hab hw hz.le hA hH hzw hwH ha
      fun i _ hi => hs (i + 1) (by omega)
    have habs : |(b : ℝ) - a| = (a : ℝ) - b := by
      have : (b : ℝ) ≤ a := by exact_mod_cast hab
      rw [abs_sub_comm]
      exact abs_of_nonneg (by linarith)
    have h1 := abs_le.1 (abs_hdist_fwd_sub_hdist_bwd hα hb hz.le hw.le)
    have h2 := abs_le.1 (abs_hdist_fwd_sub_hdist_bwd hα ha hz.le hw.le)
    have r1 := rr_le_rr haz
    have r2 := rr_le_rr haw
    have r3 := rr_le_rr hbz
    have r4 := rr_le_rr hbw
    rw [habs]
    linarith [h1.1, h1.2, h2.1, h2.2]

/-- The second bound of (9.3): at a strict ancestor `M` of an arc of the stopped tree,
`d(s_i(z_M)) ≤ (√B + √σ)² ≤ 4B`. -/
theorem StoppedTree.dH_bwd_le {N : ℕ} {σ B : ℝ} {𝒯 : Finset Arc} (hσB : σ ≤ B)
    (hT : StoppedTree α N σ B 𝒯) {J : Arc} (hJ : J ∈ 𝒯) {M : Arc} (hJM : J ≤ M) (hne : M ≠ J)
    {i : ℕ} (hi : i ≤ N) : dH (bwd α N i M.center) ≤ 4 * B := by
  have hM1 := Arc.norm_center_lt_one M
  have hfw : dH (fwd α i M.center) < B := hT.d_lt J hJ M hJM hne i hi
  have hD : Dmis α N i M.center ≤ B :=
    ((Dmis_le_Gfun hα hi hM1).trans (hT.G_le M (hT.anc J hJ M hJM))).trans hσB
  have hB : 0 ≤ B := (dH_nonneg (norm_fwd_lt_one hα i hM1.le)).trans hfw.le
  have h1 : Real.sqrt (dH (fwd α i M.center)) ≤ Real.sqrt B := Real.sqrt_le_sqrt hfw.le
  have h2 : Real.sqrt (Dmis α N i M.center) ≤ Real.sqrt B := Real.sqrt_le_sqrt hD
  have h := dH_bwd_le_sq hα hi hM1.le
  have hsq := Real.sq_sqrt hB
  nlinarith [Real.sqrt_nonneg (dH (fwd α i M.center)), Real.sqrt_nonneg (Dmis α N i M.center),
    Real.sqrt_nonneg B]

/-- Transfer of the displacement in the proof of Proposition 9.2. Let `M` be a strict ancestor
of an arc `J` of the stopped tree with `4 e^{4B} ≤ Λ_M`, and let the tests of cost `q` of the
cuts `a` and `b` pass at `J` and at `M`. Then
`𝘅_b ≤ 𝘅_a + 4√2 (1 + π) · |b - a| |M| · √B e^{4B} + 4 𝔯(q)`,
where `𝘅_i = β(u_i(z_J), u_i(z_M))`. -/
theorem hdist_fwd_transfer_arc {N : ℕ} {σ B : ℝ} {𝒯 : Finset Arc} (hσB : σ ≤ B)
    (hT : StoppedTree α N σ B 𝒯) {J : Arc} (hJ : J ∈ 𝒯) {M : Arc} (hJM : J ≤ M) (hne : M ≠ J)
    (hMB : 4 * Real.exp (4 * B) ≤ 2 ^ M.gen) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {ϱ q : ℝ}
    (hϱ : 0 ≤ ϱ) (haJ : Passes α N ϱ q a J) (haM : Passes α N ϱ q a M)
    (hbJ : Passes α N ϱ q b J) (hbM : Passes α N ϱ q b M) :
    hdist (fwd α b J.center) (fwd α b M.center) ≤ hdist (fwd α a J.center) (fwd α a M.center) +
      4 * Real.sqrt 2 * (1 + Real.pi) * (|(b : ℝ) - a| * M.len) *
        (Real.sqrt B * Real.exp (4 * B)) + 4 * rr q := by
  have hB : 0 < B := by
    have := hT.d_lt J hJ M hJM hne 0 (Nat.zero_le N)
    simpa using this
  have hw : ‖M.center‖ = 1 - M.len := Arc.norm_center M
  have hlen : M.len = ((2 : ℝ) ^ M.gen)⁻¹ := rfl
  have hzw : ‖J.center - M.center‖ ≤ (1 + Real.pi) * (1 - ‖M.center‖) := by
    refine (Arc.norm_center_sub_center_le hJM).trans ?_
    rw [hw]
    have := J.len_pos
    have hπ := Real.pi_pos
    nlinarith
  have hwH : 1 - ‖M.center‖ ^ 2 ≤ Real.exp (-(4 * B)) / 2 := by
    have hpow : (0 : ℝ) < 2 ^ M.gen := by positivity
    have hexp := Real.exp_pos (4 * B)
    have h1 : 1 - ‖M.center‖ ^ 2 ≤ 2 * M.len := by
      rw [hw]
      nlinarith [M.len_pos]
    refine h1.trans ?_
    rw [hlen, Real.exp_neg]
    have h2 := inv_anti₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hexp) hMB
    rw [mul_inv] at h2
    linarith
  have h := hdist_fwd_transfer hα ha hb (Arc.norm_center_lt_one J) (Arc.norm_center_lt_one M)
    (A := 1 + Real.pi) (H := 4 * B) (q := q) (by positivity) (by positivity) hzw hwH
    (fun i hi => ((hT.d_lt J hJ M hJM hne i hi).le.trans (by linarith)))
    (fun i hi => StoppedTree.dH_bwd_le hα hσB hT hJ hJM hne hi)
    (haJ _ (Arc.center_mem_testBall' hϱ J)) (haM _ (Arc.center_mem_testBall' hϱ M))
    (hbJ _ (Arc.center_mem_testBall' hϱ J)) (hbM _ (Arc.center_mem_testBall' hϱ M))
  have hsqrt : Real.sqrt (4 * B) = 2 * Real.sqrt B := by
    rw [show (4 : ℝ) * B = 2 ^ 2 * B by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [hsqrt, hw] at h
  refine h.trans (le_of_eq ?_)
  ring

end StrongCarleson
