module

public import StrongCarleson.RecursionPhase
public import StrongCarleson.RecursionTransfer
public import StrongCarleson.RecursionLarge

/-!
# Proposition 9.2: the partner of an accepted pair

Section 9.1 of the manuscript, the pointwise part of the proof of Proposition 9.2. Let `(b, J)`
be accepted at level `ℓ` and suppose that no test of cost `q_ℓ` fails at an arc `K ⊇ J` for a
cut `i` with `|i - b| ≤ Λ_J`. Then there are a pair `(j, I)` accepted at level `ℓ + 1` (the
partner) and an arc `Q` with `J ⊆ Q ⊆ I` such that `|b - j| ≤ Λ_J`, the tests of `j` pass from
`I` down to `Q`, and `β(u_j(z_Q), u_j(z_I)) ≥ c_* Ψ(σ_ℓ)`, `c_* = 3/64` (`exists_partner`).

`partner_core` is the same statement with abstract parameters and the numerical requirements
as hypotheses.
-/

@[expose] public section

noncomputable section

namespace StrongCarleson

variable {α : ℕ → ℂ}

theorem mem_crossSet_iff {N : ℕ} {𝒯 : Finset Arc} {ς : ℝ} {J : Arc} {b : ℕ} :
    b ∈ crossSet α N 𝒯 ς J ↔ J ∈ 𝒯 ∧ b ≤ N ∧ ς ≤ dH (fwd α b J.center) ∧
      ∀ K : Arc, J ≤ K → K ≠ J → dH (fwd α b K.center) < ς := by
  unfold crossSet
  split_ifs with h
  · simp [Finset.mem_filter, Finset.mem_range, h]
  · simp [h]

/-- The first crossing of the height `t` on the way from the root to an arc of the tree is an
offer at the height `t`. -/
theorem mem_crossSet_anc {N : ℕ} {σ B : ℝ} {𝒯 : Finset Arc} (hT : StoppedTree α N σ B 𝒯)
    {J : Arc} (hJ : J ∈ 𝒯) {b : ℕ} (hb : b ≤ N) {t : ℝ} {k₀ : ℕ}
    (hcross : t ≤ dH (fwd α b (J.anc k₀).center))
    (hbelow : ∀ k, k₀ < k → k ≤ J.gen → dH (fwd α b (J.anc k).center) < t) :
    b ∈ crossSet α N 𝒯 t (J.anc k₀) := by
  refine mem_crossSet_iff.2 ⟨hT.anc J hJ _ (J.le_anc k₀), hb, hcross, fun K hK hne => ?_⟩
  have hKeq := Arc.eq_anc_of_le hK
  rw [Arc.anc_anc] at hKeq
  have hgen := Arc.gen_le_of_le hK
  rw [Arc.anc_gen] at hgen hKeq
  have hd : 0 < J.gen - k₀ - K.gen := by
    by_contra h0
    apply hne
    rw [hKeq, show J.gen - k₀ - K.gen = 0 by omega, add_zero]
  rw [hKeq]
  exact hbelow _ (by omega) (by omega)

section

variable (hα : ∀ j, ‖α j‖ < 1)

include hα

/-- The pointwise lemma of the proof of Proposition 9.2 with abstract parameters: `ς` is the
height, `q` the test cost, `m` the waiting time, `Θ'` the separation at the lower level. -/
theorem partner_core {N : ℕ} {σ B ϱ : ℝ} (hϱ : rho0 ≤ ϱ) (hσB : σ ≤ B) {𝒯 : Finset Arc}
    (hT : StoppedTree α N σ B 𝒯) {ς q Θ' : ℝ} {m : ℕ} (hς : 0 < ς) (hq : 0 ≤ q)
    (h1 : ((m : ℝ) + 1) * (2 * harnackConst ϱ * Psi q) ≤ 3 / 64 * Psi ς)
    (h2 : 4 * Real.exp (4 * B) ≤ 2 ^ m) (hΘ0 : 0 ≤ Θ') (h3 : Θ' ≤ 2 ^ m)
    (h4 : 4 * Real.sqrt 2 * (1 + Real.pi) * (Θ' / 2 ^ m) * (Real.sqrt B * Real.exp (4 * B)) +
      4 * rr q ≤ 3 / 64 * Psi ς)
    {J : Arc} (hJ : J ∈ 𝒯) {b : ℕ} (hbN : b ≤ N) (hJς : ς ≤ dH (fwd α b J.center))
    (hNF : ∀ K, J ≤ K → ∀ i ≤ N, |(i : ℝ) - b| ≤ 2 ^ J.gen → Passes α N ϱ q i K) :
    ∃ (I : Arc) (j : ℕ) (Q : Arc), j ∈ accAt (crossSet α N 𝒯 (ς / 4)) Θ' I ∧ J ≤ Q ∧ Q ≤ I ∧
      |(b : ℝ) - j| ≤ 2 ^ J.gen ∧ (∀ K, Q ≤ K → K ≤ I → Passes α N ϱ q j K) ∧
      3 / 64 * Psi ς ≤ hdist (fwd α j Q.center) (fwd α j I.center) := by
  have hpb : ∀ K, J ≤ K → Passes α N ϱ q b K := fun K hK => hNF K hK b hbN (by simp)
  obtain ⟨k₀, hmk, hk₀, hcross, hbelow, h99⟩ := phase_one hα hbN hϱ hς hq h1 hJς hpb
  obtain ⟨I, hJ'I, j, hj, hlj⟩ :=
    exists_accAt_near hΘ0 (mem_crossSet_anc hT hJ hbN hcross hbelow)
  have hjN : j ≤ N := (mem_crossSet_iff.1 (accAt_subset hj)).2.1
  have hJM : J ≤ J.anc (k₀ - m) := J.le_anc _
  have hMgen : (J.anc (k₀ - m)).gen = (J.anc k₀).gen + m := by
    simp only [Arc.anc_gen]
    omega
  have hMJ' : J.anc (k₀ - m) ≤ J.anc k₀ := by
    have h : J.anc k₀ = (J.anc (k₀ - m)).anc m := by
      rw [Arc.anc_anc, Nat.sub_add_cancel hmk.le]
    rw [h]
    exact Arc.le_anc _ m
  have hne : J.anc (k₀ - m) ≠ J := fun h => by
    have := congrArg Arc.gen h
    rw [Arc.anc_gen] at this
    omega
  have hpowM : (2 : ℝ) ^ (J.anc (k₀ - m)).gen = 2 ^ (J.anc k₀).gen * 2 ^ m := by
    rw [hMgen, pow_add]
  have hl : |(b : ℝ) - j| ≤ 2 ^ J.gen :=
    calc |(b : ℝ) - j| ≤ Θ' * 2 ^ (J.anc k₀).gen := hlj
      _ ≤ 2 ^ m * 2 ^ (J.anc k₀).gen := by gcongr
      _ = 2 ^ (J.anc (k₀ - m)).gen := by rw [hpowM]; ring
      _ ≤ 2 ^ J.gen := pow_le_pow_right₀ (by norm_num) (Arc.gen_le_of_le hJM)
  have hpj : ∀ K, J ≤ K → Passes α N ϱ q j K := fun K hK =>
    hNF K hK j hjN (by rwa [abs_sub_comm])
  have htr := hdist_fwd_transfer_arc hα hσB hT hJ hJM hne
    (h2.trans (pow_le_pow_right₀ one_le_two (by omega))) hjN hbN (rho0_nonneg.trans hϱ)
    (hpj J le_rfl) (hpj _ hJM) (hpb J le_rfl) (hpb _ hJM)
  have hly : |(b : ℝ) - j| * (J.anc (k₀ - m)).len ≤ Θ' / 2 ^ m := by
    rw [show (J.anc (k₀ - m)).len = ((2 : ℝ) ^ (J.anc (k₀ - m)).gen)⁻¹ from rfl, hpowM,
      ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc |(b : ℝ) - j| * 2 ^ m ≤ Θ' * 2 ^ (J.anc k₀).gen * 2 ^ m := by gcongr
      _ = Θ' * (2 ^ (J.anc k₀).gen * 2 ^ m) := by ring
  have hxj : 6 / 64 * Psi ς ≤
      hdist (fwd α j J.center) (fwd α j (J.anc (k₀ - m)).center) := by
    have hB : 0 ≤ Real.sqrt B * Real.exp (4 * B) := by positivity
    have hπ := Real.pi_pos
    have : 4 * Real.sqrt 2 * (1 + Real.pi) * (|(b : ℝ) - j| * (J.anc (k₀ - m)).len) *
        (Real.sqrt B * Real.exp (4 * B)) ≤
        4 * Real.sqrt 2 * (1 + Real.pi) * (Θ' / 2 ^ m) * (Real.sqrt B * Real.exp (4 * B)) := by
      gcongr
    linarith
  have hd : ∀ K : Arc, ‖fwd α j K.center‖ < 1 := fun K =>
    norm_fwd_lt_one hα j (Arc.norm_center_lt_one K).le
  have htri := hdist_triangle (hd J) (hd (J.anc (k₀ - m))) (hd I)
  rcases le_total (3 / 64 * Psi ς) (hdist (fwd α j J.center) (fwd α j I.center)) with h | h
  · exact ⟨I, j, J, hj, le_rfl, (J.le_anc k₀).trans hJ'I, hl, fun K hK _ => hpj K hK, h⟩
  · refine ⟨I, j, J.anc (k₀ - m), hj, hJM, hMJ'.trans hJ'I, hl,
      fun K hK _ => hpj K (hJM.trans hK), ?_⟩
    rw [hdist_comm]
    linarith

/-- The pointwise lemma of the proof of Proposition 9.2: an accepted pair `(b, J)` of level `ℓ`
without failures has a partner `(j, I)` accepted at level `ℓ + 1`, with `|b - j| ≤ Λ_J`, and an
arc `Q`, `J ⊆ Q ⊆ I`, such that the tests of `j` pass from `I` down to `Q` and
`β(u_j(z_Q), u_j(z_I)) ≥ c_* Ψ(σ_ℓ)`. -/
theorem exists_partner {N : ℕ} {ϱ ε₀ σ : ℝ} {M0 : ℕ} (hϱ : rho0 ≤ ϱ) (hM : LargeM0 ϱ ε₀ M0)
    (hσ : 0 < σ) {𝒯 : Finset Arc} (hT : StoppedTree α N σ (max σ (σ ^ 2)) 𝒯) {ℓ : ℕ} {J : Arc}
    {b : ℕ} (hb : b ∈ accL α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) ℓ J)
    (hNF : ∀ K, J ≤ K → ∀ i ≤ N, |(i : ℝ) - b| ≤ 2 ^ J.gen →
      Passes α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) i K) :
    ∃ (I : Arc) (j : ℕ) (Q : Arc), j ∈ accL α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1) I ∧ J ≤ Q ∧
      Q ≤ I ∧ |(b : ℝ) - j| ≤ 2 ^ J.gen ∧
      (∀ K, Q ≤ K → K ≤ I → Passes α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) j K) ∧
      3 / 64 * Psi (sigL σ ℓ) ≤ hdist (fwd α j Q.center) (fwd α j I.center) := by
  have hϱ0 : 0 ≤ ϱ := rho0_nonneg.trans hϱ
  obtain ⟨hJ, hbN, hJς, -⟩ := mem_crossSet_iff.1 (accAt_subset hb)
  have hM1 : (1 : ℝ) ≤ M0 := by exact_mod_cast hM.one_le
  set B : ℝ := max σ (σ ^ 2) with hBdef
  have hσB : σ ≤ B := le_max_left _ _
  have hς := sigL_pos hσ ℓ
  have hq := qL_pos_of_one_le hM.one_le hσ B ℓ
  have hΨq := Psi_qL_le hM.one_le hσ B ℓ
  have hΨq0 : 0 ≤ Psi (qL M0 σ B ℓ) := Psi_nonneg hq.le
  have hΨς : 0 ≤ Psi (sigL σ ℓ) := Psi_nonneg hς.le
  have hw0 : (0 : ℝ) ≤ (waitL M0 B ℓ : ℝ) := Nat.cast_nonneg _
  have hwait := hM.wait σ hσ ℓ
  rw [← hBdef] at hwait
  have hpow : (0 : ℝ) < 2 ^ waitL M0 B ℓ := by positivity
  have hc : 0 < Real.sqrt B * Real.exp (4 * B) :=
    mul_pos (Real.sqrt_pos.2 (hσ.trans_le hσB)) (Real.exp_pos _)
  have hΘ0 : 0 ≤ ThetaL ϱ M0 σ B (ℓ + 1) := by unfold ThetaL; positivity
  have hsς : Real.sqrt (sigL σ ℓ) ≤ Real.sqrt B * Real.exp (4 * B) := by
    have h1 : Real.sqrt (sigL σ ℓ) ≤ Real.sqrt B :=
      Real.sqrt_le_sqrt ((sigL_le hσ.le ℓ).trans hσB)
    have h2 : (1 : ℝ) ≤ Real.exp (4 * B) := Real.one_le_exp (by linarith [hσ.trans_le hσB])
    nlinarith [Real.sqrt_nonneg B]
  -- (i): the total motion of Phase 1
  have h1 : ((waitL M0 B ℓ : ℝ) + 1) * (2 * harnackConst ϱ * Psi (qL M0 σ B ℓ)) ≤
      3 / 64 * Psi (sigL σ ℓ) := by
    have := mul_le_mul_of_nonneg_right hM.harnack
      (mul_nonneg (by linarith : (0 : ℝ) ≤ (waitL M0 B ℓ : ℝ) + 1) hΨq0)
    nlinarith
  -- `Θ_{ℓ+1} ≤ 2^𝗺`
  have h3 : ThetaL ϱ M0 σ B (ℓ + 1) ≤ 2 ^ waitL M0 B ℓ := by
    refine le_of_mul_le_mul_right ?_ (mul_pos hc (by linarith : (0 : ℝ) < M0))
    calc ThetaL ϱ M0 σ B (ℓ + 1) * (Real.sqrt B * Real.exp (4 * B) * M0)
        = ThetaL ϱ M0 σ B (ℓ + 1) * (Real.sqrt B * Real.exp (4 * B)) * M0 := by ring
      _ ≤ Real.sqrt (sigL σ ℓ) * 2 ^ waitL M0 B ℓ := hwait
      _ ≤ Real.sqrt B * Real.exp (4 * B) * M0 * 2 ^ waitL M0 B ℓ := by
          gcongr
          nlinarith
      _ = 2 ^ waitL M0 B ℓ * (Real.sqrt B * Real.exp (4 * B) * M0) := by ring
  -- (ii), (9.11): the cost of the transfer
  have h4 : 4 * Real.sqrt 2 * (1 + Real.pi) *
      (ThetaL ϱ M0 σ B (ℓ + 1) / 2 ^ waitL M0 B ℓ) * (Real.sqrt B * Real.exp (4 * B)) +
        4 * rr (qL M0 σ B ℓ) ≤ 3 / 64 * Psi (sigL σ ℓ) := by
    have hM0 : (0 : ℝ) < M0 := by linarith
    have e1 : ThetaL ϱ M0 σ B (ℓ + 1) / 2 ^ waitL M0 B ℓ * (Real.sqrt B * Real.exp (4 * B)) ≤
        Psi (sigL σ ℓ) / M0 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hpow hM0]
      have : Real.sqrt (sigL σ ℓ) ≤ Psi (sigL σ ℓ) := by unfold Psi; linarith
      nlinarith
    have e2 : rr (qL M0 σ B ℓ) ≤ Psi (sigL σ ℓ) / M0 := by
      rw [le_div_iff₀ hM0]
      calc rr (qL M0 σ B ℓ) * M0 ≤ Psi (qL M0 σ B ℓ) * M0 :=
            mul_le_mul_of_nonneg_right (rr_le_Psi hq.le) hM0.le
        _ ≤ (M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1) * Psi (qL M0 σ B ℓ) := by
            nlinarith [mul_nonneg (mul_nonneg hM0.le hw0) hΨq0]
        _ ≤ Psi (sigL σ ℓ) := hΨq
    have e3 : (4 * Real.sqrt 2 * (1 + Real.pi) + 4) * (Psi (sigL σ ℓ) / M0) ≤
        3 / 64 * Psi (sigL σ ℓ) := by
      have := mul_le_mul_of_nonneg_right hM.transfer (div_nonneg hΨς hM0.le)
      have e : 3 / 64 * (M0 : ℝ) * (Psi (sigL σ ℓ) / M0) = 3 / 64 * Psi (sigL σ ℓ) := by
        field_simp
      exact this.trans_eq e
    have hπ := Real.pi_pos
    have hA : 0 ≤ 4 * Real.sqrt 2 * (1 + Real.pi) := by positivity
    have := mul_le_mul_of_nonneg_left e1 hA
    nlinarith
  have key := partner_core hα hϱ hσB hT hς hq.le h1 (four_exp_le_two_pow_waitL M0 B ℓ) hΘ0 h3 h4
    hJ hbN hJς hNF
  rw [← sigL_succ] at key
  exact key

end

end StrongCarleson
