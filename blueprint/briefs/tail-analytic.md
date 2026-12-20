# Задание: раздел 11, аналитическая часть (леммы 11.2, 11.3, деревья предложения 11.1)

Рукопись: `strong Carleson/strong Carleson.tex`, раздел 11 (строки 1722–1835). Блупринт: `blueprint/s11.md`,
`blueprint/constants.md`. Готовые зависимости (API в `blueprint/api/`): `Mismatch.md`
((4.11): `dH_bwd_le_sq`, `Dmis_le_two_mul`; (4.13): `Dmis_le_Gfun`; `continuousOn_fwd`,
`continuousOn_bwd`), `Motion.md` (`propagation_fwd`, `propagation_bwd`,
`abs_hdist_fwd_sub_hdist_bwd`), `Dyadic.md` (`Arc.norm_center_sub_center_le`,
`Arc.hdist_center_parent_center_le`, `Arc.norm_center_sub_circ_le`, …), `Hyperbolic.md`
(`hdist_map_le` — Шварц–Пик, `hdist_zero_left_eq_rr`, `two_log_cosh_rr`, `rr_le_Psi`,
`abs_two_log_cosh_sub_le`, …), `PoissonCircle.md` (`poissonInt_harmonic`), `MainTheorem.md`,
`StrongCarleson/CountDefs.lean` (`CappedTree`, `ArcWeakType` — не менять),
`StrongCarleson/ProductAnalytic.lean`, `ProductMatrix.lean` (`hfwd_eq_dH`, `height_eq_hfwd`),
`Entropy.lean` (`Dmis_eq_log`, `one_add_fwd_mul_bwd_ne_zero`), `MaximalDefs.lean` (`dyadMax`,
`Gfun`). Всюду `hα : ∀ j, ‖α j‖ < 1`.

Файлы: `StrongCarleson/TailPfun.lean`, `TailRareGrowth.lean`, `TailGroupingStep.lean`,
`TailTree.lean` (каждый ≤ ~400 строк).

## A. Функция `𝖯_j` (11.3), (11.4)

```lean
def Pfun (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℝ :=
  (1 - ‖fwd α j z * bwd α N j z‖ ^ 2) / ‖1 + fwd α j z * bwd α N j z‖ ^ 2
```

При `j ≤ N`: `Pfun` — вещественная часть `(1 − u s)/(1 + u s)`; гармонична в окрестности
замкнутого круга (`HarmonicOnNhd (Pfun α N j) (closedBall 0 1)`), положительна при `‖z‖ ≤ 1`;
`poissonInt (fun x => Pfun α N j (circ x)) z = Pfun α N j z` при `‖z‖ < 1`; граничная функция
непрерывна и неотрицательна. При `‖z‖ ≤ 1`:
`Pfun α N j z = (exp (dH u) + exp (dH s) − 1) * exp (−Dmis α N j z)`,
`exp (dH (fwd α j z) − Dmis α N j z) ≤ Pfun α N j z`, `Pfun α N j z ≤ 4 * exp (dH (fwd α j z))`.

## B. Лемма 11.2 (редкий рост)

```lean
theorem rare_growth {C₅ : ℝ} (hC : 0 < C₅) (h5 : ArcWeakType C₅) {δ σ : ℝ} (hδ : 0 < δ)
    (hσ : 0 < σ) {𝒯 : Finset Arc} (hT : CappedTree α N δ σ 𝒯) {j : ℕ} (hj : j ≤ N) {I : Arc}
    (hI : I ∈ 𝒯) (hjI : dH (fwd α j I.center) ≤ σ + 2 * rho0) (t : ℝ) :
    mT (⋃ Q ∈ {Q : Arc | Q ∈ 𝒯 ∧ Q ≤ I ∧ t ≤ dH (fwd α j Q.center)}, Q.set) ≤
      ENNReal.ofReal (4 * C₅ * Real.exp (2 * rho0) * Real.exp ((1 + δ) * σ - t) * I.len)
```

(`𝖯_j(z_I) ≤ 4e^{σ+2ϱ₀}`; на `Q ∈ 𝒯`: `Dmis ≤ Gfun ≤ δσ`, значит `𝖯_j(z_Q) ≥ e^{t−δσ}`;
`ArcWeakType` с `λ = e^{t−δσ}` для конечного множества дуг `{Q ∈ 𝒯 | …}`.)

## C. Оценка (11.6)

`1 ≤ Q.gen → dH (fwd α b Q.parent.center) < σ → dH (fwd α b Q.center) ≤ σ + 2 * rho0` (при
`0 ≤ σ`; Шварц–Пик для `fwd α b`, (5.1) `hdist z_Q z_{Q⁻} ≤ ϱ₀`,
`2 log cosh (rr σ + ϱ₀) ≤ σ + 2ϱ₀`). И `dH (fwd α b Arc.root.center) = 0`.

## D. Шаг леммы 11.3

```lean
theorem grouping_step : ∃ C₉ : ℝ, 0 < C₉ ∧ ∃ C₇ : ℝ, 0 < C₇ ∧
    ∀ (α : ℕ → ℂ) (N : ℕ), (∀ j, ‖α j‖ < 1) → ∀ δ σ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ σ →
    ∀ 𝒯 : Finset Arc, CappedTree α N δ σ 𝒯 → ∀ W ∈ 𝒯, ∀ i j : ℕ, i ≤ N → j ≤ N →
      |(i : ℝ) - j| ≤ Real.exp (-C₇ * (10 * σ)) * 2 ^ W.gen →
      dH (fwd α i W.center) ≤ 10 * σ + 2 * rho0 →
      dH (fwd α j W.center) ≤ 10 * σ + 2 * rho0 →
      (∀ r, min i j ≤ r → r ≤ max i j →
        dH (fwd α r W.center) ≤ (1 + C₉) * (10 * σ) + 2 * rho0) →
      ∀ Q ∈ 𝒯, Q ≤ W → dH (fwd α i Q.center) ≤ dH (fwd α j Q.center) + C₉ * (10 * σ)
```

Доказательство (рукопись, лемма 11.3; `𝖫 = 10σ`, `w = z_W`, `z = z_Q`, `y = 1 − ‖w‖ = W.len`):
при `i = j` тривиально; иначе `1 ≤ |i − j| ≤ θ 2^{gen}`, значит `y ≤ θ` и `|i − j| y ≤ θ`.
Высоты `dH (fwd α r w) ≤ H₀ := (1 + C₉)𝖫 + 2ϱ₀` и (из (4.11), `Dmis ≤ Gfun ≤ δσ ≤ σ`)
`dH (bwd α N r w) ≤ 2H₀ + 2σ` для `r` между `i` и `j`; `H := C₁₀𝖫` мажорирует оба.
`C₇` такое, что при `𝖫 ≥ 10`: `2θ ≤ e^{−H}/2` и `2√2·A·θ·√H·e^H ≤ 1` (`A = 1 + π`,
`‖z − w‖ ≤ (1+π)(W.len − Q.len) ≤ A y`). Лемма 7.1 даёт `𝘅_i ≤ 𝘅_j + 1` при `i > j`
(`propagation_fwd`, `𝘅_r = hdist (fwd α r z) (fwd α r w)`), а при `i < j`
`𝘆_i ≤ 𝘆_j + 1` (`propagation_bwd`) и через (7.2) и `Dmis ≤ δσ` в `z` и `w`:
`𝘅_i ≤ 𝘅_j + 1 + 4 rr(δσ)`. Затем `β(0, u_i z) ≤ β(0, u_i w) + 𝘅_i`,
`𝘅_j ≤ β(0, u_j z) + β(0, u_j w)`, `β(0, u) = rr (dH u)`, `2 log cosh` 2-липшицева:
`dH (u_i z) ≤ dH (u_j z) + 2(2 rr(𝖫 + 2ϱ₀) + 1 + 4 rr(δσ))`, и `C₉` выбирается так, что правая
добавка `≤ C₉𝖫` при `σ ≥ 1` (`rr t ≤ t/2 + log 2`). `C₉` не зависит от `C₇`.

## E. Деревья предложения 11.1

```lean
/-- Arcs of generation at most `n₁` with the caps of (10.1) at the arc and all its ancestors
and all forward heights below `σ²` at the strict ancestors. -/
def capTree (α : ℕ → ℂ) (N : ℕ) (δ σ : ℝ) (n₁ : ℕ) : Finset Arc
```

- `CappedTree α N δ σ (capTree α N δ σ n₁)`; `capTree … n₁ ⊆ capTree … (n₁ + 1)`;
  `J ∈ capTree … n₁ → J.gen ≤ n₁`.
- Первая дуга: если `0 < δ`, `0 < σ`, `K₁ * σ < σ ^ 2`, `0 ≤ K₁`,
  `dyadMax (Gfun α N) x ≤ ENNReal.ofReal (δ * σ)`, `dyadMax (gfun α N) x ≤ ENNReal.ofReal (σ ^ 2)`
  и `K₁ * σ < maxHeight α N x`, то `∃ n₁, ∃ Q ∈ capTree α N δ σ n₁, x ∈ Q.set ∧ ∃ i ≤ N,
  K₁ * σ < dH (fwd α i Q.center)`. (`height α n x = dH (fwd α n (circ x))`; непрерывность
  `z ↦ dH (fwd α n z)` на замкнутом круге; `(arcOf m x).center → circ x`; первая дуга ветви,
  где какая-то высота превышает `K₁σ`.)
- Следствие (предел по глубине): если для всех `n₁`
  `mT (⋃ Q ∈ {Q : Arc | Q ∈ capTree α N δ σ n₁ ∧ ∃ i ≤ N, K₁ * σ < dH (fwd α i Q.center)}, Q.set) ≤ ENNReal.ofReal B`,
  то `(mT {x | K₁ * σ < maxHeight α N x}).toReal ≤
  (mT {x | ENNReal.ofReal (δ * σ) < dyadMax (Gfun α N) x}).toReal +
  (mT {x | ENNReal.ofReal (σ ^ 2) < dyadMax (gfun α N) x}).toReal + B` (при `0 ≤ B`; множества
  по `n₁` возрастают; измеримость `dyadMax` — `measurable_dyadMax`).

Сделай всё без `sorry`. Константы можно менять (явные), но вид формулировок B, D, E сохранить
(если что-то в них не доказывается — опиши в отчёте, не добавляя гипотез молча). В конце
запиши `blueprint/api/Tail.md` и дай отчёт по правилам `blueprint/AGENT-BRIEF.md`.
