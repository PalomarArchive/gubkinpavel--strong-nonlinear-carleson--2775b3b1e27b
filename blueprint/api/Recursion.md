# API: предложение 9.2, рекурсия (9.6)

Модули `StrongCarleson/Recursion*.lean` (раздел 9.1 рукописи, доказательство предложения 9.2
до абзаца «Iteration»). Пространство имён `StrongCarleson`. Для использования достаточно
`public import StrongCarleson.Recursion`.
Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

| Модуль | Строк | Импорт | Содержание |
|---|---|---|---|
| `RecursionPhase` | 154 | `StoppedDefs`, `Motion`, `DyadicHyperbolic` | первое пересечение, (9.8), фаза 1, (9.9) |
| `RecursionTransfer` | 135 | `StoppedDefs`, `Motion`, `Propagation`, `MismatchBounds`, `DyadicHyperbolic` | перенос смещения между разрезами, (9.3) |
| `RecursionParams` | 268 | `StoppedDefs`, `HyperbolicRr` | свойства параметров (9.4) |
| `RecursionLarge` | 187 | `RecursionParams`, `HarnackBall` | требования на `𝖬₀` (`LargeM0`), (9.11) |
| `RecursionPointwise` | 213 | `RecursionPhase`, `RecursionTransfer`, `RecursionLarge` | поточечная лемма (партнёр) |
| `RecursionCount` | 155 | `StoppedDefs`, `TreeCount` | комбинаторика двух подсчётов |
| `Recursion` | 222 | `RecursionPointwise`, `RecursionCount`, `MainTheoremHeights` | итог: `recursionStep_of` |

Соглашения: `α : ℕ → ℂ` неявный; у теорем, помеченных **[hα]**, первый явный аргумент —
`(hα : ∀ j, ‖α j‖ < 1)`. `Λ_J = 2 ^ J.gen`; предки дуги `J` нумеруются как `J.anc k`,
`0 ≤ k ≤ J.gen`. Константы: `c_* = 3/64`, `c = 3/16`, `C'_ϱ = 2 * harnackConst ϱ`, `A = 1 + π`.

## `StrongCarleson/Recursion.lean` — итог

```lean
theorem recursionStep_of {pstar ϱ ε₀ C : ℝ} (hp : 0 < pstar) (hϱ : rho0 ≤ ϱ) (hε : 0 < ε₀)
    (hC : 0 < C) (hD : DisplacementBound pstar (3 / 64) ϱ ε₀) (hF : PackingFailures ϱ C) :
    ∃ M₁ : ℕ, ∀ M0 : ℕ, M₁ ≤ M0 → RecursionStep pstar ϱ C M0
```
Предложение 9.2, рекурсия (9.6): при всех достаточно больших `𝖬₀`. Формулировка задания.

```lean
theorem recursionStep_of_largeM0 (hp : 0 < pstar) (hϱ : rho0 ≤ ϱ) (hC : 0 < C)
    (hD : DisplacementBound pstar (3 / 64) ϱ ε₀) (hF : PackingFailures ϱ C)
    (hM : LargeM0 ϱ ε₀ M0) : RecursionStep pstar ϱ C M0
```
То же для конкретного `𝖬₀`, удовлетворяющего требованиям `LargeM0`.

```lean
def FailsAt (α : ℕ → ℂ) (N : ℕ) (ϱ q : ℝ) (p r : ℕ × Arc) : Prop :=
  p.2 ≤ r.2 ∧ r.1 ≤ N ∧ |(r.1 : ℝ) - p.1| ≤ 2 ^ p.2.gen ∧ ¬Passes α N ϱ q r.1 r.2
def HasFailure (α : ℕ → ℂ) (N : ℕ) (ϱ q : ℝ) (p : ℕ × Arc) : Prop :=
  ∃ r : ℕ × Arc, FailsAt α N ϱ q p r
```
Запись о неудаче `r = (i, K)` пары `p = (b, J)`: `K ⊇ J`, `i ≤ N`, `|i − b| ≤ Λ_J`, тест `i`
цены `q` на `K` не пройден; пара с неудачей.

```lean
theorem mem_tree_of_mem_accL {J : Arc} {b : ℕ} (hb : b ∈ accL α N 𝒯 ϱ M0 σ B ℓ J) : J ∈ 𝒯
theorem accL_sep {x : UnitAddCircle} {p p' : ℕ × Arc}
    (hp : p ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁)
    (hp' : p' ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁) (hx : x ∈ p.2.set) (hx' : x ∈ p'.2.set)
    (hne : p ≠ p') :
    ThetaL ϱ M0 σ B ℓ * max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) < |(p.1 : ℝ) - p'.1|
```
Принятая пара лежит на дереве; (A1) для пар семейства `pairsUpTo (accL …) n₁`.

```lean
theorem sum_len_failures_le [DecidablePred (HasFailure α N ϱ (qL M0 σ B ℓ))] (hϱ : 0 ≤ ϱ)
    (hM : 1 ≤ M0) (hF : PackingFailures ϱ C) (hσ : 0 < σ) (hT : StoppedTree α N σ B 𝒯) :
    ∑ p ∈ (pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁).filter (HasFailure α N ϱ (qL M0 σ B ℓ)),
        ENNReal.ofReal p.2.len ≤
      ENNReal.ofReal (C * (XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ∂mT)
```
**[hα]** Подсчёт неудач (лемма 6.6): `∑_{(b,J) с неудачей} |J| ≤ C (Ξ_ℓ/q_ℓ) ∫_{Bd} g dm`.
Верно при любом `B` и любом `n₁`.

```lean
theorem exists_partner_pair (hϱ : rho0 ≤ ϱ) (hM : LargeM0 ϱ ε₀ M0) (hσ : 0 < σ)
    (hB : B = max σ (σ ^ 2)) (hT : StoppedTree α N σ B 𝒯) (hn : ∀ J ∈ 𝒯, J.gen ≤ n₁)
    {p : ℕ × Arc} (hp : p ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁)
    (hnf : ¬HasFailure α N ϱ (qL M0 σ B ℓ) p) [∀ I : Arc, DecidablePred fun J : Arc => J ≤ I] :
    ∃ r : ℕ × Arc, r ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B (ℓ + 1)) n₁ ∧
      p.2.set ⊆ (⋃ J ∈ {J : Arc | J ∈ 𝒯.filter (fun J => J ≤ r.2) ∧
        (∀ K : Arc, J ≤ K → K ≤ r.2 → Passes α N ϱ (qL M0 σ B ℓ) r.1 K) ∧
        3 / 64 * Psi (sigL σ ℓ) ≤ hdist (fwd α r.1 J.center) (fwd α r.1 r.2.center)}, J.set) ∧
      |(p.1 : ℝ) - r.1| ≤ 2 ^ p.2.gen
```
**[hα]** Партнёр пары без неудач как элемент семейства уровня `ℓ + 1`; дуга пары лежит в
множестве `S(j, I)` леммы 8.1 (дерево `{Q ∈ 𝒯 | Q ≤ I}`, параметры `(σ_ℓ, q_ℓ)`).

```lean
theorem sum_len_passing_le [DecidablePred (HasFailure α N ϱ (qL M0 σ B ℓ))] (hp : 0 < pstar)
    (hϱ : rho0 ≤ ϱ) (hM : LargeM0 ϱ ε₀ M0) (hD : DisplacementBound pstar (3 / 64) ϱ ε₀)
    (hσ : 0 < σ) (hB : B = max σ (σ ^ 2)) (hT : StoppedTree α N σ B 𝒯)
    (hn : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    ∑ p ∈ (pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁).filter
        (fun p => ¬HasFailure α N ϱ (qL M0 σ B ℓ) p), ENNReal.ofReal p.2.len ≤
      ENNReal.ofReal (pstar * Lcount α N 𝒯 ϱ M0 σ B (ℓ + 1))
```
**[hα]** Подсчёт проходящих пар (лемма 8.1): `∑_{(b,J) без неудач} |J| ≤ p_* L_{ℓ+1}`.

## `StrongCarleson/RecursionPointwise.lean` — поточечная лемма

```lean
theorem mem_crossSet_iff {N : ℕ} {𝒯 : Finset Arc} {ς : ℝ} {J : Arc} {b : ℕ} :
    b ∈ crossSet α N 𝒯 ς J ↔ J ∈ 𝒯 ∧ b ≤ N ∧ ς ≤ dH (fwd α b J.center) ∧
      ∀ K : Arc, J ≤ K → K ≠ J → dH (fwd α b K.center) < ς
```
Развёртка определения предложений.

```lean
theorem mem_crossSet_anc {N : ℕ} {σ B : ℝ} {𝒯 : Finset Arc} (hT : StoppedTree α N σ B 𝒯)
    {J : Arc} (hJ : J ∈ 𝒯) {b : ℕ} (hb : b ≤ N) {t : ℝ} {k₀ : ℕ}
    (hcross : t ≤ dH (fwd α b (J.anc k₀).center))
    (hbelow : ∀ k, k₀ < k → k ≤ J.gen → dH (fwd α b (J.anc k).center) < t) :
    b ∈ crossSet α N 𝒯 t (J.anc k₀)
```
Первое пересечение высоты `t` на пути от корня к дуге дерева — предложение высоты `t`.

```lean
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
      3 / 64 * Psi ς ≤ hdist (fwd α j Q.center) (fwd α j I.center)
```
**[hα]** Поточечная лемма с абстрактными параметрами (`ς` — высота, `q` — цена теста, `m` — время
ожидания, `Θ'` — разделение нижнего уровня); числовые требования — гипотезы `h1`–`h4`.

```lean
theorem exists_partner {N : ℕ} {ϱ ε₀ σ : ℝ} {M0 : ℕ} (hϱ : rho0 ≤ ϱ) (hM : LargeM0 ϱ ε₀ M0)
    (hσ : 0 < σ) {𝒯 : Finset Arc} (hT : StoppedTree α N σ (max σ (σ ^ 2)) 𝒯) {ℓ : ℕ} {J : Arc}
    {b : ℕ} (hb : b ∈ accL α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) ℓ J)
    (hNF : ∀ K, J ≤ K → ∀ i ≤ N, |(i : ℝ) - b| ≤ 2 ^ J.gen →
      Passes α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) i K) :
    ∃ (I : Arc) (j : ℕ) (Q : Arc), j ∈ accL α N 𝒯 ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1) I ∧ J ≤ Q ∧
      Q ≤ I ∧ |(b : ℝ) - j| ≤ 2 ^ J.gen ∧
      (∀ K, Q ≤ K → K ≤ I → Passes α N ϱ (qL M0 σ (max σ (σ ^ 2)) ℓ) j K) ∧
      3 / 64 * Psi (sigL σ ℓ) ≤ hdist (fwd α j Q.center) (fwd α j I.center)
```
**[hα]** Поточечная лемма задания (фазы 1, 2, перенос, неравенство треугольника).

## `StrongCarleson/RecursionPhase.lean` — первое пересечение и фаза 1

```lean
theorem Arc.center_anc_gen (J : Arc) : (J.anc J.gen).center = 0
theorem Arc.parent_anc (J : Arc) (k : ℕ) : (J.anc k).parent = J.anc (k + 1)
```
Предок поколения 0 — корень с центром `0`; родитель `k`-го предка — `(k+1)`-й предок.

```lean
theorem exists_first_crossing_anc {b : ℕ} {J : Arc} {t : ℝ} (ht : 0 < t)
    (hJ : t ≤ dH (fwd α b J.center)) :
    ∃ k₀, k₀ < J.gen ∧ t ≤ dH (fwd α b (J.anc k₀).center) ∧
      ∀ k, k₀ < k → k ≤ J.gen → dH (fwd α b (J.anc k).center) < t
```
Первая дуга `J' = J.anc k₀` от корня с `d(u_b) ≥ t`; она не корень (без `hα`).

```lean
theorem hdist_fwd_ge_of_cross {b : ℕ} {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {ς : ℝ}
    (hς : 0 ≤ ς) (h1 : ς ≤ dH (fwd α b z)) (h2 : dH (fwd α b w) ≤ ς / 4) :
    3 / 16 * Psi ς ≤ hdist (fwd α b z) (fwd α b w)
```
**[hα]** Неравенство (9.8).

```lean
theorem hdist_fwd_anc_le {N b : ℕ} (hb : b ≤ N) {ϱ q : ℝ} (hϱ : rho0 ≤ ϱ) (hq : 0 ≤ q)
    (J : Arc) (k n : ℕ) (hk : k + n ≤ J.gen)
    (hpass : ∀ i < n, Passes α N ϱ q b (J.anc (k + i))) :
    hdist (fwd α b (J.anc (k + n)).center) (fwd α b (J.anc k).center) ≤
      n * (2 * harnackConst ϱ * Psi q)
```
**[hα]** Суммарное движение `u_b` вдоль цепочки из `n` дуг с пройденными тестами (лемма 7.2).

```lean
theorem phase_one {N b : ℕ} (hb : b ≤ N) {ϱ ς q : ℝ} (hϱ : rho0 ≤ ϱ) (hς : 0 < ς)
    (hq : 0 ≤ q) {m : ℕ}
    (hsmall : ((m : ℝ) + 1) * (2 * harnackConst ϱ * Psi q) ≤ 3 / 64 * Psi ς) {J : Arc}
    (hJ : ς ≤ dH (fwd α b J.center)) (hpass : ∀ K, J ≤ K → Passes α N ϱ q b K) :
    ∃ k₀, m < k₀ ∧ k₀ < J.gen ∧ ς / 4 ≤ dH (fwd α b (J.anc k₀).center) ∧
      (∀ k, k₀ < k → k ≤ J.gen → dH (fwd α b (J.anc k).center) < ς / 4) ∧
      9 / 64 * Psi ς ≤ hdist (fwd α b J.center) (fwd α b (J.anc (k₀ - m)).center)
```
**[hα]** Фаза 1: `J' = J.anc k₀` выше `J` более чем на `m` поколений, и в `M = J.anc (k₀ - m)`
выполнено (9.9) с `(3/4)c = 9/64`.

## `StrongCarleson/RecursionTransfer.lean` — перенос смещения

```lean
theorem hdist_fwd_transfer {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) {A H q : ℝ} (hA : 0 ≤ A) (hH : 0 < H) (hzw : ‖z - w‖ ≤ A * (1 - ‖w‖))
    (hwH : 1 - ‖w‖ ^ 2 ≤ Real.exp (-H) / 2) (hu : ∀ i ≤ N, dH (fwd α i w) ≤ H)
    (hs : ∀ i ≤ N, dH (bwd α N i w) ≤ H) (haz : Dmis α N a z ≤ q) (haw : Dmis α N a w ≤ q)
    (hbz : Dmis α N b z ≤ q) (hbw : Dmis α N b w ≤ q) :
    hdist (fwd α b z) (fwd α b w) ≤ hdist (fwd α a z) (fwd α a w) +
      2 * Real.sqrt 2 * A * |(b : ℝ) - a| * (1 - ‖w‖) * Real.sqrt H * Real.exp H +
        4 * rr q
```
**[hα]** Лемма 7.1 и (7.2) вместе: `𝘅_b ≤ 𝘅_a + ϖ + 4𝔯(q)` при любом порядке разрезов `a`, `b`.

```lean
theorem StoppedTree.dH_bwd_le {N : ℕ} {σ B : ℝ} {𝒯 : Finset Arc} (hσB : σ ≤ B)
    (hT : StoppedTree α N σ B 𝒯) {J : Arc} (hJ : J ∈ 𝒯) {M : Arc} (hJM : J ≤ M) (hne : M ≠ J)
    {i : ℕ} (hi : i ≤ N) : dH (bwd α N i M.center) ≤ 4 * B
```
**[hα]** Вторая оценка (9.3): `d(s_i(z_M)) ≤ 4B` на строгих предках дуг дерева.

```lean
theorem hdist_fwd_transfer_arc {N : ℕ} {σ B : ℝ} {𝒯 : Finset Arc} (hσB : σ ≤ B)
    (hT : StoppedTree α N σ B 𝒯) {J : Arc} (hJ : J ∈ 𝒯) {M : Arc} (hJM : J ≤ M) (hne : M ≠ J)
    (hMB : 4 * Real.exp (4 * B) ≤ 2 ^ M.gen) {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {ϱ q : ℝ}
    (hϱ : 0 ≤ ϱ) (haJ : Passes α N ϱ q a J) (haM : Passes α N ϱ q a M)
    (hbJ : Passes α N ϱ q b J) (hbM : Passes α N ϱ q b M) :
    hdist (fwd α b J.center) (fwd α b M.center) ≤ hdist (fwd α a J.center) (fwd α a M.center) +
      4 * Real.sqrt 2 * (1 + Real.pi) * (|(b : ℝ) - a| * M.len) *
        (Real.sqrt B * Real.exp (4 * B)) + 4 * rr q
```
**[hα]** Перенос в `z = z_J`, `w = z_M` (`M` — строгий предок `J ∈ 𝒯`, `4e^{4B} ≤ Λ_M`), `H = 4B`,
`A = 1 + π`.

## `StrongCarleson/RecursionParams.lean` — параметры (9.4)

Неявные `{ϱ σ B : ℝ} {M0 ℓ : ℕ}`.

```lean
theorem sigL_pos (hσ : 0 < σ) (ℓ : ℕ) : 0 < sigL σ ℓ
theorem sigL_succ (σ : ℝ) (ℓ : ℕ) : sigL σ (ℓ + 1) = sigL σ ℓ / 4
theorem sigL_le (hσ : 0 ≤ σ) (ℓ : ℕ) : sigL σ ℓ ≤ σ
theorem sqrt_sigL (hσ : 0 ≤ σ) (ℓ : ℕ) : Real.sqrt (sigL σ ℓ) * 2 ^ (ℓ + 1) = Real.sqrt σ
```
Пороги `σ_ℓ`.

```lean
theorem waitL_cast (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    (waitL M0 B ℓ : ℝ) = (M0 : ℝ) + (⌈20 * max 1 B⌉₊ : ℝ) + 2 * (ℓ : ℝ)
theorem waitL_ge (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    (M0 : ℝ) + 20 * max 1 B + 2 * (ℓ : ℝ) ≤ (waitL M0 B ℓ : ℝ)
theorem waitL_succ (M0 : ℕ) (B : ℝ) (ℓ : ℕ) : waitL M0 B (ℓ + 1) = waitL M0 B ℓ + 2
theorem exp_two_thirds_mul_le_two_pow (n : ℕ) : Real.exp (2 / 3 * n) ≤ (2 : ℝ) ^ n
theorem four_exp_le_two_pow_waitL (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    4 * Real.exp (4 * B) ≤ (2 : ℝ) ^ waitL M0 B ℓ
```
Время ожидания; последнее — требование (v) `2^{2−𝗺} ≤ e^{−4B}` (верно всегда).

```lean
theorem qL_eq_div_sq (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) :
    qL M0 σ B ℓ = sigL σ ℓ / ((M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1)) ^ 2
theorem one_le_mul_waitL (hM : 1 ≤ M0) (B : ℝ) (ℓ : ℕ) :
    (1 : ℝ) ≤ (M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1)
theorem qL_pos_of_one_le (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) : 0 < qL M0 σ B ℓ
theorem qL_le_sigL (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) : qL M0 σ B ℓ ≤ sigL σ ℓ
theorem qL_le_eps {ε₀ : ℝ} (hM : 1 ≤ M0) (hε : 1 ≤ ε₀ * (M0 : ℝ) ^ 2) (hσ : 0 < σ) (B : ℝ)
    (ℓ : ℕ) : qL M0 σ B ℓ ≤ ε₀ * sigL σ ℓ
theorem Psi_qL_le (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    (M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1) * Psi (qL M0 σ B ℓ) ≤ Psi (sigL σ ℓ)
```
Цена теста: `q_ℓ ≤ σ_ℓ`, `q_ℓ ≤ ε₀σ_ℓ` при `𝖬₀^{-2} ≤ ε₀`, `𝖬₀(𝗺_ℓ+1)Ψ(q_ℓ) ≤ Ψ(σ_ℓ)`.

```lean
theorem one_le_div_qL (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) : 1 ≤ σ / qL M0 σ B ℓ
theorem one_le_XiL (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    1 ≤ XiL ϱ M0 σ B ℓ
theorem four_le_kL (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    (4 : ℝ) ≤ kL ϱ M0 σ B ℓ
theorem le_kL (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) :
    4 * (1 + Real.log (Xi ϱ (qL M0 σ B ℓ) σ)) ≤ kL ϱ M0 σ B ℓ
theorem ThetaL_sub_two (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    12 * 2 ^ dRho ϱ * (kL ϱ M0 σ B ℓ : ℝ) ≤ ThetaL ϱ M0 σ B ℓ - 2
theorem two_le_ThetaL (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    2 ≤ ThetaL ϱ M0 σ B ℓ
```
`Ξ_ℓ ≥ 1`, `k_ℓ ≥ 4`, гипотеза леммы 6.6 на `k_ℓ`, требование (vi).

```lean
def thetaConst (ϱ : ℝ) : ℝ := 100 * 2 ^ dRho ϱ * (16 * ϱ + 333)
theorem thetaConst_pos (hϱ : 0 ≤ ϱ) : 0 < thetaConst ϱ
theorem div_qL_eq (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    σ / qL M0 σ B ℓ = 4 ^ (ℓ + 1) * ((M0 : ℝ) * ((waitL M0 B ℓ : ℝ) + 1)) ^ 2
theorem log_div_qL_le (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    Real.log (σ / qL M0 σ B ℓ) ≤ 7 * (waitL M0 B ℓ : ℝ) ^ 2
theorem ThetaL_le (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (B : ℝ) (ℓ : ℕ) :
    ThetaL ϱ M0 σ B ℓ ≤ thetaConst ϱ * (waitL M0 B ℓ : ℝ) ^ 2
```
Точное значение `σ/q_ℓ` (пригодится в итерации (9.12)) и грубая оценка `Θ_ℓ ≤ C_ϱ 𝗺_ℓ²`
(вместо `Θ_ℓ ≲ 1 + ℓ + log 𝖬₀ + log(1+B)` рукописи; для (9.11) её достаточно).

## `StrongCarleson/RecursionLarge.lean` — выбор `𝖬₀`

```lean
structure LargeM0 (ϱ ε₀ : ℝ) (M0 : ℕ) : Prop where
  one_le : 1 ≤ M0
  harnack : 2 * harnackConst ϱ ≤ 3 / 64 * (M0 : ℝ)
  transfer : 4 * Real.sqrt 2 * (1 + Real.pi) + 4 ≤ 3 / 64 * (M0 : ℝ)
  eps : 1 ≤ ε₀ * (M0 : ℝ) ^ 2
  wait : ∀ σ : ℝ, 0 < σ → ∀ ℓ : ℕ,
    ThetaL ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1) *
        (Real.sqrt (max σ (σ ^ 2)) * Real.exp (4 * max σ (σ ^ 2))) * M0 ≤
      Real.sqrt (sigL σ ℓ) * 2 ^ waitL M0 (max σ (σ ^ 2)) ℓ
```
Требования (i)–(iv) задания на `𝖬₀` (без делений); `wait` — неравенство (9.11).

```lean
theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp (7 / 10 * n)
theorem sqrt_max_le {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (max σ (σ ^ 2)) ≤ (1 + max σ (σ ^ 2)) * Real.sqrt σ
theorem exp_mul_two_pow_le (M0 : ℕ) (B : ℝ) (ℓ : ℕ) :
    Real.exp (4 * B) * 2 ^ (ℓ + 1) * Real.exp ((waitL M0 B ℓ : ℝ) / 4) ≤
      (2 : ℝ) ^ waitL M0 B ℓ
theorem theta_wait_le {ϱ σ : ℝ} {M0 : ℕ} (hϱ : 0 ≤ ϱ) (hM : 1 ≤ M0) (hσ : 0 < σ) (ℓ : ℕ)
    (hsmall : 4 * thetaConst ϱ * (waitL M0 (max σ (σ ^ 2)) ℓ : ℝ) ^ 4 *
      Real.exp (-((waitL M0 (max σ (σ ^ 2)) ℓ : ℝ) / 4)) ≤ 1) :
    ThetaL ϱ M0 σ (max σ (σ ^ 2)) (ℓ + 1) *
        (Real.sqrt (max σ (σ ^ 2)) * Real.exp (4 * max σ (σ ^ 2))) * M0 ≤
      Real.sqrt (sigL σ ℓ) * 2 ^ waitL M0 (max σ (σ ^ 2)) ℓ
theorem exists_pow_four_exp_small {C : ℝ} (hC : 0 < C) :
    ∃ M₁ : ℕ, ∀ u : ℝ, (M₁ : ℝ) ≤ u → C * u ^ 4 * Real.exp (-(u / 4)) ≤ 1
```
Шаги проверки (9.11): `√(B/σ) ≤ 1 + B`, `e^{4B} 2^{ℓ+1} e^{𝗺/4} ≤ 2^{𝗺}`, сведение к малости
`4C_ϱ u⁴ e^{-u/4}` при `u = 𝗺_ℓ ≥ 𝖬₀`.

```lean
theorem exists_largeM0 {ϱ ε₀ : ℝ} (hϱ : 0 ≤ ϱ) (hε : 0 < ε₀) :
    ∃ M₁ : ℕ, ∀ M0 : ℕ, M₁ ≤ M0 → LargeM0 ϱ ε₀ M0
```
Все требования выполнены при больших `𝖬₀`.

## `StrongCarleson/RecursionCount.lean` — комбинаторика подсчётов

Неявные `{α : ℕ → ℂ} {N : ℕ} {𝒯 : Finset Arc} {ϱ σ B : ℝ} {M0 ℓ n₁ : ℕ}`.

```lean
theorem sum_pairsUpTo_ofReal_len (A : Arc → Finset ℕ) (n₁ : ℕ) :
    ∑ p ∈ pairsUpTo A n₁, ENNReal.ofReal p.2.len =
      ∑ J ∈ arcsUpTo n₁, ((A J).card : ℝ≥0∞) * ENNReal.ofReal J.len
theorem accL_eq_empty {J : Arc} (hJ : J ∉ 𝒯) : accL α N 𝒯 ϱ M0 σ B ℓ J = ∅
theorem zero_le_Lcount (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) :
    0 ≤ Lcount α N 𝒯 ϱ M0 σ B ℓ
theorem ofReal_Lcount_eq (hn : ∀ J ∈ 𝒯, J.gen ≤ n₁) :
    ENNReal.ofReal (Lcount α N 𝒯 ϱ M0 σ B ℓ) =
      ∑ p ∈ pairsUpTo (accL α N 𝒯 ϱ M0 σ B ℓ) n₁, ENNReal.ofReal p.2.len
```
`L_ℓ ≥ 0`; `L_ℓ` как сумма `|J|` по принятым парам (при `n₁ ≥` поколений дуг дерева).

```lean
theorem lt_abs_sub_of_near {Θ D a a' c c' L L' R R' : ℝ} (hD : 0 ≤ D) (hDΘ : D ≤ Θ - 2)
    (hsep : Θ * max L L' < |a - a'|) (h : |c - a| ≤ L) (h' : |c' - a'| ≤ L') (hR : R ≤ L)
    (hR' : R' ≤ L') : D * max R R' < |c - c'|
```
Разделение записей двух разделённых пар: `|i₁ − i₂| > (Θ − 2) max Λ_J ≥ D max Λ_K`.

```lean
theorem exists_records {P : Finset (ℕ × Arc)} {rec : ℕ × Arc → ℕ × Arc} {D : ℝ} (hD : 0 ≤ D)
    (hgen : ∀ p ∈ P, p.2.gen ≤ n₁) (hrec : ∀ p ∈ P, p.2 ≤ (rec p).2 ∧ (rec p).1 ≤ N)
    (hsep : ∀ x : UnitAddCircle, ∀ p ∈ P, ∀ p' ∈ P, x ∈ p.2.set → x ∈ p'.2.set → p ≠ p' →
      D * max ((2 : ℝ) ^ (rec p).2.gen) ((2 : ℝ) ^ (rec p').2.gen) <
        |((rec p).1 : ℝ) - (rec p').1|) :
    ∃ 𝓛 : UnitAddCircle → Finset (ℕ × Arc), BranchLists N n₁ 𝓛 ∧ Separated D 𝓛 ∧
      (∀ x, ∀ r ∈ 𝓛 x, ∃ p ∈ P, rec p = r) ∧
      ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT = ∑ p ∈ P, ENNReal.ofReal p.2.len
```
Списки записей на ветвях: `BranchLists`, `Separated D` и `∫ #𝓛 dm = ∑_{(b,J) ∈ P} |J|`.
Пригодна и для лемм 10.1, 10.2 (записи — произвольное отображение `rec`).

```lean
theorem sum_len_le_of_partner {P P' : Finset (ℕ × Arc)} {par : ℕ × Arc → ℕ × Arc}
    {S : ℕ × Arc → Set UnitAddCircle} (hS : ∀ r ∈ P', MeasurableSet (S r))
    (hpar : ∀ p ∈ P, par p ∈ P' ∧ p.2.set ⊆ S (par p))
    (hinj : ∀ x : UnitAddCircle, ∀ p ∈ P, ∀ p' ∈ P, x ∈ p.2.set → x ∈ p'.2.set →
      par p = par p' → p = p') :
    ∑ p ∈ P, ENNReal.ofReal p.2.len ≤ ∑ r ∈ P', mT (S r)
```
Интегрирование инъекции партнёров: `∑_{(b,J) ∈ P} |J| ≤ ∑_{(j,I) ∈ P'} m(S(j,I))`.

## Замечания

- `n₁` в итоговом доказательстве — `𝒯.sup Arc.gen`.
- Отличия констант от рукописи (формулировки не затронуты): `A₀` заменено на `1 + π`
  (`Arc.norm_center_sub_center_le`), оценка `Θ_ℓ` — квадратичная по `𝗺_ℓ` (см. `ThetaL_le`),
  «первая в порядке обработки» пара из (A2) заменена произвольной (выбор через `choose`):
  в подсчёте используется только инъективность партнёров на ветви.
- Неотрицательность `∫_{Bd} g dm` берётся из `height_nonneg`
  (`StrongCarleson/MainTheoremHeights.lean`).
- Имена выбраны так, чтобы не совпадать с объявлениями параллельных модулей
  `CoarseCountCross`, `SmallHeightsIter`, `SmallHeightsParams` (там уже есть `mem_crossSet`,
  `exists_first_crossing`, `Lcount_nonneg`, `qL_eq`, `qL_pos`); здесь соответствующие леммы
  называются `mem_crossSet_iff`, `exists_first_crossing_anc`, `zero_le_Lcount`, `qL_eq_div_sq`,
  `qL_pos_of_one_le`. Остальные короткие имена этого раздела (`mem_crossSet_anc`,
  `accL_eq_empty`, `mem_tree_of_mem_accL`, `Arc.center_anc_gen`, `Arc.parent_anc`, `sigL_pos`,
  `sigL_succ`, `sigL_le`, `sqrt_sigL`, `waitL_cast`, `waitL_ge`, `waitL_succ`) модули,
  импортирующие `Recursion`, не должны объявлять повторно.
