# API: итерация предложения 9.2, лемма 10.1, предложение 9.1 (разделы 9.1–9.2, 10.1)

Модули (пространство имён `StrongCarleson`), в порядке импорта:

| модуль | строк | содержание |
|---|---|---|
| `StrongCarleson/SmallHeightsParams.lean` | 218 | параметры (9.4): `σ/q_ℓ`, рост, ряд, оценка `Θ₀` |
| `StrongCarleson/SmallHeightsIter.lean` | 263 | `L_ℓ ≤ N+1`, итерация (9.6), (9.12), первая оценка (9.7) |
| `StrongCarleson/CoarseCountCross.lean` | 98 | первое пересечение, ближайшая принятая пара, `#𝓛(x) ≤ 𝒩(x)` |
| `StrongCarleson/CoarseCount.lean` | 86 | `∫ 𝒩_ℓ ≤ L_ℓ`, **лемма 10.1** (`coarseCount_of`) |
| `StrongCarleson/SmallHeightsTree.lean` | 198 | деревья раздела 9.2, `m{H^*>T} ≤ m{𝖦^*>T} + sup L₀` |
| `StrongCarleson/SmallHeightsBands.lean` | 262 | кратность полос по `T = 4^{-n}`, диадическая сумма слоёв |
| `StrongCarleson/SmallHeights.lean` | 169 | (9.13), **предложение 9.1** (`smallHeights_of`) |

Для потребителей достаточно `public import StrongCarleson.SmallHeights` (тянет все остальные).
Все теоремы доказаны без `sorry`; аксиомы — `propext`, `Classical.choice`, `Quot.sound`.
Единственный вход — гипотезы-интерфейсы `RecursionStep pstar ϱ C M0` и `StrongMaxBound p C₄`.

## Главные теоремы

```lean
theorem coarseCount_of {p pstar ϱ C : ℝ} {M0 : ℕ} (hp : 1 ≤ p) (hpstar : 0 < pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hC : 0 < C) (hM0 : 1 ≤ M0) (hϱ : rho0 ≤ ϱ)
    (hR : RecursionStep pstar ϱ C M0) :
    ∃ C₆ C', 0 < C₆ ∧ 0 < C' ∧ CoarseCount p C₆ C'
```
**Лемма 10.1.** Константы: `C₆ = 4·C₂` (`C₂` из `ThetaL_zero_le`), `C' = lcConst p ϱ C M0 + 1`.
Гипотеза `hϱ` используется только как `0 ≤ ϱ` (чтобы `Ξ₀ ≥ 1`).

```lean
theorem smallHeights_of {p pstar ϱ C C₄ : ℝ} {M0 : ℕ} (hp : 1 ≤ p) (hpstar : 0 < pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hC : 0 < C) (hM0 : 1 ≤ M0)
    (hR : RecursionStep pstar ϱ C M0) (hS : StrongMaxBound p C₄) : ∃ C', SmallHeights p C'
```
**Предложение 9.1.** Константа `C' = shConst p ϱ C C₄ M0 D₀`, `D₀` из `exists_bandDepth`.
Гипотезы `rho0 ≤ ϱ` здесь **нет** (она не нужна); знак `C₄` не требуется.

## `SmallHeightsParams.lean`

Действует `variable {M0 : ℕ} {σ B ϱ p pstar : ℝ} {ℓ : ℕ}`.

```lean
def AL (M0 : ℕ) (B : ℝ) (ℓ : ℕ) : ℝ :=
  4 ^ (ℓ + 1) * ((M0 : ℝ) ^ 2 * ((waitL M0 B ℓ : ℝ) + 1) ^ 2)
def aConst (M0 : ℕ) : ℝ := 4 * (M0 : ℝ) ^ 2 * ((M0 : ℝ) + 22) ^ 2
```
`A_ℓ = σ/q_ℓ = 4^{ℓ+1}𝖬₀²(𝗺_ℓ+1)²` и константа `4𝖬₀²(𝖬₀+22)²` из оценки `A_ℓ`.

```lean
theorem one_le_aConst (hM0 : 1 ≤ M0) : 1 ≤ aConst M0
theorem one_le_AL (hM0 : 1 ≤ M0) : 1 ≤ AL M0 B ℓ
theorem AL_pos (hM0 : 1 ≤ M0) : 0 < AL M0 B ℓ
theorem qL_eq (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : qL M0 σ B ℓ = σ / AL M0 B ℓ
theorem qL_pos (hM0 : 1 ≤ M0) (hσ : 0 < σ) : 0 < qL M0 σ B ℓ
theorem div_qL (hσ : 0 < σ) : σ / qL M0 σ B ℓ = AL M0 B ℓ
theorem XiL_eq (hσ : 0 < σ) :
    XiL ϱ M0 σ B ℓ = 64 * Real.exp (4 * (ϱ + 2)) * AL M0 B ℓ ^ (3 / 2 : ℝ)
```
Явный вид `q_ℓ`, `σ/q_ℓ`, `Ξ_ℓ`; `A_ℓ` не зависит от `σ`.

```lean
theorem waitL_of_le_one (hB : B ≤ 1) : waitL M0 B ℓ = waitL M0 1 ℓ
theorem AL_of_le_one (hB : B ≤ 1) : AL M0 B ℓ = AL M0 1 ℓ
```
При `B ≤ 1` (`max(1,B) = 1`) время ожидания и `A_ℓ` не зависят от `B`.

```lean
theorem waitL_add_one_le (hB : 0 ≤ B) :
    (waitL M0 B ℓ : ℝ) + 1 ≤ ((M0 : ℝ) + 22) * ((1 + B) * (1 + ℓ))
theorem AL_le (hB : 0 ≤ B) :
    AL M0 B ℓ ≤ aConst M0 * (4 ^ ℓ * ((1 + B) ^ 2 * (1 + (ℓ : ℝ)) ^ 2))
```
`σ/q_ℓ ≤ 4𝖬₀²(𝖬₀+22)²·4^ℓ(1+B)²(1+ℓ)²`.

```lean
theorem pstar_pow_mul_AL_rpow_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hM0 : 1 ≤ M0) (hB : 0 ≤ B) :
    pstar ^ ℓ * AL M0 B ℓ ^ (p + 3 / 2 : ℝ) ≤
      aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + B) ^ (2 * p + 3) *
        ((1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ (2 * p + 3))
```
Общий член ряда (9.12) мажорируется `(1/2)^ℓ(1+ℓ)^{2p+3}`.

```lean
theorem summable_geomWeight (s : ℝ) :
    Summable fun ℓ : ℕ => (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ s
def geomWeight (s : ℝ) : ℝ := ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ s
theorem geomWeight_nonneg (s : ℝ) : 0 ≤ geomWeight s
theorem sum_geomWeight_le (s : ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, (1 / 2 : ℝ) ^ ℓ * (1 + (ℓ : ℝ)) ^ s ≤ geomWeight s
```
Сходимость ряда `∑ (1/2)^ℓ (1+ℓ)^s` для любого вещественного `s`, его сумма и оценка частичных сумм.

```lean
theorem ThetaL_nonneg (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ) (ℓ : ℕ) : 0 ≤ ThetaL ϱ M0 σ B ℓ
theorem ThetaL_zero_le (hϱ : 0 ≤ ϱ) (hM0 : 1 ≤ M0) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ σ B : ℝ, 0 < σ → 0 ≤ B →
      ThetaL ϱ M0 σ B 0 ≤ C₂ * (1 + Real.log (1 + B))
```
Вторая оценка (9.7): `Θ₀ ≲ 1 + log(1+B)` (для любого `B ≥ 0`, не только `max σ σ²`).

## `SmallHeightsIter.lean`

Действует `variable {α : ℕ → ℂ} {N : ℕ} {𝒯 : Finset Arc} {ϱ σ B p pstar C ς : ℝ} {M0 ℓ : ℕ} {J : Arc}`.

```lean
theorem crossSet_subset_range (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ς : ℝ) (J : Arc) :
    crossSet α N 𝒯 ς J ⊆ Finset.range (N + 1)
theorem crossSet_of_notMem (h : J ∉ 𝒯) : crossSet α N 𝒯 ς J = ∅
theorem accL_of_notMem (h : J ∉ 𝒯) : accL α N 𝒯 ϱ M0 σ B ℓ J = ∅
```
Предложения — разрезы `≤ N`; вне дерева предложений и принятий нет.

```lean
theorem Lcount_eq_sum_arcsUpTo {n : ℕ} (h : ∀ J ∈ 𝒯, J.gen ≤ n) :
    Lcount α N 𝒯 ϱ M0 σ B ℓ =
      ∑ J ∈ arcsUpTo n, ((accL α N 𝒯 ϱ M0 σ B ℓ J).card : ℝ) * J.len
theorem Lcount_nonneg : 0 ≤ Lcount α N 𝒯 ϱ M0 σ B ℓ
theorem Lcount_le : Lcount α N 𝒯 ϱ M0 σ B ℓ ≤ N + 1
theorem sum_arcsUpTo_le_Lcount (n : ℕ) :
    ∑ J ∈ arcsUpTo n, ((accL α N 𝒯 ϱ M0 σ B ℓ J).card : ℝ) * J.len ≤
      Lcount α N 𝒯 ϱ M0 σ B ℓ
```
`L_ℓ` как сумма по всем дугам до поколения `n`; `0 ≤ L_ℓ ≤ N + 1` (для любого конечного `𝒯`,
без гипотез на `α`).

```lean
theorem le_sum_add_of_recursion {L t : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ ℓ, L ℓ ≤ t ℓ + r * L (ℓ + 1)) (n : ℕ) :
    L 0 ≤ ∑ ℓ ∈ Finset.range n, r ^ ℓ * t ℓ + r ^ n * L n
```
Абстрактная итерация рекурсии.

```lean
theorem measurableSet_band (hα : ∀ j < N, ‖α j‖ < 1) (ϱ q T : ℝ) :
    MeasurableSet (band α N ϱ q T)
theorem setIntegral_band_height_le (hα : ∀ j < N, ‖α j‖ < 1) (hp : 1 ≤ p) {q : ℝ} (hq : 0 < q)
    (T : ℝ) :
    ∫ x in band α N ϱ q T, height α N x ∂mT ≤
      (64 / q) ^ (p - 1) * ∫ x in band α N ϱ q T, height α N x ^ p ∂mT
theorem setIntegral_band_rpow_nonneg (hα : ∀ j < N, ‖α j‖ < 1) (ϱ q T p : ℝ) :
    0 ≤ ∫ x in band α N ϱ q T, height α N x ^ p ∂mT
theorem setIntegral_band_rpow_le_Ep (hα : ∀ j < N, ‖α j‖ < 1) (hp : 0 ≤ p) (ϱ q T : ℝ) :
    ∫ x in band α N ϱ q T, height α N x ^ p ∂mT ≤ Ep p α N
```
Полоса измерима; на полосе `g ≤ (64/q)^{p-1} g^p`; интегралы по полосе лежат в `[0, E_p]`.

```lean
theorem rpow_mul_Xi_div_mul_eq {A E : ℝ} (hσ : 0 < σ) (hA : 0 < A) :
    σ ^ p * (64 * E * A ^ (3 / 2 : ℝ) / (σ / A)) * (64 / (σ / A)) ^ (p - 1) =
      64 ^ p * E * A ^ (p + 3 / 2 : ℝ)
theorem rpow_mul_step_le (hα : ∀ j < N, ‖α j‖ < 1) (hp : 1 ≤ p) (hC : 0 ≤ C) (hM0 : 1 ≤ M0)
    (hσ : 0 < σ) :
    σ ^ p * (C * (XiL ϱ M0 σ B ℓ / qL M0 σ B ℓ) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ∂mT) ≤
      C * 64 ^ p * Real.exp (4 * (ϱ + 2)) * (AL M0 B ℓ ^ (p + 3 / 2 : ℝ) *
        ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ^ p ∂mT)
```
Один член (9.12): `σ^p (Ξ_ℓ/q_ℓ)(64/q_ℓ)^{p-1} = 64^p e^{4(ϱ+2)} (σ/q_ℓ)^{p+3/2}`.

```lean
theorem rpow_mul_Lcount_zero_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar) (hC : 0 ≤ C) (hM0 : 1 ≤ M0)
    (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1) (hσ : 0 < σ)
    (hB : B = max σ (σ ^ 2)) (h𝒯 : StoppedTree α N σ B 𝒯) (n : ℕ) :
    σ ^ p * Lcount α N 𝒯 ϱ M0 σ B 0 ≤
      C * 64 ^ p * Real.exp (4 * (ϱ + 2)) *
          ∑ ℓ ∈ Finset.range n, pstar ^ ℓ * AL M0 B ℓ ^ (p + 3 / 2 : ℝ) *
            ∫ x in band α N ϱ (qL M0 σ B ℓ) σ, height α N x ^ p ∂mT +
        σ ^ p * (pstar ^ n * (N + 1))
```
**(9.12)** с остатком после `n` итераций (`C_p = C·64^p·e^{4(ϱ+2)}`, `σ/q_ℓ = AL M0 B ℓ`).
`B` — свободная переменная с гипотезой `hB`; подставлять `(max_eq_right _).symm` при `σ ≥ 1`
и `(max_eq_left _).symm` при `σ ≤ 1`.

```lean
def lcConst (p ϱ C : ℝ) (M0 : ℕ) : ℝ :=
  C * 64 ^ p * Real.exp (4 * (ϱ + 2)) * (aConst M0 ^ (p + 3 / 2 : ℝ) * geomWeight (2 * p + 3))
theorem lcConst_nonneg (hC : 0 ≤ C) (hM0 : 1 ≤ M0) : 0 ≤ lcConst p ϱ C M0
theorem pstar_le_half (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) : pstar ≤ 1 / 2
theorem Lcount_zero_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar) (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2)
    (hC : 0 ≤ C) (hM0 : 1 ≤ M0) (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1)
    (hσ : 0 < σ) (hB : B = max σ (σ ^ 2)) (h𝒯 : StoppedTree α N σ B 𝒯) :
    Lcount α N 𝒯 ϱ M0 σ B 0 ≤
      lcConst p ϱ C M0 * σ ^ (-p) * (1 + B) ^ (2 * p + 3) * Ep p α N
```
**Первая оценка (9.7)** с явной константой `lcConst`.

## `CoarseCountCross.lean`

Действует `variable {α : ℕ → ℂ} {N : ℕ} {𝒯 : Finset Arc} {ς Θ : ℝ} {J : Arc} {b : ℕ}`.

```lean
theorem mem_crossSet :
    b ∈ crossSet α N 𝒯 ς J ↔ J ∈ 𝒯 ∧ b ≤ N ∧ ς ≤ dH (fwd α b J.center) ∧
      ∀ K : Arc, J ≤ K → K ≠ J → dH (fwd α b K.center) < ς
```
Характеризация предложений.

```lean
theorem exists_first_crossing (f : Arc → ℝ) (ς : ℝ) (J : Arc) (hJ : ς ≤ f J) :
    ∃ K, J ≤ K ∧ ς ≤ f K ∧ ∀ M : Arc, K ≤ M → M ≠ K → f M < ς
theorem exists_mem_crossSet (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯) (hJ : J ∈ 𝒯)
    (hb : b ≤ N) (h : ς ≤ dH (fwd α b J.center)) : ∃ K, J ≤ K ∧ b ∈ crossSet α N 𝒯 ς K
theorem exists_accAt_crossSet_near (hΘ : 0 ≤ Θ) (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯)
    (hJ : J ∈ 𝒯) (hb : b ≤ N) (h : ς ≤ dH (fwd α b J.center)) :
    ∃ K, J ≤ K ∧ ∃ b' ∈ accAt (crossSet α N 𝒯 ς) Θ K, |(b : ℝ) - b'| ≤ Θ * 2 ^ J.gen
```
Первое пересечение порога на пути от корня; оно даёт предложение на `K ⊇ J`; по (A2) есть принятая
пара на `K ⊇ J` в пределах `ΘΛ_J`. Нужна только замкнутость `𝒯` относительно предков.

```lean
theorem card_le_accCount_of_separated {L : Finset (ℕ × Arc)} {x : UnitAddCircle} {n₁ : ℕ}
    {D : ℝ} (hΘ : 0 ≤ Θ) (hD : 2 * Θ ≤ D) (hanc : ∀ J ∈ 𝒯, ∀ K : Arc, J ≤ K → K ∈ 𝒯)
    (hmem : ∀ p ∈ L, x ∈ p.2.set ∧ p.2.gen ≤ n₁ ∧ p.1 ≤ N)
    (hcross : ∀ p ∈ L, p.2 ∈ 𝒯 ∧ ς ≤ dH (fwd α p.1 p.2.center))
    (hsep : ∀ p ∈ L, ∀ p' ∈ L, p ≠ p' →
      D * max ((2 : ℝ) ^ p.2.gen) ((2 : ℝ) ^ p'.2.gen) < |(p.1 : ℝ) - p'.1|) :
    L.card ≤ accCount (crossSet α N 𝒯 ς) Θ n₁ x
```
`#𝓛(x) ≤ 𝒩(x)` для `2Θ`-разделённого списка пар с высотами `≥ ς` на ветви `x`.

## `CoarseCount.lean`

```lean
theorem lintegral_accCount_le (α : ℕ → ℂ) (N : ℕ) (𝒯 : Finset Arc) (ϱ : ℝ) (M0 : ℕ) (σ B : ℝ)
    (ℓ n₁ : ℕ) :
    ∫⁻ x, (accCount (crossSet α N 𝒯 (sigL σ ℓ)) (ThetaL ϱ M0 σ B ℓ) n₁ x : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (Lcount α N 𝒯 ϱ M0 σ B ℓ)
```
`∫ 𝒩_ℓ dm ≤ L_ℓ` (принятые пары поколения `≤ n₁`). Далее `coarseCount_of` (см. выше).

## `SmallHeightsTree.lean`

Действует `variable {α : ℕ → ℂ} {N : ℕ} {T ς Θ ϱ : ℝ} {M0 : ℕ} {J : Arc} {m n n₁ : ℕ}`.

```lean
theorem tendsto_center_arcOf (x : UnitAddCircle) :
    Tendsto (fun n => (arcOf n x).center) atTop (𝓝 (circ x))
theorem tendsto_dH_fwd_center (hα : ∀ j, ‖α j‖ < 1) (i : ℕ) (x : UnitAddCircle) :
    Tendsto (fun n => dH (fwd α i (arcOf n x).center)) atTop (𝓝 (height α i x))
```
Центры дуг ветви `x` сходятся к `e(x)`; высоты откликов в центрах сходятся к `H_i(x)`.

```lean
def shTree (α : ℕ → ℂ) (N : ℕ) (T : ℝ) (n₁ : ℕ) : Finset Arc :=
  open Classical in
  (arcsUpTo n₁).filter fun J =>
    (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ T) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < T
theorem mem_shTree :
    J ∈ shTree α N T n₁ ↔ J.gen ≤ n₁ ∧ (∀ K : Arc, J ≤ K → Gfun α N K.center ≤ T) ∧
      ∀ M : Arc, J ≤ M → M ≠ J → ∀ i ≤ N, dH (fwd α i M.center) < T
theorem stoppedTree_shTree (α : ℕ → ℂ) (N : ℕ) (T : ℝ) (n₁ : ℕ) :
    StoppedTree α N T T (shTree α N T n₁)
```
Дерево раздела 9.2 глубины `n₁` с порогом `T`; оно удовлетворяет (9.2) с `σ = B = T`.

```lean
theorem mem_shTree_iff_of_le (hmn : m ≤ n) (hJ : J.gen ≤ m) :
    J ∈ shTree α N T m ↔ J ∈ shTree α N T n
theorem accAt_crossSet_shTree_eq (hmn : m ≤ n) (hJ : J.gen ≤ m) :
    accAt (crossSet α N (shTree α N T m) ς) Θ J =
      accAt (crossSet α N (shTree α N T n) ς) Θ J
theorem accCount_shTree_mono (hmn : m ≤ n) (x : UnitAddCircle) :
    accCount (crossSet α N (shTree α N T m) ς) Θ m x ≤
      accCount (crossSet α N (shTree α N T n) ς) Θ n x
```
Принятие на дуге не зависит от глубины дерева; `𝒩₀` не убывает по `n₁`.

```lean
theorem exists_one_le_accCount (hα : ∀ j, ‖α j‖ < 1) (hT : 0 < T) (hςT : ς ≤ T) (hΘ : 0 ≤ Θ)
    {x : UnitAddCircle} (hx1 : T < maxHeight α N x)
    (hx2 : dyadMax (Gfun α N) x ≤ ENNReal.ofReal T) :
    ∃ n₁, 1 ≤ accCount (crossSet α N (shTree α N T n₁) ς) Θ n₁ x
theorem measure_maxHeight_gt_le (hα : ∀ j, ‖α j‖ < 1) (hT : 0 < T) {b : ℝ}
    (hb : ∀ n₁, Lcount α N (shTree α N T n₁) ϱ M0 T T 0 ≤ b) :
    (mT {x | T < maxHeight α N x}).toReal ≤
      (mT {x | ENNReal.ofReal T < dyadMax (Gfun α N) x}).toReal + b
```
Если `H^*(x) > T` и `𝖦^*(x) ≤ T`, то на ветви `x` есть принятая пара; отсюда
`m{H^* > T} ≤ m{𝖦^* > T} + sup_{n₁} L₀`.

## `SmallHeightsBands.lean`

```lean
theorem sum_setIntegral_le_of_card_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset ι) (E : ι → Set X) (hE : ∀ i ∈ s, MeasurableSet (E i)) {g : X → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) {k : ℕ}
    (hk : ∀ x, ∀ t ⊆ s, (∀ i ∈ t, x ∈ E i) → t.card ≤ k) :
    ∑ i ∈ s, ∫ x in E i, g x ∂μ ≤ k * ∫ x, g x ∂μ
theorem card_le_of_band {a b h : ℝ} {D : ℕ} (ha : 0 < a) (hab : b ≤ 4 ^ D * a) (t : Finset ℕ)
    (ht : ∀ n ∈ t, (4 : ℝ)⁻¹ ^ n * a ≤ h ∧ h ≤ (4 : ℝ)⁻¹ ^ n * b) : t.card ≤ D + 1
```
Семейство множеств кратности `≤ k`; число отрезков `[4^{-n}a, 4^{-n}b]`, содержащих данное число.

Далее `variable {α : ℕ → ℂ} {N M0 ℓ : ℕ} {ϱ p T : ℝ}`.

```lean
theorem exists_bandDepth (ϱ : ℝ) (hM0 : 1 ≤ M0) :
    ∃ D₀ : ℕ, ∀ ℓ : ℕ,
      64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ (D₀ + 6 * ℓ)
theorem mem_band_qL (hT : 0 < T) (hT1 : T ≤ 1) {x : UnitAddCircle}
    (hx : x ∈ band α N ϱ (qL M0 T T ℓ) T) :
    T * (64 * AL M0 1 ℓ)⁻¹ ≤ height α N x ∧
      height α N x ≤
        T * ((64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 / AL M0 1 ℓ)
theorem sum_setIntegral_band_le (hα : ∀ j < N, ‖α j‖ < 1) (hp : 0 ≤ p) (hM0 : 1 ≤ M0) {D : ℕ}
    (hD : 64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ D) (M : ℕ) :
    ∑ n ∈ Finset.range M,
        ∫ x in band α N ϱ (qL M0 ((4 : ℝ)⁻¹ ^ n) ((4 : ℝ)⁻¹ ^ n) ℓ) ((4 : ℝ)⁻¹ ^ n),
          height α N x ^ p ∂mT ≤
      ((D + 1 : ℕ) : ℝ) * Ep p α N
```
`64Ξ_ℓ² ≤ 4^{D₀+6ℓ}`; полоса при `σ = B = T ≤ 1` есть `{T·a ≤ g ≤ T·b}`;
`∑_n ∫_{Bd_{ℓ,4^{-n}}} g^p ≤ (D+1) E_p`.

```lean
theorem sum_rpow_ite_le_of_nonneg {y : ℝ} (hp : 1 ≤ p) (hy : 0 ≤ y) (M : ℕ) :
    ∑ n ∈ Finset.range M, (if (4 : ℝ)⁻¹ ^ n < y then ((4 : ℝ)⁻¹ ^ n) ^ p else 0) ≤
      4 / 3 * y ^ p
theorem sum_rpow_mul_measure_lt_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {f : X → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hI : ∫⁻ x, f x ^ p ∂μ ≤ ENNReal.ofReal c) (M : ℕ) :
    ∑ n ∈ Finset.range M,
        ((4 : ℝ)⁻¹ ^ n) ^ p * (μ {x | ENNReal.ofReal ((4 : ℝ)⁻¹ ^ n) < f x}).toReal ≤
      4 / 3 * c
```
Диадическая сумма слоёв: `∑_n T_n^p μ{f > T_n} ≤ (4/3) ∫ f^p`, `T_n = 4^{-n}`.

## `SmallHeights.lean`

Действует `variable {α : ℕ → ℂ} {N M0 : ℕ} {p pstar ϱ C T : ℝ}`.

```lean
theorem rpow_mul_measure_maxHeight_gt_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar) (hC : 0 ≤ C)
    (hM0 : 1 ≤ M0) (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1) (hT : 0 < T)
    (hT1 : T ≤ 1) (k : ℕ) :
    T ^ p * (mT {x | T < maxHeight α N x}).toReal ≤
      T ^ p * (mT {x | ENNReal.ofReal T < dyadMax (Gfun α N) x}).toReal +
        (C * 64 ^ p * Real.exp (4 * (ϱ + 2)) *
            ∑ ℓ ∈ Finset.range k, pstar ^ ℓ * AL M0 1 ℓ ^ (p + 3 / 2 : ℝ) *
              ∫ x in band α N ϱ (qL M0 T T ℓ) T, height α N x ^ p ∂mT +
          T ^ p * (pstar ^ k * (N + 1)))
```
**(9.13)** с остатком после `k` итераций, для любого `0 < T ≤ 1`.

```lean
theorem sum_weight_band_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hM0 : 1 ≤ M0) (hα : ∀ j < N, ‖α j‖ < 1)
    {D₀ : ℕ} (hD₀ : ∀ ℓ : ℕ,
      64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ (D₀ + 6 * ℓ))
    (k M : ℕ) :
    ∑ ℓ ∈ Finset.range k, pstar ^ ℓ * AL M0 1 ℓ ^ (p + 3 / 2 : ℝ) *
        ∑ n ∈ Finset.range M,
          ∫ x in band α N ϱ (qL M0 ((4 : ℝ)⁻¹ ^ n) ((4 : ℝ)⁻¹ ^ n) ℓ) ((4 : ℝ)⁻¹ ^ n),
            height α N x ^ p ∂mT ≤
      aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + 1) ^ (2 * p + 3) * ((D₀ : ℝ) + 6) *
        geomWeight (2 * p + 4) * Ep p α N
```
Двойная сумма по уровням и порогам интегралов по полосам.

```lean
def shConst (p ϱ C C₄ : ℝ) (M0 D₀ : ℕ) : ℝ :=
  4 / 3 * max C₄ 0 + C * 64 ^ p * Real.exp (4 * (ϱ + 2)) *
    (aConst M0 ^ (p + 3 / 2 : ℝ) * (1 + 1) ^ (2 * p + 3) * ((D₀ : ℝ) + 6) *
      geomWeight (2 * p + 4))
theorem sum_rpow_mul_measure_maxHeight_gt_le (hp : 1 ≤ p) (hps0 : 0 ≤ pstar)
    (hps : pstar * 4 ^ (p + 3 / 2 : ℝ) ≤ 1 / 2) (hC : 0 ≤ C) (hM0 : 1 ≤ M0)
    (hR : RecursionStep pstar ϱ C M0) (hα : ∀ j, ‖α j‖ < 1) {C₄ : ℝ}
    (hI : ∫⁻ x, dyadMax (Gfun α N) x ^ p ∂mT ≤ ENNReal.ofReal (C₄ * Ep p α N)) {D₀ : ℕ}
    (hD₀ : ∀ ℓ : ℕ,
      64 * (64 * Real.exp (4 * (ϱ + 2)) * AL M0 1 ℓ ^ (3 / 2 : ℝ)) ^ 2 ≤ 4 ^ (D₀ + 6 * ℓ))
    (k M : ℕ) :
    ∑ n ∈ Finset.range M,
        ((4 : ℝ)⁻¹ ^ n) ^ p * (mT {x | (4 : ℝ)⁻¹ ^ n < maxHeight α N x}).toReal ≤
      shConst p ϱ C C₄ M0 D₀ * Ep p α N + M * (pstar ^ k * (N + 1))
```
Константа предложения 9.1 и оценка (9.1) с остатком `M p_*^k (N+1)` при `∀ j, ‖α j‖ < 1`;
`smallHeights_of` получается пределом `k → ∞` и заменой `α` на `truncCoeff α N`.

## Отличия от рукописи (формулировки интерфейсов не затронуты)

- **[изменение]** В сумме по порогам члена с `𝖦^*` вместо `(1 − 4^{-p})^{-1}` стоит `4/3`
  (верно при `p ≥ 1`); вместо (5.13) используется прямо `StrongMaxBound`.
- **[уточнение]** Число полос, содержащих данное значение `g`, оценено через `D₀ + 6ℓ + 1`
  (`64Ξ_ℓ² ≤ 4^{D₀+6ℓ}`) вместо `1 + log₄(64Ξ_ℓ²)`; показатель в итоговом ряде — `2p+4`, как в рукописи.
- **[уточнение]** «Первая дуга ветви, где высота достигает `T`» берётся как наименьшее поколение `n₀`
  с `∃ i ≤ N, dH(u_i(z_{arcOf n₀ x})) ≥ T`; дерево глубины `n₀` уже содержит эту дугу, а возрастание
  множеств `{𝒩₀ ≥ 1}` по `n₁` доказано отдельно (`accCount_shTree_mono`).
- Предельный переход `n → ∞` в итерации делается после суммирования по порогам (остаток
  `M p_*^k (N+1) → 0`), а не для каждого `T` отдельно.
