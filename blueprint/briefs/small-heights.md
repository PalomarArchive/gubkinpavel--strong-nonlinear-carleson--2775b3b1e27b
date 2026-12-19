# Задание: итерация предложения 9.2, лемма 10.1, предложение 9.1

Рукопись: `strong Carleson/strong Carleson.tex`, абзац «Iteration» доказательства предложения 9.2 (строки
1600–1612), раздел 9.2 (строки 1614–1631), лемма 10.1 (строки 1643–1658). Блупринт:
`blueprint/s09.md`, `blueprint/s10.md`. Готовые определения — `StrongCarleson/StoppedDefs.lean`
(`RecursionStep`, `Lcount`, `accL`, `crossSet`, параметры (9.4)), `CountDefs.lean`
(`StoppedTree`, `BranchLists`, `Separated`, `CoarseCount`, `band`, `Xi`),
`MaximalDefs.lean` (`SmallHeights`, `StrongMaxBound`, `dyadMax`, `Gfun`) — **не менять**.
Зависимости (API в `blueprint/api/`): `TreeGreedy.md`, `MainTheorem.md` (`Ep`, `height_nonneg`,
`continuous_height`, `measurable_dyadMax`, `maxHeight_*`), `Mismatch.md` (`continuousOn_fwd`),
`Dyadic.md`, `StrongCarleson/ProductAnalytic.lean` (`height_eq_hfwd`, `truncCoeff`,
`height_truncCoeff`, `maxHeight_truncCoeff`), `ProductMatrix.lean` (`hfwd_eq_dH`). Файлы:
`StrongCarleson/SmallHeights*.lean`, `StrongCarleson/CoarseCount*.lean` (каждый ≤ ~400 строк).

Параметр `pstar` должен удовлетворять `pstar * 4 ^ (p + 3/2) ≤ 1/2` (в применении
`pstar = min (2^{-12}) (4^{-p-2})`).

## A. Итерация, (9.12) и (9.7)

Дано `hR : RecursionStep pstar ϱ C M0`, `0 < pstar`, `pstar * 4 ^ (p + 3/2 : ℝ) ≤ 1/2`,
`1 ≤ p`, `0 < C`, `1 ≤ M0`, `rho0 ≤ ϱ`. Для `σ > 0`, `B = max σ (σ^2)`, дерева
`StoppedTree α N σ B 𝒯` (`hα : ∀ j, ‖α j‖ < 1`):

- `Lcount … ℓ ≤ N + 1` (на ветви не более `N + 1` принятых пар; `sum_card_accAt_mul_len_le`),
  поэтому остаток `pstar^n (N+1) → 0` и
  `Lcount … 0 ≤ ∑' ℓ, pstar^ℓ * C * (Ξ_ℓ/q_ℓ) * ∫_{band_ℓ} height` (или в виде «для всех `n`
  частичная сумма плюс остаток»).
- (9.12): `σ^p * Lcount … 0 ≤ C' ∑_ℓ pstar^ℓ (σ/q_ℓ)^{p+3/2} ∫_{band_ℓ} height^p`
  (на полосе `height ≥ q_ℓ/64`, значит `height ≤ (64/q_ℓ)^{p-1} height^p`).
- `σ/q_ℓ = 4^{ℓ+1} M0² (𝗺_ℓ+1)² ≤ C''·4^ℓ (1+B)² (1+ℓ)²`; ряд
  `∑ (pstar 4^{p+3/2})^ℓ (1+ℓ)^{2p+3}` сходится. Итог (9.7):
  `∃ C₁, ∀ …, Lcount … 0 ≤ C₁ * σ^(-p) * (1+B)^(2p+3) * Ep p α N` и
  `∃ C₂, ∀ σ > 0, ThetaL ϱ M0 σ B 0 ≤ C₂ * (1 + Real.log (1 + B))`.

## B. Лемма 10.1

```lean
theorem coarseCount_of {p pstar ϱ C : ℝ} {M0 : ℕ} (hp : 1 ≤ p) … (hR : RecursionStep pstar ϱ C M0) :
    ∃ C₆ C', 0 < C₆ ∧ 0 < C' ∧ CoarseCount p C₆ C'
```

(`σ ≥ 1`, `B = σ² = max σ (σ^2)`. Каждая пара списка `(b, J)` с `dH (u_b z_J) ≥ σ/4 = sigL σ 0`:
первое пересечение `σ/4` на пути от корня — предложение уровня 0 на `K ≥ J`; по (A2) есть
принятая `(b', K')`, `K' ≥ K`, `|b - b'| ≤ Θ₀ Λ_K ≤ Θ₀ Λ_J`. При `2Θ₀ ≤ C₆(1 + log σ)` разные
пары списка дают разные принятые пары на ветви: `#𝓛(x) ≤ 𝒩₀(x)`; интеграл — `Lcount … 0`.)

## C. Предложение 9.1

```lean
theorem smallHeights_of {p pstar ϱ C C₄ : ℝ} {M0 : ℕ} (hp : 1 ≤ p) …
    (hR : RecursionStep pstar ϱ C M0) (hS : StrongMaxBound p C₄) : ∃ C', SmallHeights p C'
```

План. Переход от `∀ j < N` к `∀ j` — через `truncCoeff`. `T = 4^{-n}`, `σ = B = T ≤ 1`.
Дерево глубины `n₁`: дуги поколения `≤ n₁` с `Gfun ≤ T` в центре дуги и всех предков и со всеми
`dH (fwd α i ·) < T`, `i ≤ N`, в центрах строгих предков — `StoppedTree α N T T`.
Если `T < maxHeight α N x` и `dyadMax (Gfun α N) x ≤ ofReal T`, то при больших `n₁` на ветви
`x` есть принятая пара уровня 0 (`height α n x = dH (fwd α n (circ x))`, непрерывность,
центры дуг ветви сходятся к `circ x`; первая дуга ветви, где какая-то высота `≥ T`, лежит в
дереве; её разрез имеет предложение уровня 0 (`sigL T 0 = T/4`) на ней или выше; (A2)).
Поэтому `mT {T < H*} ≤ mT {ofReal T < dyadMax Gfun} + sup_{n₁} Lcount … 0` (множества
`{𝒩₀ ≥ 1}` возрастают по `n₁` — либо просто `liminf`/монотонная сходимость по тем `n₁`, для
которых точка покрыта). (9.13) из (9.12). При `σ = B = T ≤ 1` величины `A_ℓ = T/q_ℓ` и `Ξ_ℓ`
не зависят от `T`; полоса `band α N ϱ q_ℓ T = {T/(64A_ℓ) ≤ height ≤ Ξ_ℓ² T/A_ℓ}`; каждое
положительное значение `height` лежит не более чем в `1 + log₄(64Ξ_ℓ²)` полосах по `T = 4^{-n}`,
значит `∑_n ∫_{band_{ℓ,T_n}} height^p ≤ C(1+ℓ) Ep p α N`. Слагаемое с `Gfun`:
`∑_n T_n^p mT{ofReal T_n < dyadMax Gfun} ≤ (1 - 4^{-p})^{-1} ∫⁻ (dyadMax Gfun)^p ≤ C·C₄·Ep`
(`StrongMaxBound`). Итог — `SmallHeights p C'`.

Сделай всё без `sorry`. Формулировки интерфейсов менять нельзя. В конце запиши
`blueprint/api/SmallHeights.md` и дай отчёт по правилам `blueprint/AGENT-BRIEF.md`. Если шаг не
проходит математически — остановись на нём и опиши проблему; гипотез не добавлять.
