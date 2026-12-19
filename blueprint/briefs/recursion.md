# Задание: предложение 9.2, рекурсия (9.6)

Рукопись: `strong Carleson/strong Carleson.tex`, раздел 9.1 (строки 1450–1600): дерево (9.2), параметры (9.4),
предложения и принятия, доказательство предложения 9.2 до абзаца «Iteration» (не включая
его). Блупринт: `blueprint/s09.md`. Готовые определения — `StrongCarleson/StoppedDefs.lean`
(`crossSet`, `sigL`, `waitL`, `qL`, `XiL`, `kL`, `ThetaL`, `accL`, `Lcount`, `RecursionStep`) и
`StrongCarleson/CountDefs.lean` (`StoppedTree`, `BranchLists`, `Separated`, `Xi`, `band`, `dRho`,
`PackingFailures`, `DisplacementBound`) — **не менять**. Готовые зависимости (API в
`blueprint/api/`): `TreeGreedy.md` ((A1) `accAt_sep_of_le`/`accAt_sep_of_mem`, (A2)
`exists_accAt_near`, `mem_accAt_iff`, счётчики `lintegral_card_filter_arc`,
`lintegral_card_filter_mem`, `lintegral_card_of_arcOf_const`, `accCount_eq_card`, …),
`Motion.md` (`motion`, `propagation_fwd`, `propagation_bwd`, `abs_hdist_fwd_sub_hdist_bwd`),
`Mismatch.md` (`dH_bwd_le_sq` (9.3), `Dmis_le_Gfun`), `Dyadic.md`
(`Arc.hdist_center_parent_center_le`, `Arc.norm_center_sub_center_le`, …), `Hyperbolic.md`
(`hdist_triangle`, `hdist_zero_left_eq_rr`, `rr_sub_rr_quarter`, `rr_monotone`, `rr_le_Psi`,
`Psi`), `Harnack.md` (`harnackConst`). Файлы: `StrongCarleson/Recursion*.lean` (каждый ≤ ~400
строк, доказательства ≤ ~80 строк).

## Итоговая теорема

```lean
theorem recursionStep_of {pstar ϱ ε₀ C : ℝ} (hp : 0 < pstar) (hϱ : rho0 ≤ ϱ) (hε : 0 < ε₀)
    (hC : 0 < C) (hD : DisplacementBound pstar (3 / 64) ϱ ε₀) (hF : PackingFailures ϱ C) :
    ∃ M₁ : ℕ, ∀ M0 : ℕ, M₁ ≤ M0 → RecursionStep pstar ϱ C M0
```

## План (проверен; `c_* = 3/64`, `c = 3/16 = 4c_*`)

Фиксируем `σ > 0`, `B = max σ (σ^2)`, дерево `𝒯`, уровень `ℓ`; `ς = sigL σ ℓ`,
`q = qL M0 σ B ℓ`, `k = kL …`, `𝗺 = waitL M0 B ℓ`, `Θ = ThetaL … ℓ`, `Θ' = ThetaL … (ℓ+1)`.
`sigL σ (ℓ+1) = ς/4`. `Λ_J = 2 ^ J.gen`. Принятая пара уровня `ℓ`: `J ∈ 𝒯`, `b ∈ accL … ℓ J`.

**Требования на `𝖬₀`** (все выполняются при `M0 ≥ M₁`; `C' = 2 * harnackConst ϱ`):
(i) `1 ≤ M0`, `C'/M0 ≤ c/4`; (ii) `(4√2(1+π) + 4)/M0 ≤ c_*`; (iii) `M0^{-2} ≤ ε₀`;
(iv) (9.11): для всех `σ > 0`, `ℓ`:
`ThetaL ϱ M0 σ B (ℓ+1) * 2^{-𝗺} * √B * e^{4B} ≤ √ς / M0`
(проверка: `Θ' ≤ C_ϱ(1 + ℓ + log M0 + log(1+B))`, `√(B/σ) ≤ 1 + B`,
`2^{-⌈20 max(1,B)⌉} e^{4B} ≤ e^{-9B}`, множитель `2^{-M0-2ℓ}·2^{ℓ+1}`; `M0 log M0·2^{-M0} → 0`);
(v) `2^{2-𝗺} ≤ e^{-4B}` (верно всегда: `𝗺 ≥ 20 max(1,B)`); (vi) `Θ ≥ 12·2^{d}·k + 2`, `Θ ≥ 2`
(верно всегда, `k ≥ 1`).

**Поточечная лемма (фазы).** Пусть `(b, J)` принята на уровне `ℓ` и нет неудач:
`(NF) ∀ K, J ≤ K → ∀ i ≤ N, |(i:ℝ) - b| ≤ 2 ^ J.gen → Passes α N ϱ q i K`.
Тогда существуют `I ∈ 𝒯`, `j ∈ accL … (ℓ+1) I`, `Q` такие, что `J ≤ Q`, `Q ≤ I`,
`|(b:ℝ) - j| ≤ 2 ^ J.gen`, `∀ K, Q ≤ K → K ≤ I → Passes α N ϱ q j K` и
`3/64 * Psi ς ≤ hdist (fwd α j Q.center) (fwd α j I.center)`.

Шаги:
0. `J'` — первая дуга на пути от корня к `J` с `dH (fwd α b J'.center) ≥ ς/4`; `J' ≠ root`
   (`fwd α b 0 = 0`); `P = J'.parent`, `dH (u_b z_P) < ς/4`; `b ∈ crossSet α N 𝒯 (ς/4) J'`.
   (9.8): `hdist (u_b z_J) (u_b z_P) ≥ rr ς - rr (ς/4) ≥ (3/16) Psi ς`.
1. Фаза 1. Дуги от `J'` вниз к `J`, не более `𝗺 + 1` штук, последняя — `M`
   (`M = J`, если `J.gen ≤ J'.gen + 𝗺`, иначе предок `J` поколения `J'.gen + 𝗺`). На каждой
   тест `b` проходит (NF). Лемма 7.2 (`motion` с `z = K.parent.center`,
   `hdist z_{K⁻} z_K ≤ ϱ₀ ≤ ϱ`): `hdist (u_b z_{K⁻}) (u_b z_K) ≤ C' Psi q`. Сумма от `P` до `M`:
   `≤ C'(𝗺+1) Psi q ≤ (C'/M0) Psi ς ≤ (c/4) Psi ς` (так как `Psi q ≤ Psi ς/(M0(𝗺+1))`).
   Значит `M ≠ J`, `M.gen = J'.gen + 𝗺`, и (9.9): `hdist (u_b z_J) (u_b z_M) ≥ (3/4)c Psi ς`.
2. Фаза 2. (A2) для предложения `(b, J')` уровня `ℓ+1`: `I ≥ J'`, `j ∈ accL … (ℓ+1) I`,
   `l := |b - j| ≤ Θ'·2^{J'.gen} = Θ' 2^{-𝗺} Λ_M`. Из (iv): `l·y·√B·e^{4B} ≤ √ς/M0` при
   `y = M.len`; в частности `l ≤ Λ_M ≤ Λ_J`, поэтому по (NF) тесты `j` проходят на всех
   `K ≥ J`.
3. Перенос. `w = z_M`, `z = z_J`. `M` — строгий предок `J ∈ 𝒯`: `dH (u_i w) < B`,
   `dH (s_i w) ≤ 4B` (`dH_bwd_le_sq`, `Dmis ≤ Gfun ≤ σ ≤ B`), `H = 4B`.
   `‖z - w‖ ≤ (1+π) y`, `1 - ‖w‖² ≤ 2y ≤ 2^{1-𝗺} ≤ e^{-4B}/2`. Лемма 7.1 между разрезами `b`
   и `j`: ошибка `ϖ ≤ 2√2(1+π)·l·y·√(4B)·e^{4B} ≤ 4√2(1+π)√ς/M0`. Если `j ≤ b`:
   `𝘅_b ≤ 𝘅_j + ϖ` (`𝘅_i = hdist (u_i z) (u_i w)`); если `b < j`: `𝘆_b ≤ 𝘆_j + ϖ` и (7.2) с
   `Dmis ≤ q` в `z_J`, `z_M` для обоих разрезов (центр дуги лежит в её тестовом шаре):
   `𝘅_b ≤ 𝘅_j + ϖ + 4 rr q`. `rr q ≤ Psi q ≤ Psi ς/M0`, `√ς ≤ Psi ς`. Итог:
   `𝘅_j ≥ 3c_* Psi ς - (4√2(1+π)+4) Psi ς/M0 ≥ 2c_* Psi ς`.
4. Неравенство треугольника: для `Q = M` или `Q = J`
   `hdist (u_j z_Q) (u_j z_I) ≥ c_* Psi ς`; `J ≤ Q ≤ J' ≤ I`.

**Подсчёт.** `n₁` — максимум поколений дуг `𝒯`. Для каждой принятой пары `(b, J)` уровня `ℓ`
либо есть неудача — запись `(i, K)`: `J ≤ K`, `i ≤ N`, `|i - b| ≤ Λ_J`,
`¬Passes α N ϱ q i K` (выбрать через `Classical.choose`), либо партнёр из поточечной леммы.
- Неудачи: список `𝓛(x)` записей принятых пар `(b, J)`, `x ∈ J.set`, с неудачей. Записи разных
  пар различны и разделены: `|i₁ - i₂| > (Θ - 2) max(Λ_{J₁}, Λ_{J₂}) ≥
  12·2^{d}·k·max(Λ_{K₁}, Λ_{K₂})` ((A1)). `BranchLists N n₁ 𝓛`; `Gfun α N K.center ≤ σ`
  (`K ∈ 𝒯`). `PackingFailures` с `q`, `T = σ`, `k`: `∫⁻ #𝓛 ≤ C (Ξ/q) ∫_{band} height`.
- Проходящие: на ветви `x` партнёры разных пар различны (общий партнёр дал бы
  `|b₁ - b₂| ≤ 2 max Λ`, противоречие с (A1)); `x ∈ Q.set ⊆ S(j, I)`, где `S(j, I)` —
  множество из `DisplacementBound` для `J₀ = I`, дерева `{Q ∈ 𝒯 | Q ≤ I}`, параметров
  `(ς, q)` (`q ≤ ε₀ ς` по (iii)). Значит число проходящих пар на ветви `x` не больше числа
  принятых пар `(j, I)` уровня `ℓ+1` с `x ∈ S(j, I)`; интегрирование:
  `∑ mT(S(j, I)) ≤ pstar · Lcount … (ℓ+1)`.
- `Lcount … ℓ = ∫ (число принятых пар уровня ℓ на ветви x) dm` — сумма двух интегралов.

Сделай всё без `sorry`. Константы внутри доказательства можно менять, формулировку
`RecursionStep` и итоговой теоремы — нельзя. В конце запиши `blueprint/api/Recursion.md` и
дай отчёт по правилам `blueprint/AGENT-BRIEF.md`. Если шаг не проходит математически —
остановись на нём и точно опиши проблему в отчёте; дополнительных гипотез не вводить.
