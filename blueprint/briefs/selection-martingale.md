# Задание: лемма 6.4 (отбор), вероятностная часть

Рукопись: `strong Carleson/strong Carleson.tex`, раздел 6.2 (строки 1183–1245). Блупринт: `blueprint/s06.md`,
раздел «Лемма 6.4». Готовые зависимости (API в `blueprint/api/`): `Selection.md`
(детерминированный процесс: `selState`, `selMerged`, `selSel`, `selPhi` и пункты 0–10),
`Chain.md` (цепь Пуассона: `chainMeasure`, `chainPt`, `chainEnd`, `chainFiltration`, `stepAvg`,
`setIntegral_chainPt_succ`, `integral_chainPt_of_mean`, …), `StrongCarleson/PackingDefs.lean`
(`PackingTriple`). Файлы: `StrongCarleson/SelectionMartingale*.lean` (каждый ≤ ~400 строк).

## Формулировки (менять нельзя; гипотезу наблюдения можно только ослаблять)

Цепь глубины `nstar + 1`: `μ = chainMeasure (nstar + 1)`, `Z_n = chainPt (nstar + 1) n θ`
(`n ≤ nstar + 1` — внутренние точки, `‖Z_n‖ = 1 − 2^{−n}`), `X = chainEnd (nstar + 1) θ`.
Списки — пары (разрез, поколение).

```lean
theorem selection_caseI {N : ℕ} {f t : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hT : PackingTriple N f t g)
    {k : ℕ} (hk : 1 ≤ k) {κ : ℝ} (hκ : 0 < κ) (nstar : ℕ)
    (cand : ℕ → (ℕ → ℝ) → Finset ℕ)
    (hcN : ∀ n θ, cand n θ ⊆ Finset.range (N + 1))
    (hcm : ∀ n ≤ nstar, ∀ j, MeasurableSet[chainFiltration n] {θ | j ∈ cand n θ})
    (hI : ∀ n ≤ nstar, ∀ θ, ∀ j ∈ cand n θ,
      κ ≤ t j (chainPt (nstar + 1) n θ) - f j (chainPt (nstar + 1) n θ) -
        Real.exp (-(k : ℝ)) * g (chainPt (nstar + 1) n θ))
    (d : ℕ) {η : ℝ} (hη : 0 < η) (𝓛 : UnitAddCircle → Finset (ℕ × ℕ))
    (h𝓛m : ∀ p, MeasurableSet {x | p ∈ 𝓛 x})
    (h𝓛 : ∀ x, ∀ p ∈ 𝓛 x, p.1 ≤ N ∧ p.2 + d ≤ nstar)
    (hobs : ∀ p : ℕ × ℕ, ENNReal.ofReal η * mT {x | p ∈ 𝓛 x} ≤
      chainMeasure (nstar + 1)
        {θ | p ∈ 𝓛 (chainEnd (nstar + 1) θ) ∧ p.1 ∈ cand (p.2 + d) θ})
    (hsep : ∀ x, ∀ p ∈ 𝓛 x, ∀ p' ∈ 𝓛 x, p ≠ p' →
      12 * k * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤ ENNReal.ofReal (g 0 / κ)

theorem selection_caseII (… те же hT, hk, hκ, nstar, cand, hcN, hcm …)
    (hII : ∀ n ≤ nstar, ∀ θ, ∀ j ∈ cand n θ,
      Real.exp (-(k : ℝ)) * g (chainPt (nstar + 1) n θ) ≤ κ ∧
      2 * κ ≤ f j (chainPt (nstar + 1) n θ) - stepAvg n (f j) (chainPt (nstar + 1) n θ) ∧
      2 * κ ≤ stepAvg n (t j) (chainPt (nstar + 1) n θ) - t j (chainPt (nstar + 1) n θ))
    (d : ℕ) {η : ℝ} (hη : 0 < η) {lam : ℝ} (hlam : 0 < lam) (𝓛 …) (h𝓛m) (h𝓛) (hobs)
    (hsep : ∀ x, ∀ p ∈ 𝓛 x, ∀ p' ∈ 𝓛 x, p ≠ p' →
      lam * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|) :
    ENNReal.ofReal η * ∫⁻ x, ((𝓛 x).card : ℝ≥0∞) ∂mT ≤
      ENNReal.ofReal (2 * (1 + 12 * k / lam) * (g 0 / κ))
```

Гипотеза `hobs` — интегральная форма условия «при почти всех `x` каждый разрез списка
является кандидатом на шаге `n(J) + d` с вероятностью `≥ η` при условии `X = x`» (из него она
следует интегрированием по множеству `{x | p ∈ 𝓛 x}`).

## План доказательства (проверен)

Для траектории `θ` положим `c_θ n := cand n θ`, `S_n(θ) := selState k II c_θ n`,
`Mg_n`, `Sel_n` — аналогично; `M_n(θ) := (Sel_n(θ)).card`. Из `selState_congr` и т. п.:
`S_{n+1}(θ)`, `Mg_n(θ)`, `Sel_n(θ)` — функции от `cand 0 θ, …, cand n θ`, значит принимают
конечное число значений (подмножества `range (N+1) ×ˢ range (N+1)`, `selState_le_N`) и
множества уровня `{θ | S_{n+1}(θ) = S}` измеримы относительно `chainFiltration n` (`n ≤ nstar`).

Для `z` в круге: `a s := f s z`, `b τ := t τ z`, `c0 := e^{−k} g z`,
`Φ(S, z) := selPhi a b c0 S`; `Φ⁻_n(θ) := Φ(S_n(θ), Z_n(θ))`.

1. **Одношаговое неравенство (поточечно).** Для `n ≤ nstar`, `z = Z_n(θ)`, `‖z‖ = 1 − 2^{−n}`:
   `∑ p ∈ S_{n+1}(θ), stepAvg n (h_p) z ≥ Φ(S_n(θ), z) + κ M_n(θ)`,
   где `h_p = t p.2 − f p.1 − e^{−k} g`. Доказательство: линейность `stepAvg`
   (нужна круговая интегрируемость — из непрерывности на шаре), `g_mean` даёт
   `stepAvg n g z = g z`, `t_sub` и `f_super` дают `db j := stepAvg n (t j) z − t j z ≥ 0`,
   `da j := f j z − stepAvg n (f j) z ≥ 0` при `j ≤ N`; поэтому левая часть равна
   `Φ(S_{n+1}, z) + ∑ p ∈ S_{n+1}, (db p.2 + da p.1)`. Далее:
   - слияние: `selPhi_selState_le_selMerged` с `H`: при `τ + k 2^n ≤ s' ≤ N`
     `t τ z − f s' z ≤ exp(−(s' − τ)(1 − ‖z‖)) g z ≤ e^{−k} g z` (`decouple`, `1 − ‖z‖ = 2^{−n}`,
     `g z ≥ 0`);
   - случай (I): `selPhi_selMerged_add_le_caseI` с `L = κ` (`hI`, `selSel_subset`); сумма
     инцидентностей `≥ 0`;
   - случай (II): `selPhi_selMerged_add_le_of_monotoneOn` с `L = −κ` (`t ≥ f`, `c0 ≤ κ`;
     монотонность `f_mono`, `t_mono`) и `selIncidence` с `w = 2κ`.
2. **Интегрирование.** `∫ Φ⁻_{n+1} dμ = ∫ ∑ p ∈ S_{n+1}(θ), stepAvg n h_p (Z_n) dμ`: разбить по
   значениям `S_{n+1}(θ) = S` (конечное число, множества из `chainFiltration n`) и применить
   `setIntegral_chainPt_succ` к каждой `h_p` (непрерывна на шаре). Отсюда
   `∫ Φ⁻_{n+1} ≥ ∫ Φ⁻_n + κ ∫ M_n` при `n ≤ nstar`.
3. **Оценка сверху.** `Φ⁻_n ≤ g(Z_n)` (`selPhi_selState_le` с `G = g z`), `∫ g(Z_{nstar+1}) dμ = g 0`
   (`integral_chainPt_of_mean`/`g_mean` при `w = 0`), `Φ⁻_0 = 0`. Итог:
   `κ ∑_{n ≤ nstar} ∫ M_n dμ ≤ g 0`.
4. **Подсчёт на траектории.** `L_θ := {(p.1, p.2 + d) | p ∈ 𝓛 (X θ), p.1 ∈ cand (p.2 + d) θ}`.
   Разделение переносится (`2^d·2^ν = 2^{ν+d}`), отображение инъективно. Пункты 8 и 10
   (`card_le_sum_card_selSel_caseI` — разделение в `ℕ`-форме, вывести из вещественного;
   `card_le_sum_card_selSel_caseII`) дают `card L_θ ≤ 𝖼 · ∑_{i ≤ nstar} M_i(θ)`,
   `𝖼 = 1` или `2(1 + 12k/lam)`.
5. **Наблюдение.** `∫ card L_θ dμ = ∑_p μ{θ | p ∈ 𝓛 (X θ) ∧ p.1 ∈ cand (p.2 + d) θ} ≥
   ∑_p η · m{x | p ∈ 𝓛 x} = η ∫ #𝓛 dm` (сумма по конечному множеству
   `range (N+1) ×ˢ range (nstar+1)`, `hobs`).

Сделай всё без `sorry`. В конце запиши `blueprint/api/SelectionMartingale.md` и дай отчёт по
правилам `blueprint/AGENT-BRIEF.md`. Если шаг плана неверен — остановись на нём и опиши
проблему в отчёте; дополнительных гипотез не вводить.
