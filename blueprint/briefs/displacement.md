# Задание: лемма 8.1 (смещение на цепочке проходящих тестов)

Зависимости (готовые модули, читать API в `blueprint/api/`): `Hyperbolic.md`, `Dyadic.md`,
`Harnack.md` (`harmonic_le_of_frontier_le`, `harnackConst`), `Motion.md` (`motion`),
`StrongCarleson/EntropyHarmonic.lean` (`harmonicAt_dd_add_dd_sub_Dmis`), `Entropy.lean`
(`Dmis_nonneg`), `TestDefs.lean` (`testBall`, `Passes`), `ArcDefs.lean`. Рукопись: раздел 8
(`NLFT-Part-3.tex`, строки 1375–1432). Блупринт: `blueprint/s08.md`.

Файлы (имена начинаются с `Displacement`): `DisplacementKernel.lean` (функция `𝗵_𝒥` и её
оценки), `DisplacementRegion.lean` (область `Ω`, выбор дуги `K`), `Displacement.lean` (итог).

## Формулировка

```lean
theorem displacement {pstar cstar : ℝ} (hp : 0 < pstar) (hp1 : pstar < 1) (hc : 0 < cstar) :
    ∃ ϱ : ℝ, rho0 ≤ ϱ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (α : ℕ → ℂ) (N j : ℕ), (∀ i, ‖α i‖ < 1) → j ≤ N →
      ∀ (σ q : ℝ), 0 < σ → 0 < q → q ≤ ε₀ * σ →
      ∀ (J₀ : Arc) (𝒯 : Finset Arc), (∀ J ∈ 𝒯, J ≤ J₀) →
        mT (⋃ J ∈ {J ∈ 𝒯 | (∀ K : Arc, J ≤ K → K ≤ J₀ → Passes α N ϱ q j K) ∧
            cstar * Psi σ ≤ hdist (fwd α j J.center) (fwd α j J₀.center)}, J.set) ≤
          ENNReal.ofReal (pstar * J₀.len)
```

`ϱ` должно зависеть только от `pstar` (в доказательстве это видно из явной формулы; в
формулировке достаточно порядка кванторов выше — но выбери `ϱ` до использования `cstar`,
и дай отдельную лемму-определение `def dispRadius (pstar : ℝ) : ℝ`, чтобы зависимость была
явной: итоговая теорема тогда имеет вид «для `ϱ = dispRadius pstar` существует `ε₀` …»).

## Доказательство (проверено на бумаге, константы явные)

Обозначения: `y₀ = J₀.len`, `z₀ = J₀.center`, `C₁` — константа леммы о сумме длин из
`Dyadic.md` (сумма длин попарно не пересекающихся дуг с `‖z − J.mid‖ ≤ R`, `J.len ≤ R`
не больше `C₁ R`; в рукописи `C₁ = 1 + π`), `η = pstar / (2 (1+π)²)`.

1. «Хорошие» дуги — элементы `𝒯` с условиями (1), (2). `𝒥` — максимальные по включению
   хорошие дуги (нет хорошего строгого предка в `𝒯`). Они попарно не пересекаются (дуги
   вложены или не пересекаются) и покрывают объединение; каждая строго меньше `J₀`
   (для `J₀` условие (2) ложно: расстояние `0 < cstar·Psi σ`), поэтому `2·J.len ≤ y₀`;
   `∑_{J∈𝒥} J.len ≤ y₀`; `mT(S) ≤ ∑_{J∈𝒥} J.len`. Если `𝒥 = ∅`, утверждение тривиально.
2. `hker 𝒥 z := ∑ J ∈ 𝒥, J.len * (1 - ‖z‖^2) / ‖z - J.mid‖^2`. Гармонична в каждой точке,
   не равной ни одному `J.mid` (слагаемое — `J.len * Re((J.mid + z)/(J.mid − z))`,
   `AnalyticAt.harmonicAt_re`), непрерывна там же; равна `0` при `‖z‖ = 1`, `z ≠ J.mid`.
3. (8.1): `‖z₀ − J.mid‖ ≤ (1+π) y₀` (точка `J.mid = circ x`, `x ∈ J.set ⊆ J₀.set`),
   `1 − ‖z₀‖² ≥ y₀`, значит `∑ J.len ≤ (1+π)² y₀ · hker 𝒥 z₀`.
4. `Ω := {z | ‖z‖ < 1 ∧ η < hker 𝒥 z ∧ ∀ J ∈ 𝒥, J.len < ‖z − J.mid‖}` — открыто, ограничено.
   `closure Ω ⊆ Ω' := {z | ‖z‖ < 1 ∧ η ≤ hker 𝒥 z ∧ ∀ J ∈ 𝒥, J.len ≤ ‖z − J.mid‖}`
   (на единичной окружности вне полюсов `hker = 0 < η` и `hker` там непрерывна, поэтому
   точки окружности не лежат в замыкании; полюсы исключены условием на расстояние).
   `frontier Ω ⊆ {z ∈ Ω' | hker 𝒥 z = η ∨ ∃ J ∈ 𝒥, ‖z − J.mid‖ = J.len}`.
   `z₀ ∈ Ω`, если `η < hker 𝒥 z₀` (расстояния: `‖z₀ − J.mid‖ ≥ 1 − ‖z₀‖ = y₀ ≥ 2 J.len`).
5. (8.2) для `z ∈ Ω'`, `y = 1 − ‖z‖`, `r = min_{J∈𝒥} ‖z − J.mid‖` (`r ≥ y`):
   `hker 𝒥 z ≤ 2 y₀ / y` (каждое слагаемое `≤ J.len·2y/y²`);
   `hker 𝒥 z ≤ 8 C₁ y / r` (кольца `2ⁿ r ≤ ‖z − J.mid‖ < 2ⁿ⁺¹ r`: дуги с `‖z − J.mid‖ ≤ R`
   имеют `J.len ≤ R`, сумма их длин `≤ C₁ R`; слагаемое в `n`-м кольце
   `≤ J.len·2y/(2ⁿ r)²`; сумма по кольцу `≤ 4 C₁ y/(2ⁿ r)`; геометрическая прогрессия).
   Следствия: `r ≤ 8 C₁ y/η`, `y ≤ 2 y₀/η`.
6. Выбор `K` для `z ∈ Ω'`: пусть `J ∈ 𝒥` — ближайшая (`‖z − J.mid‖ = r`), `J.len ≤ r`.
   Существует `K` с `J ≤ K ≤ J₀` и `sinh (hdist z K.center) ≤ Cη`:
   - если `y > y₀`: `K = J₀` (`y₀ ≥ ηy/2`);
   - если `y < J.len`: `K = J` (`J.len ≤ r ≤ 8C₁y/η`);
   - иначе `K` — предок `J` с `y ≤ K.len < 2y` (длины предков `J.len·2^i ≤ y₀`).
   Во всех случаях `sinh (hdist z K.center) ≤ ‖z − K.center‖/√(y·K.len)` (лемма C4 из
   `Dyadic.md`) и `‖z − K.center‖ ≤ r + (1+π) K.len`. Явная `Cη` — максимум трёх оценок,
   например `Cη = (2+π)(8C₁/η + 2)·√(2/η)`. `dispRadius pstar := max rho0 (arsinh Cη)`.
   Следствие: `Dmis α N j z ≤ q` на `Ω'` (тест проходит на `K`, `hdist z K.center ≤ ϱ ≤ ϱ+2`).
7. Если `‖z − J.mid‖ = J.len` для `J ∈ 𝒥` (`z ∈ Ω'`), то `J` — ближайшая (середины
   непересекающихся дуг разделены: `‖J.mid − J'.mid‖ ≥ 2(J.len + J'.len)`), `r = J.len`,
   `y ≤ r ≤ 8C₁y/η`, `sinh (hdist z J.center) ≤ (2+π)√(8C₁/η) ≤ Cη`, т. е.
   `hdist z J.center ≤ ϱ`. По лемме 7.2 (`motion`, тест проходит на `J`):
   `hdist (fwd α j z) (fwd α j J.center) ≤ 2·harnackConst ϱ·Psi q`. По (2) и неравенству
   треугольника `hdist 𝔭 (fwd α j z) ≥ cstar·Psi σ − 2𝖧·Psi q ≥ (cstar/2)·Psi σ`, если
   `2𝖧·√ε₀ ≤ cstar/2` (`Psi q ≤ Psi (ε₀σ) ≤ √ε₀·Psi σ` при `ε₀ ≤ 1`, `Psi_mul_le`). Тогда
   `dd 𝔭 (fwd α j z) ≥ c²σ` с `c = min (cstar/2) 1` (`dd_ge_of_hdist_ge`), а
   `hker 𝒥 z ≤ 8C₁` (так как `y ≤ r`).
8. `𝔭 = fwd α j z₀`, `𝔳 = bwd α N j z₀`,
   `Bfun z = dd 𝔭 (fwd α j z) + dd 𝔳 (bwd α N j z) − Dmis α N j z + q` — гармонична в
   открытом круге; на `Ω'`: `Bfun ≥ dd 𝔭 (fwd α j z) ≥ 0`; `Bfun z₀ = q − Dmis z₀ ≤ q`.
   На `frontier Ω`: `hker − η − (C/σ)·Bfun ≤ 0` с `C = 8C₁/c²`. Принцип максимума
   (`harmonic_le_of_frontier_le`, функция гармонична в окрестности `closure Ω ⊆ Ω'`).
   Итог: либо `hker z₀ ≤ η`, либо `hker z₀ ≤ η + C q/σ ≤ η + C ε₀`;
   `mT(S) ≤ (1+π)² y₀ (η + C ε₀) ≤ pstar·y₀`, если `(1+π)² C ε₀ ≤ pstar/2`.
   `ε₀ := min 1 (min ((cstar/(4𝖧))²) (pstar/(2(1+π)² C)))`.
