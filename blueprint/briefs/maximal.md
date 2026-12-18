# Задание: (F8c), леммы 5.2 и 5.3

Зависимости: `blueprint/api/HLMaximal.md` (`HLmax`, `laverage_ball_le_HLmax`,
`measure_ofReal_lt_HLmax_le`, `lintegral_HLmax_rpow_le`), `PoissonCircle.md`, `Dyadic.md`,
`StrongCarleson/ProductAnalytic.lean` (`harmonicOnNhd_hfwd`, `height_eq_hfwd`: `gfun α N = hfwd α N`
гармонична в окрестности замкнутого круга, на окружности равна `height α N`), `Entropy.lean`
(`gfun_nonneg`), `StrongCarleson/CountDefs.lean` (интерфейс `ArcWeakType` — не менять),
`StrongCarleson/MaximalDefs.lean` (`dyadMax`, `Gfun`, `WeakMaxBound`, `StrongMaxBound`),
`MainTheorem.md` (свойства `height`, `Ep`). Рукопись: (F8) (строка 560), раздел 5.4
(строки 1045–1085). Блупринт: `blueprint/s05.md`, раздел 5.4.

Файлы (имена начинаются с `Maximal`): `MaximalNontangential.lean`, `MaximalPositive.lean`,
`MaximalBounds.lean`.

1. (F8c) Нетангенциальная оценка. Для `A ≥ 0` существует явная `C_A` такая, что для
   измеримой `φ : UnitAddCircle → ℝ`, `‖z‖ < 1`, `x` с `‖z − circ x‖ ≤ (1 + A)(1 − ‖z‖)`:
   `ENNReal.ofReal (poissonInt (fun y => |φ y|) z) ≤ ENNReal.ofReal C_A * HLmax φ x`
   (лучше сразу в `lintegral`-форме: `∫⁻ y, ofReal (P z y) * ‖φ y‖ₑ ≤ ofReal C_A * HLmax φ x`).
   Доказательство: шары метрики окружности `B_k = ball x (2^k (1−‖z‖))`, на `B_k \ B_{k−1}`
   ядро `P z y ≤ C·4^{−k}/(1−‖z‖)` (хорда сравнима с расстоянием на окружности:
   `‖circ x − circ y‖ ≥ 4·dist x y` при `dist ≤ 1/2`; `‖circ y − z‖ ≥ ‖circ y − circ x‖ −
   (1+A)(1−‖z‖)`), среднее по шару `≤ HLmax φ x`, `mT (ball) ≤ 2·radius`.
2. Лемма 5.2 для `𝖯 = poissonInt h`, `h ≥ 0` непрерывна: существует абсолютная `C₅` такая,
   что для дуги `I`, `λ > 0`, конечного множества дуг `𝒬` с `Q ≤ I` и
   `λ ≤ poissonInt h Q.center` при `Q ∈ 𝒬`:
   `mT (⋃ Q ∈ 𝒬, Q.set) ≤ ENNReal.ofReal (C₅ * I.len * poissonInt h I.center / λ)`.
   (Отношение ядер `P z_Q ξ / P z_I ξ ≤ 4 + 4A₀²·I.len·P z_Q ξ`… см. рукопись и `s05.md`;
   затем (F8c) с `A = π` для функции `h·P z_I` и слабый тип (1,1).) Дай и версию для
   счётного объединения по всем дугам `Q ≤ I` (монотонный предел конечных).
   Итог оформить как `theorem arcWeakType : ∃ C₅ : ℝ, 0 < C₅ ∧ ArcWeakType C₅`
   (`ArcWeakType` из `CountDefs.lean`).
3. (5.11): `WeakMaxBound p C` для некоторой `C` при `p ≥ 1`: `gfun α N z ^ p ≤
   poissonInt (fun x => height α N x ^ p) z` (Йенсен; `gfun` на окружности равна `height`),
   лемма 5.2 при `I = Arc.root`, порог `λ^p`; `{x | ofReal λ < dyadMax g x}` — объединение
   дуг `Q` с `g(z_Q) > λ`.
4. (5.12): `StrongMaxBound p C`: для `x ∈ J.set`: `‖J.center − circ x‖ ≤ (1+π)·J.len`,
   (F8c) даёт `Gfun (z_J) ≤ C·(HLmax (g^{3/4}) x)^{4/3}`, затем `lintegral_HLmax_rpow_le`
   с показателем `4p/3 > 1`.
5. (5.13): для `c > 0` и всех конечных наборов степеней четырёх:
   `∑ n ∈ Finset.range M, ((4:ℝ)⁻¹^n)^p * (mT {x | ofReal (c * (4:ℝ)⁻¹^n) < dyadMax (Gfun α N) x}).toReal
     ≤ C * c^(-p) * Ep p α N` (в предложении 9.1 используются только `T = 4^{-n}`, `n ≥ 0`).
Итоговые теоремы: `∃ C, WeakMaxBound p C` и `∃ C, StrongMaxBound p C` при `1 ≤ p` — в точности
интерфейсы из `MaximalDefs.lean`, с гипотезой `∀ j < N, ‖α j‖ < 1` (переход от `∀ j` — через
`truncCoeff` из `ProductAnalytic.lean`: докажи `gfun (truncCoeff α N) N = gfun α N` и то же для
`Gfun`, `height`, `Ep`; что уже есть — см. `height_truncCoeff`, `maxHeight_truncCoeff`).
Пункт 5 — тоже при `∀ j < N`. Если в `blueprint/api/Mismatch.md` (пишет другой исполнитель)
уже есть нужные факты о `Gfun`/`gfun` — пользуйся ими, но не жди их.
