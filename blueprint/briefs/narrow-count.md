# Задание: лемма 10.2 (узкий подсчёт)

Рукопись: `strong Carleson/strong Carleson.tex`, раздел 10.2 (строки 1660–1720). Блупринт: `blueprint/s10.md`.
Интерфейсы `NarrowCount`, `CoarseCount`, `CappedTree`, `StoppedTree`, `narrowK`, `BranchLists`,
`Separated` — в `StrongCarleson/CountDefs.lean`, **не менять**. Зависимости (API в
`blueprint/api/`): `SelectionMartingale.md` (`selection_caseII`), `Packing.md` (`Ufull`, `Ucut`,
`fV`, `tV`, `gV`, `gainF`, `gainT` и их квадратичность, `fV α (Ufull α N) j = Ffun α j`, …),
`Chain.md` (`stepAvg`, (5.9) `chainConst_mul_le_chainMeasure`, `chainPt_mem_cone_iff`,
`measurableSet_chainPt_mem_cone`), `Mismatch.md` (формулы Пуассона для `Ups ∘ fwd` и
`Ups (-conj (bwd …))`, `norm_sq_sub_le_circleAverage_of_coord`,
`circleAverage_poissonKernel_smul_gfun`, `Dmis_le_Gfun`), `StrongCarleson/EntropyHarmonic.lean`
(`harmonicAt_dd_sub_dH`), `ProductAnalytic.lean` (`harmonicOnNhd_hfwd`, `harmonicOnNhd_hbwd`),
`Motion.md` (`abs_hdist_fwd_sub_hdist_bwd`), `Hyperbolic.md` (`rr_sub_rr_quarter`,
`dd_ge_of_hdist_ge`, `rr_le_Psi`, `Psi_mul_le`, `hdist_triangle`), `PoissonCircle.md`
(`poissonKernel_circ_le_exp_mul`, `poissonInt_le_exp_mul`), `Dyadic.md`
(`Arc.hdist_center_le_of_mem_cone`, `sinh_hdist_le`, `Arc.norm_center_sub_le_of_le`),
`TreeGreedy.md`. Файлы: `StrongCarleson/NarrowCount*.lean`.

## Итог

```lean
theorem narrowCount_of {p C₆ C' : ℝ} (hp : 1 ≤ p) (hC₆ : 0 < C₆) (hC' : 0 < C')
    (h : CoarseCount p C₆ C') : ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ NarrowCount p (2⁻¹ ^ 10) C₀ C
```

## План (проверен; `δ = 2^{-10}`)

`k = narrowK C₀ σ θ`, `l = ⌈log₂(1024 k/θ)⌉₊` (`1024k ≤ θ 2^l ≤ 2048k`). Для пары `(b, J)` списка
`U = J.anc l` (корень, если поколений меньше).

1. Грубые пары: `σ/4 ≤ dH (fwd α b U.center)`. Тогда `U ≠ root`, `U.gen = J.gen − l`. Список
   `(b, U)`: разделение `> θ 2^l max(Λ_U, Λ_{U'}) ≥ 1024k·max ≥ C₆(1 + log σ)·max` при
   `C₀ ≥ C₆/1024`; `CappedTree` ⇒ `StoppedTree α N σ (σ^2)` (`δσ ≤ σ`); `CoarseCount` даёт
   первый член.
2. Активные пары: `dH (u_b z_U) < σ/4`, `σ ≤ dH (u_b z_J)`. `J ≠ root`.
   `hdist (u_b z_U) (u_b z_J) ≥ rr σ − rr (σ/4) ≥ (3/16) Psi σ`; по (7.2) и `Dmis ≤ δσ` на `𝒯`:
   для `v = fwd α b` и `v = bwd α N b`: `hdist (v z_U) (v z_J) ≥ Psi σ/8`
   (`2 rr(δσ) ≤ 2 Psi(δσ) ≤ 2√δ Psi σ = Psi σ/16`).
3. Одно наблюдение (10.3), детерминированно. Существует абсолютная `c₂ > 0`: для активной
   `(b, J)`, `n = J.gen`, `z ∈ J.cone`, обоих `v`:
   `stepAvg n (fun w => dH (v w)) z − dH (v z) ≥ a := c₂ 2^{−l} σ`.
   (`𝔭 = v z`; `dH (v w) − dd 𝔭 (v w)` гармонична, поэтому левая часть равна
   `stepAvg n (fun w => dd 𝔭 (v w)) z`; для `K ∈ {U, J}` с `hdist 𝔭 (v z_K) ≥ Psi σ/16`:
   `dd 𝔭 (v z_K) ≥ σ/256`; `w ↦ dd 𝔭 (v w) = ‖Ups 𝔭 − Ups (v w)‖²` удовлетворяет неравенству о
   среднем на окружности радиуса `r = 1 − 2^{−(n+1)}` с полюсом `z_K`; Гарнак для ядер:
   `P_{z/r} ≥ c 2^{−l} P_{z_K/r}` на окружности (`e^{2 hdist(z/r, z_K/r)} ≤ C·K.len/J.len ≤ C 2^l`;
   глубины полюсов `≥ J.len/2`, `K.len/2`, расстояние `≤ C·K.len`).)
   Следствие: `Ffun α b z − stepAvg n (Ffun α b) z ≥ a` и
   `stepAvg n (Rfun α N b) z − Rfun α N b z ≥ a` (гармоничность `hfwd`, `hbwd`, `gfun`).
4. Срезка. `Bset = {x | a/4 ≤ height α N x}`, `V = Ucut α N Bset`, `W = Ucut α N Bsetᶜ`.
   `gainF α W … ≤ gV W z ≤ a/4`, квадратичность: `gainF α V b r z ≥ a/2 − a/4 = a/4`, то же
   для `gainT`. `gV V ≤ gfun α N`, `gV V 0 = ∫_{Bset} height ≤ (4/a)^{p−1} Ep p α N`.
5. Отбор. `γ = e^{−k}`; (10.4): `e^{−k} e^{2ϱ₀} σ² ≤ a/8` при большом `C₀` (`2^l ≤ 2048k/θ`,
   `σ/θ ≤ e^{k/C₀}`, `k ≥ C₀`). Кандидаты на шаге `1 ≤ n ≤ n₁`: если наблюдаемая дуга
   `J = arcOf n (chainDir n θ)` лежит в `𝒯` — все активные на `J` разрезы `b ≤ N`; иначе и
   при `n = 0` — пусто. `gV V (Z_n) ≤ gfun (Z_n) ≤ e^{2ϱ₀} gfun (z_J) ≤ e^{2ϱ₀} σ²` (Гарнак (5.3),
   `Z_n ∈ J.cone`). `selection_caseII` для тройки `V` с `nstar = n₁`, `κ = a/8`, `d = 0`,
   `lam = θ`, `η = chainConst` (гипотеза наблюдения — (5.9) для каждой дуги поколения `ν`):
   `chainConst ∫ #𝓛_акт ≤ 2(1 + 12k/θ)·gV V 0/κ ≤ C (k/θ) a^{−p} Ep ≤ C' σ^{−p} (k/θ)^{p+1} Ep`.

Сделай всё без `sorry`. Константы внутри можно менять, формулировку интерфейса и значение
`δ = 2⁻¹ ^ 10` — нельзя (если `δ` не подходит — опиши в отчёте). В конце запиши
`blueprint/api/NarrowCount.md` и дай отчёт по правилам `blueprint/AGENT-BRIEF.md`. Если шаг не
проходит — остановись и опиши проблему; гипотез не добавлять.
