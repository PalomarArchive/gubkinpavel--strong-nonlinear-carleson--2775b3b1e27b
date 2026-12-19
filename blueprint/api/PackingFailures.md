# API: `StrongCarleson.PackingFailures*` (лемма 6.6, упаковка неудач)

Раздел 6.4 рукописи (строки 1256–1309), лемма 6.6. Пространство имён `StrongCarleson`.
Все объявления без `sorry`; аксиомы — `propext`, `Classical.choice`, `Quot.sound`.

| Модуль | Импорты | Содержание | Строк |
|---|---|---|---|
| `PackingFailuresWitness` | `CountDefs`, `PackingCut`, `PoissonCircleHarnack` | шаг 1: `Ξ ≥ 64`, полоса измерима, оценка (6.9) в свидетеле | 237 |
| `PackingFailuresGeom` | `CountDefs`, `DyadicHyperbolic` | шаг 2, геометрия: `2e^{2(ϱ+2)} ≤ 2^{d_ϱ}`, полюсы `ξ/r` и `r x`, константа `cRho` | 179 |
| `PackingFailuresObs` | два предыдущих, `PackingGain`, `ChainArc` | шаг 2: `Dflat`, `obsSet`, оценка (6.10) в интегральной форме | 206 |
| `PackingFailures` | `PackingFailuresObs`, `SelectionMartingale`, `TreeCount` | шаг 3: кандидаты, списки (разрез, поколение), `packingFailures` | 250 |

Для итога достаточно `public import StrongCarleson.PackingFailures`.

## Главная теорема (`PackingFailures.lean`)

```lean
theorem packingFailures {ϱ : ℝ} (hϱ : rho0 ≤ ϱ) : ∃ C : ℝ, 0 < C ∧ PackingFailures ϱ C
```
**Лемма 6.6.** Интерфейс `PackingFailures ϱ C` из `CountDefs.lean` не менялся (`K = 4`).

```lean
theorem packingFailures_cRho {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : PackingFailures ϱ (32 / cRho ϱ)
```
То же с явной константой `C_ϱ = 32 / c_ϱ`; используется только `ϱ ≥ 0`.

## `PackingFailuresWitness.lean` — шаг 1

```lean
theorem Xi_ge {ϱ q T : ℝ} (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) : 64 ≤ Xi ϱ q T
theorem Xi_pos {ϱ q T : ℝ} (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) : 0 < Xi ϱ q T
theorem rpow_three_quarters_pow_four {x : ℝ} (hx : 0 ≤ x) : (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3
theorem Xi_sq_mul {ϱ q T : ℝ} (hq : 0 < q) (hT : 0 ≤ T) :
    Xi ϱ q T ^ 2 * q = (8 * Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ) / Real.sqrt q) ^ 4
theorem sqrt_le_mul_rpow_of_lt {E T q g : ℝ} (hE : 0 < E) (hT : 0 < T) (hq : 0 < q)
    (hg : (8 * E * T ^ (3 / 4 : ℝ) / Real.sqrt q) ^ 4 < g) :
    Real.sqrt g ≤ Real.sqrt q / (8 * E * T ^ (3 / 4 : ℝ)) * g ^ (3 / 4 : ℝ)
```
`Ξ ≥ 64`; верхний край полосы `Ξ² q = (8 e^{2(ϱ+2)} T^{3/4}/√q)⁴`; выше полосы
`√g ≤ c g^{3/4}` с `c = √q / (8 e^{2(ϱ+2)} T^{3/4})` (то же, что `(Ξ² q)^{-1/4}` рукописи).

Далее действует `variable {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} (hα : ∀ j, ‖α j‖ < 1)`, первый явный
аргумент — `hα`.

```lean
theorem measurableSet_band_of_norm_lt : MeasurableSet (band α N ϱ q T)
theorem continuous_Umis_circ (N j : ℕ) :
    Continuous fun x : UnitAddCircle => Umis α N j (circ x)
theorem norm_Umis_circ_sq {j : ℕ} (hj : j ≤ N) (x : UnitAddCircle) :
    ‖Umis α N j (circ x)‖ ^ 2 = height α N x
theorem norm_bandData_le (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ} (hj : j ≤ N)
    (x : UnitAddCircle) :
    ‖(band α N ϱ q T).indicator (fun x => Umis α N j (circ x)) x‖ ≤ Xi ϱ q T * Real.sqrt q
theorem norm_indicator_compl_band_le (hq : 0 < q) (hT : 0 < T) {j : ℕ} (hj : j ≤ N)
    (x : UnitAddCircle) :
    ‖(band α N ϱ q T)ᶜ.indicator (fun x => Umis α N j (circ x)) x‖ ≤
      Real.sqrt q / 8 + Real.sqrt q / (8 * Real.exp (2 * (ϱ + 2)) * T ^ (3 / 4 : ℝ)) *
        gfun α N (circ x) ^ (3 / 4 : ℝ)
```
Полоса измерима (имя с суффиксом: `measurableSet_band` уже есть в `SmallHeightsIter.lean` с
гипотезой `∀ j < N` и явными `ϱ q T`); граничные значения `𝖴_j` непрерывны, `‖𝖴_j‖² = H_N`;
срезанные данные ограничены `Ξ√q`; вне полосы `‖𝖴_j‖ ≤ √q/8 + c g^{3/4}` (оба хвоста сразу).

```lean
theorem half_sqrt_le_norm_poissonInt_band (hq : 0 < q) (hqT : q ≤ T) {j : ℕ} (hj : j ≤ N)
    {J : Arc} (hG : Gfun α N J.center ≤ T) {ξ : ℂ} (hξ : ‖ξ‖ < 1)
    (hξJ : hdist ξ J.center ≤ ϱ + 2) (hD : q < Dmis α N j ξ) :
    Real.sqrt q / 2 ≤
      ‖poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) ξ‖
```
**Оценка (6.9)** в свидетеле `ξ ∈ 𝔹_J` (на самом деле доказано `> 3√q/4`).

## `PackingFailuresGeom.lean` — геометрия наблюдения

```lean
theorem two_mul_exp_le_two_pow_dRho (ϱ : ℝ) :
    2 * Real.exp (2 * (ϱ + 2)) ≤ (2 : ℝ) ^ dRho ϱ
theorem one_le_dRho {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : 1 ≤ dRho ϱ
def obsDist (ϱ : ℝ) : ℝ :=
  Real.arsinh ((2 + Real.pi + 2 * Real.exp (ϱ + 2) * Real.sinh (ϱ + 2)) *
    Real.sqrt (2 * Real.exp (2 * (ϱ + 2)) * 2 ^ dRho ϱ))
def cRho (ϱ : ℝ) : ℝ := Real.exp (-(2 * obsDist ϱ)) / 4
theorem cRho_pos (ϱ : ℝ) : 0 < cRho ϱ
theorem obsRadius_pos {m : ℕ} (hm : 1 ≤ m) : (0 : ℝ) < 1 - ((2 : ℝ) ^ m)⁻¹
theorem obsRadius_lt_one (m : ℕ) : (1 : ℝ) - ((2 : ℝ) ^ m)⁻¹ < 1
```
Выбор задержки `d_ϱ`; `obsDist ϱ` — оценка гиперболического расстояния между полюсами;
`cRho ϱ = e^{-2 obsDist ϱ}/4` — константа `c_ϱ` из (6.10); радиус `r_m = 1 − 2^{−m}` лежит в
`(0, 1)` при `m ≥ 1`.

Далее `variable {ϱ : ℝ} {J : Arc} {ξ : ℂ}`.

```lean
theorem inv_two_pow_le_half_depth (hξ : ‖ξ‖ < 1) (hξJ : hdist ξ J.center ≤ ϱ + 2) :
    ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ = J.len / 2 ^ dRho ϱ ∧
      J.len / 2 ^ dRho ϱ ≤ J.len / (2 * Real.exp (2 * (ϱ + 2))) ∧
        J.len / (2 * Real.exp (2 * (ϱ + 2))) ≤ (1 - ‖ξ‖) / 2
theorem norm_lt_obsRadius (hξ : ‖ξ‖ < 1) (hξJ : hdist ξ J.center ≤ ϱ + 2) :
    ‖ξ‖ < 1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹
theorem hdist_div_mul_circ_le (hξ : ‖ξ‖ < 1) (hξJ : hdist ξ J.center ≤ ϱ + 2)
    {x : UnitAddCircle} (hx : x ∈ J.set) :
    hdist (ξ / ((1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ : ℝ) : ℂ))
      (((1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ : ℝ) : ℂ) * circ x) ≤ obsDist ϱ
```
`1 − r = 2^{−d_ϱ}|J| ≤ (1 − |ξ|)/2` (из (5.5)); `|ξ| < r`; полюсы `ξ/r` и `r x`, `x ∈ J`, на
расстоянии `≤ obsDist ϱ` (через `hdist_le_arsinh`, глубины `≥ |J|/(2e^{2(ϱ+2)})` и `2^{−d_ϱ}|J|`,
евклидово расстояние `≤ (2 + π + 2e^{ϱ+2} sinh(ϱ+2))|J|`).

## `PackingFailuresObs.lean` — наблюдение (6.10)

```lean
theorem div_le_measureReal_of_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ψ : Ω → ℝ} (hψ : Integrable ψ μ) {a M : ℝ} (ha : 0 ≤ a)
    (hM : 0 < M) (hle : ∀ y, ψ y ≤ M) (hint : a ≤ ∫ y, ψ y ∂μ) {S : Set Ω}
    (hS : MeasurableSet S) (hout : ∀ y, y ∉ S → ψ y ≤ a / 2) : a / (2 * M) ≤ μ.real S
```
Общая лемма: функция `≤ M` со средним `≥ a` превышает `a/2` на множестве меры `≥ a/(2M)`.

```lean
def Dflat (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j : ℕ) (z : ℂ) : ℝ :=
  ‖poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) z‖ ^ 2
def obsSet (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j m : ℕ) : Set UnitAddCircle :=
  {y | q / 16 ≤ Dflat α N ϱ q T j (((1 - ((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) * circ y)}
theorem continuousOn_Dflat (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j : ℕ) :
    ContinuousOn (Dflat α N ϱ q T j) (ball 0 1)
theorem measurableSet_obsSet (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (j : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    MeasurableSet (obsSet α N ϱ q T j m)
```
`Dflat` — срезанное рассогласование `𝒟♭_j = ‖P[𝟙_𝖡𝖽 𝖴_j]‖²` (при `j ≤ N`, `‖z‖ < 1` равно
`tV − fV` тройки `Ucut` по `tV_sub_fV_Ucut`, по определению); `obsSet … j m` — множество `𝖮`
направлений `y` с `𝒟♭_j(r_m y) ≥ q/16` (зависит только от разреза и поколения, не от дуги).

Далее с `hα` (как выше):

```lean
theorem integrable_bandData (j : ℕ) :
    Integrable ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) mT
theorem norm_poissonInt_bandData_le (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ}
    (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖poissonInt ((band α N ϱ q T).indicator fun x => Umis α N j (circ x)) z‖ ≤
      Xi ϱ q T * Real.sqrt q
theorem cRho_div_le_poissonMeasure (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ}
    (hj : j ≤ N) {J : Arc} (hG : Gfun α N J.center ≤ T) (hfail : ¬Passes α N ϱ q j J)
    {x : UnitAddCircle} (hx : x ∈ J.set) :
    ENNReal.ofReal (cRho ϱ / Xi ϱ q T) ≤
      poissonMeasure (((1 - ((2 : ℝ) ^ (J.gen + dRho ϱ))⁻¹ : ℝ) : ℂ) * circ x)
        (obsSet α N ϱ q T j (J.gen + dRho ϱ))
```
`ψ ≤ Ξ√q`; шаг 2 в точке: `ω_{r x}(𝖮) ≥ c_ϱ/Ξ` для `x ∈ J`, если `j` проваливает тест на `J`
и `𝖦(z_J) ≤ T` (полугруппа `poissonInt_poissonInt_mul_circ`, `norm_poissonInt_le`, Гарнак
для мер `poissonMeasure_real_le_exp_mul`).

```lean
theorem ofReal_mul_measure_le_chainMeasure (hϱ : 0 ≤ ϱ) (hq : 0 < q) (hqT : q ≤ T) {j : ℕ}
    (hj : j ≤ N) {ν nstar : ℕ} (hν : ν + dRho ϱ ≤ nstar) {A : Set UnitAddCircle}
    (hA : MeasurableSet A)
    (hfail : ∀ x ∈ A, ∃ J : Arc, J.gen = ν ∧ x ∈ J.set ∧ Gfun α N J.center ≤ T ∧
      ¬Passes α N ϱ q j J) :
    ENNReal.ofReal (cRho ϱ / Xi ϱ q T) * mT A ≤
      chainMeasure (nstar + 1) {θ | chainEnd (nstar + 1) θ ∈ A ∧
        q / 16 ≤ Dflat α N ϱ q T j (chainPt (nstar + 1) (ν + dRho ϱ) θ)}
```
**Оценка (6.10)** в интегральной форме, сразу для измеримого `A`, покрытого дугами поколения `ν`,
на которых `j` проваливает тест (обращение `chainMeasure_chainDir_chainEnd`).

## `PackingFailures.lean` — шаг 3

```lean
theorem exp_neg_mul_sq_le {Ξ k : ℝ} (hΞ : 64 ≤ Ξ) (hk : 4 * (1 + Real.log Ξ) ≤ k) :
    Real.exp (-k) * Ξ ^ 2 ≤ 1 / 32
```
Константа `K = 4`.

```lean
def failCand (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (nstar i : ℕ) (θ : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun j => q / 16 ≤ Dflat α N ϱ q T j (chainPt (nstar + 1) i θ)
theorem mem_failCand {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} {nstar i j : ℕ} {θ : ℕ → ℝ} :
    j ∈ failCand α N ϱ q T nstar i θ ↔
      j ≤ N ∧ q / 16 ≤ Dflat α N ϱ q T j (chainPt (nstar + 1) i θ)
theorem failCand_subset (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) (nstar i : ℕ) (θ : ℕ → ℝ) :
    failCand α N ϱ q T nstar i θ ⊆ Finset.range (N + 1)
theorem measurableSet_mem_failCand (α : ℕ → ℂ) (N : ℕ) (ϱ q T : ℝ) {nstar i : ℕ}
    (hi : i ≤ nstar + 1) (j : ℕ) :
    MeasurableSet[chainFiltration i] {θ | j ∈ failCand α N ϱ q T nstar i θ}
theorem failCand_caseI {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} (hα : ∀ j, ‖α j‖ < 1) (hϱ : 0 ≤ ϱ)
    (hq : 0 < q) (hqT : q ≤ T) {k : ℕ} (hk : 4 * (1 + Real.log (Xi ϱ q T)) ≤ k) {nstar i : ℕ}
    (hi : i ≤ nstar + 1) (θ : ℕ → ℝ) {j : ℕ} (hj : j ∈ failCand α N ϱ q T nstar i θ) :
    q / 32 ≤ tV α (Ucut α N (band α N ϱ q T) (measurableSet_band_of_norm_lt hα)) j
        (chainPt (nstar + 1) i θ) -
      fV α (Ucut α N (band α N ϱ q T) (measurableSet_band_of_norm_lt hα)) j
        (chainPt (nstar + 1) i θ) -
      Real.exp (-(k : ℝ)) *
        gV (Ucut α N (band α N ϱ q T) (measurableSet_band_of_norm_lt hα))
          (chainPt (nstar + 1) i θ)
```
Кандидаты `𝒞_i = {j ≤ N : 𝒟♭_j(Z_i) ≥ q/16}`; измеримость относительно `chainFiltration i`
(непрерывность `Dflat` в открытом круге); гипотеза (I) леммы 6.4 с `κ = q/32`.

```lean
def genList (𝓛 : UnitAddCircle → Finset (ℕ × Arc)) (x : UnitAddCircle) : Finset (ℕ × ℕ) :=
  (𝓛 x).image fun p => (p.1, p.2.gen)
```
Список пар (разрез, поколение). Далее `variable {N n₁ : ℕ} {𝓛 : UnitAddCircle → Finset (ℕ × Arc)}
(hBL : BranchLists N n₁ 𝓛)`, первый явный аргумент — `hBL`:

```lean
theorem mem_genList {x : UnitAddCircle} {p : ℕ × ℕ} :
    p ∈ genList 𝓛 x ↔ (p.1, arcOf p.2 x) ∈ 𝓛 x
theorem card_genList (x : UnitAddCircle) : (genList 𝓛 x).card = (𝓛 x).card
theorem measurableSet_mem_genList (p : ℕ × ℕ) : MeasurableSet {x | p ∈ genList 𝓛 x}
theorem genList_bounds {d : ℕ} (x : UnitAddCircle) {p : ℕ × ℕ} (hp : p ∈ genList 𝓛 x) :
    p.1 ≤ N ∧ p.2 + d ≤ n₁ + d
theorem genList_sep {d k : ℕ} (hsep : Separated (12 * 2 ^ d * k) 𝓛) (x : UnitAddCircle)
    {p : ℕ × ℕ} (hp : p ∈ genList 𝓛 x) {p' : ℕ × ℕ} (hp' : p' ∈ genList 𝓛 x) (hne : p ≠ p') :
    12 * (k : ℝ) * 2 ^ d * max ((2 : ℝ) ^ p.2) ((2 : ℝ) ^ p'.2) < |(p.1 : ℝ) - p'.1|
```
Переход от списков (разрез, дуга) к спискам (разрез, поколение) для `selection_caseI`:
инъективность (`J = arcOf J.gen x`), измеримость, границы, разделение. Эти леммы не зависят от
леммы 6.6 и годятся для лемм 10.1, 10.2.

```lean
theorem failCand_obs {α : ℕ → ℂ} {N : ℕ} {ϱ q T : ℝ} (hα : ∀ j, ‖α j‖ < 1) (hϱ : 0 ≤ ϱ)
    (hq : 0 < q) (hqT : q ≤ T) {n₁ : ℕ} {𝓛 : UnitAddCircle → Finset (ℕ × Arc)}
    (hBL : BranchLists N n₁ 𝓛)
    (hfail : ∀ x, ∀ p ∈ 𝓛 x, Gfun α N p.2.center ≤ T ∧ ¬Passes α N ϱ q p.1 p.2)
    (p : ℕ × ℕ) :
    ENNReal.ofReal (cRho ϱ / Xi ϱ q T) * mT {x | p ∈ genList 𝓛 x} ≤
      chainMeasure (n₁ + dRho ϱ + 1) {θ | p ∈ genList 𝓛 (chainEnd (n₁ + dRho ϱ + 1) θ) ∧
        p.1 ∈ failCand α N ϱ q T (n₁ + dRho ϱ) (p.2 + dRho ϱ) θ}
```
Гипотеза наблюдения `hobs` леммы 6.4 в глобальной форме, `η = c_ϱ/Ξ`, `nstar = n₁ + d_ϱ`.

## Отличия от рукописи и от плана брифа (формулировки не затронуты)

- Шаг 1: два хвоста `{g < q/64}` и `{g > Ξ² q}` оцениваются одним поточечным неравенством
  `𝟙_{𝖡𝖽ᶜ}√g ≤ √q/8 + c g^{3/4}`; константы те же, итог `‖P[V_j](ξ)‖ > 3√q/4 ≥ √q/2`.
- Шаг 2: вместо субгармоничности `ψ` — полугрупповое тождество и `‖P[Φ]‖ ≤ P[‖Φ‖]` (как в
  брифе). Евклидово расстояние между полюсами оценено как
  `(1−r) + |ξ − z_J| + |z_J − x| + (1−r) ≤ (2 + π + 2e^{ϱ+2} sinh(ϱ+2))|J|`
  (первое слагаемое `|ξ/r − ξ| = |ξ/r|(1−r) ≤ 1−r` вместо `(1−r)/r`).
  Константа: `c_ϱ = e^{-2β₀}/4`, `β₀ = arsinh((2 + π + 2e^{ϱ+2} sinh(ϱ+2)) √(2 e^{2(ϱ+2)} 2^{d_ϱ}))`.
- Наблюдение доказано сразу в глобальной форме (без суммирования по дугам поколения `ν`):
  множество `𝖮` зависит только от пары (разрез, поколение), поэтому обращение (5.10) применяется
  один раз к множеству `{x | (j, ν) ∈ 𝓛'(x)}`, а оценка `ω_{r x}(𝖮) ≥ c_ϱ/Ξ` — в каждой его точке.
- Кандидаты определены через `Dflat` (а не через `tV − fV`); по (6.2) это одно и то же в круге.
- Используется только `ϱ ≥ 0` (из `rho0 ≤ ϱ` через `rho0_nonneg`).
