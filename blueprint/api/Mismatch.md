# API: `StrongCarleson.Mismatch*`

Вектор рассогласования `𝖴_j` (раздел 4.2 рукописи: (4.10), (4.11), лемма 4.4) и оставшиеся
части леммы 4.1 ((4.3) в форме неравенств о среднем). Пространство имён `StrongCarleson`.
Четыре модуля, импортируются цепочкой:

| Модуль | Файл | Импорт | Содержание |
|---|---|---|---|
| `StrongCarleson.MismatchDefs` | `StrongCarleson/MismatchDefs.lean` | `Entropy`, `EmbeddingMob`, `EmbeddingDiag` | `Umis`, (4.10), (4.11), отделённость от границы, лемма 4.4 (ii), (iii) |
| `StrongCarleson.MismatchPoisson` | `StrongCarleson/MismatchPoisson.lean` | `MismatchDefs`, `PoissonCircleJensen` | лемма 4.4 (i): непрерывность, формула Пуассона |
| `StrongCarleson.MismatchBounds` | `StrongCarleson/MismatchBounds.lean` | `MismatchPoisson`, `MaximalDefs` | лемма 4.4 (iv), (4.13); формула Пуассона для `g` |
| `StrongCarleson.MismatchMean` | `StrongCarleson/MismatchMean.lean` | `MismatchBounds` | лемма 4.1, (4.3): `SuperMean F_j`, `SubMean R_j`, `SubMean 𝒟_j`; непрерывность |

Соглашения.

- Во всех теоремах, кроме отмеченных словами «без `hα`», первый явный аргумент —
  `(hα : ∀ j, ‖α j‖ < 1)`; `α : ℕ → ℂ` неявный. Ниже сигнатуры скопированы из кода, где `hα` —
  переменная секции; вызов: `norm_Umis_sq hα hj hz`.
- `conj` — `starRingEnd ℂ` (`open ComplexConjugate`); `closedBall`, `ball` — `Metric.*`;
  `HarmonicOnNhd`, `HarmonicAt` — `InnerProductSpace.*`.
- Радиусы: формулы Пуассона и неравенства о среднем доказаны при `‖w‖ < r`, `r ≤ 1`
  (включая `r = 1`); `SubMean`/`SuperMean` — их частный случай `r < 1`.
- `Ups v = 0` при `‖v‖ ≥ 1`, поэтому `Umis` определён при всех `z`, но содержательные
  утверждения — при `‖z‖ ≤ 1`.
- Гипотеза `j ≤ N` стоит только там, где она нужна (`Dmis_eq_dd`); непрерывность, формула
  Пуассона, `SuperMean (Ffun α j)`, `SubMean (Rfun α N j)` верны при всех `j` (при `j ≥ N`
  `bwd α N j = 0`).

Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

## `MismatchDefs`

```lean
def Umis (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : L2 := Ups (fwd α j z) - Ups (-conj (bwd α N j z))
```
Вектор рассогласования `𝖴_j(z) = Υ(u_j(z)) − Υ(−conj s_j(z))`, (4.10).

```lean
theorem neg_conj_bwd_eq {N j : ℕ} (h : j < N) (z : ℂ) :
    -conj (bwd α N j z) = mob (-conj (α j)) (-conj (z * bwd α N (j + 1) z))
```
Отражённая рекурсия суффикса (без `hα`, без ограничений на `z`).

```lean
theorem norm_neg_conj_bwd_lt_one (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖-conj (bwd α N j z)‖ < 1
```
`−conj s_j` лежит в круге.

```lean
theorem norm_Ups_fwd_sq (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (fwd α j z)‖ ^ 2 = dH (fwd α j z)
theorem norm_Ups_neg_conj_bwd_sq (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (-conj (bwd α N j z))‖ ^ 2 = dH (bwd α N j z)
theorem norm_Ups_fwd (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (fwd α j z)‖ = Real.sqrt (dH (fwd α j z))
theorem norm_Ups_neg_conj_bwd (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Ups (-conj (bwd α N j z))‖ = Real.sqrt (dH (bwd α N j z))
```
`‖Υ(u_j)‖² = d(u_j)`, `‖Υ(−conj s_j)‖² = d(s_j)` и варианты с корнем.

```lean
theorem norm_Umis_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Umis α N j z‖ ^ 2 = Dmis α N j z
theorem norm_Umis {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Umis α N j z‖ = Real.sqrt (Dmis α N j z)
```
(4.10): `𝒟_j = ‖𝖴_j‖²` в замкнутом круге.

```lean
theorem abs_sqrt_dH_fwd_sub_sqrt_dH_bwd_le {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |Real.sqrt (dH (fwd α j z)) - Real.sqrt (dH (bwd α N j z))| ≤ Real.sqrt (Dmis α N j z)
theorem Dmis_le_two_mul {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Dmis α N j z ≤ 2 * (dH (fwd α j z) + dH (bwd α N j z))
```
(4.11), оба неравенства.

```lean
theorem dH_bwd_le_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dH (bwd α N j z) ≤ (Real.sqrt (dH (fwd α j z)) + Real.sqrt (Dmis α N j z)) ^ 2
theorem dH_fwd_le_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    dH (fwd α j z) ≤ (Real.sqrt (dH (bwd α N j z)) + Real.sqrt (Dmis α N j z)) ^ 2
```
Следствия (4.11) в форме (9.3) рукописи и симметричное.

```lean
theorem continuousOn_fwd (j : ℕ) : ContinuousOn (fwd α j) (closedBall 0 1)
theorem continuousOn_bwd (N j : ℕ) : ContinuousOn (bwd α N j) (closedBall 0 1)
```
Непрерывность откликов на замкнутом круге (из аналитичности).

```lean
theorem exists_norm_fwd_bwd_le (N j : ℕ) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖fwd α j z‖ ≤ ρ ∧ ‖bwd α N j z‖ ≤ ρ
```
Равномерная отделённость от границы (число `𝗋` из доказательства леммы 4.4); `α, N, j` фиксированы.

```lean
theorem norm_Umis_sq_circle {N j : ℕ} (hj : j ≤ N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖Umis α N j ζ‖ ^ 2 = gfun α N ζ
theorem norm_Umis_circle {N j : ℕ} (hj : j ≤ N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ‖Umis α N j ζ‖ = Real.sqrt (gfun α N ζ)
```
Лемма 4.4 (ii): на окружности `‖𝖴_j‖² = g`.

```lean
theorem mob_conj_neg_conj_bwd {N j : ℕ} (h : j < N) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    mob (conj (α j)) (-conj (bwd α N j z)) = -conj (z * bwd α N (j + 1) z)
```
`φ_{conj α_j}(−conj s_j) = −conj (z s_{j+1})` в замкнутом круге.

```lean
theorem Umis_succ_circle {N j : ℕ} (h : j < N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    Umis α N (j + 1) ζ = Sdiag ζ (Tmob (conj (α j)) (Umis α N j ζ))
```
Лемма 4.4 (iii), (4.12).

## `MismatchPoisson`

Общие леммы об `ℓ²`-значных функциях с гармоническими координатами (без `hα`).

```lean
theorem circleIntegrable_poissonKernel_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContinuousOn f (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : CircleIntegrable (poissonKernel 0 w • f) 0 r
```
Круговая интегрируемость `P_w • f` для `f`, непрерывной на замкнутом круге.

```lean
theorem circleAverage_poissonKernel_smul_of_coord {V : ℂ → L2}
    (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • V) 0 r = V w
```
Формула Пуассона для `V : ℂ → ℓ²`, непрерывной на замкнутом круге, с координатами,
гармоническими в его окрестности (проверка покоординатно через `lp.evalCLM`).

```lean
theorem poissonInt_of_coord {V : ℂ → L2} (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => V (circ x)) w = V w
```
То же в форме `poissonInt`.

```lean
theorem norm_sq_le_circleAverage_of_coord {V : ℂ → L2} (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) :
    ‖V w‖ ^ 2 ≤ Real.circleAverage (poissonKernel 0 w • fun z => ‖V z‖ ^ 2) 0 r
```
Неравенство о среднем для `‖V‖²` (Йенсен).

```lean
theorem norm_sq_sub_le_circleAverage_of_coord {V : ℂ → L2}
    (hc : ContinuousOn V (closedBall 0 1))
    (hh : ∀ l, HarmonicOnNhd (fun z => V z l) (closedBall 0 1)) {h : ℂ → ℝ}
    (hharm : HarmonicOnNhd h (closedBall 0 1)) {r : ℝ} (hr : r ≤ 1) {w : ℂ} (hw : ‖w‖ < r) :
    ‖V w‖ ^ 2 - h w ≤
      Real.circleAverage (poissonKernel 0 w • fun z => ‖V z‖ ^ 2 - h z) 0 r
```
Неравенство о среднем для `‖V‖² − h`, `h` гармонична в окрестности замкнутого круга.

```lean
theorem Ups_neg_conj_apply (v : ℂ) (l : ℕ) : (Ups (-conj v)) l = conj ((Ups (-v)) l)
```
Координаты `Υ(−conj v)` сопряжены координатам `Υ(−v)` (при всех `v`).

```lean
theorem continuousOn_Ups_comp {u : ℂ → ℂ} {s : Set ℂ} (hu : ContinuousOn u s)
    (h1 : ∀ z ∈ s, ‖u z‖ < 1) : ContinuousOn (fun z => Ups (u z)) s
theorem harmonicAt_Ups_comp_apply {u : ℂ → ℂ} {z : ℂ} (hu : AnalyticAt ℂ u z) (h1 : ‖u z‖ < 1)
    (l : ℕ) : HarmonicAt (fun w => (Ups (u w)) l) z
theorem harmonicAt_Ups_neg_conj_comp_apply {s : ℂ → ℂ} {z : ℂ} (hs : AnalyticAt ℂ s z)
    (h1 : ‖s z‖ < 1) (l : ℕ) : HarmonicAt (fun w => (Ups (-conj (s w))) l) z
```
Непрерывность `Υ ∘ u`; гармоничность координат `Υ ∘ u` (аналитические) и `Υ(−conj s)`
(антианалитические) для аналитических `u`, `s` со значениями в круге.

Далее с `hα`.

```lean
theorem continuousOn_Ups_fwd (j : ℕ) :
    ContinuousOn (fun z => Ups (fwd α j z)) (closedBall 0 1)
theorem continuousOn_Ups_neg_conj_bwd (N j : ℕ) :
    ContinuousOn (fun z => Ups (-conj (bwd α N j z))) (closedBall 0 1)
theorem harmonicOnNhd_Ups_fwd_apply (j l : ℕ) :
    HarmonicOnNhd (fun z => (Ups (fwd α j z)) l) (closedBall 0 1)
theorem harmonicOnNhd_Ups_neg_conj_bwd_apply (N j l : ℕ) :
    HarmonicOnNhd (fun z => (Ups (-conj (bwd α N j z))) l) (closedBall 0 1)
```
Непрерывность и гармоничность координат двух слагаемых `𝖴_j`.

```lean
theorem continuousOn_Umis (N j : ℕ) : ContinuousOn (Umis α N j) (closedBall 0 1)
theorem harmonicOnNhd_Umis_apply (N j l : ℕ) :
    HarmonicOnNhd (fun z => (Umis α N j z) l) (closedBall 0 1)
```
Лемма 4.4 (i): `𝖴_j` непрерывна на замкнутом круге, координаты гармоничны.

```lean
theorem circleAverage_poissonKernel_smul_Ups_fwd (j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) :
    Real.circleAverage (poissonKernel 0 w • fun z => Ups (fwd α j z)) 0 r = Ups (fwd α j w)
theorem poissonInt_Ups_fwd (j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => Ups (fwd α j (circ x))) w = Ups (fwd α j w)
theorem circleAverage_poissonKernel_smul_Ups_neg_conj_bwd (N j : ℕ) {r : ℝ} (hr : r ≤ 1)
    {w : ℂ} (hw : ‖w‖ < r) :
    Real.circleAverage (poissonKernel 0 w • fun z => Ups (-conj (bwd α N j z))) 0 r =
      Ups (-conj (bwd α N j w))
theorem poissonInt_Ups_neg_conj_bwd (N j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => Ups (-conj (bwd α N j (circ x)))) w = Ups (-conj (bwd α N j w))
```
Формула Пуассона отдельно для `Υ ∘ u_j` и для `z ↦ Υ(−conj s_j(z))`.

```lean
theorem circleAverage_poissonKernel_smul_Umis (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • Umis α N j) 0 r = Umis α N j w
theorem poissonInt_Umis (N j : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => Umis α N j (circ x)) w = Umis α N j w
```
Лемма 4.4 (i): формула Пуассона для `𝖴_j`.

## `MismatchBounds`

```lean
theorem continuousOn_gfun (N : ℕ) : ContinuousOn (gfun α N) (closedBall 0 1)
theorem continuous_gfun_circ (N : ℕ) : Continuous fun x : UnitAddCircle => gfun α N (circ x)
theorem gfun_circ_nonneg (N : ℕ) (x : UnitAddCircle) : 0 ≤ gfun α N (circ x)
```
`g` непрерывна на замкнутом круге; граничная функция непрерывна и неотрицательна.

```lean
theorem circleAverage_poissonKernel_smul_gfun (N : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) : Real.circleAverage (poissonKernel 0 w • gfun α N) 0 r = gfun α N w
theorem poissonInt_gfun (N : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    poissonInt (fun x => gfun α N (circ x)) w = gfun α N w
```
Формула Пуассона для гармонической `g`; `P[g] = g`.

```lean
theorem Dmis_le_poissonInt_sqrt_sq {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    Dmis α N j z ≤ (poissonInt (fun x => Real.sqrt (gfun α N (circ x))) z) ^ 2
theorem poissonInt_sqrt_gfun_sq_le_Gfun (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (poissonInt (fun x => Real.sqrt (gfun α N (circ x))) z) ^ 2 ≤ Gfun α N z
theorem Gfun_le_gfun (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : Gfun α N z ≤ gfun α N z
```
Три неравенства (4.13): `𝒟_j ≤ (P[√g])² ≤ 𝖦 ≤ g`.

```lean
theorem Gfun_nonneg (N : ℕ) {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ Gfun α N z
theorem Dmis_le_Gfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    Dmis α N j z ≤ Gfun α N z
theorem Dmis_le_Gfun_le_gfun {N j : ℕ} (hj : j ≤ N) {z : ℂ} (hz : ‖z‖ < 1) :
    Dmis α N j z ≤ Gfun α N z ∧ Gfun α N z ≤ gfun α N z
```
`𝖦 ≥ 0`; итог леммы 4.4 (iv).

## `MismatchMean`

```lean
theorem Ffun_eq_sub_norm_sq (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Ffun α j z = hfwd α j z - ‖Ups (fwd α j z)‖ ^ 2
theorem Rfun_eq_add_norm_sq (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Rfun α N j z = gfun α N z - hbwd α N j z + ‖Ups (-conj (bwd α N j z))‖ ^ 2
```
`F_j`, `R_j` через нормы вложения (в замкнутом круге).

```lean
theorem continuousOn_Ffun (j : ℕ) : ContinuousOn (Ffun α j) (closedBall 0 1)
theorem continuousOn_Rfun (N j : ℕ) : ContinuousOn (Rfun α N j) (closedBall 0 1)
theorem continuousOn_Dmis (N j : ℕ) : ContinuousOn (Dmis α N j) (closedBall 0 1)
```
Непрерывность на замкнутом круге (на открытом: `.mono Metric.ball_subset_closedBall`).

```lean
theorem neg_Ffun_le_circleAverage (j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ} (hw : ‖w‖ < r) :
    -Ffun α j w ≤ Real.circleAverage (poissonKernel 0 w • fun z => -Ffun α j z) 0 r
theorem superMean_Ffun (j : ℕ) : SuperMean (Ffun α j)
```
Лемма 4.1, (4.3): `F_j` супергармонична (неравенство о среднем; первая форма — при `r ≤ 1`).

```lean
theorem Rfun_le_circleAverage (N j : ℕ) {r : ℝ} (hr : r ≤ 1) {w : ℂ} (hw : ‖w‖ < r) :
    Rfun α N j w ≤ Real.circleAverage (poissonKernel 0 w • Rfun α N j) 0 r
theorem subMean_Rfun (N j : ℕ) : SubMean (Rfun α N j)
```
Лемма 4.1, (4.3): `R_j` субгармонична.

```lean
theorem Dmis_le_circleAverage {N j : ℕ} (hj : j ≤ N) {r : ℝ} (hr : r ≤ 1) {w : ℂ}
    (hw : ‖w‖ < r) :
    Dmis α N j w ≤ Real.circleAverage (poissonKernel 0 w • Dmis α N j) 0 r
theorem subMean_Dmis {N j : ℕ} (hj : j ≤ N) : SubMean (Dmis α N j)
```
Дополнительно (в задании не требовалось): неравенство о среднем для `𝒟_j = ‖𝖴_j‖²`.

## Замечания для следующих модулей

- Лемма 4.4 (i) в рукописи говорит ещё, что `z ↦ ⟨𝖴_j(z), c⟩` гармонична для каждого
  `c ∈ ℓ²`. В таком виде это не доказано и дальше не требуется: вместо этого доказана формула
  Пуассона для самого вектора (`circleAverage_poissonKernel_smul_Umis`), из которой формула
  Пуассона для `⟨𝖴_j, c⟩` получается через `ContinuousLinearMap.circleAverage_comp_comm` и
  `circleIntegrable_poissonKernel_smul (continuousOn_Umis hα N j)`.
- Для изометричности на окружности: `norm_Tmob`, `norm_Sdiag_of_norm_eq_one` вместе с
  `Umis_succ_circle` дают `‖𝖴_{j+1}(ζ)‖ = ‖𝖴_j(ζ)‖`; напрямую это уже есть в
  `norm_Umis_circle`.
- `Gfun_nonneg`, `Gfun_le_gfun` требуют `‖z‖ < 1` (вне круга `poissonInt` не контролируется).
