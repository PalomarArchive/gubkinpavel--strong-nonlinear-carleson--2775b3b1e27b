# API: `StrongCarleson.Packing*`

Вторая половина леммы 6.2 рукописи (тройки упаковки из семейства (6.1) в `L²(𝕋; ℓ²)`),
формулы дисперсии для леммы 10.2, полные данные и лемма 6.3, срезка данных. Раздел 6.1
рукописи (строки 1092–1181) и абзац «Restricting the data» (строки 1697–1708).
Пространство имён `StrongCarleson`. Шесть новых модулей, импортируются цепочкой

`PackingFamily → PackingProj → PackingGain → PackingTriple → PackingFull → PackingCut`

| Модуль | Дополнительные импорты | Содержание |
|---|---|---|
| `PackingFamily` | `FourierVecEvolution`, `PackingDefs` | `famV`, `varP`, `gV`, `fV`, `tV`; умножение на `√P_z`; разложение дисперсий, (6.2), `0 ≤ 𝖿 ≤ 𝗍 ≤ 𝗀`, непрерывность |
| `PackingProj` | `HilbertSplit` | подпространства `𝒜`, `𝒜₀` в `L²(ω_z; ℓ²)`, проекции, `SplitStep` для шага (6.1), монотонность, расщепление |
| `PackingGain` | — | формулы дисперсии, `gainF`, `gainT`, свойство (a) |
| `PackingTriple` | — | лемма 6.2: `packingTriple_fV` |
| `PackingFull` | `MismatchMean` | `Ufull`, `V_j⁺ = Υ(u_j)`, `V_j⁻ = −Υ(−conj s_j)`, лемма 6.3, `packingTriple_full` |
| `PackingCut` | `MaximalBounds` | `Ucut`, срезка индикатором |

`PackingDefs.lean` (`PackingTriple`) не менялся. Сигнатуры ниже скопированы из кода. Все
объявления без `sorry`; аксиомы — `propext`, `Classical.choice`, `Quot.sound`.

Соглашения.

- `H0 = Lp L2 2 mT`; `conj = starRingEnd ℂ`; `ball = Metric.ball`.
- Общие переменные: `{z : ℂ}`, в `PackingGain` ещё `{r : ℝ}`.
- В `PackingFull` и `PackingCut` у теорем, отмеченных «(с `hα`)», первый явный аргумент —
  `(hα : ∀ j, ‖α j‖ < 1)` (переменная секции), `α : ℕ → ℂ` неявный. Вызов:
  `fV_Ufull hα hj hz`.
- `poissonL z = 0` при `‖z‖ ≥ 1`, поэтому `varP`, `fV`, `tV` определены при всех `z`, но
  содержательны только при `‖z‖ < 1`.
- Скалярное произведение Mathlib сопряжённо-линейно по первому аргументу.

## `StrongCarleson/PackingFamily.lean`

### Определения (как в задании)

```lean
def famV (α : ℕ → ℂ) (V₀ : H0) : ℕ → H0
  | 0 => V₀
  | j + 1 => evoStep (starRingEnd ℂ (α j)) (famV α V₀ j)
def varP (z : ℂ) (W : H0) : ℝ := poissonInt (fun x => ‖W x‖ ^ 2) z - ‖poissonL z W‖ ^ 2
def gV (V₀ : H0) (z : ℂ) : ℝ := poissonInt (fun x => ‖V₀ x‖ ^ 2) z
def fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) : ℝ := varP z (posPart (famV α V₀ j))
def tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) : ℝ := gV V₀ z - varP z (negPart (famV α V₀ j))
```
Семейство (6.1); дисперсия по гармонической мере; функции `𝗀`, `𝖿_j`, `𝗍_j` леммы 6.2.

### Семейство

```lean
@[simp] theorem famV_zero (α : ℕ → ℂ) (V₀ : H0) : famV α V₀ 0 = V₀
theorem famV_succ (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) :
    famV α V₀ (j + 1) = evoStep (conj (α j)) (famV α V₀ j)
theorem famV_add (α : ℕ → ℂ) (V W : H0) (j : ℕ) :
    famV α (V + W) j = famV α V j + famV α W j
theorem famV_smul (α : ℕ → ℂ) (t : ℂ) (V : H0) (j : ℕ) : famV α (t • V) j = t • famV α V j
theorem famV_mulL (α : ℕ → ℂ) {φ : UnitAddCircle → ℝ} {C : ℝ} (hφ : Measurable φ)
    (hC : ∀ x, |φ x| ≤ C) (V₀ : H0) (j : ℕ) :
    famV α (mulL φ hφ C hC V₀) j = mulL φ hφ C hC (famV α V₀ j)
theorem norm_famV_ae (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ∀ᵐ x ∂mT, ‖famV α V₀ j x‖ = ‖V₀ x‖
theorem norm_famV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ‖famV α V₀ j‖ = ‖V₀‖
theorem poissonInt_norm_sq_famV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) :
    poissonInt (fun x => ‖famV α V₀ j x‖ ^ 2) z = gV V₀ z
```
Рекурсия; линейность по начальному вектору (семейства образуют линейное пространство);
перестановочность со скалярной срезкой; поточечная норма не зависит от `j`; `𝗀 = P[‖V_j‖²]`.

### Умножение на `√P_z` (реализация `L²(ω_z; ℓ²)` внутри `H0`)

```lean
def sqrtP (z : ℂ) (x : UnitAddCircle) : ℝ := Real.sqrt (poissonKernel 0 z (circ x))
theorem measurable_sqrtP (z : ℂ) : Measurable (sqrtP z)
theorem measurable_inv_sqrtP (z : ℂ) : Measurable fun x => (sqrtP z x)⁻¹
theorem sqrtP_pos (hz : ‖z‖ < 1) (x : UnitAddCircle) : 0 < sqrtP z x
theorem sqrtP_sq (hz : ‖z‖ < 1) (x : UnitAddCircle) :
    sqrtP z x ^ 2 = poissonKernel 0 z (circ x)
theorem abs_sqrtP_le (hz : ‖z‖ < 1) (x : UnitAddCircle) :
    |sqrtP z x| ≤ Real.sqrt ((1 + ‖z‖) / (1 - ‖z‖))
theorem abs_inv_sqrtP_le (hz : ‖z‖ < 1) (x : UnitAddCircle) :
    |(sqrtP z x)⁻¹| ≤ Real.sqrt ((1 + ‖z‖) / (1 - ‖z‖))
def sqP (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0    -- mulL (sqrtP z) …
def isqP (z : ℂ) (hz : ‖z‖ < 1) : H0 →L[ℂ] H0   -- mulL (fun x => (sqrtP z x)⁻¹) …
theorem sqP_ae (hz : ‖z‖ < 1) (h : H0) :
    sqP z hz h =ᵐ[mT] fun x => (sqrtP z x : ℂ) • h x
theorem isqP_ae (hz : ‖z‖ < 1) (h : H0) :
    isqP z hz h =ᵐ[mT] fun x => ((sqrtP z x)⁻¹ : ℝ) • h x
theorem isqP_sqP (hz : ‖z‖ < 1) (h : H0) : isqP z hz (sqP z hz h) = h
theorem sqP_isqP (hz : ‖z‖ < 1) (h : H0) : sqP z hz (isqP z hz h) = h
theorem evoStep_sqP (hz : ‖z‖ < 1) (a : ℂ) (h : H0) :
    evoStep a (sqP z hz h) = sqP z hz (evoStep a h)
theorem evoStep_isqP (hz : ‖z‖ < 1) (a : ℂ) (h : H0) :
    evoStep a (isqP z hz h) = isqP z hz (evoStep a h)
```
`sqP z hz` — умножение на `√P_z`, `isqP z hz` — обратный оператор; оба коммутируют с шагом
эволюции.

```lean
theorem inner_sqP (hz : ‖z‖ < 1) (f g : H0) :
    ⟪sqP z hz f, sqP z hz g⟫_ℂ = poissonInt (fun x => ⟪f x, g x⟫_ℂ) z
theorem norm_sqP_sq (hz : ‖z‖ < 1) (f : H0) :
    ‖sqP z hz f‖ ^ 2 = poissonInt (fun x => ‖f x‖ ^ 2) z
theorem poissonL_const (hz : ‖z‖ < 1) (c : L2) : poissonL z (monoVec 0 c) = c
theorem inner_sqP_const (hz : ‖z‖ < 1) (c : L2) (g : H0) :
    ⟪sqP z hz (monoVec 0 c), sqP z hz g⟫_ℂ = ⟪c, poissonL z g⟫_ℂ
theorem inner_sqP_of_mem (hz : ‖z‖ < 1) {k h : H0} (hk : k ∈ Bsub) (hh : h ∈ Asub) :
    ⟪sqP z hz k, sqP z hz h⟫_ℂ = ⟪poissonL z k, poissonL z h⟫_ℂ
theorem norm_sqP_const (hz : ‖z‖ < 1) (c : L2) : ‖sqP z hz (monoVec 0 c)‖ = ‖c‖
theorem norm_sqP_sub_const_sq (hz : ‖z‖ < 1) (W : H0) :
    ‖sqP z hz (W - monoVec 0 (poissonL z W))‖ ^ 2 = varP z W
```
Скалярное произведение и норма `L²(ω_z; ℓ²)`; постоянный вектор `c` — это `monoVec 0 c`;
ключевое тождество раздела 6.1 в этих терминах; норма центрированной функции равна дисперсии.

### Дисперсии, (6.2), поточечные оценки, непрерывность

```lean
theorem varP_nonneg (hz : ‖z‖ < 1) (W : H0) : 0 ≤ varP z W
theorem gV_nonneg (hz : ‖z‖ < 1) (V₀ : H0) : 0 ≤ gV V₀ z
theorem poissonInt_norm_sq_eq (hz : ‖z‖ < 1) (V : H0) :
    poissonInt (fun x => ‖V x‖ ^ 2) z =
      varP z (posPart V) + varP z (negPart V) + ‖poissonL z V‖ ^ 2
```
Ортогональное разложение `V = (V⁺ − P[V⁺](z)) + P[V](z) + (V⁻ − P[V⁻](z))` в терминах
квадратов норм.

```lean
theorem tV_sub_fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    tV α V₀ j z - fV α V₀ j z = ‖poissonL z (famV α V₀ j)‖ ^ 2
```
**Формула (6.2).**

```lean
theorem fV_nonneg (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) : 0 ≤ fV α V₀ j z
theorem fV_le_tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) : fV α V₀ j z ≤ tV α V₀ j z
theorem tV_le_gV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) : tV α V₀ j z ≤ gV V₀ z
theorem continuousOn_gV (V₀ : H0) : ContinuousOn (gV V₀) (ball 0 1)
theorem continuousOn_varP (W : H0) : ContinuousOn (fun z => varP z W) (ball 0 1)
theorem continuousOn_fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ContinuousOn (fV α V₀ j) (ball 0 1)
theorem continuousOn_tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : ContinuousOn (tV α V₀ j) (ball 0 1)
```
Оценки `0 ≤ 𝖿_j ≤ 𝗍_j ≤ 𝗀` из (b); непрерывность в открытом круге.

## `StrongCarleson/PackingProj.lean`

```lean
def Az (z : ℂ) (hz : ‖z‖ < 1) : Submodule ℂ H0 := Asub.comap (isqP z hz).toLinearMap
def A0z (z : ℂ) (hz : ‖z‖ < 1) : Submodule ℂ H0 :=
  (Asub ⊓ LinearMap.ker (poissonL z).toLinearMap).comap (isqP z hz).toLinearMap
theorem mem_Az (hz : ‖z‖ < 1) {u : H0} : u ∈ Az z hz ↔ isqP z hz u ∈ Asub
theorem mem_A0z (hz : ‖z‖ < 1) {u : H0} :
    u ∈ A0z z hz ↔ isqP z hz u ∈ Asub ∧ poissonL z (isqP z hz u) = 0
theorem sqP_mem_Az (hz : ‖z‖ < 1) {h : H0} : sqP z hz h ∈ Az z hz ↔ h ∈ Asub
theorem sqP_mem_A0z (hz : ‖z‖ < 1) {h : H0} :
    sqP z hz h ∈ A0z z hz ↔ h ∈ Asub ∧ poissonL z h = 0
theorem A0z_le_Az (hz : ‖z‖ < 1) : A0z z hz ≤ Az z hz
theorem isClosed_Az (hz : ‖z‖ < 1) : IsClosed (Az z hz : Set H0)
theorem isClosed_A0z (hz : ‖z‖ < 1) : IsClosed (A0z z hz : Set H0)
instance instCompleteSpaceAz (z : ℂ) (hz : ‖z‖ < 1) : CompleteSpace (Az z hz)
instance instCompleteSpaceA0z (z : ℂ) (hz : ‖z‖ < 1) : CompleteSpace (A0z z hz)
```
`Az = √P_z·𝒜`, `A0z = √P_z·{h ∈ 𝒜 | P[h](z) = 0}` (подпространства `𝒜`, `𝒜₀` рукописи в
`L²(ω_z; ℓ²)`); замкнутость и полнота (отсюда `HasOrthogonalProjection` автоматически).

```lean
theorem monoVec_zero_mem_Asub (c : L2) : monoVec 0 c ∈ Asub
theorem starProjection_A0z_sqP_of_mem (hz : ‖z‖ < 1) {k : H0} (hk : k ∈ Asub) :
    (A0z z hz).starProjection (sqP z hz k) = sqP z hz (k - monoVec 0 (poissonL z k))
theorem starProjection_A0z_sqP (hz : ‖z‖ < 1) (V : H0) :
    (A0z z hz).starProjection (sqP z hz V) =
      sqP z hz (posPart V - monoVec 0 (poissonL z (posPart V)))
theorem starProjection_Az_sqP (hz : ‖z‖ < 1) (V : H0) :
    (Az z hz).starProjection (sqP z hz V) =
      sqP z hz (posPart V + monoVec 0 (poissonL z (negPart V)))
theorem norm_starProjection_A0z_sq (hz : ‖z‖ < 1) (V : H0) :
    ‖(A0z z hz).starProjection (sqP z hz V)‖ ^ 2 = varP z (posPart V)
theorem norm_starProjection_Az_sq (hz : ‖z‖ < 1) (V : H0) :
    ‖(Az z hz).starProjection (sqP z hz V)‖ ^ 2 =
      poissonInt (fun x => ‖V x‖ ^ 2) z - varP z (negPart V)
```
Проекции: `Π_{𝒜₀} V = V⁺ − P[V⁺](z)`, `Π_𝒜 V = V⁺ + P[V⁻](z)`; их нормы.

```lean
theorem splitStep_evoStep (hz : ‖z‖ < 1) (a : ℂ) :
    SplitStep (A0z z hz) (Az z hz) (evoStep a) ‖z‖
theorem sqP_famV_succ (hz : ‖z‖ < 1) (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) :
    sqP z hz (famV α V₀ (j + 1)) = evoStep (conj (α j)) (sqP z hz (famV α V₀ j))
```
Шаг (6.1) удовлетворяет условиям абстрактной части с `r = ‖z‖`.

```lean
theorem fV_eq_norm_sq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    fV α V₀ j z = ‖(A0z z hz).starProjection (sqP z hz (famV α V₀ j))‖ ^ 2
theorem tV_eq_norm_sq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    tV α V₀ j z = ‖(Az z hz).starProjection (sqP z hz (famV α V₀ j))‖ ^ 2
theorem gV_eq_norm_sq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hz : ‖z‖ < 1) :
    gV V₀ z = ‖sqP z hz (famV α V₀ j)‖ ^ 2
```
`𝖿_j = ‖Π_{𝒜₀}V_j‖²_z`, `𝗍_j = ‖Π_𝒜 V_j‖²_z`, `𝗀 = ‖V_j‖²_z`.

```lean
theorem fV_mono (α : ℕ → ℂ) (V₀ : H0) {i j : ℕ} (h : i ≤ j) (hz : ‖z‖ < 1) :
    fV α V₀ i z ≤ fV α V₀ j z
theorem tV_mono (α : ℕ → ℂ) (V₀ : H0) {i j : ℕ} (h : i ≤ j) (hz : ‖z‖ < 1) :
    tV α V₀ i z ≤ tV α V₀ j z
theorem tV_sub_fV_le_pow (α : ℕ → ℂ) (V₀ : H0) {a b : ℕ} (h : a ≤ b) (hz : ‖z‖ < 1) :
    tV α V₀ a z - fV α V₀ b z ≤ ‖z‖ ^ (b - a) * gV V₀ z
theorem norm_pow_le_exp (z : ℂ) (n : ℕ) : ‖z‖ ^ n ≤ Real.exp (-(n : ℝ) * (1 - ‖z‖))
theorem tV_sub_fV_le_exp (α : ℕ → ℂ) (V₀ : H0) {a b : ℕ} (h : a ≤ b) (hz : ‖z‖ < 1) :
    tV α V₀ a z - fV α V₀ b z ≤ Real.exp (-((b - a : ℕ) : ℝ) * (1 - ‖z‖)) * gV V₀ z
```
Монотонность по разрезу (b) (ограничения `j ≤ N` нет: семейство определено при всех `j`);
свойство (c) в острой форме (`‖z‖ ^ (b - a)`) и в форме определения 6.1.

## `StrongCarleson/PackingGain.lean`

Вспомогательное:

```lean
theorem norm_div_ofReal_lt_one (hz : ‖z‖ < r) : ‖z / (r : ℂ)‖ < 1
theorem norm_ofReal_mul_circ_lt_one (hr0 : 0 < r) (hr : r < 1) (x : UnitAddCircle) :
    ‖(r : ℂ) * circ x‖ < 1
theorem ofReal_mul_div_cancel (hz : ‖z‖ < r) : (r : ℂ) * (z / r) = z
theorem continuous_poissonL_mul_circ (W : H0) (hr0 : 0 < r) (hr : r < 1) :
    Continuous fun x : UnitAddCircle => poissonL (r * circ x) W
theorem continuous_varP_mul_circ (W : H0) (hr0 : 0 < r) (hr : r < 1) :
    Continuous fun x : UnitAddCircle => varP (r * circ x) W
theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2
theorem poissonInt_norm_sub_sq {u : ℂ} (hu : ‖u‖ < 1) {T : UnitAddCircle → L2}
    (hT : Integrable T mT) (hT2 : Integrable (fun x => ‖T x‖ ^ 2) mT) :
    poissonInt (fun x => ‖T x - poissonInt T u‖ ^ 2) u =
      poissonInt (fun x => ‖T x‖ ^ 2) u - ‖poissonInt T u‖ ^ 2
```
Последняя — формула дисперсии для граничной функции со значениями в `ℓ²`.

Приращение дисперсии одной функции `W`:

```lean
def gainVar (W : H0) (r : ℝ) (z : ℂ) : ℝ :=
  varP z W - Real.circleAverage (poissonKernel 0 z • fun w => varP w W) 0 r
theorem gainVar_eq_poissonInt (W : H0) (hr : r < 1) (hz : ‖z‖ < r) :
    gainVar W r z =
      poissonInt (fun x => ‖poissonL (r * circ x) W - poissonL z W‖ ^ 2) (z / r)
theorem gainVar_eq (W : H0) (hr : r < 1) (hz : ‖z‖ < r) :
    gainVar W r z = Real.circleAverage
      (poissonKernel 0 z • fun w => ‖poissonL w W - poissonL z W‖ ^ 2) 0 r
theorem gainVar_nonneg (W : H0) (hr : r < 1) (hz : ‖z‖ < r) : 0 ≤ gainVar W r z
theorem gainVar_le_varP (W : H0) (hr : r < 1) (hz : ‖z‖ < r) : gainVar W r z ≤ varP z W
theorem gainVar_add_le (V W : H0) (hr : r < 1) (hz : ‖z‖ < r) :
    gainVar (V + W) r z ≤ 2 * gainVar V r z + 2 * gainVar W r z
```

Приращения `𝖿_j` и `𝗍_j` (определения как в задании):

```lean
def gainF (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (r : ℝ) (z : ℂ) : ℝ :=
  fV α V₀ j z - Real.circleAverage (poissonKernel 0 z • fV α V₀ j) 0 r
def gainT (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (r : ℝ) (z : ℂ) : ℝ :=
  Real.circleAverage (poissonKernel 0 z • tV α V₀ j) 0 r - tV α V₀ j z
theorem gainF_eq_gainVar (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (r : ℝ) (z : ℂ) :
    gainF α V₀ j r z = gainVar (posPart (famV α V₀ j)) r z
theorem gainT_eq_gainVar (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α V₀ j r z = gainVar (negPart (famV α V₀ j)) r z
theorem gainF_eq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α V₀ j r z = Real.circleAverage (poissonKernel 0 z • fun w =>
      ‖poissonL w (posPart (famV α V₀ j)) - poissonL z (posPart (famV α V₀ j))‖ ^ 2) 0 r
theorem gainT_eq (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α V₀ j r z = Real.circleAverage (poissonKernel 0 z • fun w =>
      ‖poissonL w (negPart (famV α V₀ j)) - poissonL z (negPart (famV α V₀ j))‖ ^ 2) 0 r
theorem gainF_nonneg (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    0 ≤ gainF α V₀ j r z
theorem gainT_nonneg (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    0 ≤ gainT α V₀ j r z
theorem gainF_le_gV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α V₀ j r z ≤ gV V₀ z
theorem gainT_le_gV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α V₀ j r z ≤ gV V₀ z
theorem gainF_add_le (α : ℕ → ℂ) (V W : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainF α (V + W) j r z ≤ 2 * gainF α V j r z + 2 * gainF α W j r z
theorem gainT_add_le (α : ℕ → ℂ) (V W : H0) (j : ℕ) (hr : r < 1) (hz : ‖z‖ < r) :
    gainT α (V + W) j r z ≤ 2 * gainT α V j r z + 2 * gainT α W j r z
```
Формулы дисперсии; неотрицательность; оценка через `𝗀(z)`; «квадратичность» в том виде, в
каком она нужна лемме 10.2.

```lean
theorem superMean_fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : SuperMean (fV α V₀ j)
theorem subMean_tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) : SubMean (tV α V₀ j)
```
Свойство (a) леммы 6.2.

## `StrongCarleson/PackingTriple.lean`

```lean
theorem packingTriple_fV (α : ℕ → ℂ) (V₀ : H0) (N : ℕ) :
    PackingTriple N (fV α V₀) (tV α V₀) (gV V₀)
```
**Лемма 6.2.**

## `StrongCarleson/PackingFull.lean`

```lean
def toH0 (f : UnitAddCircle → L2) : H0 :=
  open Classical in if h : MemLp f 2 mT then h.toLp f else 0
theorem toH0_ae {f : UnitAddCircle → L2} (hf : Continuous f) : toH0 f =ᵐ[mT] f
theorem integral_analytic_circ {F : ℂ → ℂ} (hF : ∀ w ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ F w) :
    ∫ x, F (circ x) ∂mT = F 0
```
Класс функции в `H0` (`0`, если функция не из `L²`); теорема о среднем для аналитической
функции.

```lean
def Ufull (α : ℕ → ℂ) (N : ℕ) : H0 := toH0 fun x => Umis α N 0 (circ x)
def UpsFwd (α : ℕ → ℂ) (j : ℕ) : H0 := toH0 fun x => Ups (fwd α j (circ x))
def UpsBwd (α : ℕ → ℂ) (N j : ℕ) : H0 := toH0 fun x => -Ups (-conj (bwd α N j (circ x)))
```
Полные данные `𝖴_0|_𝕋`; классы `Υ(u_j)|_𝕋` и `−Υ(−conj s_j)|_𝕋`. Гипотезы `hα` в определениях
нет (без неё функция может не быть непрерывной, тогда значение не используется).

Все теоремы ниже — с `hα`.

```lean
theorem Ufull_ae (N : ℕ) : Ufull α N =ᵐ[mT] fun x => Umis α N 0 (circ x)
theorem UpsFwd_ae (j : ℕ) : UpsFwd α j =ᵐ[mT] fun x => Ups (fwd α j (circ x))
theorem UpsBwd_ae (N j : ℕ) :
    UpsBwd α N j =ᵐ[mT] fun x => -Ups (-conj (bwd α N j (circ x)))
theorem famV_Ufull_ae {N j : ℕ} (hj : j ≤ N) :
    famV α (Ufull α N) j =ᵐ[mT] fun x => Umis α N j (circ x)
theorem UpsFwd_mem_Aplus (j : ℕ) : UpsFwd α j ∈ Aplus
theorem UpsBwd_mem_Bsub (N j : ℕ) : UpsBwd α N j ∈ Bsub
theorem famV_Ufull_eq_add {N j : ℕ} (hj : j ≤ N) :
    famV α (Ufull α N) j = UpsFwd α j + UpsBwd α N j
theorem posPart_famV_Ufull {N j : ℕ} (hj : j ≤ N) :
    posPart (famV α (Ufull α N) j) = UpsFwd α j
theorem negPart_famV_Ufull {N j : ℕ} (hj : j ≤ N) :
    negPart (famV α (Ufull α N) j) = UpsBwd α N j
theorem posPart_famV_Ufull_ae {N j : ℕ} (hj : j ≤ N) :
    posPart (famV α (Ufull α N) j) =ᵐ[mT] fun x => Ups (fwd α j (circ x))
theorem negPart_famV_Ufull_ae {N j : ℕ} (hj : j ≤ N) :
    negPart (famV α (Ufull α N) j) =ᵐ[mT] fun x => -Ups (-conj (bwd α N j (circ x)))
```
Семейство полных данных — `V_j = 𝖴_j|_𝕋` (из (4.12)); расщепление восстанавливает два
отклика.

```lean
theorem gV_Ufull (N : ℕ) (hz : ‖z‖ < 1) : gV (Ufull α N) z = gfun α N z
theorem varP_UpsFwd (j : ℕ) (hz : ‖z‖ < 1) : varP z (UpsFwd α j) = Ffun α j z
theorem varP_UpsBwd (N j : ℕ) (hz : ‖z‖ < 1) :
    gfun α N z - varP z (UpsBwd α N j) = Rfun α N j z
theorem fV_Ufull {N j : ℕ} (hj : j ≤ N) (hz : ‖z‖ < 1) :
    fV α (Ufull α N) j z = Ffun α j z
theorem tV_Ufull {N j : ℕ} (hj : j ≤ N) (hz : ‖z‖ < 1) :
    tV α (Ufull α N) j z = Rfun α N j z
```
Тройка полных данных — `(F_j, R_j, g)` в открытом круге.

```lean
theorem Rfun_sub_Ffun_le_pow {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (hz : ‖z‖ < 1) :
    Rfun α N a z - Ffun α b z ≤ ‖z‖ ^ (b - a) * gfun α N z
theorem Rfun_sub_Ffun_le_exp {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) (hz : ‖z‖ < 1) :
    Rfun α N a z - Ffun α b z ≤ Real.exp (-((b - a : ℕ) : ℝ) * (1 - ‖z‖)) * gfun α N z
```
**Лемма 6.3**, оба неравенства (6.3).

```lean
theorem packingTriple_full (N : ℕ) : PackingTriple N (Ffun α) (Rfun α N) (gfun α N)
```
`(F_j, R_j, g)` — тройка упаковки. Поля (a), (b) и непрерывность взяты из готовых лемм
(`superMean_Ffun`, `subMean_Rfun`, `Ffun_mono`, `Rfun_mono`, …, раздел 4), поле (c) — лемма 6.3.

## `StrongCarleson/PackingCut.lean`

```lean
theorem measurable_indicator_one {B : Set UnitAddCircle} (hB : MeasurableSet B) :
    Measurable (B.indicator (1 : UnitAddCircle → ℝ))
theorem abs_indicator_one_le (B : Set UnitAddCircle) (x : UnitAddCircle) :
    |B.indicator (1 : UnitAddCircle → ℝ) x| ≤ 1
def cutL (B : Set UnitAddCircle) (hB : MeasurableSet B) : H0 →L[ℂ] H0 :=
  mulL (B.indicator 1) (measurable_indicator_one hB) 1 (abs_indicator_one_le B)
theorem cutL_ae {B : Set UnitAddCircle} (hB : MeasurableSet B) (h : H0) :
    cutL B hB h =ᵐ[mT] B.indicator (⇑h)
theorem famV_cutL (α : ℕ → ℂ) {B : Set UnitAddCircle} (hB : MeasurableSet B) (V₀ : H0) (j : ℕ) :
    famV α (cutL B hB V₀) j = cutL B hB (famV α V₀ j)
theorem cutL_add_cutL_compl {B : Set UnitAddCircle} (hB : MeasurableSet B) (h : H0) :
    cutL B hB h + cutL Bᶜ hB.compl h = h
```
Умножение на индикатор измеримого множества как оператор на `H0`.

```lean
def Ucut (α : ℕ → ℂ) (N : ℕ) (B : Set UnitAddCircle) (hB : MeasurableSet B) : H0 :=
  mulL (B.indicator 1) (measurable_indicator_one hB) 1 (abs_indicator_one_le B) (Ufull α N)
theorem Ucut_eq_cutL (α : ℕ → ℂ) (N : ℕ) (hB : MeasurableSet B) :
    Ucut α N B hB = cutL B hB (Ufull α N)
theorem Ufull_eq_add (α : ℕ → ℂ) (N : ℕ) (hB : MeasurableSet B) :
    Ufull α N = Ucut α N B hB + Ucut α N Bᶜ hB.compl
```
Срезанные данные `𝟙_B 𝖴_0|_𝕋`; разбиение `𝖴|_𝕋 = V + W` (без `hα`; `{B : Set UnitAddCircle}`
неявный).

С `hα`:

```lean
theorem famV_Ucut_ae {N j : ℕ} (hj : j ≤ N) (hB : MeasurableSet B) :
    famV α (Ucut α N B hB) j =ᵐ[mT] B.indicator (fun x => Umis α N j (circ x))
theorem gV_Ucut (N : ℕ) (hB : MeasurableSet B) (z : ℂ) :
    gV (Ucut α N B hB) z = poissonInt (B.indicator fun x => height α N x) z
theorem gV_Ucut_zero (N : ℕ) (hB : MeasurableSet B) :
    gV (Ucut α N B hB) 0 = ∫ x in B, height α N x ∂mT
theorem gV_Ucut_le (N : ℕ) (hB : MeasurableSet B) (hz : ‖z‖ < 1) :
    gV (Ucut α N B hB) z ≤ gfun α N z
theorem tV_sub_fV_Ucut {N j : ℕ} (hj : j ≤ N) (hB : MeasurableSet B) (hz : ‖z‖ < 1) :
    tV α (Ucut α N B hB) j z - fV α (Ucut α N B hB) j z =
      ‖poissonInt (B.indicator fun x => Umis α N j (circ x)) z‖ ^ 2
```
Семейство срезанных данных; `𝗀 = P[𝟙_B H_N]`, `𝗀(0) = ∫_B H_N dm`, `𝗀 ≤ g`; (6.2) для срезки.

## Замечания для следующих модулей

- Тройка срезанных данных: `packingTriple_fV α (Ucut α N B hB) N`. Для леммы 10.2:
  `Ufull_eq_add` + `gainF_add_le`/`gainT_add_le` дают `Q(𝖴) ≤ 2Q(V) + 2Q(W)`, а
  `gainF_le_gV`/`gainT_le_gV` + `gV_Ucut` оценивают `Q(W)` через `P[𝟙_{Bᶜ} H_N](z)`.
- Приращения полных данных: `gainF α (Ufull α N) j r z` — это
  `Ffun α j z − circleAverage (P_z • Ffun α j) 0 r` только после замены `fV` на `Ffun` на
  окружности `|w| = r` (`fV_Ufull` верна при `‖w‖ < 1`; для переписывания под средним —
  `Real.circleAverage_congr_sphere`). Готовой леммы об этом нет.
- Средние в `gainF`, `gainT` — `Real.circleAverage` с весом `poissonKernel 0 z` на окружности
  радиуса `r`; мост к `poissonInt` по единичной окружности —
  `circleAverage_poissonKernel_smul` (`PoissonCircleBasic`), в этой форме записана
  `gainVar_eq_poissonInt`.
- Порядок шагов рукописи сохранён. Отличия в изложении (формулировки не затронуты):
  непрерывность и свойство (a) получены не через «хвосты рядов», а из непрерывности
  `poissonInt` и из тождества `gainVar_eq`; `L²(ω_z; ℓ²)` реализовано внутри `H0` умножением на
  `√P_z`; проекция `Π_{M𝒜}` не вводится (см. `HilbertSplit.md`).
