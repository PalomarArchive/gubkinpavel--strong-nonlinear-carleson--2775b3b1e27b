# Задание: лемма 6.2 (тройки упаковки), лемма 6.3, срезка данных

Рукопись: `strong Carleson/strong Carleson.tex`, раздел 6.1 (строки 1092–1181), лемма 10.2, абзац «Restricting
the data» (строки 1697–1708). Блупринт: `blueprint/s06.md`, раздел «Лемма 6.2». Готовые
зависимости (API в `blueprint/api/`): `FourierVec.md` (`H0`, `posPart`, `negPart`, `poissonL`,
`poissonInt_inner_eq`, `evoStep`, `evoStep_mem_Asub`, `evoStep_mem_Aplus`, `poissonL_evoStep`,
`norm_poissonL_evoStep_le`, `evoStep_mulL`, `mulL`, `norm_mulL_sq`; заметки в конце файла),
`HilbertSplit.md` (абстрактная часть: `SplitStep`, `.comp`, `.seq_decouple`,
`.seq_norm_starProjection₀_le`, …), `PoissonCircle.md` (полугруппа
`circleAverage_poissonKernel_smul_poissonInt`, `subMean_norm_poissonInt_sq`,
`continuousOn_poissonInt`, …), `Mismatch.md` (`Umis`, `Umis_succ_circle` (4.17),
`norm_Umis_sq_circle`, `poissonInt_Ups_fwd`, `poissonInt_Ups_neg_conj_bwd`, `Ffun_eq_sub_norm_sq`,
`Rfun_eq_add_norm_sq`, `poissonInt_gfun`, непрерывности), `StrongCarleson/PackingDefs.lean`
(`PackingTriple` — не менять). Файлы: `StrongCarleson/Packing*.lean`, кроме `PackingDefs.lean`
(каждый ≤ ~400 строк).

## Определения

```lean
/-- The family (6.1) with initial vector `V₀`. -/
def famV (α : ℕ → ℂ) (V₀ : H0) : ℕ → H0
  | 0 => V₀
  | j + 1 => evoStep (starRingEnd ℂ (α j)) (famV α V₀ j)
/-- The variance under harmonic measure. -/
def varP (z : ℂ) (W : H0) : ℝ := poissonInt (fun x => ‖W x‖ ^ 2) z - ‖poissonL z W‖ ^ 2
def gV (V₀ : H0) (z : ℂ) : ℝ := poissonInt (fun x => ‖V₀ x‖ ^ 2) z
def fV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) : ℝ := varP z (posPart (famV α V₀ j))
def tV (α : ℕ → ℂ) (V₀ : H0) (j : ℕ) (z : ℂ) : ℝ := gV V₀ z - varP z (negPart (famV α V₀ j))
```

## Что доказать

1. **Лемма 6.2.** `theorem packingTriple_fV (α) (V₀ : H0) (N : ℕ) :
   PackingTriple N (fV α V₀) (tV α V₀) (gV V₀)` и (6.2): при `‖z‖ < 1`
   `tV α V₀ j z - fV α V₀ j z = ‖poissonL z (famV α V₀ j)‖ ^ 2`.
   План: поточечная норма `‖famV j x‖ = ‖V₀ x‖` п.в.; свойство (a) — полугруппа для
   `P[‖W‖²]` и `SubMean` для `‖P[W]‖²`; непрерывность по `z`; при фиксированном `z`
   пространство `L²(ω_z; ℓ²)` реализуется внутри `H0` умножением на `√P_z`
   (`mulL`; оператор обратим, так как ядро отделено от нуля и бесконечности), подпространства
   `A^z = √P_z·Asub`, `A₀^z = √P_z·{h ∈ Asub | poissonL z h = 0}`; ортогональное разложение
   `V = (V⁺ − P[V⁺](z)) + P[V](z) + (V⁻ − P[V⁻](z))` (ключевое тождество
   `poissonInt_inner_eq`); `fV = ‖Π_{A₀}V_j‖²_z`, `tV = ‖Π_A V_j‖²_z`, `gV = ‖V_j‖²_z`;
   монотонность и свойство (c) — из `SplitStep` с `r = ‖z‖` для каждого шага
   (`norm_poissonL_evoStep_le`, `evoStep_mem_Asub`) и `SplitStep.seq_decouple`:
   `t_a − f_b ≤ ‖z‖^{b−a} g ≤ exp(−(b−a)(1−‖z‖)) g`.
2. **Формулы дисперсии и квадратичность** (для леммы 10.2). Для `‖z‖ < r`, `r < 1`:
   ```lean
   def gainF (α V₀ j) (r : ℝ) (z : ℂ) : ℝ :=
     fV α V₀ j z - Real.circleAverage (poissonKernel 0 z • fV α V₀ j) 0 r
   def gainT (α V₀ j) (r : ℝ) (z : ℂ) : ℝ :=
     Real.circleAverage (poissonKernel 0 z • tV α V₀ j) 0 r - tV α V₀ j z
   ```
   `gainF … = circleAverage (poissonKernel 0 z • fun w => ‖poissonL w W⁺ - poissonL z W⁺‖ ^ 2) 0 r`
   с `W⁺ = posPart (famV α V₀ j)`, аналогично `gainT` с `W⁻`; следствия:
   `0 ≤ gainF`, `0 ≤ gainT`, `gainF ≤ gV V₀ z`, `gainT ≤ gV V₀ z`,
   `gainF α (V + W) j r z ≤ 2 * gainF α V j r z + 2 * gainF α W j r z` и то же для `gainT`
   (`famV`, `posPart`, `negPart`, `poissonL` линейны по `V₀`).
3. **Полные данные.** `def Ufull (α : ℕ → ℂ) (N : ℕ) : H0` — класс функции
   `x ↦ Umis α N 0 (circ x)` (непрерывна, значит в `L²`). При `hα : ∀ j, ‖α j‖ < 1`, `j ≤ N`:
   `famV α (Ufull α N) j =ᵐ[mT] fun x => Umis α N j (circ x)`;
   `posPart … =ᵐ fun x => Ups (fwd α j (circ x))`,
   `negPart … =ᵐ fun x => -Ups (-conj (bwd α N j (circ x)))`
   (единственность разложения `posPart_eq_of_add`: коэффициенты Фурье функции
   `Ups (fwd α j ∘ circ)` при частотах `≤ 0` равны нулю — координаты аналитичны и обращаются
   в нуль в `0`; у `Ups (-conj (bwd …))` — при частотах `> 0`; удобно через формулу Пуассона
   для этих функций и `vecCoeff`/`poissonL` на мономах, либо покоординатно);
   при `‖z‖ < 1`: `gV (Ufull α N) z = gfun α N z`, `fV α (Ufull α N) j z = Ffun α j z`,
   `tV α (Ufull α N) j z = Rfun α N j z`.
   **Лемма 6.3:** `theorem packingTriple_full : PackingTriple N (Ffun α) (Rfun α N) (gfun α N)`
   и её пункт (c) отдельно: `Rfun α N a z - Ffun α b z ≤ ‖z‖ ^ (b - a) * gfun α N z` при
   `a ≤ b ≤ N`, `‖z‖ < 1`.
4. **Срезка.** Для измеримого `B : Set UnitAddCircle`:
   `def Ucut (α N) (B) (hB : MeasurableSet B) : H0 := mulL (B.indicator 1) … (Ufull α N)`.
   При `hα`, `j ≤ N`, `‖z‖ < 1`:
   `famV α (Ucut α N B hB) j =ᵐ[mT] B.indicator (fun x => Umis α N j (circ x))`;
   `gV (Ucut …) z = poissonInt (B.indicator fun x => height α N x) z`
   (на окружности `‖Umis‖² = gfun = height`), в частности
   `gV (Ucut …) 0 = ∫ x in B, height α N x ∂mT` и `gV (Ucut …) z ≤ gfun α N z`;
   (6.2) в виде `tV α (Ucut …) j z - fV α (Ucut …) j z =
   ‖poissonInt (B.indicator fun x => Umis α N j (circ x)) z‖ ^ 2`;
   `Ufull α N = Ucut α N B hB + Ucut α N Bᶜ hB.compl`.

Сделай всё без `sorry`. Формулировку `PackingTriple` менять нельзя. В конце запиши
`blueprint/api/Packing.md` и дай отчёт по правилам `blueprint/AGENT-BRIEF.md`. Если шаг не
проходит — остановись на нём и опиши проблему; дополнительных гипотез не вводить.
