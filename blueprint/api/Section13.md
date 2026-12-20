# API раздела 12 (непрерывная оценка)

Модули (цепочка импортов): `MeshCell → MeshAlpha → MeshEvolution → MeshAverages →
MeshConvergence → {MeshHeight → MeshScaling, ScatteringBasic → ScatteringExist →
ScatteringWellPosed} → HalfLine → Line`. Для итоговых теорем достаточно
`public import StrongCarleson.Line`.

Зависимости: `StrongCarleson.Interfaces` (`StrongEstimate`, `mT`), `WeakCarleson.EvolutionGlue`
(`IsEvolution`, Гронуолл, склейка). Оценка (11.11) для односторонних последовательностей используется только как гипотеза
`StrongEstimate C`. Других модулей `StrongCarleson` раздел не импортирует.

Итоговые формулировки Challenge выражены через перенос `lineTransfer F s t k = G_{[s,t)}(k)`
и собраны в `LineTransfer.lean` (импортирует `Line`): `lineTransfer_eq`, `lineTransfer_congr`,
`lineTransfer_wellPosed'`; `signJ_of_isEvolution` (решения лежат в `SU(1,1)`, через предел
сеточных решений, `exists_mesh_limit` теперь даёт и `J`-унитарность);
`norm_lineTransfer_reflect` (`|a_{[s,t)}(k)| = |a♮_{[−t,−s)}(−k)|` для `F♮(x) = −F(−x)`);
`lineStrong_of_strongEstimate` (оценка (12.1)) и
`lineStrongLeft_of_strongEstimate` (оценка (12.2)). Теоремы ниже
в терминах решения `Y` остаются библиотечными леммами.

Пространства имён. Четыре итоговые теоремы и леммы `IsScattering.*` лежат в `StrongCarleson`.
Все вспомогательные объявления лежат в `StrongCarleson.Sec13` (чтобы не пересекаться с именами
других модулей: `nlft_succ`, `rho_pos`, `continuous_circ`, `volume_unitAddCircle` и т. п.).

## Итоговые теоремы (`namespace StrongCarleson`)

```lean
-- ScatteringWellPosed.lean
theorem scattering_wellPosed' (F : ℝ → ℂ) (k x₀ : ℝ) (S : Set ℝ) (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    ∃ Y, IsScattering F k x₀ S Y ∧ ∀ Z, IsScattering F k x₀ S Z → ∀ x ∈ S, Z x = Y x

-- HalfLine.lean; оценка (12.1) при s = 0 с константой πC
theorem halfLine_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ F : ℝ → ℂ, MemLp F 2 (volume.restrict (Set.Ioi 0)) →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 (Set.Ici 0) (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ⨆ _ : 0 ≤ x, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (Real.pi * C * ∫ x in Set.Ioi 0, ‖F x‖ ^ 2)

-- Line.lean; комментарий после теоремы 1.1: нормировка на −∞
theorem leftSupported_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ x₀ : ℝ, (∀ᵐ x ∂volume, x < x₀ → F x = 0) →
        ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k x₀ Set.univ (Y k)) →
          ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
            ENNReal.ofReal (Real.pi * C * ∫ x, ‖F x‖ ^ 2)

-- Line.lean; теорема 1.1 при `r = 0`
theorem line_of_strongEstimate {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) :
    ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ k, IsScattering F k 0 Set.univ (Y k)) →
        ∫⁻ k : ℝ, ⨆ x : ℝ, ENNReal.ofReal (Real.log (‖Y k x 0 0‖ ^ 2)) ≤
          ENNReal.ofReal (Real.pi * C * ∫ x, ‖F x‖ ^ 2)
```

Применение в `Solution.lean`: теоремы `lineStrongMaximalEstimate` и
`lineStrongMaximalEstimate_leftEndpoint` получаются в `Final.lean` из
`lineStrong_of_strongEstimate` и `lineStrongLeft_of_strongEstimate` с константой `πC₀`;
`lineTransfer_wellPosed` — термом `lineTransfer_wellPosed' F s t k hst hF`.

## Леммы об `IsScattering` (`namespace StrongCarleson`, точечная запись)

```lean
theorem IsScattering.mono (h : IsScattering F k x₀ S Y) (hTS : T ⊆ S) : IsScattering F k x₀ T Y
-- решение на S ⊇ [x₀,b] есть эволюция на [x₀,b]
theorem IsScattering.isEvolution (h : IsScattering F k x₀ S Y) {b : ℝ} (hb : Icc x₀ b ⊆ S) :
    WeakCarleson.IsEvolution (scatGen F k) x₀ b Y
-- отражение (доказательство (12.2))
theorem IsScattering.reflect (h : IsScattering F k x₀ S Y) :
    IsScattering (fun s => -F (-s)) (-k) (-x₀) (Neg.neg ⁻¹' S) (fun s => Y (-s))
-- сдвиг начальной точки: сопряжение диагональной унитарной матрицей (шаг 0 доказательства (1.2))
theorem IsScattering.shift (h : IsScattering F k x₀ S Y) (hS : S.OrdConnected) (h₀ : x₀ ∈ S)
    (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    IsScattering (fun s => F (x₀ + s)) k 0 ((fun s => x₀ + s) ⁻¹' S)
      (fun s => Sec13.diagU (Sec13.shiftPhase k x₀)⁻¹ * Y (x₀ + s) *
        Sec13.diagU (Sec13.shiftPhase k x₀))
theorem IsScattering.congr (h : IsScattering F k x₀ S Y) (hS : S.OrdConnected) (h₀ : x₀ ∈ S)
    (hYY : ∀ x ∈ S, Y' x = Y x) : IsScattering F k x₀ S Y'
-- единственность
theorem IsScattering.unique (hS : S.OrdConnected) (h₀ : x₀ ∈ S)
    (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) (hY : IsScattering F k x₀ S Y)
    (hZ : IsScattering F k x₀ S Z) : ∀ x ∈ S, Z x = Y x
```

## Вспомогательные объявления (`namespace StrongCarleson.Sec13`)

### `MeshCell.lean` — матрица клетки `exp(s·X(w))`

```lean
theorem potMatrix_mul_self (c : ℂ) :
    potMatrix c * potMatrix c = (((‖c‖ ^ 2 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem potMatrix_sub (c d : ℂ) : potMatrix c - potMatrix d = potMatrix (c - d)
theorem potMatrix_neg (c : ℂ) : potMatrix (-c) = -potMatrix c
theorem potMatrix_zero : potMatrix 0 = 0
theorem norm_potMatrix_le (c : ℂ) : ‖potMatrix c‖ ≤ ‖c‖
theorem continuous_potMatrix : Continuous potMatrix
def sinhDiv (r s : ℝ) : ℝ := if r = 0 then s else Real.sinh (r * s) / r
def cellMatrix (w : ℂ) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cosh (‖w‖ * s) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((sinhDiv ‖w‖ s : ℝ) : ℂ) • potMatrix w
theorem norm_cellMatrix_le (w : ℂ) {s : ℝ} (hs : 0 ≤ s) : ‖cellMatrix w s‖ ≤ Real.exp (‖w‖ * s)
theorem isEvolution_cellMatrix (w : ℂ) (a b : ℝ) :
    IsEvolution (fun _ => potMatrix w) a b (fun u => cellMatrix w (u - a))
```

### `MeshAlpha.lean` — параметры сетки и множители одностороннего произведения

```lean
def meshAlpha (c : ℂ) : ℂ := if c = 0 then 0 else (c / (‖c‖ : ℂ)) * (Real.tanh ‖c‖ : ℂ)
theorem norm_meshAlpha (c : ℂ) : ‖meshAlpha c‖ = Real.tanh ‖c‖
theorem meshAlpha_in_disk (c : ℂ) : ‖meshAlpha c‖ < 1
theorem rho_meshAlpha (c : ℂ) : rho (meshAlpha c) = (Real.cosh ‖c‖)⁻¹
-- энтропия клетки: −log(1−|α|²) = 2 log cosh|c| ≤ |c|²
theorem neg_log_one_sub_meshAlpha_le (c : ℂ) : -Real.log (1 - ‖meshAlpha c‖ ^ 2) ≤ ‖c‖ ^ 2
theorem nlftFactor_eq (α : ℕ → ℂ) (j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    nlftFactor α j ζ = ((rho (α j) : ℂ)⁻¹) • (1 + potMatrix (α j * ζ ^ j))
-- матрица клетки есть j-й множитель одностороннего произведения
theorem cellMatrix_eq_nlftFactor {α : ℕ → ℂ} {c ζ : ℂ} (hζ : ‖ζ‖ = 1) {τ : ℝ} (hτ : 0 < τ)
    {j : ℕ} (hα : α j = meshAlpha c) :
    cellMatrix ((c / (τ : ℂ)) * ζ ^ j) τ = nlftFactor α j ζ
theorem conjTranspose_nlftFactor (α : ℕ → ℂ) (j : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nlftFactor α j ζ)ᴴ = nlftFactor α j ζ
theorem nlft_zero' (α : ℕ → ℂ) (ζ : ℂ) : nlft α 0 ζ = 1
theorem nlft_succ' (α : ℕ → ℂ) (n : ℕ) (ζ : ℂ) :
    nlft α (n + 1) ζ = nlft α n ζ * nlftFactor α n ζ
theorem conjTranspose_nlft_succ (α : ℕ → ℂ) (n : ℕ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nlft α (n + 1) ζ)ᴴ = nlftFactor α n ζ * (nlft α n ζ)ᴴ
def signJ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem nlft_signJ {α : ℕ → ℂ} (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (nlft α n ζ)ᴴ * signJ * nlft α n ζ = signJ
-- |a_n| ≥ 1 на окружности
theorem one_le_norm_nlft_entry {α : ℕ → ℂ} (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) : 1 ≤ ‖nlft α n ζ 0 0‖
```

### `MeshEvolution.lean` — сеточное уравнение есть произведение

```lean
def cellInt (f : ℝ → ℂ) (τ : ℝ) (j : ℕ) : ℂ := ∫ v in (j : ℝ) * τ..((j : ℝ) + 1) * τ, f v
def meshSeq (f : ℝ → ℂ) (τ : ℝ) (j : ℕ) : ℂ := meshAlpha (cellInt f τ j)
def meshGen (f : ℝ → ℂ) (τ : ℝ) (ζ : ℂ) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  potMatrix ((cellInt f τ ⌊v / τ⌋₊ / (τ : ℂ)) * ζ ^ ⌊v / τ⌋₊)
theorem meshSeq_in_disk (f : ℝ → ℂ) (τ : ℝ) (j : ℕ) : ‖meshSeq f τ j‖ < 1
-- сеточное решение Y_τ на [0, mτ]: значения в узлах — сопряжённые к произведениям (1.5)
theorem exists_meshEvolution (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) {ζ : ℂ} (hζ : ‖ζ‖ = 1) (m : ℕ) :
    ∃ H : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsEvolution (meshGen f τ ζ) 0 ((m : ℝ) * τ) H ∧
      IntervalIntegrable (meshGen f τ ζ) volume 0 ((m : ℝ) * τ) ∧
      (∀ n ≤ m, H ((n : ℝ) * τ) = (nlft (meshSeq f τ) n ζ)ᴴ) ∧
      ∀ u ∈ Icc 0 ((m : ℝ) * τ),
        ‖H u‖ ≤ Real.exp (∑ i ∈ Finset.range m, ‖cellInt f τ i‖)
```

### `MeshAverages.lean`, `MeshConvergence.lean` — сходимость в `L¹` и предел сетки

```lean
def cellAvg (f : ℝ → ℂ) (τ : ℝ) (v : ℝ) : ℂ := cellInt f τ ⌊v / τ⌋₊ / (τ : ℂ)
theorem tendsto_integral_cellAvg_sub {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume 0 R) {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto τ atTop (𝓝 0)) (hgrid : ∀ n, ∃ m : ℕ, R = (m : ℝ) * τ n) :
    Tendsto (fun n => ∫ v in (0 : ℝ)..R, ‖cellAvg f (τ n) v - f v‖) atTop (𝓝 0)
def gridPhase (k τ : ℝ) : ℂ := Complex.exp (2 * Complex.I * k * τ)
theorem norm_gridPhase (k τ : ℝ) : ‖gridPhase k τ‖ = 1
theorem norm_scatGen_le (f : ℝ → ℂ) (k v : ℝ) : ‖scatGen f k v‖ ≤ ‖f v‖
theorem intervalIntegrable_scatGen {f : ℝ → ℂ} {p q : ℝ} (hf : IntervalIntegrable f volume p q)
    (k : ℝ) : IntervalIntegrable (scatGen f k) volume p q
theorem norm_meshGen_sub_scatGen_le (f : ℝ → ℂ) {τ : ℝ} (hτ : 0 < τ) (k : ℝ) {v : ℝ}
    (hv : 0 ≤ v) :
    ‖meshGen f τ (gridPhase k τ) v - scatGen f k v‖ ≤
      ‖cellAvg f τ v - f v‖ + 2 * |k| * τ * ‖f v‖
theorem tendsto_integral_meshGen_sub {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume 0 R) (k : ℝ) {τ : ℕ → ℝ} (hτ : ∀ n, 0 < τ n)
    (hτ0 : Tendsto τ atTop (𝓝 0)) (hgrid : ∀ n, ∃ m : ℕ, R = (m : ℝ) * τ n) :
    Tendsto (fun n => ∫ v in (0 : ℝ)..R, ‖meshGen f (τ n) (gridPhase k (τ n)) v - scatGen f k v‖)
      atTop (𝓝 0)
def meshStep (R : ℝ) (N : ℕ) : ℝ := R / ((N + 1 : ℕ) : ℝ)   -- сетка из N+1 клеток на [0,𝖱]
theorem meshStep_mul (R : ℝ) (N : ℕ) : ((N + 1 : ℕ) : ℝ) * meshStep R N = R
-- предел сетки: равномерная сходимость сеточных решений к решению уравнения раздела 12
theorem exists_mesh_limit {f : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : IntervalIntegrable f volume 0 R) (k : ℝ) :
    ∃ (G : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (H : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      IsEvolution (scatGen f k) 0 R G ∧ TendstoUniformlyOn H G atTop (Icc 0 R) ∧
      ∀ N : ℕ, ∀ n : ℕ, n ≤ N + 1 → H N ((n : ℝ) * meshStep R N) =
        (nlft (meshSeq f (meshStep R N)) n (gridPhase k (meshStep R N)))ᴴ
```

### `MeshHeight.lean` — высоты и энтропия

```lean
def hgt (y : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.log (‖y‖ ^ 2))
theorem continuous_hgt : Continuous hgt          -- непрерывна и в нуле
theorem hgt_conj (y : ℂ) : hgt (conj y) = hgt y
theorem ofReal_height (α : ℕ → ℂ) (n : ℕ) (x : UnitAddCircle) :
    ENNReal.ofReal (height α n x) = hgt (nlft α n (circ x) 0 0)
theorem continuous_height {α : ℕ → ℂ} (n : ℕ) (hα : ∀ j < n, ‖α j‖ < 1) :
    Continuous (height α n)
theorem height_zero (α : ℕ → ℂ) (x : UnitAddCircle) : height α 0 x = 0
theorem height_le_maxHeight (α : ℕ → ℂ) {n N : ℕ} (hn : n ≤ N) (x : UnitAddCircle) :
    height α n x ≤ maxHeight α N x
theorem maxHeight_nonneg (α : ℕ → ℂ) (N : ℕ) (x : UnitAddCircle) : 0 ≤ maxHeight α N x
theorem continuous_maxHeight {α : ℕ → ℂ} (N : ℕ) (hα : ∀ j < N, ‖α j‖ < 1) :
    Continuous (maxHeight α N)
theorem integrable_maxHeight {α : ℕ → ℂ} (N : ℕ) (hα : ∀ j < N, ‖α j‖ < 1) :
    Integrable (maxHeight α N) mT
theorem lintegral_maxHeight_le {C : ℝ} (h : StrongEstimate C) {α : ℕ → ℂ} (N : ℕ)
    (hα : ∀ j < N, ‖α j‖ < 1) :
    ∫⁻ x, ENNReal.ofReal (maxHeight α N x) ∂mT ≤ ENNReal.ofReal (C * entropy α N)
-- Коши–Буняковский на клетке и оценка энтропии E_τ ≤ τ∫|F|²
theorem norm_cellInt_sq_le {F : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (j : ℕ)
    (hF : IntervalIntegrable F volume ((j : ℝ) * τ) (((j : ℝ) + 1) * τ))
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)) :
    ‖cellInt F τ j‖ ^ 2 ≤ τ * ∫ x in (j : ℝ) * τ..((j : ℝ) + 1) * τ, ‖F x‖ ^ 2
theorem entropy_meshSeq_le {F : ℝ → ℂ} {τ : ℝ} (hτ : 0 < τ) (m : ℕ)
    (hF : IntervalIntegrable F volume 0 ((m : ℝ) * τ))
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 ((m : ℝ) * τ)) :
    entropy (meshSeq F τ) m ≤ τ * ∫ x in (0 : ℝ)..(m : ℝ) * τ, ‖F x‖ ^ 2
```

### `MeshScaling.lean` — замена переменной и оценка (12.3)

```lean
def gridPoint (k τ : ℝ) : UnitAddCircle := ((k * τ / Real.pi : ℝ) : UnitAddCircle)
theorem circ_gridPoint (k τ : ℝ) : circ (gridPoint k τ) = gridPhase k τ
def periodSet (τ : ℝ) : Set ℝ := {k | τ / Real.pi * k ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)}
theorem eventually_mem_periodSet {τ : ℕ → ℝ} (hτ0 : Tendsto τ atTop (𝓝 0)) (k : ℝ) :
    ∀ᶠ N in atTop, k ∈ periodSet (τ N)
-- dm = (τ/π) dk на одном периоде
theorem lintegral_periodSet {τ : ℝ} (hτ : 0 < τ) {φ : UnitAddCircle → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ k, (periodSet τ).indicator (fun k => φ (gridPoint k τ)) k =
      ENNReal.ofReal (Real.pi / τ) * ∫⁻ x, φ x ∂mT
def gridMax (F : ℝ → ℂ) (R : ℝ) (N : ℕ) (k : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (maxHeight (meshSeq F (meshStep R N)) (N + 1) (gridPoint k (meshStep R N)))
theorem measurable_gridMax (F : ℝ → ℂ) (R : ℝ) (N : ℕ) : Measurable (gridMax F R N)
-- оценка (12.3)
theorem lintegral_gridMax_le {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) {F : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : IntervalIntegrable F volume 0 R)
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 R) (N : ℕ) :
    ∫⁻ k, (periodSet (meshStep R N)).indicator (gridMax F R N) k ≤
      ENNReal.ofReal (Real.pi * C * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2)
```

### `ScatteringBasic.lean`, `ScatteringExist.lean`, `ScatteringWellPosed.lean`

```lean
theorem scatGen_reflect (F : ℝ → ℂ) (k s : ℝ) :
    scatGen (fun s => -F (-s)) (-k) s = -scatGen F k (-s)
theorem isEvolution_shift {E : Type*} [NormedRing E] [NormedSpace ℝ E] {A : ℝ → E} {p q : ℝ}
    {G : ℝ → E} (h : IsEvolution (fun s => A (p + s)) 0 (q - p) G) :
    IsEvolution A p q (fun u => G (u - p))
def diagU (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![p, 0; 0, p⁻¹]
def shiftPhase (k x₀ : ℝ) : ℂ := Complex.exp (((k * x₀ : ℝ) : ℂ) * Complex.I)   -- e^{ikx₀}
theorem diagU_conj_apply {p : ℂ} (hp : p ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (diagU p⁻¹ * M * diagU p) 0 0 = M 0 0
theorem scatGen_shift (F : ℝ → ℂ) (k x₀ r : ℝ) :
    diagU (shiftPhase k x₀)⁻¹ * scatGen F k (x₀ + r) * diagU (shiftPhase k x₀) =
      scatGen (fun s => F (x₀ + s)) k r
-- существование решения на [p,q]
theorem exists_isEvolution_scatGen {F : ℝ → ℂ} {p q : ℝ} (hpq : p ≤ q)
    (hF : IntervalIntegrable F volume p q) (k : ℝ) : ∃ G, IsEvolution (scatGen F k) p q G
-- априорная оценка через мажоранту генератора
theorem exists_bound_of_dominated {a : ℝ → ℝ} {p q : ℝ} (ha : IntervalIntegrable a volume p q)
    (ha0 : ∀ x, 0 ≤ a x) :
    ∃ K : ℝ, ∀ (B G : ℝ → Matrix (Fin 2) (Fin 2) ℂ), IntervalIntegrable B volume p q →
      IsEvolution B p q G → (∀ v, ‖B v‖ ≤ a v) → ∀ u ∈ Icc p q, ‖G u‖ ≤ K
-- непрерывность решения по спектральному параметру (нужна для измеримости по k)
theorem continuous_param {F : ℝ → ℂ} {R : ℝ} (hF : IntervalIntegrable F volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsEvolution (scatGen F k) 0 R (Y k))
    {x : ℝ} (hx : x ∈ Icc 0 R) : Continuous fun k => Y k x
def fwdSol (F : ℝ → ℂ) (k x₀ : ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ   -- решение правее x₀
def fullSol (F : ℝ → ℂ) (k x₀ : ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x₀ ≤ x then fwdSol F k x₀ x else fwdSol (fun s => -F (-s)) (-k) (-x₀) (-x)
theorem isEvolution_fwdSol {F : ℝ → ℂ} {k x₀ b : ℝ} (hb : x₀ ≤ b)
    (hF : IntervalIntegrable F volume x₀ b) : IsEvolution (scatGen F k) x₀ b (fwdSol F k x₀)
theorem isScattering_fullSol {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (h₀ : x₀ ∈ S) (hF : ∀ x ∈ S, IntervalIntegrable F volume x₀ x) :
    IsScattering F k x₀ S (fullSol F k x₀)
```

### `HalfLine.lean`, `Line.lean`

```lean
-- шаг 3 поточечно: высота решения не превосходит нижнего предела сеточных максимумов
theorem hgt_le_liminf_gridMax {F : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hF : IntervalIntegrable F volume 0 R) (k : ℝ) {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : IsEvolution (scatGen F k) 0 R Y) {x : ℝ} (hx : x ∈ Icc 0 R) :
    hgt (Y x 0 0) ≤
      liminf (fun N => (periodSet (meshStep R N)).indicator (gridMax F R N) k) atTop
-- шаг 3: оценка на [0,𝖱] (лемма Фату)
theorem lintegral_iSup_Icc_le {C : ℝ} (hC : 0 < C) (h : StrongEstimate C) {F : ℝ → ℂ} {R : ℝ}
    (hR : 0 < R) (hF : IntervalIntegrable F volume 0 R)
    (hF2 : IntervalIntegrable (fun x => ‖F x‖ ^ 2) volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsEvolution (scatGen F k) 0 R (Y k)) :
    ∫⁻ k, ⨆ x ∈ Icc (0 : ℝ) R, hgt (Y k x 0 0) ≤
      ENNReal.ofReal (Real.pi * C * ∫ x in (0 : ℝ)..R, ‖F x‖ ^ 2)
theorem measurable_iSup_Icc {F : ℝ → ℂ} {R : ℝ} (hF : IntervalIntegrable F volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsEvolution (scatGen F k) 0 R (Y k)) :
    Measurable fun k => ⨆ x ∈ Icc (0 : ℝ) R, hgt (Y k x 0 0)
theorem intervalIntegrable_of_memLp_two {F : ℝ → ℂ} (hF : MemLp F 2 volume) (a b : ℝ) :
    IntervalIntegrable F volume a b
-- левее носителя решение единичное
theorem eq_one_of_ae_zero {F : ℝ → ℂ} {k x₀ : ℝ} {S : Set ℝ}
    {Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (h : IsScattering F k x₀ S Y)
    (hF0 : ∀ᵐ x ∂volume, x < x₀ → F x = 0) {x : ℝ} (hx : x ∈ S) (hle : x ≤ x₀) : Y x = 1
theorem measurable_iSup_nonneg {F : ℝ → ℂ} (hF : ∀ R : ℝ, IntervalIntegrable F volume 0 R)
    {Y : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ k, IsScattering F k 0 (Ici 0) (Y k)) :
    Measurable fun k => ⨆ x : ℝ, ⨆ _ : 0 ≤ x, hgt (Y k x 0 0)
```

## Отличия от рукописи (формулировки теорем не затронуты)

- **[уточнение]** Сетка: `τ_N = 𝖱/(N+1)`, клеток `N+1` (вместо `τ = 𝖱/N`, `N ≥ 1`).
- **[уточнение]** Предельный переход шага 3 не использует заранее, что `|Y₁₁| ≥ 1` и что `Y`
  принимает значения в `SU(1,1)`: функция `hgt y = ofReal (log |y|²)` непрерывна по `y` (в том
  числе в нуле), поэтому достаточно равномерной сходимости `Y_τ → Y` и полунепрерывности
  снизу. Значения сеточного решения внутри клеток не нужны: используются только узлы.
- **[уточнение]** Измеримость по `k` в шаге 4, в комментарии после теоремы 1.1 и в замечании 12.1: `Y(x,k)` непрерывна по `k`
  при фиксированном `x` (Гронуолл, `continuous_param`), поэтому супремум по `x`
  полунепрерывен снизу. В шаге 3 измеримость предельной функции не нужна (`lintegral_mono`
  и лемма Фату для измеримых сеточных функций).
- **[уточнение]** Теорема 1.1 при `r = 0`: «сложить две оценки» требует аддитивности
  нижнего интеграла, то есть измеримости одного из слагаемых; она получена тем же способом.
  Сумма констант: `∫_{x>0}|F|² + ∫_{x≤0}|F|² = ∫|F|²`, константа остаётся `πC`.
- Период по `k`: `(−π/(2τ), π/(2τ)]` (полуоткрытый, `periodSet`).
