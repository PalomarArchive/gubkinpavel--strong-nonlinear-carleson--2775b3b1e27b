# API: геометрия диадических дуг (раздел 5.1)

Модули `StrongCarleson/DyadicArcs.lean`, `DyadicGeometry.lean`, `DyadicSeparation.lean`,
`DyadicHyperbolic.lean`. Пространство имён `StrongCarleson`; имена ниже записаны с префиксом `Arc.`
там, где объявление лежит в `namespace Arc`. Определения `Arc`, `Arc.len`, `Arc.set`, `Arc.mid`,
`Arc.center`, `Arc.anc`, `Arc.parent`, `≤`, `Arc.cone`, `arcOf`, `Arc.root`, `rho0` — в
`StrongCarleson/ArcDefs.lean` (не менялся). Новые определения: `Arc.midPt`, `arcsUpTo`, экземпляры
`DecidableEq Arc` и `PartialOrder Arc` (поле `le` — прежний `LE Arc` из `ArcDefs`).
Цепочка импортов: `ArcDefs ← DyadicArcs ← DyadicGeometry ← DyadicSeparation`,
`DyadicGeometry, HyperbolicDist ← DyadicHyperbolic`.
Все теоремы зависят только от `propext`, `Classical.choice`, `Quot.sound`.

Неявные переменные в сигнатурах `namespace Arc`: `{J K L M : Arc} {x y : UnitAddCircle} {w z : ℂ}
{ϱ : ℝ}`. Запись `((J.idx : ℕ) : ℝ)` — номер дуги как
вещественное число. `Arc.midPt J` — класс числа `(idx + 1/2) / 2 ^ gen` в `UnitAddCircle`.

Отличия от задания: оценка суммы длин доказана с константой `1 + π/2` (`Arc.sum_len_le_of_near'`),
версия с `1 + π` (`Arc.sum_len_le_of_near`) — следствие; в (5.5) гипотеза `0 ≤ ϱ` не нужна
(следует из `hdist_nonneg`) и опущена; пункты B.5–B.6 вынесены в четвёртый файл
`DyadicSeparation.lean`.

## `StrongCarleson/DyadicArcs.lean` — комбинаторика дуг (пункт A)

```lean
theorem Arc.ext' (hg : J.gen = K.gen) (hi : (J.idx : ℕ) = K.idx) : J = K
```
Two arcs with the same generation and the same position are equal.

```lean
instance : DecidableEq Arc
```
Разрешимое равенство дуг (нужно для `Finset Arc`).

```lean
theorem Arc.len_pos (J : Arc) : 0 < J.len
```
`|J| > 0`.

```lean
theorem Arc.len_le_one (J : Arc) : J.len ≤ 1
```
`|J| ≤ 1`.

```lean
theorem Arc.len_le_len_of_gen_le (h : K.gen ≤ J.gen) : J.len ≤ K.len
```
The length decreases with the generation.

```lean
theorem Arc.two_mul_len_le_of_gen_lt (h : K.gen < J.gen) : 2 * J.len ≤ K.len
```
An arc of a strictly later generation is at most half as long.

```lean
theorem Arc.len_le_half (h : 1 ≤ J.gen) : J.len ≤ 1 / 2
```
`|J| ≤ 1/2` для некорневой дуги.

```lean
theorem Arc.len_eq_one_iff : J.len = 1 ↔ J.gen = 0
```
`|J| = 1` тогда и только тогда, когда `J` — корень (поколение 0).

```lean
theorem Arc.mem_set_iff : x ∈ J.set ↔ dyadicIndex J.gen x = J.idx
```
Развёртка определения `J.set` (верно по `Iff.rfl`).

```lean
theorem Arc.mem_set_iff_arcOf : x ∈ J.set ↔ arcOf J.gen x = J
```
`x ∈ J` if and only if `J` is the arc of its generation containing `x`.

```lean
theorem Arc.eq_arcOf_of_mem (hx : x ∈ J.set) : J = arcOf J.gen x
```
Если `x ∈ J`, то `J = arcOf J.gen x`.

```lean
theorem Arc.mem_set_iff_coord :
    x ∈ J.set ↔ ((J.idx : ℕ) : ℝ) / 2 ^ J.gen ≤ unitCoordinate x ∧
      unitCoordinate x < (((J.idx : ℕ) : ℝ) + 1) / 2 ^ J.gen
```
Membership in an arc in terms of the coordinate in `[0,1)`.

```lean
theorem Arc.coe_mem_set_iff {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    (t : UnitAddCircle) ∈ J.set ↔ ((J.idx : ℕ) : ℝ) / 2 ^ J.gen ≤ t ∧
      t < (((J.idx : ℕ) : ℝ) + 1) / 2 ^ J.gen
```
Membership of the class of a real number of `[0,1)` in an arc.

```lean
def Arc.midPt (J : Arc) : UnitAddCircle
```
The midpoint of the arc as a point of `UnitAddCircle`; `J.mid = circ J.midPt`.

```lean
theorem Arc.mid_eq (J : Arc) : J.mid = circ J.midPt
```
`ζ_J = circ J.midPt` (верно по `rfl`).

```lean
theorem Arc.idx_add_one_le (J : Arc) : ((J.idx : ℕ) : ℝ) + 1 ≤ 2 ^ J.gen
```
`idx + 1 ≤ 2^gen` в вещественных числах.

```lean
theorem Arc.midParam_mem (J : Arc) :
    (((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen ∈ Set.Ico (0 : ℝ) 1
```
The parameter of the midpoint lies in `[0,1)`.

```lean
theorem Arc.midPt_mem_set (J : Arc) : J.midPt ∈ J.set
```
The midpoint of an arc belongs to the arc.

```lean
theorem Arc.set_nonempty (J : Arc) : J.set.Nonempty
```
Дуга непуста.

```lean
theorem Arc.measurableSet_set (J : Arc) : MeasurableSet J.set
```
Дуга измерима.

```lean
theorem Arc.measure_set (J : Arc) : mT J.set = ENNReal.ofReal J.len
```
`m(J) = |J|`.

```lean
theorem Arc.disjoint_set_of_gen_eq (hg : J.gen = K.gen) (hne : J ≠ K) : Disjoint J.set K.set
```
Distinct arcs of the same generation are disjoint.

```lean
@[simp] theorem arcOf_gen (n : ℕ) (x : UnitAddCircle) : (arcOf n x).gen = n
```
Поколение `arcOf n x` равно `n` (simp).

```lean
theorem mem_arcOf_set (n : ℕ) (x : UnitAddCircle) : x ∈ (arcOf n x).set
```
`x ∈ arcOf n x`.

```lean
theorem exists_arc_gen_mem (n : ℕ) (x : UnitAddCircle) : ∃ J : Arc, J.gen = n ∧ x ∈ J.set
```
The arcs of generation `n` cover the circle.

```lean
theorem iUnion_set_gen (n : ℕ) : ⋃ i : Fin (2 ^ n), (Arc.mk n i).set = Set.univ
```
The arcs of generation `n` cover the circle.

```lean
theorem pairwise_disjoint_set_gen (n : ℕ) :
    Pairwise fun i j : Fin (2 ^ n) => Disjoint (Arc.mk n i).set (Arc.mk n j).set
```
The arcs of generation `n` are pairwise disjoint.

```lean
@[simp] theorem Arc.anc_gen (J : Arc) (k : ℕ) : (J.anc k).gen = J.gen - k
```
Поколение предка (simp).

```lean
@[simp] theorem Arc.parent_gen (J : Arc) : J.parent.gen = J.gen - 1
```
Поколение родителя (simp).

```lean
theorem arcOf_anc (n k : ℕ) (x : UnitAddCircle) :
    (arcOf n x).anc k = arcOf (n - k) x
```
The ancestors of the branch of `x` are the branch of `x`.

```lean
theorem Arc.anc_eq_arcOf (hx : x ∈ J.set) (k : ℕ) : J.anc k = arcOf (J.gen - k) x
```
Если `x ∈ J`, то `J.anc k = arcOf (J.gen - k) x`.

```lean
theorem Arc.mem_anc_set (hx : x ∈ J.set) (k : ℕ) : x ∈ (J.anc k).set
```
Точка дуги лежит во всех её предках.

```lean
theorem Arc.set_subset_anc (J : Arc) (k : ℕ) : J.set ⊆ (J.anc k).set
```
An arc is contained in its ancestors.

```lean
@[simp] theorem Arc.anc_zero (J : Arc) : J.anc 0 = J
```
`J.anc 0 = J` (simp).

```lean
theorem Arc.anc_anc (J : Arc) (k l : ℕ) : (J.anc k).anc l = J.anc (k + l)
```
Композиция предков.

```lean
theorem Arc.len_anc {k : ℕ} (h : k ≤ J.gen) : (J.anc k).len = 2 ^ k * J.len
```
Длина предка: `|J.anc k| = 2^k |J|` при `k ≤ J.gen`.

```lean
theorem Arc.parent_len (h : 1 ≤ J.gen) : J.parent.len = 2 * J.len
```
`|J⁻| = 2|J|`.

```lean
theorem Arc.parent_arcOf_succ (n : ℕ) (x : UnitAddCircle) : (arcOf (n + 1) x).parent = arcOf n x
```
Родитель `arcOf (n+1) x` — это `arcOf n x`.

```lean
theorem Arc.le_iff_of_mem (hx : x ∈ J.set) : J ≤ K ↔ K.gen ≤ J.gen ∧ x ∈ K.set
```
If `x ∈ J`, then `K` is an ancestor of `J` if and only if `K` is at least as coarse as `J` and contains `x`.

```lean
theorem Arc.le_iff_subset : J ≤ K ↔ K.gen ≤ J.gen ∧ J.set ⊆ K.set
```
`J ≤ K` if and only if `K` is at least as coarse as `J` and contains `J`.

```lean
theorem Arc.le_iff_exists_mem : J ≤ K ↔ K.gen ≤ J.gen ∧ ∃ x ∈ J.set, x ∈ K.set
```
`J ≤ K` if and only if `K` is at least as coarse as `J` and meets `J`.

```lean
theorem Arc.gen_le_of_le (h : J ≤ K) : K.gen ≤ J.gen
```
Из `J ≤ K` следует `K.gen ≤ J.gen`.

```lean
theorem Arc.set_subset_of_le (h : J ≤ K) : J.set ⊆ K.set
```
Из `J ≤ K` следует `J.set ⊆ K.set`.

```lean
instance : PartialOrder Arc
```
The order on arcs: `J ≤ K` if `K` is `J` or an ancestor of `J`.

```lean
theorem Arc.root_set : Arc.root.set = Set.univ
```
Корневая дуга — вся окружность.

```lean
@[simp] theorem Arc.root_gen : Arc.root.gen = 0
```
Поколение корня равно 0 (simp).

```lean
@[simp] theorem Arc.root_len : Arc.root.len = 1
```
`|𝕋| = 1` (simp).

```lean
@[simp] theorem Arc.root_center : Arc.root.center = 0
```
`z_𝕋 = 0`.

```lean
theorem Arc.le_root (J : Arc) : J ≤ Arc.root
```
Every arc is contained in the root.

```lean
theorem Arc.eq_root_of_gen_eq_zero (h : J.gen = 0) : J = Arc.root
```
An arc of generation `0` is the root.

```lean
theorem Arc.le_anc (J : Arc) (k : ℕ) : J ≤ J.anc k
```
`J ≤ J.anc k`.

```lean
theorem Arc.le_parent (J : Arc) : J ≤ J.parent
```
`J ≤ J⁻`.

```lean
theorem arcOf_le_arcOf {m n : ℕ} (h : m ≤ n) (x : UnitAddCircle) :
    arcOf n x ≤ arcOf m x
```
`arcOf n x ≤ arcOf m x` при `m ≤ n`.

```lean
theorem Arc.le_or_le_of_mem (hJ : x ∈ J.set) (hK : x ∈ K.set) : J ≤ K ∨ K ≤ J
```
Two dyadic arcs with a common point are nested.

```lean
theorem Arc.le_or_le_or_disjoint (J K : Arc) : J ≤ K ∨ K ≤ J ∨ Disjoint J.set K.set
```
Two dyadic arcs are nested or disjoint.

```lean
theorem Arc.disjoint_of_not_le (h1 : ¬J ≤ K) (h2 : ¬K ≤ J) : Disjoint J.set K.set
```
Incomparable arcs are disjoint.

```lean
theorem Arc.eq_anc_of_le (h : J ≤ K) : K = J.anc (J.gen - K.gen)
```
Если `J ≤ K`, то `K = J.anc (J.gen - K.gen)`.

```lean
theorem Arc.le_iff_exists_anc : J ≤ K ↔ ∃ k ≤ J.gen, J.anc k = K
```
The arcs above `J` are the chain of its ancestors.

```lean
theorem Arc.setOf_le_eq (J : Arc) : {K | J ≤ K} = {K | ∃ k ≤ J.gen, J.anc k = K}
```
Множество дуг над `J` — цепь её предков `{J.anc k | k ≤ J.gen}`.

```lean
theorem Arc.len_le_len_of_le (h : J ≤ K) : J.len ≤ K.len
```
Из `J ≤ K` следует `|J| ≤ |K|`.

```lean
theorem Arc.gen_lt_of_lt (h : J < K) : K.gen < J.gen
```
Из `J < K` следует `K.gen < J.gen`.

```lean
theorem Arc.two_mul_len_le_of_lt (h : J < K) : 2 * J.len ≤ K.len
```
Из `J < K` следует `2|J| ≤ |K|`.

```lean
def arcsUpTo (n : ℕ) : Finset Arc
```
The finite set of all dyadic arcs of generation at most `n`.

```lean
theorem mem_arcsUpTo {n : ℕ} {J : Arc} : J ∈ arcsUpTo n ↔ J.gen ≤ n
```
`J ∈ arcsUpTo n ↔ J.gen ≤ n`.

## `StrongCarleson/DyadicGeometry.lean` — хорды и евклидовы оценки (пункты B.1–B.4)

```lean
theorem norm_circ_coe_sub_circ_coe (s t : ℝ) :
    ‖circ (s : UnitAddCircle) - circ (t : UnitAddCircle)‖ =
      2 * |Real.sin (Real.pi * (s - t))|
```
The chord between two points of the circle.

```lean
theorem norm_circ_coe_sub_circ_coe_le (s t : ℝ) :
    ‖circ (s : UnitAddCircle) - circ (t : UnitAddCircle)‖ ≤ 2 * Real.pi * |s - t|
```
A chord is not longer than its arc.

```lean
theorem two_mul_le_abs_sin {δ c : ℝ} (h1 : c ≤ |δ|) (h2 : |δ| ≤ 1 - c) :
    2 * c ≤ |Real.sin (Real.pi * δ)|
```
Jordan's inequality on a period: if `c ≤ |δ| ≤ 1 - c`, then `|sin (π δ)| ≥ 2c`.

```lean
theorem four_mul_norm_sub_le (x y : UnitAddCircle) : 4 * ‖x - y‖ ≤ ‖circ x - circ y‖
```
A chord is at least four times the distance in `UnitAddCircle`.

```lean
theorem coe_unitCoordinate (x : UnitAddCircle) : ((unitCoordinate x : ℝ) : UnitAddCircle) = x
```
Every point of the circle is the class of its coordinate.

```lean
theorem Arc.div_eq_mul_len (J : Arc) (a : ℝ) : a / 2 ^ J.gen = a * J.len
```
`a / 2^gen = a · |J|`.

```lean
theorem Arc.midParam_eq (J : Arc) :
    (((J.idx : ℕ) : ℝ) + 1 / 2) / 2 ^ J.gen = ((J.idx : ℕ) : ℝ) * J.len + J.len / 2
```
Параметр середины: `(idx + 1/2)/2^gen = idx·|J| + |J|/2`.

```lean
theorem Arc.mem_set_iff_coord' : x ∈ J.set ↔ ((J.idx : ℕ) : ℝ) * J.len ≤ unitCoordinate x ∧
    unitCoordinate x < ((J.idx : ℕ) : ℝ) * J.len + J.len
```
Принадлежность дуге через координату, в форме `idx·|J| ≤ u < idx·|J| + |J|`.

```lean
theorem Arc.left_add_len_le_one (J : Arc) : ((J.idx : ℕ) : ℝ) * J.len + J.len ≤ 1
```
Правый конец дуги не больше 1.

```lean
theorem Arc.left_nonneg (J : Arc) : 0 ≤ ((J.idx : ℕ) : ℝ) * J.len
```
Левый конец дуги неотрицателен.

```lean
@[simp] theorem Arc.norm_mid (J : Arc) : ‖J.mid‖ = 1
```
`‖ζ_J‖ = 1` (simp).

```lean
theorem Arc.norm_center (J : Arc) : ‖J.center‖ = 1 - J.len
```
`‖z_J‖ = 1 − |J|`.

```lean
theorem Arc.norm_center_lt_one (J : Arc) : ‖J.center‖ < 1
```
`‖z_J‖ < 1`.

```lean
theorem Arc.center_eq_zero_iff : J.center = 0 ↔ J.gen = 0
```
`z_J = 0` тогда и только тогда, когда `J` — корень.

```lean
theorem Arc.mem_cone_iff : w ∈ J.cone ↔ ∃ x ∈ J.set, ((1 - J.len : ℝ) : ℂ) * circ x = w
```
Развёртка определения `Γ_J` (верно по `Iff.rfl`).

```lean
theorem Arc.norm_of_mem_cone (hw : w ∈ J.cone) : ‖w‖ = 1 - J.len
```
All points of `Γ_J` have depth `|J|`.

```lean
theorem Arc.norm_lt_one_of_mem_cone (hw : w ∈ J.cone) : ‖w‖ < 1
```
Точки `Γ_J` лежат в открытом круге.

```lean
theorem Arc.center_mem_cone (J : Arc) : J.center ∈ J.cone
```
`z_J ∈ Γ_J`.

```lean
theorem Arc.norm_cone_sub_circ (J : Arc) (x : UnitAddCircle) :
    ‖((1 - J.len : ℝ) : ℂ) * circ x - circ x‖ = J.len
```
The distance from a point of the circle to the point of `Γ_J` below it is `|J|`.

```lean
theorem Arc.norm_center_sub_mid (J : Arc) : ‖J.center - J.mid‖ = J.len
```
`‖z_J − ζ_J‖ = |J|`.

```lean
theorem Arc.norm_circ_sub_mid_le (hx : x ∈ J.set) : ‖circ x - J.mid‖ ≤ Real.pi * J.len
```
The chord from a point of `J` to the midpoint of `J` is at most `π|J|`.

```lean
theorem Arc.norm_circ_sub_circ_le (hx : x ∈ J.set) (hy : y ∈ J.set) :
    ‖circ x - circ y‖ ≤ 2 * Real.pi * J.len
```
The chord between two points of `J` is at most `2π|J|`.

```lean
theorem Arc.norm_sub_center_le_of_mem_cone (hw : w ∈ J.cone) :
    ‖w - J.center‖ ≤ Real.pi * J.len
```
`|w - z_J| ≤ π|J|` for `w ∈ Γ_J`.

```lean
theorem Arc.norm_center_sub_circ_le (hx : x ∈ J.set) :
    ‖J.center - circ x‖ ≤ (1 + Real.pi) * J.len
```
`|z_J - x| ≤ (1 + π)|J|` for `x ∈ J`.

```lean
theorem Arc.anc_idx (J : Arc) (k : ℕ) :
    ((J.anc k).idx : ℕ) = (J.idx : ℕ) / 2 ^ (J.gen - (J.gen - k))
```
Номер предка (верно по `rfl`).

```lean
theorem Arc.idx_of_le (h : J ≤ K) : (K.idx : ℕ) = (J.idx : ℕ) / 2 ^ (J.gen - K.gen)
```
Если `J ≤ K`, то номер `K` равен `J.idx / 2^(J.gen − K.gen)`.

```lean
theorem Arc.norm_mid_sub_mid_le (h : J ≤ K) : ‖J.mid - K.mid‖ ≤ Real.pi * (K.len - J.len)
```
The midpoints of nested arcs: the chord is at most `π(|K| - |J|)`.

```lean
theorem Arc.norm_center_sub_center_le (h : J ≤ K) :
    ‖J.center - K.center‖ ≤ (1 + Real.pi) * (K.len - J.len)
```
The centers of nested arcs: `|z_J - z_K| ≤ (1 + π)(|K| - |J|)`.

```lean
theorem Arc.norm_mid_sub_parent_mid_le (h : 1 ≤ J.gen) :
    ‖J.mid - J.parent.mid‖ ≤ Real.pi * J.len
```
The midpoints of an arc and its parent: the chord is at most `π|J|`.

```lean
theorem Arc.norm_center_sub_parent_center_le (h : 1 ≤ J.gen) :
    ‖J.center - J.parent.center‖ ≤ (1 + Real.pi) * J.len
```
`|z_J - z_{J⁻}| ≤ (1 + π)|J|`.

```lean
theorem Arc.norm_center_sub_le_of_le (h : J ≤ M) (hw : w ∈ M.cone) :
    ‖J.center - w‖ ≤ (2 + 3 * Real.pi) * M.len
```
Estimate (5.6): `|z_J - w| ≤ A₀|M|` for `J ⊆ M` and `w ∈ Γ_M`, with `A₀ = 2 + 3π`.

## `StrongCarleson/DyadicSeparation.lean` — разделение непересекающихся дуг (пункты B.5–B.6)

```lean
theorem Arc.left_add_len_le_or_of_disjoint (h : Disjoint J.set K.set) :
    ((J.idx : ℕ) : ℝ) * J.len + J.len ≤ ((K.idx : ℕ) : ℝ) * K.len ∨
      ((K.idx : ℕ) : ℝ) * K.len + K.len ≤ ((J.idx : ℕ) : ℝ) * J.len
```
Disjoint dyadic arcs are disjoint intervals of `[0,1)`: one of them lies to the left of the other.

```lean
theorem Arc.two_mul_len_add_len_le_norm_mid_sub_mid (h : Disjoint J.set K.set) :
    2 * (J.len + K.len) ≤ ‖J.mid - K.mid‖
```
The midpoints of disjoint dyadic arcs are separated: `‖ζ_J - ζ_K‖ ≥ 2(|J| + |K|)`.

```lean
theorem Arc.len_add_two_mul_len_le_of_disjoint (h : Disjoint J.set K.set) (hz : ‖z - J.mid‖ ≤ J.len) :
    J.len + 2 * K.len ≤ ‖z - K.mid‖
```
If `z` is within `|J|` of the midpoint of `J` and `K` is disjoint from `J`, then `z` is at distance at least `|J| + 2|K|` from the midpoint of `K`.

```lean
theorem Arc.len_lt_norm_sub_mid_of_disjoint (h : Disjoint J.set K.set) (hz : ‖z - J.mid‖ ≤ J.len) :
    K.len < ‖z - K.mid‖
```
If `z` is within `|J|` of the midpoint of `J` and `K` is disjoint from `J`, then `z` is farther than `|K|` from the midpoint of `K`.

```lean
theorem Arc.measure_biUnion_set {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set) :
    mT (⋃ J ∈ 𝒥, J.set) = ENNReal.ofReal (∑ J ∈ 𝒥, J.len)
```
The total length of pairwise disjoint dyadic arcs.

```lean
theorem Arc.sum_len_le_of_near' {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ J ∈ 𝒥, ‖z₀ - J.mid‖ ≤ R ∧ J.len ≤ R) :
    ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi / 2) * R
```
Pairwise disjoint dyadic arcs of length at most `R` whose midpoints are within `R` of a point `z₀` have total length at most `(1 + π/2) R`.

```lean
theorem Arc.sum_len_le_of_near {𝒥 : Finset Arc} (hd : (𝒥 : Set Arc).PairwiseDisjoint Arc.set)
    {z₀ : ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ J ∈ 𝒥, ‖z₀ - J.mid‖ ≤ R ∧ J.len ≤ R) :
    ∑ J ∈ 𝒥, J.len ≤ (1 + Real.pi) * R
```
Pairwise disjoint dyadic arcs of length at most `R` whose midpoints are within `R` of a point `z₀` have total length at most `(1 + π) R`.

## `StrongCarleson/DyadicHyperbolic.lean` — гиперболические оценки (пункт C)

```lean
theorem rho0_nonneg : 0 ≤ rho0
```
`ϱ₀ ≥ 0`.

```lean
theorem sinh_rho0 : Real.sinh rho0 = Real.pi
```
`sinh ϱ₀ = π`.

```lean
theorem sinh_hdist_le {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.sinh (hdist z w) ≤ ‖z - w‖ / Real.sqrt ((1 - ‖z‖) * (1 - ‖w‖))
```
Formula (2.2) with depths in place of `1 - |z|²`: `sinh β(z,w) ≤ |z - w| / √((1 - |z|)(1 - |w|))`.

```lean
theorem hdist_le_arsinh {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) {c : ℝ} (hc : 0 ≤ c)
    (h : ‖p - q‖ ^ 2 ≤ c ^ 2 * ((1 - ‖p‖ ^ 2) * (1 - ‖q‖ ^ 2))) :
    hdist p q ≤ Real.arsinh c
```
A bound for `β` from a Euclidean bound, by formula (2.2).

```lean
theorem exp_two_artanh_mul {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Real.exp (2 * Real.artanh r) * (1 - r) = 1 + r
```
`e^{2 artanh r} (1 - r) = 1 + r`.

```lean
theorem one_sub_norm_le_exp_mul {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - ‖z‖ ≤ Real.exp (2 * hdist z w) * (1 - ‖w‖)
```
Comparison of depths: `1 - |z| ≤ e^{2β(z,w)} (1 - |w|)`.

```lean
theorem Arc.hdist_center_le_of_mem_cone (hw : w ∈ J.cone) : hdist J.center w ≤ rho0
```
Estimate (5.1), first part: `β(z_J, w) ≤ ϱ₀` for `w ∈ Γ_J`.

```lean
theorem Arc.hdist_center_parent_center_le (h : 1 ≤ J.gen) :
    hdist J.center J.parent.center ≤ rho0
```
Estimate (5.1), second part: `β(z_J, z_{J⁻}) ≤ ϱ₀`.

```lean
theorem hdist_center_arcOf_succ_le (n : ℕ) (x : UnitAddCircle) :
    hdist (arcOf (n + 1) x).center (arcOf n x).center ≤ rho0
```
Estimate (5.1) along the branch of a point: consecutive centers are within `ϱ₀`.

```lean
theorem Arc.exp_neg_mul_len_le (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) :
    Real.exp (-2 * ϱ) * J.len ≤ 1 - ‖z‖
```
Estimate (5.5), lower bound for the depth: `e^{-2ϱ}|J| ≤ 1 - |z|` if `β(z, z_J) ≤ ϱ`.

```lean
theorem Arc.one_sub_norm_le_exp_mul_len (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) :
    1 - ‖z‖ ≤ Real.exp (2 * ϱ) * J.len
```
Estimate (5.5), upper bound for the depth: `1 - |z| ≤ e^{2ϱ}|J|` if `β(z, z_J) ≤ ϱ`.

```lean
theorem Arc.norm_sub_center_le_of_hdist_le (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) :
    ‖z - J.center‖ ≤ 2 * Real.exp ϱ * Real.sinh ϱ * J.len
```
Estimate (5.5): `|z - z_J| ≤ 2 e^ϱ sinh ϱ |J|` if `β(z, z_J) ≤ ϱ`.

```lean
theorem Arc.norm_sub_le_of_hdist_le (hz : ‖z‖ < 1) (h : hdist z J.center ≤ ϱ) (hw : w ∈ J.cone) :
    ‖z - w‖ ≤ (2 * Real.exp ϱ * Real.sinh ϱ + Real.pi) * J.len
```
Estimate (5.5): `|z - w| ≤ A(ϱ)|J|` for `w ∈ Γ_J` if `β(z, z_J) ≤ ϱ`, with `A(ϱ) = 2 e^ϱ sinh ϱ + π`.

