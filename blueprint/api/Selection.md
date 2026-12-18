# API: комбинаторная часть леммы отбора 6.4

Детерминированный процесс отбора из доказательства леммы 6.4 рукописи (абзацы «Selection»,
«Expected number of selections», «Counting the list»). Только `ℕ`, `Finset`, `List`, `ℝ`; теории
меры нет. Пространство имён `StrongCarleson`. Все теоремы без `sorry`, аксиомы только
`propext`, `Classical.choice`, `Quot.sound`.

Модули (цепочка импортов сверху вниз; для всего интерфейса достаточно импортировать
`StrongCarleson.SelectionCount`, `StrongCarleson.SelectionCountII`,
`StrongCarleson.SelectionIncidence`):

| файл | содержание | строк |
|---|---|---|
| `SelectionProcess.lean` | определения, пункты 0 и 1 | 227 |
| `SelectionMerge.lean` | слияние и сортировка (списки) | 273 |
| `SelectionGreedy.lean` | рассматриваемые кандидаты, жадный выбор, `SelUpd` | 168 |
| `SelectionUpdate.lean` | обновление (списки) | 237 |
| `SelectionInvariants.lean` | пункт 2 | 220 |
| `SelectionPotential.lean` | пункты 3, 4, 6 | 203 |
| `SelectionIncidence.lean` | пункт 5 | 138 |
| `SelectionCount.lean` | пункты 7, 8 (случай (I)) | 144 |
| `SelectionOps.lean` | пункт 9 (операции) | 132 |
| `SelectionCountII.lean` | пункт 10 (случай (II)) | 130 |

Обозначения: `k : ℕ`, `II : Bool` (`false` — случай (I), `true` — случай (II)),
`c : ℕ → Finset ℕ` — множества кандидатов, `D = 2 ^ n`. Пара `(s, t) : ℕ × ℕ` — отрезок `[s,t]`.
В списках пар `L` пункта 8 и 10 пара `x = (j, n)`: `x.1` — разрез, `x.2` — шаг.

## Отличия от формулировок задания

1. `selState_succ_caseI` (равенство `S_{n+1} = Mg_n ∪ {(σ,σ)}` в случае (I)) требует
   `hk : 1 ≤ k` (нужна корректность `s ≤ t` отрезков `Mg_n`).
2. Пункт 4, случай (II): неравенство доказано для любого `II` (не только `true`), в двух
   вариантах: `MonotoneOn a (Set.Iic N)`, `MonotoneOn b (Set.Iic N)` при `c i ⊆ range (N+1)`
   и `Monotone a`, `Monotone b` без ограничения на кандидатов.
3. Пункт 5 дан в двух вариантах: неотрицательность `da`, `db` на `j ≤ N` при
   `c i ⊆ range (N+1)` (`selIncidence`) и всюду (`selIncidence'`).
4. «Не покрыт» и монотонность покрытия сформулированы через предикат `selCovered`.
5. Разделение в пункте 8 записано в `ℕ` без вычитания (дизъюнкция), в пункте 10 — в `ℝ`
   через `|(x.1 : ℝ) - (y.1 : ℝ)|`.
6. Покрытие операциями (пункт 9) и длина операции не требуют `1 ≤ k`.
7. Радиус шага хранится как `selR k n = 2 * k * 2 ^ n`; пороги слияния и жадного выбора в
   определениях записаны как `4 * selR k n` и `3 * selR k n` (леммы `four_selR`, `three_selR`,
   `selR_eq` переводят в `8 * k * 2 ^ n`, `6 * k * 2 ^ n`, `k * 2 ^ (n + 1)`). В формулировках
   интерфейса ниже везде стоят `k * 2 ^ n`, `8 * k * 2 ^ n`, `6 * k * 2 ^ n`, `12 * k * 2 ^ n`.

Других отличий нет: ни одно утверждение не ослаблено.

## Определения (`SelectionProcess.lean`)

Алгоритм на списках (внутреннее представление):

```lean
def SelCov (l : List (ℕ × ℕ)) (j : ℕ) : Prop := ∃ p ∈ l, p.1 ≤ j ∧ j ≤ p.2
def SelGood (g : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  l.Pairwise (fun p q => p.2 + g ≤ q.1) ∧ ∀ p ∈ l, p.1 ≤ p.2
def SelSep (g : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  l.Pairwise (fun p q => p.2 + g ≤ q.1 ∨ q.2 + g ≤ p.1) ∧ ∀ p ∈ l, p.1 ≤ p.2
def selMergeStep (G : ℕ) (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: r => if q.1 < p.2 + G then (p.1, q.2) :: r else p :: q :: r
def selMergeL (G : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.foldr (selMergeStep G) []
def selMergeOps (G : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | p :: q :: l =>
    if q.1 < p.2 + G then (p.2, q.1) :: selMergeOps G (q :: l) else selMergeOps G (q :: l)
def selSortL (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.insertionSort (fun p q => p.1 ≤ q.1)
def selConsidered (r : ℕ) (Mg : List (ℕ × ℕ)) (C : Finset ℕ) : List ℕ :=
  (C.sort (· ≤ ·)).filter (fun j => decide (∀ p ∈ Mg, j + r < p.1 ∨ p.2 + r < j))
def selGreedyAux (W : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | x, j :: l => if x + W < j then j :: selGreedyAux W j l else selGreedyAux W x l
def selGreedy (W : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: l => j :: selGreedyAux W j l
def selNewL (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : ℕ :=
  (sel.find? (fun σ => decide (σ < p.1 ∧ p.1 ≤ σ + r))).getD p.1
def selNewR (r : ℕ) (sel : List ℕ) (p : ℕ × ℕ) : ℕ :=
  (sel.find? (fun σ => decide (p.2 < σ ∧ σ ≤ p.2 + r))).getD p.2
def SelNear (r σ : ℕ) (p : ℕ × ℕ) : Prop :=
  (σ < p.1 ∧ p.1 ≤ σ + r) ∨ (p.2 < σ ∧ σ ≤ p.2 + r)
def selSingles (r : ℕ) (Mg : List (ℕ × ℕ)) (sel : List ℕ) : List ℕ :=
  sel.filter (fun σ => decide (∀ p ∈ Mg, ¬ SelNear r σ p))
def selUpdate (r : ℕ) (Mg : List (ℕ × ℕ)) (sel : List ℕ) : List (ℕ × ℕ) :=
  Mg.map (fun p => (selNewL r sel p, selNewR r sel p)) ++
    (selSingles r Mg sel).map (fun σ => (σ, σ))
def selR (k n : ℕ) : ℕ := 2 * k * 2 ^ n
def selMergedOf (k n : ℕ) (S : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  selMergeL (4 * selR k n) (selSortL S)
def selSelOf (k : ℕ) (II : Bool) (n : ℕ) (S : List (ℕ × ℕ)) (C : Finset ℕ) : List ℕ :=
  selGreedy (3 * selR k n) (selConsidered (if II then 0 else selR k n) (selMergedOf k n S) C)
def selNextOf (k : ℕ) (II : Bool) (n : ℕ) (S : List (ℕ × ℕ)) (C : Finset ℕ) : List (ℕ × ℕ) :=
  selUpdate (selR k n) (selMergedOf k n S) (selSelOf k II n S C)
def selStateL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => selNextOf k II n (selStateL k II c n) (c n)
def selMergedL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  selMergedOf k n (selStateL k II c n)
def selSelL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : List ℕ :=
  selSelOf k II n (selStateL k II c n) (c n)
def selOpsL (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : List (ℕ × ℕ) :=
  selMergeOps (4 * selR k n) (selSortL (selStateL k II c n)) ++
    (selSelL k II c n).map (fun σ => (σ - selR k n, σ + 3 * selR k n))
```

Интерфейсные определения:

```lean
def selState (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (selStateL k II c n).toFinset      -- S_n, перед шагом n
def selMerged (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (selMergedL k II c n).toFinset     -- Mg_n, после слияния шага n
def selSel (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset ℕ :=
  (selSelL k II c n).toFinset        -- Sel_n, выбранные на шаге n
def selOps (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (selOpsL k II c n).toFinset        -- операции шага n: зазоры (t, s') и (σ - 2kD, σ + 6kD)
def selPhi (a b : ℕ → ℝ) (c0 : ℝ) (S : Finset (ℕ × ℕ)) : ℝ := ∑ p ∈ S, (b p.2 - a p.1 - c0)
-- SelectionInvariants.lean:
def selCovered (S : Finset (ℕ × ℕ)) (j : ℕ) : Prop := ∃ p ∈ S, p.1 ≤ j ∧ j ≤ p.2
```

## Пункты 0 и 1 (`SelectionProcess.lean`)

```lean
theorem selState_zero (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) : selState k II c 0 = ∅
theorem selState_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i < n, c i = c' i) : selState k II c n = selState k II c' n
theorem selMerged_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selMerged k II c n = selMerged k II c' n
theorem selSel_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selSel k II c n = selSel k II c' n
theorem selState_succ_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selState k II c (n + 1) = selState k II c' (n + 1)
theorem selOps_congr {k : ℕ} {II : Bool} {c c' : ℕ → Finset ℕ} {n : ℕ}
    (h : ∀ i ≤ n, c i = c' i) : selOps k II c n = selOps k II c' n
```

Вспомогательное: `selStateL_congr`, `selStateL_succ`, `selR_pos`, `four_selR`, `three_selR`,
`selR_eq`, `selR_succ`, `selR_mono`.

## Пункт 2: корректность (`SelectionInvariants.lean`)

Действует `variable {k : ℕ} {II : Bool} {c : ℕ → Finset ℕ} {n N : ℕ}`.

```lean
theorem selState_le (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : p ∈ selState k II c n) : p.1 ≤ p.2
theorem selState_sep (hk : 1 ≤ k) {p q : ℕ × ℕ} (hp : p ∈ selState k II c n)
    (hq : q ∈ selState k II c n) (hne : p ≠ q) :
    p.2 + k * 2 ^ n ≤ q.1 ∨ q.2 + k * 2 ^ n ≤ p.1
theorem selMerged_le (hk : 1 ≤ k) {p : ℕ × ℕ} (hp : p ∈ selMerged k II c n) : p.1 ≤ p.2
theorem selMerged_sep (hk : 1 ≤ k) {p q : ℕ × ℕ} (hp : p ∈ selMerged k II c n)
    (hq : q ∈ selMerged k II c n) (hne : p ≠ q) :
    p.2 + 8 * k * 2 ^ n ≤ q.1 ∨ q.2 + 8 * k * 2 ^ n ≤ p.1
theorem selState_le_N (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {p : ℕ × ℕ}
    (hp : p ∈ selState k II c n) : p.1 ≤ N ∧ p.2 ≤ N
theorem selMerged_le_N (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {p : ℕ × ℕ}
    (hp : p ∈ selMerged k II c n) : p.1 ≤ N ∧ p.2 ≤ N
theorem selSel_subset (k : ℕ) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) : selSel k II c n ⊆ c n
theorem not_selCovered_selMerged {σ : ℕ} (hσ : σ ∈ selSel k II c n) :
    ¬ selCovered (selMerged k II c n) σ
theorem selSel_far {σ : ℕ} (hσ : σ ∈ selSel k false c n) {p : ℕ × ℕ}
    (hp : p ∈ selMerged k false c n) : σ + 2 * k * 2 ^ n < p.1 ∨ p.2 + 2 * k * 2 ^ n < σ
theorem selCovered_selMerged_of_selState (hk : 1 ≤ k) {j : ℕ}
    (hj : selCovered (selState k II c n) j) : selCovered (selMerged k II c n) j
theorem selCovered_selState_succ_of_selMerged {j : ℕ}
    (hj : selCovered (selMerged k II c n) j) : selCovered (selState k II c (n + 1)) j
theorem selCovered_selState_mono (hk : 1 ≤ k) {i n j : ℕ} (hin : i ≤ n)
    (hj : selCovered (selState k II c i) j) : selCovered (selState k II c n) j
theorem selCovered_selState_succ_of_mem (hk : 1 ≤ k) {σ : ℕ} (hσ : σ ∈ selSel k II c n) :
    selCovered (selState k II c (n + 1)) σ
theorem selSel_disjoint (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (selSel k II c i) (selSel k II c j)
theorem selCovered_toFinset {l : List (ℕ × ℕ)} {j : ℕ} : selCovered l.toFinset j ↔ SelCov l j
theorem card_selSel (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (n : ℕ) :
    (selSel k II c n).card = (selSelL k II c n).length
```

Списочные версии: `selSep_selStateL`, `selGood_selSortL_selStateL`, `selUpd_selStateL`,
`selStateL_nodup`, `selMergedL_nodup`, `selSelL_nodup`, `selCov_selMergedL_of_selStateL`,
`selCov_selStateL_succ_of_selMergedL`, `selCov_selStateL_mono`, `selCov_selStateL_succ_of_mem`,
`not_mem_selSelL_of_lt`, `selSelL_subset`, `selMergedL_endpoints`, `selStateL_le_N`,
`selMergedL_le_N`.

## Пункты 3, 4, 6: потенциал (`SelectionPotential.lean`)

```lean
-- п. 3: слияние не уменьшает сумму
theorem selPhi_selState_le_selMerged (hk : 1 ≤ k) (hc : ∀ i, c i ⊆ Finset.range (N + 1))
    {a b : ℕ → ℝ} {c0 : ℝ}
    (H : ∀ t s', s' ≤ N → t + k * 2 ^ n ≤ s' → b t - a s' ≤ c0) :
    selPhi a b c0 (selState k II c n) ≤ selPhi a b c0 (selMerged k II c n)
-- п. 6: оценка сверху
theorem selPhi_selState_le (hk : 1 ≤ k) (hc : ∀ i, c i ⊆ Finset.range (N + 1))
    {a b : ℕ → ℝ} {c0 G : ℝ} (hc0 : 0 ≤ c0) (hG : 0 ≤ G) (ha : ∀ s ≤ N, 0 ≤ a s)
    (hb : ∀ t ≤ N, b t ≤ G)
    (H : ∀ t s', s' ≤ N → t + k * 2 ^ n ≤ s' → b t - a s' ≤ c0) :
    selPhi a b c0 (selState k II c n) ≤ G
-- п. 4, случай (I)
theorem selState_succ_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) (n : ℕ) :
    selState k false c (n + 1) =
      selMerged k false c n ∪ (selSel k false c n).image (fun σ => (σ, σ))
theorem selMerged_disjoint_caseI (k : ℕ) (c : ℕ → Finset ℕ) (n : ℕ) :
    Disjoint (selMerged k false c n) ((selSel k false c n).image (fun σ => (σ, σ)))
theorem selPhi_selMerged_add_le_caseI (hk : 1 ≤ k) {a b : ℕ → ℝ} {c0 L : ℝ}
    (hsel : ∀ σ ∈ selSel k false c n, L ≤ b σ - a σ - c0) :
    selPhi a b c0 (selMerged k false c n) + L * (selSel k false c n).card ≤
      selPhi a b c0 (selState k false c (n + 1))
-- п. 4, случай (II) (верно для любого II); предпочтительная версия с MonotoneOn
theorem selPhi_selMerged_add_le_of_monotoneOn (hk : 1 ≤ k)
    (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {a b : ℕ → ℝ} {c0 L : ℝ} (hL : L ≤ 0)
    (ha : MonotoneOn a (Set.Iic N)) (hb : MonotoneOn b (Set.Iic N))
    (hsel : ∀ σ ∈ selSel k II c n, L ≤ b σ - a σ - c0) :
    selPhi a b c0 (selMerged k II c n) + L * (selSel k II c n).card ≤
      selPhi a b c0 (selState k II c (n + 1))
theorem selPhi_selMerged_add_le_of_monotone (hk : 1 ≤ k) {a b : ℕ → ℝ} {c0 L : ℝ}
    (hL : L ≤ 0) (ha : Monotone a) (hb : Monotone b)
    (hsel : ∀ σ ∈ selSel k II c n, L ≤ b σ - a σ - c0) :
    selPhi a b c0 (selMerged k II c n) + L * (selSel k II c n).card ≤
      selPhi a b c0 (selState k II c (n + 1))
```

Вспомогательное: `selPhi_toFinset` (сумма по `l.toFinset` равна сумме по списку без повторов),
`selStateL_succ_caseI`, `sum_selGood_le`, `sum_selUpdate_ge`, `selList_sum_le_sum`,
`selList_mul_length_le_sum`, `selSortL_nodup`, `selState_eq_toFinset_selSortL`.

## Пункт 5: инцидентности (`SelectionIncidence.lean`)

```lean
theorem selIncidence (hk : 1 ≤ k) (hc : ∀ i, c i ⊆ Finset.range (N + 1)) {da db : ℕ → ℝ}
    {w : ℝ} (hw : 0 ≤ w) (hda : ∀ j ≤ N, 0 ≤ da j) (hdb : ∀ j ≤ N, 0 ≤ db j)
    (hsel : ∀ σ ∈ selSel k II c n, w ≤ da σ ∧ w ≤ db σ) :
    w * (selSel k II c n).card ≤ ∑ p ∈ selState k II c (n + 1), (db p.2 + da p.1)
theorem selIncidence' (hk : 1 ≤ k) {da db : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hda : ∀ j, 0 ≤ da j) (hdb : ∀ j, 0 ≤ db j)
    (hsel : ∀ σ ∈ selSel k II c n, w ≤ da σ ∧ w ≤ db σ) :
    w * (selSel k II c n).card ≤ ∑ p ∈ selState k II c (n + 1), (db p.2 + da p.1)
```

Вспомогательное: `SelUpd.length_le_slots` (разные выбранные занимают разные слоты),
`SelUpd.incidence`.

## Пункты 7, 8: случай (I) (`SelectionCount.lean`)

```lean
-- п. 7: каждый кандидат шага n в пределах 6k2^n от выбора, сделанного не позже
theorem exists_selSel_near_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {n j : ℕ} (hj : j ∈ c n) :
    ∃ i ≤ n, ∃ σ ∈ selSel k false c i, j ≤ σ + 6 * k * 2 ^ n ∧ σ ≤ j + 6 * k * 2 ^ n
-- п. 8: подсчёт
theorem card_le_sum_card_selSel_caseI (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {m : ℕ}
    (L : Finset (ℕ × ℕ)) (hL : ∀ x ∈ L, x.2 ≤ m ∧ x.1 ∈ c x.2)
    (hsep : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      x.1 + 12 * k * max (2 ^ x.2) (2 ^ y.2) < y.1 ∨
        y.1 + 12 * k * max (2 ^ x.2) (2 ^ y.2) < x.1) :
    L.card ≤ ∑ i ∈ Finset.range (m + 1), (selSel k false c i).card
```

Инварианты случая (I) на списках: `selStateL_endpoints_caseI` (концы — ранее выбранные разрезы),
`selCov_selStateL_caseI`, `selCov_selMergedL_caseI` (покрытая точка `Mg_n` в пределах
`2 * selR k n = 4k2^n` от более раннего выбора).

## Пункт 9: операции (`SelectionOps.lean`)

```lean
theorem selOps_length_le {o : ℕ × ℕ} (ho : o ∈ selOps k II c n) :
    o.2 ≤ o.1 + 12 * k * 2 ^ n
theorem sum_card_selOps_le (hk : 1 ≤ k) (II : Bool) (c : ℕ → Finset ℕ) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (selOps k II c i).card ≤
      2 * ∑ i ∈ Finset.range (m + 1), (selSel k II c i).card
theorem exists_selOps_covering (k : ℕ) (c : ℕ → Finset ℕ) {n j : ℕ} (hj : j ∈ c n) :
    ∃ i ≤ n, ∃ o ∈ selOps k true c i, o.1 ≤ j ∧ j ≤ o.2
```

Вспомогательное: `mem_selOpsL`, `sum_selMergeOps_add_length_le` (число слияний плюс число
отрезков не превосходит числа выборов), `selCov_selStateL_ops`, `selCov_selMergedL_ops`.

## Пункт 10: случай (II) (`SelectionCountII.lean`)

```lean
theorem card_le_sum_card_selSel_caseII (hk : 1 ≤ k) (c : ℕ → Finset ℕ) {m : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (L : Finset (ℕ × ℕ)) (hL : ∀ x ∈ L, x.2 ≤ m ∧ x.1 ∈ c x.2)
    (hsep : ∀ x ∈ L, ∀ y ∈ L, x ≠ y →
      lam * max ((2 : ℝ) ^ x.2) ((2 : ℝ) ^ y.2) < |(x.1 : ℝ) - (y.1 : ℝ)|) :
    (L.card : ℝ) ≤
      2 * (1 + 12 * k / lam) * ∑ i ∈ Finset.range (m + 1), ((selSel k true c i).card : ℝ)
```

Вспомогательное: `selPacking` (точек отрезка длины `len` с попарными расстояниями `> δ` не
больше `1 + len / δ`), `selFiber_card_le`.

## Списочные леммы одного шага (для справки)

`SelectionMerge.lean`: `selMergeL_cons_cons`, `selMergeL_induction`, `mem_selMergeL_endpoints`,
`selGood_selMergeL`, `selCov_selMergeL`, `mem_selMergeOps`, `selCov_selMergeL_cases`,
`length_selMergeL_add`, `sum_le_sum_selMergeL`, `selSortL_perm`, `mem_selSortL`,
`selCov_selSortL`, `selGood_selSortL`.

`SelectionGreedy.lean`: `selPairwise_or`, `selGreedy_sublist`, `selGreedy_pairwise`,
`selGreedy_max`, `mem_selConsidered`, `selConsidered_pairwise`, структура

```lean
structure SelUpd (r : ℕ) (Mg : List (ℕ × ℕ)) (sel : List ℕ) : Prop where
  good : SelGood (4 * r) Mg
  sep : sel.Pairwise (fun a b => a + 3 * r < b)
  unc : ∀ σ ∈ sel, ¬ SelCov Mg σ
```

и `selUpd_step`, `mem_selSelOf`, `not_selCov_of_mem_selSelOf`, `exists_selSelOf_near`.

`SelectionUpdate.lean`: `selNewL_cases`, `selNewR_cases`, `SelUpd.selNewL_eq`,
`SelUpd.selNewR_eq`, `mem_selSingles`, `mem_selUpdate`, `mem_selUpdate_endpoints`,
`length_selUpdate_le`, `SelUpd.selSep_selUpdate` (после обновления зазоры `≥ r`),
`selCov_selUpdate`, `SelUpd.selCov_of_mem`, `selCov_selUpdate_cases`, `selUpdate_eq_of_far`.
