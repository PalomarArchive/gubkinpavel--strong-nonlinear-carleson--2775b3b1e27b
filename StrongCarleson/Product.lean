module

public import StrongCarleson.HypDefs
public import StrongCarleson.OneSidedDefs

/-!
# The product inside the disk: responses and heights

Section 3.2 of the manuscript. The responses are defined by the recursions (3.5) and the
lower right entries of the analytic transfer matrices by the recursions (3.6):

* `fwd α j` is the forward response `u_j`, `vfwd α j` is `v_j = φ_{conj α_j}(u_j)`;
* `sblock α j len` is the backward response of the block `[j, j + len)` and
  `bwd α N j = s_j` is the backward response of the suffix `[j, N)`;
* `Dfwd α j = D_{[0,j)}`, `Dblock α j len = D_{[j, j+len)}`, `Dbwd α N j = D_{[j,N)}`;
* `hfwd α j = h_j`, `hbwd α N j = h_{[j,N)}`, `gfun α N = g`.

The link with the matrices `W_I` of (3.1) is in `StrongCarleson.ProductMatrix`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

namespace StrongCarleson

/-- The forward response `u_j`: `u_0 = 0`, `u_{j+1} = z φ_{conj α_j}(u_j)`. -/
def fwd (α : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | j + 1, z => z * mob (conj (α j)) (fwd α j z)

/-- `v_j = φ_{conj α_j}(u_j)`. -/
def vfwd (α : ℕ → ℂ) (j : ℕ) (z : ℂ) : ℂ := mob (conj (α j)) (fwd α j z)

/-- The backward response of the block `[j, j + len)`. -/
def sblock (α : ℕ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | _, 0, _ => 0
  | j, len + 1, z => mob (α j) (z * sblock α (j + 1) len z)

/-- The backward response `s_j` of the suffix `[j, N)`; it vanishes for `j ≥ N`. -/
def bwd (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℂ := sblock α j (N - j) z

/-- `D_{[0,j)}`, by the first recursion in (3.6). -/
def Dfwd (α : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | j + 1, z => Dfwd α j z * ((1 + α j * fwd α j z) / (rho (α j) : ℂ))

/-- `D_{[j, j+len)}`, by the second recursion in (3.6). -/
def Dblock (α : ℕ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | _, 0, _ => 1
  | j, len + 1, z =>
    (1 + conj (α j) * (z * sblock α (j + 1) len z)) / (rho (α j) : ℂ) * Dblock α (j + 1) len z

/-- `D_{[j,N)}`. -/
def Dbwd (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℂ := Dblock α j (N - j) z

/-- The height `h_j = log |D_{[0,j)}|²`. -/
def hfwd (α : ℕ → ℂ) (j : ℕ) (z : ℂ) : ℝ := Real.log (‖Dfwd α j z‖ ^ 2)

/-- The height `h_{[j,N)} = log |D_{[j,N)}|²`. -/
def hbwd (α : ℕ → ℂ) (N j : ℕ) (z : ℂ) : ℝ := Real.log (‖Dbwd α N j z‖ ^ 2)

/-- The terminal height `g = h_N`. -/
def gfun (α : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℝ := hfwd α N z

variable {α : ℕ → ℂ}

@[simp] theorem fwd_zero (z : ℂ) : fwd α 0 z = 0 := rfl

theorem fwd_succ (j : ℕ) (z : ℂ) : fwd α (j + 1) z = z * vfwd α j z := rfl

@[simp] theorem sblock_zero (j : ℕ) (z : ℂ) : sblock α j 0 z = 0 := rfl

theorem sblock_succ (j len : ℕ) (z : ℂ) :
    sblock α j (len + 1) z = mob (α j) (z * sblock α (j + 1) len z) := rfl

theorem bwd_of_le {N j : ℕ} (h : N ≤ j) (z : ℂ) : bwd α N j z = 0 := by
  simp [bwd, Nat.sub_eq_zero_of_le h]

@[simp] theorem bwd_self (N : ℕ) (z : ℂ) : bwd α N N z = 0 := bwd_of_le le_rfl z

/-- The recursion (3.5) for the backward response. -/
theorem bwd_eq {N j : ℕ} (h : j < N) (z : ℂ) :
    bwd α N j z = mob (α j) (z * bwd α N (j + 1) z) := by
  have h1 : N - j = (N - (j + 1)) + 1 := by omega
  simp only [bwd]
  rw [h1, sblock_succ]

@[simp] theorem Dfwd_zero (z : ℂ) : Dfwd α 0 z = 1 := rfl

theorem Dfwd_succ (j : ℕ) (z : ℂ) :
    Dfwd α (j + 1) z = Dfwd α j z * ((1 + α j * fwd α j z) / (rho (α j) : ℂ)) := rfl

@[simp] theorem Dblock_zero (j : ℕ) (z : ℂ) : Dblock α j 0 z = 1 := rfl

theorem Dblock_succ (j len : ℕ) (z : ℂ) :
    Dblock α j (len + 1) z =
      (1 + conj (α j) * (z * sblock α (j + 1) len z)) / (rho (α j) : ℂ) *
        Dblock α (j + 1) len z := rfl

@[simp] theorem Dbwd_self (N : ℕ) (z : ℂ) : Dbwd α N N z = 1 := by simp [Dbwd]

/-- The second recursion in (3.6). -/
theorem Dbwd_eq {N j : ℕ} (h : j < N) (z : ℂ) :
    Dbwd α N j z =
      (1 + conj (α j) * (z * bwd α N (j + 1) z)) / (rho (α j) : ℂ) * Dbwd α N (j + 1) z := by
  have h1 : N - j = (N - (j + 1)) + 1 := by omega
  simp only [Dbwd, bwd]
  rw [h1, Dblock_succ]

@[simp] theorem fwd_at_zero (j : ℕ) : fwd α j 0 = 0 := by
  cases j <;> simp [fwd]

theorem rho_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < rho a :=
  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg a])

theorem rho_sq {a : ℂ} (ha : ‖a‖ ≤ 1) : rho a ^ 2 = 1 - ‖a‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg a])

theorem rho_ne_zero {a : ℂ} (ha : ‖a‖ < 1) : (rho a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rho_pos ha).ne'

section Disk

variable (hα : ∀ j, ‖α j‖ < 1)
include hα

/-- The forward responses take values in the disk on the closed disk. -/
theorem norm_fwd_lt_one (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖fwd α j z‖ < 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [fwd_succ, norm_mul]
    have h := norm_mob_lt_one (a := conj (α j)) (by simpa using hα j) ih
    calc ‖z‖ * ‖vfwd α j z‖ ≤ 1 * ‖vfwd α j z‖ := by gcongr
      _ < 1 := by simpa [vfwd] using h

theorem norm_vfwd_lt_one (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖vfwd α j z‖ < 1 :=
  norm_mob_lt_one (by simpa using hα j) (norm_fwd_lt_one hα j hz)

theorem norm_sblock_lt_one (j len : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖sblock α j len z‖ < 1 := by
  induction len generalizing j with
  | zero => simp
  | succ len ih =>
    rw [sblock_succ]
    refine norm_mob_lt_one (hα j) ?_
    rw [norm_mul]
    calc ‖z‖ * ‖sblock α (j + 1) len z‖ ≤ 1 * ‖sblock α (j + 1) len z‖ := by gcongr
      _ < 1 := by simpa using ih (j + 1)

/-- The backward responses take values in the disk on the closed disk. -/
theorem norm_bwd_lt_one (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖bwd α N j z‖ < 1 :=
  norm_sblock_lt_one hα j (N - j) hz

theorem norm_mul_bwd_lt_one (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z * bwd α N j z‖ < 1 := by
  rw [norm_mul]
  calc ‖z‖ * ‖bwd α N j z‖ ≤ 1 * ‖bwd α N j z‖ := by gcongr
    _ < 1 := by simpa using norm_bwd_lt_one hα N j hz

theorem one_add_mul_fwd_ne_zero (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 + α j * fwd α j z ≠ 0 := by
  have h := one_add_conj_mul_ne_zero (a := conj (α j)) (v := fwd α j z) (by simpa using hα j)
    (norm_fwd_lt_one hα j hz).le
  simpa using h

/-- `D_{[0,j)}` has no zeros in the closed disk. -/
theorem Dfwd_ne_zero (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : Dfwd α j z ≠ 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Dfwd_succ]
    exact mul_ne_zero ih (div_ne_zero (one_add_mul_fwd_ne_zero hα j hz) (rho_ne_zero (hα j)))

theorem Dblock_ne_zero (j len : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : Dblock α j len z ≠ 0 := by
  induction len generalizing j with
  | zero => simp
  | succ len ih =>
    rw [Dblock_succ]
    refine mul_ne_zero (div_ne_zero ?_ (rho_ne_zero (hα j))) (ih (j + 1))
    refine one_add_conj_mul_ne_zero (hα j) ?_
    rw [norm_mul]
    calc ‖z‖ * ‖sblock α (j + 1) len z‖ ≤ 1 * 1 :=
      mul_le_mul hz (norm_sblock_lt_one hα _ _ hz).le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- `D_{[j,N)}` has no zeros in the closed disk. -/
theorem Dbwd_ne_zero (N j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : Dbwd α N j z ≠ 0 :=
  Dblock_ne_zero hα j (N - j) hz

end Disk

end StrongCarleson
