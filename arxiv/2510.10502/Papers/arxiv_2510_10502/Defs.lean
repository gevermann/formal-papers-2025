module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Core Bidiagonal Matrices and Range-Indexed Products

This module formalizes the foundational rectangular identity matrices, ascending and
descending half-open indexed products, and range-indexed and elementary lower/upper bidiagonal
constructors of Rong Huang and Jungong Xue, *Exact deflation for accurate SVD computation of
nonnegative bidiagonal products of arbitrary rank* (`arXiv:2510.10502v1`), under standard Lean
axioms.

## Indexing convention

Paper equations use `1`-based matrix indices `1 ≤ i ≤ n`, `1 ≤ j ≤ m`, whereas Lean matrices
`Matrix (Fin n) (Fin m) R` use `0`-based indices `0 ≤ i < n`, `0 ≤ j < m`. To eliminate natural
subtraction truncation at empty ranges, range-indexed products (`rangeProdAsc`, `rangeProdDesc`)
and range-indexed bidiagonal constructors (`bilow n a b`, `biupp n a b`) take half-open `0`-based
index intervals `a ≤ p < b`, so `bilow n a b` corresponds to the paper's `L_{a+1 : b}`.

## Main declarations

* `Papers.arxiv_2510_10502.rectId`: rectangular identity matrix $I_{n, m}$ (with rectangular
  diagonal matrices $\mathbf{diag}(\{d_i\}_{i=1}^{\min(n,m)})$ via `Matrix.rectDiagMatrix`).
* `Papers.arxiv_2510_10502.rangeProdAsc`, `Papers.arxiv_2510_10502.rangeProdDesc`: ascending
  and descending half-open indexed monoid products with splitting and transpose laws.
* `Papers.arxiv_2510_10502.bilow`, `Papers.arxiv_2510_10502.biupp`,
  `Papers.arxiv_2510_10502.elemLow`, `Papers.arxiv_2510_10502.elemUpp`: range-indexed and
  elementary square lower and upper bidiagonal matrices with telescoping product factorizations.
* `Papers.arxiv_2510_10502.complOrderEmb`, `Papers.arxiv_2510_10502.deleteSubmatrix`,
  `Papers.arxiv_2510_10502.deleteRows`, `Papers.arxiv_2510_10502.deleteCols`,
  `Papers.arxiv_2510_10502.deleteRow`, `Papers.arxiv_2510_10502.deleteCol`: strictly increasing
  complement index embeddings and submatrix row/column deletion $A(\alpha \mid \beta)$.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 1
  (lines 296–300) and Section 3 (line 354).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Rectangular identity and rectangular diagonal matrices -/

section RectIdAndDiag

/-- The rectangular `n × m` identity matrix $I_{n, m}$, having `1` on the main diagonal `i = j`
and `0` elsewhere. -/
def rectId (n m : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin m) R :=
  of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional expansion of `rectId`. -/
theorem rectId_def (n m : ℕ) (R : Type*) [Zero R] [One R] :
    rectId n m R = of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

@[simp, grind =]
theorem rectId_apply (n m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin n) (j : Fin m) :
    rectId n m R i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := rfl

/-- The square rectangular identity `rectId n n R` equals `1`. -/
@[simp]
theorem rectId_self (n : ℕ) (R : Type*) [Zero R] [One R] :
    rectId n n R = 1 := by
  ext i j
  simp [rectId_apply, Matrix.one_apply, Fin.ext_iff]

/-- Transposing `rectId n m R` yields `rectId m n R`. -/
@[simp]
theorem rectId_transpose (n m : ℕ) (R : Type*) [Zero R] [One R] :
    (rectId n m R)ᵀ = rectId m n R := by
  ext i j
  simp [rectId_apply, eq_comm]

/-- Left-multiplying `M : Matrix (Fin m) (Fin p) R` by `rectId n m R` when `n ≤ m` extracts the
top `n` rows of `M`. -/
theorem rectId_mul_of_le {n m p : ℕ} {R : Type*} [NonAssocSemiring R] (h : n ≤ m)
    (M : Matrix (Fin m) (Fin p) R) :
    rectId n m R * M = M.submatrix (Fin.castLE h) id := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (Fin.castLE h i)]
  · simp [rectId_apply]
  · intro k _ hk
    have hne : (i : ℕ) ≠ (k : ℕ) := fun heq ↦ hk (Fin.ext heq.symm)
    simp [rectId_apply, hne]
  · intro hi
    exact absurd (Finset.mem_univ _) hi

/-- Right-multiplying `M : Matrix (Fin p) (Fin n) R` by `rectId n m R` when `m ≤ n` extracts the
first `m` columns of `M`. -/
theorem mul_rectId_of_le {p n m : ℕ} {R : Type*} [NonAssocSemiring R] (h : m ≤ n)
    (M : Matrix (Fin p) (Fin n) R) :
    M * rectId n m R = M.submatrix id (Fin.castLE h) := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, id_eq]
  rw [Finset.sum_eq_single (Fin.castLE h j)]
  · simp [rectId_apply]
  · intro k _ hk
    have hne : (k : ℕ) ≠ (j : ℕ) := fun heq ↦ hk (Fin.ext heq)
    simp [rectId_apply, hne]
  · intro hj
    exact absurd (Finset.mem_univ _) hj

/-- Every `rectId n m R` is upper bidiagonal. -/
theorem isUpperBidiagonal_rectId (n m : ℕ) (R : Type*) [Zero R] [One R] :
    (rectId n m R).IsUpperBidiagonal :=
  fun i j hij ↦ by simp [rectId_apply, hij.1.symm]

/-- Every `rectId n m R` is lower bidiagonal. -/
theorem isLowerBidiagonal_rectId (n m : ℕ) (R : Type*) [Zero R] [One R] :
    (rectId n m R).IsLowerBidiagonal :=
  fun i j hij ↦ by simp [rectId_apply, hij.1]

/-- Over a zero-le-one ordered type, every entry of `rectId n m R` is nonnegative. -/
theorem rectId_apply_nonneg (n m : ℕ) {R : Type*} [Zero R] [One R] [Preorder R] [ZeroLEOneClass R]
    (i : Fin n) (j : Fin m) : 0 ≤ rectId n m R i j := by
  rw [rectId_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Every `Matrix.rectDiagMatrix d` is upper bidiagonal. -/
theorem isUpperBidiagonal_rectDiagMatrix {n m : ℕ} {R : Type*} [Zero R] (d : Fin (min n m) → R) :
    (Matrix.rectDiagMatrix d).IsUpperBidiagonal :=
  fun i j hij ↦ by simp [Matrix.rectDiagMatrix_apply, hij.1.symm]

/-- Every `Matrix.rectDiagMatrix d` is lower bidiagonal. -/
theorem isLowerBidiagonal_rectDiagMatrix {n m : ℕ} {R : Type*} [Zero R] (d : Fin (min n m) → R) :
    (Matrix.rectDiagMatrix d).IsLowerBidiagonal :=
  fun i j hij ↦ by simp [Matrix.rectDiagMatrix_apply, hij.1]

/-- Entrywise nonnegativity of `Matrix.rectDiagMatrix d` is equivalent to nonnegativity of `d`. -/
theorem rectDiagMatrix_nonneg_iff {n m : ℕ} {R : Type*} [Zero R] [Preorder R]
    {d : Fin (min n m) → R} :
    (∀ i j, 0 ≤ Matrix.rectDiagMatrix d i j) ↔ ∀ k, 0 ≤ d k := by
  refine ⟨fun h k ↦ ?_, fun h i j ↦ ?_⟩
  · have hk1 : (k : ℕ) < n := (Nat.lt_min.mp k.2).1
    have hk2 : (k : ℕ) < m := (Nat.lt_min.mp k.2).2
    simpa [Matrix.rectDiagMatrix_apply] using h ⟨k, hk1⟩ ⟨k, hk2⟩
  · rw [Matrix.rectDiagMatrix_apply]
    split_ifs with hij
    · exact h _
    · exact le_rfl

end RectIdAndDiag

/-! ### 2. Ascending and descending half-open indexed products -/

section RangeProds

/-- Ascending ordered monoid product $\prod_{k = a}^{b - 1} f(k) = f(a) f(a + 1) \cdots f(b - 1)$
over the half-open interval `a ≤ k < b` (equal to `1` when `b ≤ a`). -/
def rangeProdAsc {M : Type*} [Monoid M] (a b : ℕ) (f : ℕ → M) : M :=
  ((List.range (b - a)).map (fun t ↦ f (a + t))).prod

/-- Definitional expansion of `rangeProdAsc`. -/
theorem rangeProdAsc_def {M : Type*} [Monoid M] (a b : ℕ) (f : ℕ → M) :
    rangeProdAsc a b f = ((List.range (b - a)).map (fun t ↦ f (a + t))).prod := rfl

/-- Descending ordered monoid product $\prod_{k = b - 1}^{a} f(k) = f(b - 1) \cdots f(a + 1) f(a)$
over the half-open interval `a ≤ k < b` (equal to `1` when `b ≤ a`). -/
def rangeProdDesc {M : Type*} [Monoid M] (a b : ℕ) (f : ℕ → M) : M :=
  (((List.range (b - a)).reverse).map (fun t ↦ f (a + t))).prod

/-- Definitional expansion of `rangeProdDesc`. -/
theorem rangeProdDesc_def {M : Type*} [Monoid M] (a b : ℕ) (f : ℕ → M) :
    rangeProdDesc a b f = (((List.range (b - a)).reverse).map (fun t ↦ f (a + t))).prod := rfl

@[simp]
theorem rangeProdAsc_of_le {M : Type*} [Monoid M] {a b : ℕ} (h : b ≤ a) (f : ℕ → M) :
    rangeProdAsc a b f = 1 := by
  simp [rangeProdAsc, Nat.sub_eq_zero_of_le h]

@[simp]
theorem rangeProdDesc_of_le {M : Type*} [Monoid M] {a b : ℕ} (h : b ≤ a) (f : ℕ → M) :
    rangeProdDesc a b f = 1 := by
  simp [rangeProdDesc, Nat.sub_eq_zero_of_le h]

@[simp]
theorem rangeProdAsc_one {M : Type*} [Monoid M] (a b : ℕ) :
    rangeProdAsc a b (fun _ ↦ (1 : M)) = 1 := by simp [rangeProdAsc]

@[simp]
theorem rangeProdDesc_one {M : Type*} [Monoid M] (a b : ℕ) :
    rangeProdDesc a b (fun _ ↦ (1 : M)) = 1 := by simp [rangeProdDesc]

/-- Right step recursion for `rangeProdAsc` when `a ≤ b`. -/
theorem rangeProdAsc_succ_right {M : Type*} [Monoid M] {a b : ℕ} (h : a ≤ b) (f : ℕ → M) :
    rangeProdAsc a (b + 1) f = rangeProdAsc a b f * f b := by
  rw [rangeProdAsc, rangeProdAsc, Nat.succ_sub h, List.range_succ, List.map_append,
    List.prod_append]
  simp [Nat.add_sub_of_le h]

/-- Left step recursion for `rangeProdAsc` when `a < b`. -/
theorem rangeProdAsc_succ_left {M : Type*} [Monoid M] {a b : ℕ} (h : a < b) (f : ℕ → M) :
    rangeProdAsc a b f = f a * rangeProdAsc (a + 1) b f := by
  obtain ⟨d, hd⟩ : ∃ d, b - a = d + 1 := ⟨b - a - 1, by omega⟩
  have hd' : b - (a + 1) = d := by omega
  rw [rangeProdAsc, rangeProdAsc, hd, hd', List.range_succ_eq_map, List.map_cons, List.prod_cons,
    Nat.add_zero, List.map_map]
  have hfun : ((fun t ↦ f (a + t)) ∘ Nat.succ) = fun t ↦ f (a + 1 + t) := by
    funext t
    exact congrArg f (by omega)
  rw [hfun]

/-- Right step recursion for `rangeProdDesc` when `a ≤ b`. -/
theorem rangeProdDesc_succ_right {M : Type*} [Monoid M] {a b : ℕ} (h : a ≤ b) (f : ℕ → M) :
    rangeProdDesc a (b + 1) f = f b * rangeProdDesc a b f := by
  rw [rangeProdDesc, rangeProdDesc, Nat.succ_sub h, List.range_succ, List.reverse_append]
  simp [Nat.add_sub_of_le h]

/-- Left step recursion for `rangeProdDesc` when `a < b`. -/
theorem rangeProdDesc_succ_left {M : Type*} [Monoid M] {a b : ℕ} (h : a < b) (f : ℕ → M) :
    rangeProdDesc a b f = rangeProdDesc (a + 1) b f * f a := by
  obtain ⟨d, hd⟩ : ∃ d, b - a = d + 1 := ⟨b - a - 1, by omega⟩
  have hd' : b - (a + 1) = d := by omega
  rw [rangeProdDesc, rangeProdDesc, hd, hd', List.range_succ_eq_map, List.reverse_cons,
    List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, Nat.add_zero,
    ← List.map_reverse, List.map_map]
  have hfun : ((fun t ↦ f (a + t)) ∘ Nat.succ) = fun t ↦ f (a + 1 + t) := by
    funext t
    exact congrArg f (by omega)
  rw [hfun, List.map_reverse]

@[simp]
theorem rangeProdAsc_singleton {M : Type*} [Monoid M] (a : ℕ) (f : ℕ → M) :
    rangeProdAsc a (a + 1) f = f a := by
  rw [rangeProdAsc_succ_right le_rfl, rangeProdAsc_of_le le_rfl, one_mul]

@[simp]
theorem rangeProdDesc_singleton {M : Type*} [Monoid M] (a : ℕ) (f : ℕ → M) :
    rangeProdDesc a (a + 1) f = f a := by
  rw [rangeProdDesc_succ_right le_rfl, rangeProdDesc_of_le le_rfl, mul_one]

/-- Interval concatenation for `rangeProdAsc` when `a ≤ b ≤ c`. -/
theorem rangeProdAsc_mul_rangeProdAsc {M : Type*} [Monoid M] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → M) :
    rangeProdAsc a b f * rangeProdAsc b c f = rangeProdAsc a c f := by
  induction hbc with
  | refl => simp
  | @step m hbm ih =>
    rw [rangeProdAsc_succ_right hbm, ← mul_assoc, ih,
      rangeProdAsc_succ_right (le_trans hab hbm)]

/-- Interval concatenation for `rangeProdDesc` when `a ≤ b ≤ c`. -/
theorem rangeProdDesc_mul_rangeProdDesc {M : Type*} [Monoid M] {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → M) :
    rangeProdDesc b c f * rangeProdDesc a b f = rangeProdDesc a c f := by
  induction hbc with
  | refl => simp
  | @step m hbm ih =>
    rw [rangeProdDesc_succ_right hbm, mul_assoc, ih,
      rangeProdDesc_succ_right (le_trans hab hbm)]

/-- Pointwise congruence for `rangeProdAsc` on `[a, b)`. -/
theorem rangeProdAsc_congr {M : Type*} [Monoid M] {a b : ℕ} {f g : ℕ → M}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    rangeProdAsc a b f = rangeProdAsc a b g := by
  rw [rangeProdAsc, rangeProdAsc]
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  rw [List.mem_range] at ht
  exact h (a + t) (Nat.le_add_right a t) (by omega)

/-- Pointwise congruence for `rangeProdDesc` on `[a, b)`. -/
theorem rangeProdDesc_congr {M : Type*} [Monoid M] {a b : ℕ} {f g : ℕ → M}
    (h : ∀ k, a ≤ k → k < b → f k = g k) :
    rangeProdDesc a b f = rangeProdDesc a b g := by
  rw [rangeProdDesc, rangeProdDesc]
  congr 1
  refine List.map_congr_left fun t ht ↦ ?_
  rw [List.mem_reverse, List.mem_range] at ht
  exact h (a + t) (Nat.le_add_right a t) (by omega)

/-- Transposing an ascending square matrix product over a commutative semiring reverses the order
into a descending product. -/
theorem transpose_rangeProdAsc {n : ℕ} {R : Type*} [CommSemiring R] (a b : ℕ)
    (F : ℕ → Matrix (Fin n) (Fin n) R) :
    (rangeProdAsc a b F)ᵀ = rangeProdDesc a b (fun k ↦ (F k)ᵀ) := by
  rcases le_or_gt b a with hba | hab
  · simp [hba]
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, rangeProdAsc_succ_right (Nat.le_add_right a d),
        rangeProdDesc_succ_right (Nat.le_add_right a d), Matrix.transpose_mul]
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
      · simp
      · rw [ih (by omega)]

/-- Transposing a descending square matrix product over a commutative semiring reverses the order
into an ascending product. -/
theorem transpose_rangeProdDesc {n : ℕ} {R : Type*} [CommSemiring R] (a b : ℕ)
    (F : ℕ → Matrix (Fin n) (Fin n) R) :
    (rangeProdDesc a b F)ᵀ = rangeProdAsc a b (fun k ↦ (F k)ᵀ) := by
  rw [← transpose_inj, transpose_transpose, transpose_rangeProdAsc]
  simp

end RangeProds

/-! ### 3. Range-indexed and elementary lower/upper bidiagonal matrices -/

section BilowBiupp

/-- Square `n × n` range-indexed lower bidiagonal matrix
$\mathbf{bilow}(\{\bar{x}_p, x_p\}_{p = a}^{b - 1})$, obtained from $I_n$ by replacing `(p, p)`
with `xBar p` and `(p + 1, p)` with `x p` for all `a ≤ p < b` (with `x (n - 1)` unused). -/
def bilow (n a b : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  of fun (i j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then
      if a ≤ (i : ℕ) ∧ (i : ℕ) < b then xBar i else 1
    else if (i : ℕ) = (j : ℕ) + 1 ∧ a ≤ (j : ℕ) ∧ (j : ℕ) < b then x j
    else 0

/-- Definitional expansion of `bilow`. -/
theorem bilow_def (n a b : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R) :
    bilow n a b xBar x = of fun (i j : Fin n) ↦
      if (i : ℕ) = (j : ℕ) then
        if a ≤ (i : ℕ) ∧ (i : ℕ) < b then xBar i else 1
      else if (i : ℕ) = (j : ℕ) + 1 ∧ a ≤ (j : ℕ) ∧ (j : ℕ) < b then x j
      else 0 := rfl

@[simp, grind =]
theorem bilow_apply (n a b : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R)
    (i j : Fin n) :
    bilow n a b xBar x i j =
      if (i : ℕ) = (j : ℕ) then
        if a ≤ (i : ℕ) ∧ (i : ℕ) < b then xBar i else 1
      else if (i : ℕ) = (j : ℕ) + 1 ∧ a ≤ (j : ℕ) ∧ (j : ℕ) < b then x j
      else 0 := rfl

/-- Square `n × n` range-indexed upper bidiagonal matrix
$\mathbf{biupp}(\{\bar{y}_p, y_p\}_{p = a}^{b - 1})$, obtained from $I_n$ by replacing `(p, p)`
with `yBar p` and `(p, p + 1)` with `y p` for all `a ≤ p < b` (with `y (n - 1)` unused). -/
def biupp (n a b : ℕ) {R : Type*} [Zero R] [One R] (yBar y : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  of fun (i j : Fin n) ↦
    if (i : ℕ) = (j : ℕ) then
      if a ≤ (i : ℕ) ∧ (i : ℕ) < b then yBar i else 1
    else if (j : ℕ) = (i : ℕ) + 1 ∧ a ≤ (i : ℕ) ∧ (i : ℕ) < b then y i
    else 0

/-- Definitional expansion of `biupp`. -/
theorem biupp_def (n a b : ℕ) {R : Type*} [Zero R] [One R] (yBar y : ℕ → R) :
    biupp n a b yBar y = of fun (i j : Fin n) ↦
      if (i : ℕ) = (j : ℕ) then
        if a ≤ (i : ℕ) ∧ (i : ℕ) < b then yBar i else 1
      else if (j : ℕ) = (i : ℕ) + 1 ∧ a ≤ (i : ℕ) ∧ (i : ℕ) < b then y i
      else 0 := rfl

@[simp, grind =]
theorem biupp_apply (n a b : ℕ) {R : Type*} [Zero R] [One R] (yBar y : ℕ → R)
    (i j : Fin n) :
    biupp n a b yBar y i j =
      if (i : ℕ) = (j : ℕ) then
        if a ≤ (i : ℕ) ∧ (i : ℕ) < b then yBar i else 1
      else if (j : ℕ) = (i : ℕ) + 1 ∧ a ≤ (i : ℕ) ∧ (i : ℕ) < b then y i
      else 0 := rfl

/-- Transposing `bilow` yields `biupp` with the same pair arrays. -/
@[simp]
theorem transpose_bilow (n a b : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R) :
    (bilow n a b xBar x)ᵀ = biupp n a b xBar x := by
  ext i j
  simp only [transpose_apply, bilow_apply, biupp_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · simp [hij]
  · have hji : (j : ℕ) ≠ (i : ℕ) := fun e ↦ hij e.symm
    simp [hij, hji]

/-- Transposing `biupp` yields `bilow` with the same pair arrays. -/
@[simp]
theorem transpose_biupp (n a b : ℕ) {R : Type*} [Zero R] [One R] (yBar y : ℕ → R) :
    (biupp n a b yBar y)ᵀ = bilow n a b yBar y := by
  rw [← transpose_bilow, transpose_transpose]

/-- When `b ≤ a`, `bilow n a b xBar x` reduces to the identity matrix `1`. -/
@[simp]
theorem bilow_of_le (n : ℕ) {a b : ℕ} (h : b ≤ a) {R : Type*} [Zero R] [One R]
    (xBar x : ℕ → R) : bilow n a b xBar x = 1 := by
  ext i j
  have h1 : ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) < b) := by omega
  have h2 : ¬ ((i : ℕ) = (j : ℕ) + 1 ∧ a ≤ (j : ℕ) ∧ (j : ℕ) < b) := by omega
  simp [bilow_apply, h1, h2, Matrix.one_apply, Fin.ext_iff]

/-- When `b ≤ a`, `biupp n a b yBar y` reduces to the identity matrix `1`. -/
@[simp]
theorem biupp_of_le (n : ℕ) {a b : ℕ} (h : b ≤ a) {R : Type*} [Zero R] [One R]
    (yBar y : ℕ → R) : biupp n a b yBar y = 1 := by
  rw [← transpose_bilow, bilow_of_le n h, transpose_one]

/-- When `n ≤ a`, `bilow n a b xBar x` reduces to the identity matrix `1`. -/
@[simp]
theorem bilow_of_dim_le {n a : ℕ} (h : n ≤ a) (b : ℕ) {R : Type*} [Zero R] [One R]
    (xBar x : ℕ → R) : bilow n a b xBar x = 1 := by
  ext i j
  have h1 : ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) < b) := by omega
  have h2 : ¬ ((i : ℕ) = (j : ℕ) + 1 ∧ a ≤ (j : ℕ) ∧ (j : ℕ) < b) := by omega
  simp [bilow_apply, h1, h2, Matrix.one_apply, Fin.ext_iff]

/-- When `n ≤ a`, `biupp n a b yBar y` reduces to the identity matrix `1`. -/
@[simp]
theorem biupp_of_dim_le {n a : ℕ} (h : n ≤ a) (b : ℕ) {R : Type*} [Zero R] [One R]
    (yBar y : ℕ → R) : biupp n a b yBar y = 1 := by
  rw [← transpose_bilow, bilow_of_dim_le h, transpose_one]

/-- Every `bilow n a b xBar x` is lower bidiagonal. -/
theorem isLowerBidiagonal_bilow (n a b : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R) :
    (bilow n a b xBar x).IsLowerBidiagonal :=
  fun i j hij ↦ by simp [bilow_apply, hij.1, hij.2]

/-- Every `biupp n a b yBar y` is upper bidiagonal. -/
theorem isUpperBidiagonal_biupp (n a b : ℕ) {R : Type*} [Zero R] [One R] (yBar y : ℕ → R) :
    (biupp n a b yBar y).IsUpperBidiagonal :=
  isLowerBidiagonal_transpose_iff.mp (by simpa using isLowerBidiagonal_bilow n a b yBar y)

/-- Nonnegativity of `bilow n a b xBar x` when `xBar` and `x` are nonnegative on `[a, b)`. -/
theorem bilow_apply_nonneg (n a b : ℕ) {R : Type*} [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] {xBar x : ℕ → R}
    (hxBar : ∀ p, a ≤ p → p < b → 0 ≤ xBar p) (hx : ∀ p, a ≤ p → p < b → 0 ≤ x p)
    (i j : Fin n) : 0 ≤ bilow n a b xBar x i j := by
  rw [bilow_apply]
  split_ifs with h1 h2 h3
  · exact hxBar i h2.1 h2.2
  · exact zero_le_one
  · exact hx j h3.2.1 h3.2.2
  · exact le_rfl

/-- Nonnegativity of `biupp n a b yBar y` when `yBar` and `y` are nonnegative on `[a, b)`. -/
theorem biupp_apply_nonneg (n a b : ℕ) {R : Type*} [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] {yBar y : ℕ → R}
    (hyBar : ∀ p, a ≤ p → p < b → 0 ≤ yBar p) (hy : ∀ p, a ≤ p → p < b → 0 ≤ y p)
    (i j : Fin n) : 0 ≤ biupp n a b yBar y i j := by
  rw [← transpose_bilow, transpose_apply]
  exact bilow_apply_nonneg n a b hyBar hy j i

/-- Elementary lower bidiagonal matrix $E_{k+1}(u, v) = L_{k+1:k+1}(u, v)$, obtained from $I_n$
by replacing `(k, k)` with `u` and `(k + 1, k)` with `v`. -/
def elemLow (n k : ℕ) {R : Type*} [Zero R] [One R] (u v : R) : Matrix (Fin n) (Fin n) R :=
  bilow n k (k + 1) (fun _ ↦ u) (fun _ ↦ v)

/-- Definitional expansion of `elemLow`. -/
theorem elemLow_def (n k : ℕ) {R : Type*} [Zero R] [One R] (u v : R) :
    elemLow n k u v = bilow n k (k + 1) (fun _ ↦ u) (fun _ ↦ v) := rfl

/-- Elementary upper bidiagonal matrix $U_{k+1:k+1}(u, v) = E_{k+1}(u, v)^T$, obtained from $I_n$
by replacing `(k, k)` with `u` and `(k, k + 1)` with `v`. -/
def elemUpp (n k : ℕ) {R : Type*} [Zero R] [One R] (u v : R) : Matrix (Fin n) (Fin n) R :=
  biupp n k (k + 1) (fun _ ↦ u) (fun _ ↦ v)

/-- Definitional expansion of `elemUpp`. -/
theorem elemUpp_def (n k : ℕ) {R : Type*} [Zero R] [One R] (u v : R) :
    elemUpp n k u v = biupp n k (k + 1) (fun _ ↦ u) (fun _ ↦ v) := rfl

@[simp]
theorem transpose_elemLow (n k : ℕ) {R : Type*} [Zero R] [One R] (u v : R) :
    (elemLow n k u v)ᵀ = elemUpp n k u v :=
  transpose_bilow n k (k + 1) _ _

@[simp]
theorem transpose_elemUpp (n k : ℕ) {R : Type*} [Zero R] [One R] (u v : R) :
    (elemUpp n k u v)ᵀ = elemLow n k u v :=
  transpose_biupp n k (k + 1) _ _

/-- Right-step telescoping identity `L_{a:b} * L_{b:b+1} = L_{a:b+1}` for `a ≤ b`. -/
theorem bilow_mul_elemLow (n : ℕ) {a b : ℕ} (hab : a ≤ b) {R : Type*} [NonAssocSemiring R]
    (xBar x : ℕ → R) :
    bilow n a b xBar x * elemLow n b (xBar b) (x b) = bilow n a (b + 1) xBar x := by
  ext i j
  rw [Matrix.mul_apply, elemLow]
  by_cases hjb : (j : ℕ) = b
  · by_cases hb1 : b + 1 < n
    · let j1 : Fin n := ⟨b + 1, hb1⟩
      have hj_ne_j1 : j ≠ j1 := fun e ↦ by have := congrArg Fin.val e; dsimp [j1] at this; omega
      rw [Finset.sum_eq_add j j1 hj_ne_j1]
      · have hL_jj : bilow n a b xBar x i j = if (i : ℕ) = b then 1 else 0 := by
          simp only [bilow_apply, hjb]
          by_cases hib : (i : ℕ) = b
          · simp [hib]
          · simp [hib]
        have hL_ij1 : bilow n a b xBar x i j1 = if (i : ℕ) = b + 1 then 1 else 0 := by
          simp only [bilow_apply, j1]
          by_cases hib1 : (i : ℕ) = b + 1
          · simp [hib1]
          · simp [hib1]
        have hE_jj : bilow n b (b + 1) (fun _ ↦ xBar b) (fun _ ↦ x b) j j = xBar b := by
          simp [bilow_apply, hjb]
        have hE_j1j : bilow n b (b + 1) (fun _ ↦ xBar b) (fun _ ↦ x b) j1 j = x b := by
          simp [bilow_apply, j1, hjb]
        rw [hL_jj, hL_ij1, hE_jj, hE_j1j]
        by_cases hib : (i : ℕ) = b
        · simp [bilow_apply, hib, hjb, hab]
        · by_cases hib1 : (i : ℕ) = b + 1
          · simp [bilow_apply, hib1, hjb, hab]
          · simp [bilow_apply, hib, hib1, hjb]
      · rintro k _ ⟨hk1, hk2⟩
        have hk_ne_b : (k : ℕ) ≠ b := fun e ↦ hk1 (Fin.ext (e.trans hjb.symm))
        have hk_ne_b1 : (k : ℕ) ≠ b + 1 := fun e ↦ hk2 (Fin.ext e)
        have hEk : bilow n b (b + 1) (fun _ ↦ xBar b) (fun _ ↦ x b) k j = 0 := by
          simp [bilow_apply, hjb, hk_ne_b, hk_ne_b1]
        rw [hEk, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ _) hj
      · intro hj1; exact absurd (Finset.mem_univ _) hj1
    · rw [Finset.sum_eq_single j]
      · have hib1 : (i : ℕ) ≠ b + 1 := by omega
        have hL_jj : bilow n a b xBar x i j = if (i : ℕ) = b then 1 else 0 := by
          simp only [bilow_apply, hjb]
          by_cases hib : (i : ℕ) = b
          · simp [hib]
          · simp [hib, hib1]
        have hE_jj : bilow n b (b + 1) (fun _ ↦ xBar b) (fun _ ↦ x b) j j = xBar b := by
          simp [bilow_apply, hjb]
        rw [hL_jj, hE_jj]
        by_cases hib : (i : ℕ) = b
        · simp [bilow_apply, hib, hjb, hab]
        · simp [bilow_apply, hib, hib1, hjb]
      · intro k _ hk
        have hk_ne_b : (k : ℕ) ≠ b := fun e ↦ hk (Fin.ext (e.trans hjb.symm))
        have hk_ne_b1 : (k : ℕ) ≠ b + 1 := by omega
        have hEk : bilow n b (b + 1) (fun _ ↦ xBar b) (fun _ ↦ x b) k j = 0 := by
          simp [bilow_apply, hjb, hk_ne_b, hk_ne_b1]
        rw [hEk, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_single j]
    · have hnot : ¬ (b ≤ (j : ℕ) ∧ (j : ℕ) < b + 1) := by omega
      have hE_jj : bilow n b (b + 1) (fun _ ↦ xBar b) (fun _ ↦ x b) j j = 1 := by
        rw [bilow_apply, ite_eq_left rfl, ite_eq_right hnot]
      rw [hE_jj, mul_one, bilow_apply, bilow_apply]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · simp [hij, show ((j : ℕ) < b + 1) ↔ ((j : ℕ) < b) by omega]
      · simp [hij, show ((j : ℕ) < b + 1) ↔ ((j : ℕ) < b) by omega]
    · intro k _ hk
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hk (Fin.ext e)
      have hnot : ¬ ((k : ℕ) = (j : ℕ) + 1 ∧ b ≤ (j : ℕ) ∧ (j : ℕ) < b + 1) := by omega
      have hEk : bilow n b (b + 1) (fun _ ↦ xBar b) (fun _ ↦ x b) k j = 0 := by
        rw [bilow_apply, ite_eq_right hkj, ite_eq_right hnot]
      rw [hEk, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ _) hj

/-- Telescoping interval factorization `L_{a:b} * L_{b:c} = L_{a:c}` for `a ≤ b ≤ c`. -/
theorem bilow_mul_bilow (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {R : Type*} [Semiring R] (xBar x : ℕ → R) :
    bilow n a b xBar x * bilow n b c xBar x = bilow n a c xBar x := by
  induction hbc with
  | refl => simp
  | @step m hbm ih =>
    rw [← bilow_mul_elemLow n hbm, ← Matrix.mul_assoc, ih,
      bilow_mul_elemLow n (le_trans hab hbm)]

/-- Telescoping interval factorization `U_{b:c} * U_{a:b} = U_{a:c}` for `a ≤ b ≤ c`. -/
theorem biupp_mul_biupp (n : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {R : Type*} [CommSemiring R] (yBar y : ℕ → R) :
    biupp n b c yBar y * biupp n a b yBar y = biupp n a c yBar y := by
  rw [← transpose_inj, Matrix.transpose_mul, transpose_biupp, transpose_biupp, transpose_biupp]
  exact bilow_mul_bilow n hab hbc yBar y

/-- Decomposition of `bilow n a b xBar x` as the ascending product of elementary lower bidiagonal
factors `elemLow`. -/
theorem bilow_eq_rangeProdAsc (n a b : ℕ) {R : Type*} [Semiring R] (xBar x : ℕ → R) :
    bilow n a b xBar x = rangeProdAsc a b (fun p ↦ elemLow n p (xBar p) (x p)) := by
  rcases le_or_gt b a with hba | hab
  · simp [hba]
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ, rangeProdAsc_succ_right (Nat.le_add_right a d),
        ← bilow_mul_elemLow n (Nat.le_add_right a d)]
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
      · simp
      · rw [ih (by omega)]

/-- Decomposition of `biupp n a b yBar y` as the descending product of elementary upper bidiagonal
factors `elemUpp`. -/
theorem biupp_eq_rangeProdDesc (n a b : ℕ) {R : Type*} [CommSemiring R] (yBar y : ℕ → R) :
    biupp n a b yBar y = rangeProdDesc a b (fun p ↦ elemUpp n p (yBar p) (y p)) := by
  rw [← transpose_inj, transpose_biupp, transpose_rangeProdDesc]
  simpa using bilow_eq_rangeProdAsc n a b yBar y

end BilowBiupp

/-! ### 4. Strictly increasing index complements and submatrix deletion $A(\alpha \mid \beta)$ -/

section SubmatrixDeletion

/-- Cardinality of the complement of the image of `α : Fin k ↪o Fin n` in `Fin n`. -/
theorem card_sdiff_image_orderEmb {k n : ℕ} (α : Fin k ↪o Fin n) :
    ((Finset.univ : Finset (Fin n)) \ Finset.univ.image α).card = n - k := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ α.injective, Finset.card_fin, Finset.card_fin]

/-- Strictly increasing order embedding `Fin (n - k) ↪o Fin n` enumerating the complement of the
image of `α : Fin k ↪o Fin n` in `Fin n`. -/
def complOrderEmb {k n : ℕ} (α : Fin k ↪o Fin n) : Fin (n - k) ↪o Fin n :=
  ((Finset.univ : Finset (Fin n)) \ Finset.univ.image α).orderEmbOfFin
    (card_sdiff_image_orderEmb α)

/-- Definitional expansion of `complOrderEmb`. -/
theorem complOrderEmb_def {k n : ℕ} (α : Fin k ↪o Fin n) :
    complOrderEmb α =
      ((Finset.univ : Finset (Fin n)) \ Finset.univ.image α).orderEmbOfFin
        (card_sdiff_image_orderEmb α) := rfl

/-- An index `x : Fin n` lies in the range of `complOrderEmb α` iff `x` is not in the range of
`α`. -/
theorem mem_range_complOrderEmb_iff {k n : ℕ} (α : Fin k ↪o Fin n) (x : Fin n) :
    x ∈ Set.range (complOrderEmb α) ↔ x ∉ Set.range α := by
  rw [complOrderEmb, Finset.range_orderEmbOfFin]
  simp

/-- Submatrix $A(\alpha \mid :]$ obtained by deleting the rows indexed by `α : Fin k ↪o Fin n`. -/
def deleteRows {k n m : ℕ} {R : Type*} (α : Fin k ↪o Fin n)
    (A : Matrix (Fin n) (Fin m) R) : Matrix (Fin (n - k)) (Fin m) R :=
  A.submatrix (complOrderEmb α) id

/-- Submatrix $A[: \mid \beta)$ obtained by deleting the columns indexed by `β : Fin l ↪o Fin m`. -/
def deleteCols {l n m : ℕ} {R : Type*} (β : Fin l ↪o Fin m)
    (A : Matrix (Fin n) (Fin m) R) : Matrix (Fin n) (Fin (m - l)) R :=
  A.submatrix id (complOrderEmb β)

/-- Submatrix $A(\alpha \mid \beta)$ obtained by deleting the rows indexed by `α` and columns
indexed by `β`. -/
def deleteSubmatrix {k l n m : ℕ} {R : Type*} (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m)
    (A : Matrix (Fin n) (Fin m) R) : Matrix (Fin (n - k)) (Fin (m - l)) R :=
  A.submatrix (complOrderEmb α) (complOrderEmb β)

/-- Definitional expansion of `deleteSubmatrix`. -/
theorem deleteSubmatrix_def {k l n m : ℕ} {R : Type*} (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m)
    (A : Matrix (Fin n) (Fin m) R) :
    deleteSubmatrix α β A = A.submatrix (complOrderEmb α) (complOrderEmb β) := rfl

@[simp, grind =]
theorem deleteSubmatrix_apply {k l n m : ℕ} {R : Type*} (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m)
    (A : Matrix (Fin n) (Fin m) R) (i : Fin (n - k)) (j : Fin (m - l)) :
    deleteSubmatrix α β A i j = A (complOrderEmb α i) (complOrderEmb β j) := rfl

@[simp, grind =]
theorem deleteRows_apply {k n m : ℕ} {R : Type*} (α : Fin k ↪o Fin n)
    (A : Matrix (Fin n) (Fin m) R) (i : Fin (n - k)) (j : Fin m) :
    deleteRows α A i j = A (complOrderEmb α i) j := rfl

@[simp, grind =]
theorem deleteCols_apply {l n m : ℕ} {R : Type*} (β : Fin l ↪o Fin m)
    (A : Matrix (Fin n) (Fin m) R) (i : Fin n) (j : Fin (m - l)) :
    deleteCols β A i j = A i (complOrderEmb β j) := rfl

/-- Deleting rows `α` and columns `β` commutes and equals `deleteSubmatrix α β`. -/
theorem deleteSubmatrix_eq_deleteCols_deleteRows {k l n m : ℕ} {R : Type*}
    (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m) (A : Matrix (Fin n) (Fin m) R) :
    deleteSubmatrix α β A = deleteCols β (deleteRows α A) := rfl

/-- Deleting columns `β` then rows `α` equals `deleteSubmatrix α β`. -/
theorem deleteSubmatrix_eq_deleteRows_deleteCols {k l n m : ℕ} {R : Type*}
    (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m) (A : Matrix (Fin n) (Fin m) R) :
    deleteSubmatrix α β A = deleteRows α (deleteCols β A) := rfl

@[simp] theorem transpose_deleteSubmatrix {k l n m : ℕ} {R : Type*} (α : Fin k ↪o Fin n)
    (β : Fin l ↪o Fin m) (A : Matrix (Fin n) (Fin m) R) :
    (deleteSubmatrix α β A)ᵀ = deleteSubmatrix β α Aᵀ := rfl

@[simp] theorem transpose_deleteRows {k n m : ℕ} {R : Type*} (α : Fin k ↪o Fin n)
    (A : Matrix (Fin n) (Fin m) R) : (deleteRows α A)ᵀ = deleteCols α Aᵀ := rfl

@[simp] theorem transpose_deleteCols {l n m : ℕ} {R : Type*} (β : Fin l ↪o Fin m)
    (A : Matrix (Fin n) (Fin m) R) : (deleteCols β A)ᵀ = deleteRows β Aᵀ := rfl

/-- Singleton order embedding `Fin 1 ↪o Fin n` selecting a single index `r : Fin n`. -/
def singleOrderEmb {n : ℕ} (r : Fin n) : Fin 1 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun _ ↦ r) (fun _ _ hij ↦ absurd hij (by omega))

/-- Single-row deletion $A(r \mid :]$ removing row `r : Fin n`. -/
def deleteRow {n m : ℕ} {R : Type*} (r : Fin n) (A : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin (n - 1)) (Fin m) R := deleteRows (singleOrderEmb r) A

/-- Single-column deletion $A[: \mid c)$ removing column `c : Fin m`. -/
def deleteCol {n m : ℕ} {R : Type*} (c : Fin m) (A : Matrix (Fin n) (Fin m) R) :
    Matrix (Fin n) (Fin (m - 1)) R := deleteCols (singleOrderEmb c) A

@[simp] theorem transpose_deleteRow {n m : ℕ} {R : Type*} (r : Fin n)
    (A : Matrix (Fin n) (Fin m) R) : (deleteRow r A)ᵀ = deleteCol r Aᵀ := rfl

@[simp] theorem transpose_deleteCol {n m : ℕ} {R : Type*} (c : Fin m)
    (A : Matrix (Fin n) (Fin m) R) : (deleteCol c A)ᵀ = deleteRow c Aᵀ := rfl

/-- Explicit index formula for `complOrderEmb (singleOrderEmb r)`: indices below `r` stay fixed
and indices at or above `r` shift up by `1`. -/
@[simp, grind =]
theorem coe_complOrderEmb_singleOrderEmb {n : ℕ} (r : Fin n) (i : Fin (n - 1)) :
    (complOrderEmb (singleOrderEmb r) i : ℕ) =
      if (i : ℕ) < (r : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  let g : Fin (n - 1) ↪o Fin n :=
    OrderEmbedding.ofStrictMono
      (fun j : Fin (n - 1) ↦ ⟨if (j : ℕ) < (r : ℕ) then (j : ℕ) else (j : ℕ) + 1, by
        have := j.2; have := r.2; split_ifs <;> omega⟩)
      (fun j₁ j₂ hj ↦ by
        simp only [Fin.lt_def] at hj ⊢
        split_ifs <;> omega)
  have hrange : Set.range (complOrderEmb (singleOrderEmb r)) = Set.range g := by
    ext x
    rw [mem_range_complOrderEmb_iff]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have hxr : x ≠ r := fun e ↦ hx ⟨0, by subst e; rfl⟩
      by_cases hlt : (x : ℕ) < (r : ℕ)
      · refine ⟨⟨x, by have := r.2; omega⟩, Fin.ext ?_⟩
        change (if (x : ℕ) < (r : ℕ) then (x : ℕ) else (x : ℕ) + 1) = (x : ℕ)
        exact ite_eq_left hlt
      · have hgt : (r : ℕ) < (x : ℕ) := by
          have hne : (x : ℕ) ≠ (r : ℕ) := fun e ↦ hxr (Fin.ext e)
          omega
        refine ⟨⟨(x : ℕ) - 1, by have := x.2; omega⟩, Fin.ext ?_⟩
        change (if (x : ℕ) - 1 < (r : ℕ) then (x : ℕ) - 1 else (x : ℕ) - 1 + 1) = (x : ℕ)
        rw [ite_eq_right (show ¬ ((x : ℕ) - 1 < (r : ℕ)) by omega)]
        omega
    · rintro ⟨j, rfl⟩ ⟨t, h2⟩
      have hval : (r : ℕ) = if (j : ℕ) < (r : ℕ) then (j : ℕ) else (j : ℕ) + 1 :=
        congrArg Fin.val h2
      split_ifs at hval <;> omega
  have hfun : (complOrderEmb (singleOrderEmb r) : Fin (n - 1) → Fin n) = g :=
    (complOrderEmb (singleOrderEmb r)).strictMono.eq_of_range_eq g.strictMono hrange
  exact congrArg Fin.val (congrFun hfun i)

@[simp, grind =]
theorem deleteRow_apply {n m : ℕ} {R : Type*} (r : Fin n) (A : Matrix (Fin n) (Fin m) R)
    (i : Fin (n - 1)) (j : Fin m) :
    deleteRow r A i j =
      A ⟨if (i : ℕ) < (r : ℕ) then (i : ℕ) else (i : ℕ) + 1, by
        have := i.2; have := r.2; split_ifs <;> omega⟩ j := by
  rw [deleteRow, deleteRows_apply]
  congr 1
  exact Fin.ext (coe_complOrderEmb_singleOrderEmb r i)

@[simp, grind =]
theorem deleteCol_apply {n m : ℕ} {R : Type*} (c : Fin m) (A : Matrix (Fin n) (Fin m) R)
    (i : Fin n) (j : Fin (m - 1)) :
    deleteCol c A i j =
      A i ⟨if (j : ℕ) < (c : ℕ) then (j : ℕ) else (j : ℕ) + 1, by
        have := j.2; have := c.2; split_ifs <;> omega⟩ := by
  rw [deleteCol, deleteCols_apply]
  congr 1
  exact Fin.ext (coe_complOrderEmb_singleOrderEmb c j)

end SubmatrixDeletion

end Papers.arxiv_2510_10502
