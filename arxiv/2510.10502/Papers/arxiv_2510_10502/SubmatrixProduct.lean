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

public import Papers.arxiv_2510_10502.StructuredMatrices
public import Mathlib.Algebra.Ring.Rat

/-!
# Submatrix Bidiagonal Product Extraction

This module formalizes the representation of arbitrary row/column-deleted submatrices
$A(\alpha \mid \beta)$ of rectangular matrices and bidiagonal products via multiplication by
rectangular bidiagonal row-deletion and column-deletion factors from Rong Huang and Jungong Xue
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.rectRowDel`, `Papers.arxiv_2510_10502.rectColDel`,
  `Papers.arxiv_2510_10502.rectRowDelFactor`: single-row and single-column rectangular
  bidiagonal deletion matrices $\mathcal{U}_{r:n-1}$ and $\mathcal{L}_{c:m-1}$.
* `Papers.arxiv_2510_10502.initOrderEmb`, `Papers.arxiv_2510_10502.complOrderEmb_succ_eq`,
  `Papers.arxiv_2510_10502.deleteRows_succ_eq`, `Papers.arxiv_2510_10502.deleteCols_succ_eq`:
  inductive complement decomposition for sequential row and column deletions.
* `Papers.arxiv_2510_10502.rowDelChain`, `Papers.arxiv_2510_10502.colDelChain`,
  `Papers.arxiv_2510_10502.deleteSubmatrix_eq_bidiag_mul`,
  `Papers.arxiv_2510_10502.deleteSubmatrixBidiagProd`,
  `Papers.arxiv_2510_10502.deleteSubmatrixBidiagProd_evalCast`,
  `Papers.arxiv_2510_10502.isNonneg_deleteSubmatrixBidiagProd`,
  `Papers.arxiv_2510_10502.deleteSubmatrix_bdRep_bidiagProd`: multi-row and multi-column
  bidiagonal deletion chains and nonnegative `BidiagProd` submatrix extraction.
* `Papers.arxiv_2510_10502.submatrix_col_del_subscript_mismatch_fin_three`: concrete `3 × 3`
  witness contrasting the unadjusted column-deletion subscript against the repaired subscript.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 2.2
  (`\label{sec2.2}`, lines 324–342).

## Formalization Notes

* In Section 2.2 (lines 331 and 335 of `JOMP-FinalVersion.tex`, `arXiv:2510.10502v1`), the
  right-hand column-deletion product for $\beta = (\beta_i) \in Q_{l, m}$ is printed as
  $\prod_{l}^{i=1} \mathcal{L}_{\beta_i : m - k + i - 1}$, reusing the row-deletion count $k$ in
  place of the column-deletion count $l$. At step $i = 1$, $\mathcal{L}_{\beta_1 : M - 1}$ has
  dimensions $M \times (M - 1)$, so $M - 1 = m - k$ gives row dimension $m - k + 1 \neq m$ whenever
  $k \neq l$; replacing $m - k + i - 1$ by $m - l + i - 1$ restores conformal dimensions
  $(m - l + i) \times (m - l + i - 1)$, formalized in `colDelChain`,
  `deleteSubmatrixBidiagProd_evalCast`, and `submatrix_col_del_subscript_mismatch_fin_three`.
-/

@[expose] public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

section SubmatrixExtraction
variable {R : Type*}

/-- Rectangular `(n - 1) × n` upper bidiagonal row-deletion matrix
`rectId (n - 1) n R * biupp n r (n - 1) 0 1` deleting row `r : Fin n` upon left multiplication. -/
def rectRowDel (n : ℕ) (r : Fin n) (R : Type*) [NonAssocSemiring R] :
    Matrix (Fin (n - 1)) (Fin n) R :=
  rectId (n - 1) n R * biupp n (r : ℕ) (n - 1) (fun _ ↦ (0 : R)) (fun _ ↦ 1)

/-- Rectangular `m × (m - 1)` lower bidiagonal column-deletion matrix
`bilow m c (m - 1) 0 1 * rectId m (m - 1) R` deleting column `c : Fin m` upon right
multiplication. -/
def rectColDel (m : ℕ) (c : Fin m) (R : Type*) [NonAssocSemiring R] :
    Matrix (Fin m) (Fin (m - 1)) R :=
  bilow m (c : ℕ) (m - 1) (fun _ ↦ (0 : R)) (fun _ ↦ 1) * rectId m (m - 1) R

/-- Entrywise indicator formula for `rectRowDel n r R`: entry `(i, j)` equals `1` if `j` is the
`i`-th surviving row index after omitting `r`, and `0` otherwise. -/
theorem rectRowDel_apply (n : ℕ) (r : Fin n) (R : Type*) [NonAssocSemiring R] (i : Fin (n - 1))
    (j : Fin n) : rectRowDel n r R i j =
      if (j : ℕ) = (if (i : ℕ) < (r : ℕ) then (i : ℕ) else (i : ℕ) + 1) then 1 else 0 := by
  rw [rectRowDel, rectId_mul_of_le (Nat.sub_le n 1), submatrix_apply, id_eq, biupp_apply]
  have := i.2; dsimp only [Fin.val_castLE]; split_ifs <;> first | rfl | omega

/-- Entrywise indicator formula for `rectColDel m c R`: entry `(i, j)` equals `1` if `i` is the
`j`-th surviving column index after omitting `c`, and `0` otherwise. -/
theorem rectColDel_apply (m : ℕ) (c : Fin m) (R : Type*) [NonAssocSemiring R] (i : Fin m)
    (j : Fin (m - 1)) : rectColDel m c R i j =
      if (i : ℕ) = (if (j : ℕ) < (c : ℕ) then (j : ℕ) else (j : ℕ) + 1) then 1 else 0 := by
  rw [rectColDel, mul_rectId_of_le (Nat.sub_le m 1), submatrix_apply, id_eq, bilow_apply]
  have := j.2; dsimp only [Fin.val_castLE]; split_ifs <;> first | rfl | omega

/-- The column-deletion matrix `rectColDel n r R` equals the transpose of `rectRowDel n r R`. -/
@[simp]
theorem rectColDel_eq_transpose_rectRowDel (n : ℕ) (r : Fin n) (R : Type*)
    [NonAssocSemiring R] : rectColDel n r R = (rectRowDel n r R)ᵀ := by
  ext i j; rw [rectColDel_apply, transpose_apply, rectRowDel_apply]

/-- Left-multiplying `A` by `rectRowDel n r R` deletes row `r`, yielding `deleteRow r A`. -/
theorem rectRowDel_mul {n m : ℕ} (r : Fin n) [NonAssocSemiring R] (A : Matrix (Fin n) (Fin m) R) :
    rectRowDel n r R * A = deleteRow r A := by
  ext i j; rw [Matrix.mul_apply, deleteRow_apply, Finset.sum_eq_single ⟨_, by
      have := i.2; have := r.2; split_ifs <;> omega⟩
    (fun k _ hk ↦ by rw [rectRowDel_apply, ite_eq_right fun e ↦ hk (Fin.ext e), zero_mul])
    (fun hk ↦ absurd (mem_univ _) hk), rectRowDel_apply, ite_eq_left rfl, one_mul]

/-- Right-multiplying `A` by `rectColDel m c R` deletes column `c`, yielding `deleteCol c A`. -/
theorem mul_rectColDel {n m : ℕ} (c : Fin m) [NonAssocSemiring R] (A : Matrix (Fin n) (Fin m) R) :
    A * rectColDel m c R = deleteCol c A := by
  ext i j; rw [Matrix.mul_apply, deleteCol_apply, Finset.sum_eq_single ⟨_, by
      have := j.2; have := c.2; split_ifs <;> omega⟩
    (fun k _ hk ↦ by rw [rectColDel_apply, ite_eq_right fun e ↦ hk (Fin.ext e), mul_zero])
    (fun hk ↦ absurd (mem_univ _) hk), rectColDel_apply, ite_eq_left rfl, mul_one]

private theorem orderEmb_eq_of_mem_range {d n : ℕ} (f g : Fin d ↪o Fin n)
    (h : ∀ j, g j ∈ Set.range f) : (f : Fin d → Fin n) = g := by
  have himg : (univ : Finset (Fin d)).image g = univ.image f := eq_of_subset_of_card_le
    (fun _ hx ↦ by
      rcases mem_image.mp hx with ⟨j, _, rfl⟩; rcases h j with ⟨i, hi⟩
      exact mem_image.mpr ⟨i, mem_univ i, hi⟩)
    (by rw [card_image_of_injective _ f.injective, card_image_of_injective _ g.injective])
  refine f.strictMono.eq_of_range_eq g.strictMono ?_
  simpa only [coe_image, coe_univ, Set.image_univ] using
    congrArg (fun s : Finset (Fin n) ↦ (s : Set (Fin n))) himg.symm

/-- Restricts a strictly increasing embedding `α : Fin (k + 1) ↪o Fin n` to its first `k` values as
an order embedding `Fin k ↪o Fin (n - 1)`. -/
def initOrderEmb {k n : ℕ} (α : Fin (k + 1) ↪o Fin n) : Fin k ↪o Fin (n - 1) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨(α i.castSucc : ℕ), by
      have hlt : α i.castSucc < α (Fin.last k) := α.strictMono (Fin.castSucc_lt_last i)
      have := (α (Fin.last k)).2; rw [Fin.lt_def] at hlt; omega⟩)
    (fun _ _ hij ↦ α.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hij))

/-- Coercing `initOrderEmb α i` to `ℕ` equals `(α i.castSucc : ℕ)`. -/
@[simp]
theorem coe_initOrderEmb {k n : ℕ} (α : Fin (k + 1) ↪o Fin n) (i : Fin k) :
    (initOrderEmb α i : ℕ) = (α i.castSucc : ℕ) := rfl

/-- Recursive decomposition of `complOrderEmb α` for `α : Fin (k + 1) ↪o Fin n`: omitting all
`k + 1` indices agrees with first omitting the largest index `α (Fin.last k)` and then omitting
`initOrderEmb α`. -/
theorem complOrderEmb_succ_eq {k n : ℕ} (α : Fin (k + 1) ↪o Fin n) (i : Fin (n - (k + 1))) :
    complOrderEmb α i = complOrderEmb (singleOrderEmb (α (Fin.last k)))
      (complOrderEmb (initOrderEmb α) (Fin.cast (by omega) i)) := by
  let g : Fin (n - (k + 1)) ↪o Fin n := ((Fin.castOrderIso (by omega)).toOrderEmbedding.trans
    (complOrderEmb (initOrderEmb α))).trans (complOrderEmb (singleOrderEmb (α (Fin.last k))))
  refine congrFun (orderEmb_eq_of_mem_range (complOrderEmb α) g fun j ↦ ?_) i
  rw [mem_range_complOrderEmb_iff]; rintro ⟨t, ht⟩
  set y := complOrderEmb (initOrderEmb α) (Fin.cast (by omega) j)
  rcases Fin.eq_castSucc_or_eq_last t with ⟨j₀, rfl⟩ | rfl
  · have hlt : (α j₀.castSucc : ℕ) < (α (Fin.last k) : ℕ) := α.strictMono (Fin.castSucc_lt_last j₀)
    have hval := (congrArg Fin.val ht).trans (coe_complOrderEmb_singleOrderEmb (α (Fin.last k)) y)
    exact (mem_range_complOrderEmb_iff (initOrderEmb α) y).mp ⟨_, rfl⟩
      ⟨j₀, Fin.ext (by rw [coe_initOrderEmb]; split_ifs at hval <;> omega)⟩
  · exact (mem_range_complOrderEmb_iff (singleOrderEmb (α (Fin.last k))) (g j)).mp ⟨y, rfl⟩ ⟨0, ht⟩

/-- Deleting `k + 1` rows via `α` equals deleting the last row `α (Fin.last k)` followed by
deleting the initial `k` rows `initOrderEmb α`. -/
theorem deleteRows_succ_eq {k n m : ℕ} (α : Fin (k + 1) ↪o Fin n) (A : Matrix (Fin n) (Fin m) R) :
    deleteRows α A = (deleteRows (initOrderEmb α) (deleteRow (α (Fin.last k)) A)).submatrix
      (Fin.cast (by omega)) id := by
  ext; rw [deleteRows_apply, submatrix_apply, id_eq, deleteRows_apply, complOrderEmb_succ_eq]; rfl

/-- Deleting `l + 1` columns via `β` equals deleting the last column `β (Fin.last l)` followed by
deleting the initial `l` columns `initOrderEmb β`. -/
theorem deleteCols_succ_eq {l n m : ℕ} (β : Fin (l + 1) ↪o Fin m) (A : Matrix (Fin n) (Fin m) R) :
    deleteCols β A = (deleteCols (initOrderEmb β) (deleteCol (β (Fin.last l)) A)).submatrix
      id (Fin.cast (by omega)) := by
  rw [← transpose_inj, transpose_deleteCols, deleteRows_succ_eq]; rfl

/-- Deleting zero rows (`α : Fin 0 ↪o Fin n`) leaves a matrix `A` unchanged. -/
@[simp]
theorem deleteRows_zero {n m : ℕ} (α : Fin 0 ↪o Fin n) (A : Matrix (Fin n) (Fin m) R) :
    deleteRows α A = A := by
  ext i; rw [deleteRows_apply, congrFun (orderEmb_eq_of_mem_range (complOrderEmb α) (.refl _)
    fun x ↦ (mem_range_complOrderEmb_iff α x).mpr fun ⟨t, _⟩ ↦ Fin.elim0 t) i]; rfl

/-- Rectangular upper bidiagonal `BidiagFactor (n - 1) n R` representing `rectRowDel n r R`. -/
def rectRowDelFactor (n : ℕ) (r : Fin n) (R : Type*) [Zero R] [One R] : BidiagFactor (n - 1) n R :=
  ⟨true, (r : ℕ), n - 1, fun _ ↦ 0, fun _ ↦ 1⟩

/-- Evaluating `rectRowDelFactor n r R` yields `rectRowDel n r R`. -/
@[simp]
theorem rectRowDelFactor_eval (n : ℕ) (r : Fin n) (R : Type*) [NonAssocSemiring R] :
    (rectRowDelFactor n r R).eval = rectRowDel n r R := by
  change (BidiagFactor.mk true (r : ℕ) (n - 1) _ _).eval = _
  rw [BidiagFactor.eval_def, ite_eq_left rfl]; rfl

/-- Composable `k`-factor `BidiagChain R (n - k) n` of rectangular upper bidiagonal row-deletion
factors associated with `α : Fin k ↪o Fin n`. -/
def rowDelChain {k n : ℕ} (α : Fin k ↪o Fin n) (R : Type*) [Zero R] [One R] :
    BidiagChain R (n - k) n :=
  match k with
  | 0 => .nil n
  | k' + 1 => ((rowDelChain (initOrderEmb α) R).append
      (.single (rectRowDelFactor n (α (Fin.last k')) R))).cast (by omega) rfl

/-- Left-multiplying `A` by `(rowDelChain α R).eval` deletes the rows indexed by `α`, yielding
`deleteRows α A`. -/
theorem rowDelChain_mul {k n m : ℕ} (α : Fin k ↪o Fin n) (R : Type*) [Semiring R]
    (A : Matrix (Fin n) (Fin m) R) : (rowDelChain α R).eval * A = deleteRows α A := by
  induction k generalizing n with
  | zero => exact (Matrix.one_mul A).trans (deleteRows_zero α A).symm
  | succ k ih =>
    dsimp only [rowDelChain]
    rw [(BidiagChain.cast_eval_nonneg _ _ _).1, (BidiagChain.append_eval_nonneg _ _).1,
      BidiagChain.single_eval, rectRowDelFactor_eval, deleteRows_succ_eq,
      ← ih (initOrderEmb α) (deleteRow (α (Fin.last k)) A), ← rectRowDel_mul, ← Matrix.mul_assoc]
    ext; simp [Matrix.mul_apply]

/-- Every factor in `rowDelChain α R` has nonnegative element-pair parameters (`0` and `1`) over
any preordered structure with `0 ≤ 1`. -/
theorem isNonneg_rowDelChain {k n : ℕ} (α : Fin k ↪o Fin n) (R : Type*) [Zero R] [One R]
    [Preorder R] [ZeroLEOneClass R] : (rowDelChain α R).IsNonneg := by
  induction k generalizing n with
  | zero => trivial
  | succ _ ih =>
    dsimp only [rowDelChain]
    rw [(BidiagChain.cast_eval_nonneg _ _ _).2, (BidiagChain.append_eval_nonneg _ _).2]
    exact ⟨ih (initOrderEmb α), ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ zero_le_one⟩, trivial⟩

/-- Composable `l`-factor `BidiagChain R m (m - l)` of rectangular lower bidiagonal column-deletion
factors associated with `β : Fin l ↪o Fin m`, defined as `(rowDelChain β R).transpose`. -/
def colDelChain {l m : ℕ} (β : Fin l ↪o Fin m) (R : Type*) [Zero R] [One R] :
    BidiagChain R m (m - l) :=
  (rowDelChain β R).transpose

/-- Right-multiplying `A` by `(colDelChain β R).eval` over a commutative semiring deletes the
columns indexed by `β`, yielding `deleteCols β A`. -/
theorem mul_colDelChain {l n m : ℕ} (β : Fin l ↪o Fin m) (R : Type*) [CommSemiring R]
    (A : Matrix (Fin n) (Fin m) R) : A * (colDelChain β R).eval = deleteCols β A := by
  rw [colDelChain, (BidiagChain.transpose_eval_nonneg _).1, ← transpose_inj, Matrix.transpose_mul,
    transpose_transpose, rowDelChain_mul, transpose_deleteCols]

section SubmatrixBidiagProd
variable {k l n m : ℕ} (α : Fin k ↪o Fin n) (β : Fin l ↪o Fin m)

/-- Arbitrary submatrix deletion `deleteSubmatrix α β A` factors as the two-sided bidiagonal chain
product `(rowDelChain α R).eval * A * (colDelChain β R).eval`. -/
theorem deleteSubmatrix_eq_bidiag_mul [CommSemiring R] (A : Matrix (Fin n) (Fin m) R) :
    deleteSubmatrix α β A = (rowDelChain α R).eval * A * (colDelChain β R).eval := by
  rw [deleteSubmatrix_eq_deleteCols_deleteRows, ← rowDelChain_mul α R A, ← mul_colDelChain β R]

/-- Appends `rowDelChain α R` on the left and `colDelChain β R` on the right of a
`BidiagProd K dims R` chain to form a `BidiagProd` for the submatrix `deleteSubmatrix α β`. -/
def deleteSubmatrixBidiagProd {K : ℕ} {dims : ℕ → ℕ} [Zero R] [One R] (P : BidiagProd K dims R)
    (h0 : dims 0 = n) (hK : dims K = m) :=
  (((rowDelChain α R).append (P.toChain h0 hK)).append (colDelChain β R)).toBidiagProd

/-- Evaluating `deleteSubmatrixBidiagProd α β P h0 hK` yields `deleteSubmatrix α β A` whenever
`P.evalCast h0 hK = A`. -/
theorem deleteSubmatrixBidiagProd_evalCast {K : ℕ} {dims : ℕ → ℕ} [CommSemiring R]
    (P : BidiagProd K dims R) (h0 : dims 0 = n) (hK : dims K = m) {A : Matrix (Fin n) (Fin m) R}
    (hA : P.evalCast h0 hK = A) :
    (deleteSubmatrixBidiagProd α β P h0 hK).evalCast
        (BidiagChain.dims_zero _) (BidiagChain.dims_end _) = deleteSubmatrix α β A := by
  rw [deleteSubmatrixBidiagProd, (BidiagChain.toBidiagProd_eval_nonneg _).1,
    (BidiagChain.append_eval_nonneg _ _).1, (BidiagChain.append_eval_nonneg _ _).1,
    (P.toChain_eval_nonneg h0 hK).1, hA, ← deleteSubmatrix_eq_bidiag_mul α β A]

/-- Nonnegativity of `P : BidiagProd K dims R` implies nonnegativity of
`deleteSubmatrixBidiagProd α β P h0 hK`. -/
theorem isNonneg_deleteSubmatrixBidiagProd {K : ℕ} {dims : ℕ → ℕ} [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] {P : BidiagProd K dims R} (h0 : dims 0 = n) (hK : dims K = m)
    (hP : P.IsNonneg) : (deleteSubmatrixBidiagProd α β P h0 hK).IsNonneg := by
  rw [deleteSubmatrixBidiagProd, (BidiagChain.toBidiagProd_eval_nonneg _).2,
    (BidiagChain.append_eval_nonneg _ _).2, (BidiagChain.append_eval_nonneg _ _).2, colDelChain,
    (BidiagChain.transpose_eval_nonneg _).2]
  exact ⟨⟨isNonneg_rowDelChain α R, (P.toChain_eval_nonneg h0 hK).2 hP⟩, isNonneg_rowDelChain β R⟩

/-- For any condensed bidiagonal representation `B : BDRep n m R`, `deleteSubmatrixBidiagProd`
applied to `B.toBidiagChain.toBidiagProd` evaluates to `deleteSubmatrix α β B.eval` and preserves
nonnegativity. -/
theorem deleteSubmatrix_bdRep_bidiagProd (B : BDRep n m R) :
    (∀ [CommSemiring R], (deleteSubmatrixBidiagProd α β B.toBidiagChain.toBidiagProd
        B.toBidiagChain.dims_zero B.toBidiagChain.dims_end).evalCast
        (BidiagChain.dims_zero _) (BidiagChain.dims_end _) = deleteSubmatrix α β B.eval) ∧
      (∀ [Zero R] [One R] [Preorder R] [ZeroLEOneClass R], B.IsNonneg →
        (deleteSubmatrixBidiagProd α β B.toBidiagChain.toBidiagProd
          B.toBidiagChain.dims_zero B.toBidiagChain.dims_end).IsNonneg) :=
  ⟨fun {_} ↦ deleteSubmatrixBidiagProd_evalCast α β _ _ _
    ((B.toBidiagChain.toBidiagProd_eval_nonneg).1.trans B.toBidiagChain_eval_nonneg.1),
    fun {_ _ _ _} hB ↦ isNonneg_deleteSubmatrixBidiagProd α β _ _
      ((B.toBidiagChain.toBidiagProd_eval_nonneg).2.mpr (B.toBidiagChain_eval_nonneg.2 hB))⟩
end SubmatrixBidiagProd

/-- Witness on `3 × 3` rational matrices (`n = 3`, `m = 3`, `k = 0`, `l = 1`, step `i = 1`,
deleting column `1 : Fin 3` via `singleOrderEmb (1 : Fin 3)`) showing that `m - k + i - 1 = 3`
gives ambient row dimension `m - k + i = 4 ≠ 3` for `rectColDel (m - k + i)`, whereas the
column-count subscript `m - l + i - 1 = 2` (`m - l + i = 3`) yields `(colDelChain β ℚ).eval` of
type `Matrix (Fin 3) (Fin 2) ℚ` satisfying `A * (colDelChain β ℚ).eval = deleteCols β A` and
`(rowDelChain α ℚ).eval * A * (colDelChain β ℚ).eval = deleteSubmatrix α β A`. -/
theorem submatrix_col_del_subscript_mismatch_fin_three :
    let n := 3
    let m := 3
    let k := 0
    let l := 1
    let i := 1
    let α : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono Fin.elim0 fun x ↦ Fin.elim0 x
    let β : Fin l ↪o Fin m := singleOrderEmb (1 : Fin 3)
    m - k + i - 1 = 3 ∧
      Fintype.card (Fin (m - k + i)) = 4 ∧
      m - k + i ≠ m ∧
      m - l + i - 1 = 2 ∧
      m - l + i = m ∧
      (colDelChain β ℚ).eval = rectColDel (m - l + i) (β 0) ℚ ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℚ, A * (colDelChain β ℚ).eval = deleteCols β A) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℚ,
        (rowDelChain α ℚ).eval * A * (colDelChain β ℚ).eval = deleteSubmatrix α β A) := by
  refine ⟨rfl, rfl, by decide, rfl, rfl, ?_, mul_colDelChain _ ℚ, fun A ↦ ?_⟩
  · dsimp only [colDelChain, rowDelChain, initOrderEmb]
    rw [(BidiagChain.transpose_eval_nonneg _).1, (BidiagChain.cast_eval_nonneg _ _ _).1,
      (BidiagChain.append_eval_nonneg _ _).1]
    erw [BidiagChain.eval_nil, Matrix.one_mul, BidiagChain.single_eval, rectRowDelFactor_eval,
      rectColDel_eq_transpose_rectRowDel]
    rfl
  · exact (deleteSubmatrix_eq_bidiag_mul _ _ A).symm

end SubmatrixExtraction

end Papers.arxiv_2510_10502
