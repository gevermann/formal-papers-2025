module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, "A note on matrices over
   $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once
   pure and once taken modulo $2$", arXiv:2502.01343, https://arxiv.org/abs/2502.01343v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01343.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pure Pascal Matrices and Submatrix Determinants

Algebraic and determinantal identities for the pure upper-triangular Pascal matrix $P_1$,
its one-parameter family $P_1(a)$, and the pure symmetric Pascal matrix $P_2$ over $\mathbb{Z}$:

1. **Transpose-product factorization**: $P_1^T P_1 = P_2$ via Vandermonde's identity.
2. **One-parameter group law and integer powers**: $P_1(a) P_1(b) = P_1(a + b)$ for all
   $a, b \in \mathbb{Z}$, unit structure `pascalUpperUnit` in `Matrix.ColFinite ℕ ℤ` with
   inverse $P_1(-1)$, and $(P_1)^a = P_1(a)$ for all $a \in \mathbb{Z}$.
3. **Submatrix determinants**: $\det(P_1^{(n, k)}) = 1$, upper-triangular factorization
   $P_2^{(n, k)} = (P_1^{(n)})^T P_1^{(n, k)}$, $\det(P_2^{(n, k)}) = 1$, and
   $\det(P_2^{(n)}) = 1$ for all $n, k \ge 0$.

## Main declarations

* `Papers.arxiv_2502_01343.pascalUpper_transpose_mul_pascalUpper`
* `Papers.arxiv_2502_01343.pascalUpperFamily_mul`
* `Papers.arxiv_2502_01343.pascalUpperUnit`,
  `Papers.arxiv_2502_01343.pascalUpperUnit_zpow`
* `Papers.arxiv_2502_01343.det_upperSquareSubmatrix_pascalUpper`,
  `Papers.arxiv_2502_01343.det_principalSubmatrix_pascalUpper`
* `Papers.arxiv_2502_01343.upperSquareSubmatrix_pascalSymm_eq_mul`,
  `Papers.arxiv_2502_01343.det_upperSquareSubmatrix_pascalSymm`,
  `Papers.arxiv_2502_01343.det_principalSubmatrix_pascalSymm`

## Source correspondence

* `Hofer.tex` (`arXiv:2502.01343v1`):
  - Section 2, Theorem A, Item 1: `pascalUpper_transpose_mul_pascalUpper`.
  - Section 2, Theorem A, Items 2–3: `pascalUpperFamily_mul`, `pascalUpperUnit`,
    `pascalUpperUnit_zpow`.
  - Section 2, Theorem A, Item 7: `det_upperSquareSubmatrix_pascalUpper`.
  - Section 2, Theorem A, Items 6 and 8: `upperSquareSubmatrix_pascalSymm_eq_mul`,
    `det_upperSquareSubmatrix_pascalSymm`, `det_principalSubmatrix_pascalSymm`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2502_01343

/-! ### 1. Vandermonde factorization and multiplicative family -/

private theorem sum_range_choose_mul_choose (a b : ℕ) :
    ∑ l ∈ Finset.range (a + 1), (Nat.choose a l : ℤ) * (Nat.choose b l : ℤ) =
      (Nat.choose (b + a) a : ℤ) := by
  have hnat :
      ∑ l ∈ Finset.range (a + 1), Nat.choose a l * Nat.choose b l = Nat.choose (b + a) a := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hl), Nat.mul_comm]
  exact_mod_cast hnat

/-- Transpose-product factorization $P_1^T P_1 = P_2$ of the symmetric Pascal matrix. -/
theorem pascalUpper_transpose_mul_pascalUpper :
    rowColMul pascalUpper.toMatrix.transpose pascalUpper = pascalSymm := by
  ext i j
  rw [rowColMul_apply_eq_sum_finset _ _ i j (s := Finset.range (j + 1))]
  · simp only [Matrix.ColFinite.toMatrix_apply, Matrix.transpose_apply, pascalUpper_apply,
      pascalSymm_apply]
    simp_rw [mul_comm (Nat.choose i _ : ℤ) (Nat.choose j _ : ℤ)]
    rw [sum_range_choose_mul_choose j i, ← Nat.choose_symm_add, add_comm i j]
  · intro k hk
    rw [pascalUpper_apply] at hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    exact hk (by simp [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hlt)])

/-- Multiplicative one-parameter group law $P_1(a) P_1(b) = P_1(a + b)$ for all
$a, b \in \mathbb{Z}$. -/
theorem pascalUpperFamily_mul (a b : ℤ) :
    pascalUpperFamily a * pascalUpperFamily b = pascalUpperFamily (a + b) := by
  ext i j
  rw [Matrix.ColFinite.mul_apply_eq_sum_finset _ _ i j (s := Finset.range (j + 1))]
  · simp only [pascalUpperFamily_apply]
    rcases lt_or_ge j i with hij | hij
    · rw [Nat.choose_eq_zero_of_lt hij, Int.ofNat_zero, zero_mul]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hki : k < i := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hk) hij
      simp [Nat.choose_eq_zero_of_lt hki]
    · have hsub : Finset.Ico i (j + 1) ⊆ Finset.range (j + 1) := by
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_Ico_eq_sum_range]
        have hlen : j + 1 - i = j - i + 1 := by omega
        rw [hlen, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmle : m ≤ j - i := Finset.mem_range_succ_iff.mp hm
        have him : i ≤ i + m := Nat.le_add_right i m
        have himj : i + m ≤ j := by omega
        have hchoose : Nat.choose j (i + m) * Nat.choose (i + m) i =
            Nat.choose j i * Nat.choose (j - i) m := by
          rw [Nat.choose_mul him]
          simp
        have hchoose_z : (Nat.choose j (i + m) : ℤ) * (Nat.choose (i + m) i : ℤ) =
            (Nat.choose j i : ℤ) * (Nat.choose (j - i) m : ℤ) := by
          exact_mod_cast hchoose
        have hexp1 : i + m - i = m := Nat.add_sub_cancel_left i m
        have hexp2 : j - (i + m) = j - i - m := by omega
        rw [hexp1, hexp2]
        calc
          (Nat.choose (i + m) i : ℤ) * a ^ m * ((Nat.choose j (i + m) : ℤ) * b ^ (j - i - m))
              = ((Nat.choose j (i + m) : ℤ) * (Nat.choose (i + m) i : ℤ)) *
                  (a ^ m * b ^ (j - i - m)) := by ring
          _ = ((Nat.choose j i : ℤ) * (Nat.choose (j - i) m : ℤ)) *
                  (a ^ m * b ^ (j - i - m)) := by rw [hchoose_z]
          _ = (Nat.choose j i : ℤ) *
                  (a ^ m * b ^ (j - i - m) * (Nat.choose (j - i) m : ℤ)) := by ring
      · intro k hk hkIco
        rw [Finset.mem_range, Nat.lt_succ_iff] at hk
        rw [Finset.mem_Ico, not_and] at hkIco
        have hki : k < i := by omega
        simp [Nat.choose_eq_zero_of_lt hki]
  · intro k hk
    rw [pascalUpperFamily_apply] at hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    exact hk (by simp [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hlt)])

/-- The pure upper-triangular Pascal matrix $P_1$ as a unit in `Matrix.ColFinite ℕ ℤ`, with
two-sided inverse $P_1(-1)$. -/
def pascalUpperUnit : (Matrix.ColFinite ℕ ℤ)ˣ where
  val := pascalUpper
  inv := pascalUpperFamily (-1)
  val_inv := by
    rw [← pascalUpperFamily_one, pascalUpperFamily_mul, add_neg_cancel, pascalUpperFamily_zero]
  inv_val := by
    rw [← pascalUpperFamily_one, pascalUpperFamily_mul, neg_add_cancel, pascalUpperFamily_zero]

/-- Definitional formula for `pascalUpperUnit`. -/
theorem pascalUpperUnit_def :
    pascalUpperUnit = ⟨pascalUpper, pascalUpperFamily (-1),
      by rw [← pascalUpperFamily_one, pascalUpperFamily_mul, add_neg_cancel,
        pascalUpperFamily_zero],
      by rw [← pascalUpperFamily_one, pascalUpperFamily_mul, neg_add_cancel,
        pascalUpperFamily_zero]⟩ := rfl

/-- Underlying column-finite matrix of `pascalUpperUnit`. -/
@[simp, grind =]
theorem pascalUpperUnit_val : pascalUpperUnit.val = pascalUpper := rfl

/-- Underlying column-finite matrix of `pascalUpperUnit⁻¹`. -/
@[simp, grind =]
theorem pascalUpperUnit_inv : (pascalUpperUnit⁻¹).val = pascalUpperFamily (-1) := rfl

private theorem pascalUpperUnit_pow (n : ℕ) :
    (pascalUpperUnit ^ n).val = pascalUpperFamily (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, pascalUpperUnit_val, ← pascalUpperFamily_one,
      pascalUpperFamily_mul, Nat.cast_add, Nat.cast_one]

private theorem pascalUpperUnit_inv_pow (n : ℕ) :
    (pascalUpperUnit⁻¹ ^ n).val = pascalUpperFamily (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, pascalUpperUnit_inv, pascalUpperFamily_mul]
    congr 1
    push_cast
    ring

/-- Integer power formula $P_1^a = P_1(a)$ for all $a \in \mathbb{Z}$. -/
theorem pascalUpperUnit_zpow (a : ℤ) :
    (pascalUpperUnit ^ a).val = pascalUpperFamily a := by
  cases a with
  | ofNat n => simpa using pascalUpperUnit_pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, pascalUpperUnit_inv_pow]
    rfl

/-! ### 2. Submatrix determinants of pure Pascal matrices -/

private def upperColDiffMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.1 + 1 = j.1 then -1 else 0

@[simp]
private theorem upperColDiffMat_apply (n : ℕ) (i j : Fin (n + 1)) :
    upperColDiffMat n i j = if i = j then 1 else if i.1 + 1 = j.1 then -1 else 0 := rfl

private theorem upperColDiffMat_isUpperTriangular (n : ℕ) :
    (upperColDiffMat n).IsUpperTriangular := by
  intro i j hij
  have hij_val : j.1 < i.1 := hij
  have hne : i ≠ j := hij.ne'
  have hsucc : i.1 + 1 ≠ j.1 := by omega
  simp [upperColDiffMat_apply, hne, hsucc]

private theorem det_upperColDiffMat (n : ℕ) : (upperColDiffMat n).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (upperColDiffMat_isUpperTriangular n)]
  simp [upperColDiffMat_apply]

private theorem upperSquareSubmatrix_pascalUpper_mul_upperColDiffMat (n k : ℕ) :
    (upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n) 0 0 = 1 ∧
      (∀ j : Fin n,
        (upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n) 0 j.succ = 0) ∧
      ((upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n).submatrix
        Fin.succ (0 : Fin (n + 1)).succAbove =
        upperSquareSubmatrix pascalUpper.toMatrix n k) := by
  have hcol0 : ∀ i : Fin (n + 1),
      (upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n) i 0 =
        (Nat.choose k i.1 : ℤ) := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp
    · intro l _ hl0
      simp [upperColDiffMat_apply, hl0]
    · simp
  have hcol_succ : ∀ (i : Fin (n + 1)) (j : Fin n),
      (upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n) i j.succ =
        (Nat.choose (k + j.1 + 1) i.1 : ℤ) - (Nat.choose (k + j.1) i.1 : ℤ) := by
    intro i j
    have hne : j.castSucc ≠ j.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    let s : Finset (Fin (n + 1)) := {j.castSucc, j.succ}
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ s)]
    · rw [Finset.sum_pair hne]
      have h1 : upperColDiffMat n j.castSucc j.succ = -1 := by
        simp [upperColDiffMat_apply, hne]
      have h2 : upperColDiffMat n j.succ j.succ = 1 := by
        simp [upperColDiffMat_apply]
      rw [h1, h2]
      simp only [upperSquareSubmatrix_apply, Matrix.ColFinite.toMatrix_apply, pascalUpper_apply,
        Fin.val_castSucc, Fin.val_succ]
      ring_nf
    · intro l _ hls
      have hl1 : l ≠ j.castSucc := fun h ↦ hls (by simp [s, h])
      have hl2 : l ≠ j.succ := fun h ↦ hls (by simp [s, h])
      have hne_val : l.1 ≠ j.1 := fun h ↦ hl1 (Fin.ext h)
      simp [upperColDiffMat_apply, hl2, hne_val]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hcol0 0
  · intro j
    simpa using hcol_succ 0 j
  · ext i j
    rw [Matrix.submatrix_apply, Fin.succAbove_zero, hcol_succ i.succ j]
    simp only [Fin.val_succ, upperSquareSubmatrix_apply, Matrix.ColFinite.toMatrix_apply,
      pascalUpper_apply]
    rw [Nat.choose_succ_succ (k + j.1) i.1, Nat.cast_add, add_sub_cancel_right]

/-- Every upper $n \times n$ square submatrix $P_1^{(n, k)}$ of the upper-triangular Pascal matrix
has determinant $1$. -/
theorem det_upperSquareSubmatrix_pascalUpper (n k : ℕ) :
    (upperSquareSubmatrix pascalUpper.toMatrix n k).det = 1 := by
  induction n generalizing k with
  | zero => exact Matrix.det_isEmpty
  | succ n ih =>
    obtain ⟨h00, h0succ, hsub⟩ := upperSquareSubmatrix_pascalUpper_mul_upperColDiffMat n k
    have hM_det :
        (upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n).det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hrest : ∑ j : Fin n, (-1 : ℤ) ^ (j.succ : ℕ) *
          (upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n) 0 j.succ *
          ((upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k * upperColDiffMat n).submatrix
            Fin.succ j.succ.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [h0succ j, mul_zero, zero_mul]
      rw [hrest, add_zero, h00, hsub, ih k]
      simp
    have hmul := Matrix.det_mul
      (upperSquareSubmatrix pascalUpper.toMatrix (n + 1) k) (upperColDiffMat n)
    rw [det_upperColDiffMat, mul_one] at hmul
    exact hmul.symm.trans hM_det

/-- Every principal upper-left $n \times n$ submatrix $P_1^{(n)}$ has determinant $1$. -/
theorem det_principalSubmatrix_pascalUpper (n : ℕ) :
    (principalSubmatrix pascalUpper.toMatrix n).det = 1 := by
  rw [principalSubmatrix_def, ← upperSquareSubmatrix_def]
  exact det_upperSquareSubmatrix_pascalUpper n 0

/-- Block-triangular factorization $P_2^{(n, k)} = (P_1^{(n)})^T P_1^{(n, k)}$ for all
$n, k \ge 0$. -/
theorem upperSquareSubmatrix_pascalSymm_eq_mul (n k : ℕ) :
    upperSquareSubmatrix pascalSymm n k =
      (principalSubmatrix pascalUpper.toMatrix n)ᵀ *
        upperSquareSubmatrix pascalUpper.toMatrix n k := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [upperSquareSubmatrix_apply, pascalSymm_apply, Matrix.transpose_apply,
    principalSubmatrix_apply, Matrix.ColFinite.toMatrix_apply, pascalUpper_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun l ↦ (Nat.choose i.1 l : ℤ) * (Nat.choose (k + j.1) l : ℤ))]
  have hsub : Finset.range (i.1 + 1) ⊆ Finset.range n := by
    intro l hl
    rw [Finset.mem_range] at hl ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · exact (sum_range_choose_mul_choose i.1 (k + j.1)).symm
  · intro l _ hl_not
    rw [Finset.mem_range, not_lt] at hl_not
    simp [Nat.choose_eq_zero_of_lt hl_not]

/-- Every upper $n \times n$ square submatrix $P_2^{(n, k)}$ of the symmetric Pascal matrix has
determinant $1$. -/
theorem det_upperSquareSubmatrix_pascalSymm (n k : ℕ) :
    (upperSquareSubmatrix pascalSymm n k).det = 1 := by
  rw [upperSquareSubmatrix_pascalSymm_eq_mul, Matrix.det_mul, Matrix.det_transpose,
    det_principalSubmatrix_pascalUpper, det_upperSquareSubmatrix_pascalUpper, one_mul]

/-- Every principal upper-left $n \times n$ submatrix $P_2^{(n)}$ of the symmetric Pascal matrix
has determinant $1$. -/
theorem det_principalSubmatrix_pascalSymm (n : ℕ) :
    (principalSubmatrix pascalSymm n).det = 1 := by
  rw [principalSubmatrix_def, ← upperSquareSubmatrix_def]
  exact det_upperSquareSubmatrix_pascalSymm n 0

end Papers.arxiv_2502_01343
