module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Raşa, "Kernels for composition of positive linear operators",
   arXiv:2506.23579 (v1), https://arxiv.org/abs/2506.23579v1, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130052. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2506_23579.Defs

import Mathlib.Algebra.Group.ForwardDiff

/-!
# Composition Kernels, Eigenmatrix Inverse, and Iterates (`arXiv:2506.23579v1`, Section 3)

Formalizes Section 3 of Abel, Acu, Heilmann, and Raşa (`arXiv:2506.23579v1`) on arbitrary finite
compositions $M_{n_r} \circ \cdots \circ M_{n_1}$ and iterates $M_n^r$ of classical
Bernstein–Durrmeyer operators via Derriennic's shifted-Legendre eigenstructure, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2506_23579.bernsteinEigenMatrix`: upper-triangular eigenvalue matrix $A_n$ with
  entries $k^{\underline{j}} / (k + j + 1)^{\underline{j}}$, together with upper-triangularity
  (`bernsteinEigenMatrix_blockTriangular`), determinant formulas
  (`det_bernsteinEigenMatrix_eq_prod_descFactorial`,
  `det_bernsteinEigenMatrix_eq_prod_choose_inv`), positivity, and invertibility.
* `Papers.arxiv_2506_23579.bernsteinEigenInvMatrix`: explicit upper-triangular inverse
  $A_n^{-1}$ (Theorem 7), proved via alternating binomial polynomial vanishing
  (`sum_alternating_choose_mul_eval_eq_zero`, `bernsteinEigenMatrix_mul_invMatrix`,
  `bernsteinEigenInvMatrix_mul_eigenMatrix`, `inv_bernsteinEigenMatrix`).
* `Papers.arxiv_2506_23579.IsCompCoeffSolution`,
  `Papers.arxiv_2506_23579.bernsteinCompCoeffs`,
  `Papers.arxiv_2506_23579.bernsteinCompKernelTuple_eq_sum_bernsteinPolynomial`,
  `Papers.arxiv_2506_23579.bernsteinCompOpTuple_eq_sum_bernsteinDurrmeyer`,
  `Papers.arxiv_2506_23579.bernsteinCompCLMTuple_eq_sum_bernsteinDurrmeyerCLM` (and list
  counterparts): Theorem 4 representing $K_{n_r, \dots, n_1}$ and
  $M_{n_r} \circ \cdots \circ M_{n_1}$ as linear combinations of degree-$k$ Bernstein–Durrmeyer
  kernels and operators for $0 \le k \le \min \{n_1, \dots, n_r\}$.
* `Papers.arxiv_2506_23579.IsIterateCoeffSolution`,
  `Papers.arxiv_2506_23579.bernsteinIterateCoeffs`,
  `Papers.arxiv_2506_23579.bernsteinDurrmeyerCLM_pow_eq_sum`,
  `Papers.arxiv_2506_23579.bernsteinDurrmeyer_iterate_eq_sum`: Corollary 8 representing $M_n^r$
  for $r \ge 1$, plus concrete verification $M_1^2 = \frac{2}{3} M_0 + \frac{1}{3} M_1$.

## Source correspondence

* `AAHR-Kernel-representations-arXiv.tex`, Section 3
  (`\label{sec3}`, lines 452–595):
  - Eigenvalue matrix $A_n$ & Remark 5 (`\label{eq.*}`, lines 493–509): `bernsteinEigenMatrix`,
    `det_bernsteinEigenMatrix_eq_prod_descFactorial`,
    `det_bernsteinEigenMatrix_eq_prod_choose_inv`, `sum_compCoeffSolution_eq_one`.
  - Theorem 4 (`\label{THM4}`, lines 473–532): `IsCompCoeffSolution`,
    `existsUnique_compCoeffSolution`, `bernsteinCompKernelTuple_eq_sum_bernsteinPolynomial`,
    `bernsteinCompOpTuple_eq_integral_sum_bernsteinPolynomial`,
    `bernsteinCompOpTuple_eq_sum_bernsteinDurrmeyer`,
    `bernsteinCompCLMTuple_eq_sum_bernsteinDurrmeyerCLM`.
  - Theorem 7 (lines 540–578): `bernsteinEigenInvMatrix`,
    `sum_alternating_choose_mul_eval_eq_zero`, `bernsteinEigenMatrix_mul_invMatrix`,
    `inv_bernsteinEigenMatrix`.
  - Corollary 8 (lines 583–594): `IsIterateCoeffSolution`, `existsUnique_iterateCoeffSolution`,
    `bernsteinDurrmeyerCLM_pow_eq_sum`, `bernsteinDurrmeyer_iterate_eq_sum`.

## Formalization Notes

None in Section 3 (note that $\mathbb{N} = \{1, 2, \dots\}$ for the composition length / iterate
exponent $r \ge 1$, while operator degrees $n, n_i \ge 0$ range over all nonnegative integers).
-/

public section
noncomputable section

open MeasureTheory Polynomial Set Matrix
open scoped Topology ENNReal

namespace Papers.arxiv_2506_23579

/-! ### Eigenvalue Matrix $A_n$ and Determinant Formulas (`\label{eq.*}`, lines 497–509) -/

/-- The $(n + 1) \times (n + 1)$ Bernstein–Durrmeyer eigenvalue matrix
$A_n = \bigl(k^{\underline{j}} / (k + j + 1)^{\underline{j}}\bigr)_{j, k = 0, \dots, n}$. -/
def bernsteinEigenMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (j k : Fin (n + 1)) ↦
    ((k : ℕ).descFactorial (j : ℕ) : ℝ) / (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)

/-- Unapplied unfolding of `bernsteinEigenMatrix`. -/
theorem bernsteinEigenMatrix_def (n : ℕ) :
    bernsteinEigenMatrix n = Matrix.of fun (j k : Fin (n + 1)) ↦
      ((k : ℕ).descFactorial (j : ℕ) : ℝ) /
        (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ) := by rfl

/-- Entrywise evaluation of `bernsteinEigenMatrix`. -/
@[simp, grind =]
theorem bernsteinEigenMatrix_apply (n : ℕ) (j k : Fin (n + 1)) :
    bernsteinEigenMatrix n j k =
      ((k : ℕ).descFactorial (j : ℕ) : ℝ) /
        (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ) := by rfl

/-- Entry `(j, k)` of `bernsteinEigenMatrix n` equals Derriennic's eigenvalue $\lambda_{k, j}$. -/
theorem bernsteinEigenMatrix_eq_eigenval (n : ℕ) (j k : Fin (n + 1)) :
    bernsteinEigenMatrix n j k = bernsteinDurrmeyerEigenval (k : ℕ) (j : ℕ) := by
  rw [bernsteinEigenMatrix_apply, bernsteinDurrmeyerEigenval_apply]

/-- Strict subdiagonal entries of `bernsteinEigenMatrix n` vanish since $k^{\underline{j}} = 0$
for $k < j$. -/
theorem bernsteinEigenMatrix_apply_of_lt {n : ℕ} {j k : Fin (n + 1)} (h : k < j) :
    bernsteinEigenMatrix n j k = 0 := by
  rw [bernsteinEigenMatrix_eq_eigenval]
  exact bernsteinDurrmeyerEigenval_of_lt h

/-- Upper-triangularity of the eigenvalue matrix `bernsteinEigenMatrix n`. -/
theorem bernsteinEigenMatrix_blockTriangular (n : ℕ) :
    (bernsteinEigenMatrix n).BlockTriangular id :=
  fun _ _ h ↦ bernsteinEigenMatrix_apply_of_lt h

/-- Diagonal entry $k! / (2k + 1)^{\underline{k}}$ of `bernsteinEigenMatrix n`. -/
theorem bernsteinEigenMatrix_diag (n : ℕ) (k : Fin (n + 1)) :
    bernsteinEigenMatrix n k k =
      ((k : ℕ).factorial : ℝ) / ((2 * (k : ℕ) + 1).descFactorial (k : ℕ) : ℝ) := by
  rw [bernsteinEigenMatrix_eq_eigenval, bernsteinDurrmeyerEigenval_self]

/-- Reciprocal central-binomial form $\binom{2k + 1}{k}^{-1}$ of the diagonal entries of $A_n$. -/
theorem bernsteinEigenMatrix_diag_eq_choose_inv (n : ℕ) (k : Fin (n + 1)) :
    bernsteinEigenMatrix n k k = (((2 * (k : ℕ) + 1).choose (k : ℕ) : ℝ))⁻¹ := by
  rw [bernsteinEigenMatrix_eq_eigenval, bernsteinDurrmeyerEigenval_self_eq_inv_choose]

/-- Falling-factorial product formula $\det A_n = \prod_{k=0}^n k! / (2k + 1)^{\underline{k}}$. -/
theorem det_bernsteinEigenMatrix_eq_prod_descFactorial (n : ℕ) :
    (bernsteinEigenMatrix n).det =
      ∏ k ∈ Finset.range (n + 1), ((k.factorial : ℝ) / ((2 * k + 1).descFactorial k : ℝ)) := by
  rw [Matrix.det_of_isUpperTriangular (bernsteinEigenMatrix_blockTriangular n),
    ← Fin.prod_univ_eq_prod_range
      (fun k ↦ (k.factorial : ℝ) / ((2 * k + 1).descFactorial k : ℝ)) (n + 1)]
  exact Finset.prod_congr rfl fun k _ ↦ bernsteinEigenMatrix_diag n k

/-- Binomial-coefficient product formula $\det A_n = \prod_{k=0}^n \binom{2k + 1}{k}^{-1}$. -/
theorem det_bernsteinEigenMatrix_eq_prod_choose_inv (n : ℕ) :
    (bernsteinEigenMatrix n).det =
      ∏ k ∈ Finset.range (n + 1), (((2 * k + 1).choose k : ℝ))⁻¹ := by
  rw [Matrix.det_of_isUpperTriangular (bernsteinEigenMatrix_blockTriangular n),
    ← Fin.prod_univ_eq_prod_range (fun k ↦ (((2 * k + 1).choose k : ℝ))⁻¹) (n + 1)]
  exact Finset.prod_congr rfl fun k _ ↦ bernsteinEigenMatrix_diag_eq_choose_inv n k

/-- Strict positivity $\det A_n > 0$ for every $n \in \mathbb{N}$. -/
theorem det_bernsteinEigenMatrix_pos (n : ℕ) : 0 < (bernsteinEigenMatrix n).det := by
  rw [det_bernsteinEigenMatrix_eq_prod_choose_inv]
  refine Finset.prod_pos fun k _ ↦ inv_pos.mpr ?_
  exact_mod_cast Nat.choose_pos (by omega : k ≤ 2 * k + 1)

/-- Nonvanishing $\det A_n \ne 0$ for every $n \in \mathbb{N}$. -/
theorem det_bernsteinEigenMatrix_ne_zero (n : ℕ) : (bernsteinEigenMatrix n).det ≠ 0 :=
  (det_bernsteinEigenMatrix_pos n).ne'

/-- Invertibility of $A_n$ in the matrix ring $M_{n+1}(\mathbb{R})$. -/
theorem isUnit_bernsteinEigenMatrix (n : ℕ) : IsUnit (bernsteinEigenMatrix n) :=
  (Matrix.isUnit_iff_isUnit_det (bernsteinEigenMatrix n)).mpr
    (IsUnit.mk0 _ (det_bernsteinEigenMatrix_ne_zero n))

/-! ### Explicit Inverse Matrix $A_n^{-1}$ (Theorem 7, lines 540–578) -/

/-- Candidate explicit inverse matrix
$A_n^{-1} = \bigl((-1)^{k - \ell} \frac{2\ell + 1}{k + 1} \binom{k + \ell}{\ell}
\binom{\ell}{k}\bigr)_{k, \ell = 0, \dots, n}$ using integer exponentiation $(-1)^{k - \ell}$. -/
def bernsteinEigenInvMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun (k ℓ : Fin (n + 1)) ↦
    (-1 : ℝ) ^ (((k : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ)) *
      ((2 * (ℓ : ℕ) + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) *
      (((k : ℕ) + (ℓ : ℕ)).choose (ℓ : ℕ) : ℝ) *
      (((ℓ : ℕ).choose (k : ℕ)) : ℝ)

/-- Unapplied unfolding of `bernsteinEigenInvMatrix`. -/
theorem bernsteinEigenInvMatrix_def (n : ℕ) :
    bernsteinEigenInvMatrix n = Matrix.of fun (k ℓ : Fin (n + 1)) ↦
      (-1 : ℝ) ^ (((k : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ)) *
        ((2 * (ℓ : ℕ) + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) *
        (((k : ℕ) + (ℓ : ℕ)).choose (ℓ : ℕ) : ℝ) *
        (((ℓ : ℕ).choose (k : ℕ)) : ℝ) := by rfl

/-- Entrywise evaluation of `bernsteinEigenInvMatrix`. -/
@[simp, grind =]
theorem bernsteinEigenInvMatrix_apply (n : ℕ) (k ℓ : Fin (n + 1)) :
    bernsteinEigenInvMatrix n k ℓ =
      (-1 : ℝ) ^ (((k : ℕ) : ℤ) - ((ℓ : ℕ) : ℤ)) *
        ((2 * (ℓ : ℕ) + 1 : ℝ) / ((k : ℕ) + 1 : ℝ)) *
        (((k : ℕ) + (ℓ : ℕ)).choose (ℓ : ℕ) : ℝ) *
        (((ℓ : ℕ).choose (k : ℕ)) : ℝ) := by rfl

/-- Strict subdiagonal entries of `bernsteinEigenInvMatrix n` vanish since $\binom{\ell}{k} = 0$
for $\ell < k$. -/
theorem bernsteinEigenInvMatrix_apply_of_lt {n : ℕ} {k ℓ : Fin (n + 1)} (h : ℓ < k) :
    bernsteinEigenInvMatrix n k ℓ = 0 := by
  rw [bernsteinEigenInvMatrix_apply, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]

/-- Upper-triangularity of `bernsteinEigenInvMatrix n`. -/
theorem bernsteinEigenInvMatrix_blockTriangular (n : ℕ) :
    (bernsteinEigenInvMatrix n).BlockTriangular id :=
  fun _ _ h ↦ bernsteinEigenInvMatrix_apply_of_lt h

/-- Diagonal entry $\binom{2\ell + 1}{\ell}$ of `bernsteinEigenInvMatrix n`. -/
theorem bernsteinEigenInvMatrix_diag (n : ℕ) (ℓ : Fin (n + 1)) :
    bernsteinEigenInvMatrix n ℓ ℓ = ((2 * (ℓ : ℕ) + 1).choose (ℓ : ℕ) : ℝ) := by
  set m : ℕ := (ℓ : ℕ)
  rw [bernsteinEigenInvMatrix_apply, sub_self, zpow_zero, one_mul, Nat.choose_self, Nat.cast_one,
    mul_one, show m + m = 2 * m by omega]
  have hch : (2 * m + 1) * (2 * m).choose m = (2 * m + 1).choose m * (m + 1) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m + 1)
    rw [show 2 * m - m = m by omega] at h1
    rw [show 2 * m + 1 - m = m + 1 by omega, Nat.factorial_succ m] at h2
    refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < m.factorial * m.factorial) ?_
    calc (2 * m + 1) * (2 * m).choose m * (m.factorial * m.factorial)
      _ = (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by ring
      _ = (2 * m + 1).factorial := by rw [h1, ← Nat.factorial_succ]
      _ = (2 * m + 1).choose m * m.factorial * ((m + 1) * m.factorial) := h2.symm
      _ = (2 * m + 1).choose m * (m + 1) * (m.factorial * m.factorial) := by ring
  have hchR : (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) =
      ((2 * m + 1).choose m : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast hch
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, hchR, mul_div_cancel_right₀ _ hm]

/-- Alternating binomial vanishing $\sum_{k=0}^\ell (-1)^k \binom{\ell}{k} P(k) = 0$ for any real
polynomial $P \in \mathbb{R}[X]$ of degree strictly less than $\ell$. -/
theorem sum_alternating_choose_mul_eval_eq_zero {ℓ : ℕ} {P : ℝ[X]} (hP : P.natDegree < ℓ) :
    ∑ k ∈ Finset.range (ℓ + 1), (-1 : ℝ) ^ k * (ℓ.choose k : ℝ) * P.eval (k : ℝ) = 0 := by
  have hdiff : (fwdDiff (1 : ℝ))^[ℓ] P.eval (0 : ℝ) = 0 :=
    congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  rw [fwdDiff_iter_eq_sum_shift] at hdiff
  have hmul : (-1 : ℝ) ^ ℓ *
      (∑ k ∈ Finset.range (ℓ + 1), (-1 : ℝ) ^ k * (ℓ.choose k : ℝ) * P.eval (k : ℝ)) = 0 := by
    rw [Finset.mul_sum, ← hdiff]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkℓ : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsign : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (ℓ - k) := by
      calc (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ k
        _ = (-1 : ℝ) ^ (ℓ - k + k) * (-1 : ℝ) ^ k := by rw [Nat.sub_add_cancel hkℓ]
        _ = (-1 : ℝ) ^ (ℓ - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [pow_add, mul_assoc]
        _ = (-1 : ℝ) ^ (ℓ - k) := by
            rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow, mul_one]
    simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast]
    calc (-1 : ℝ) ^ ℓ * ((-1 : ℝ) ^ k * (ℓ.choose k : ℝ) * P.eval (k : ℝ))
      _ = ((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ k) * (ℓ.choose k : ℝ) * P.eval (k : ℝ) := by ring
      _ = (-1 : ℝ) ^ (ℓ - k) * (ℓ.choose k : ℝ) * P.eval (k : ℝ) := by rw [hsign]
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero ℓ (by norm_num))

/-- Vanishing of $\sum_{k=0}^\ell (-1)^{k - \ell} \binom{\ell}{k} k^{\underline{j}}
(k + j + 2)^{\overline{\ell - j - 1}}$ for $j < \ell$, proved by applying
`sum_alternating_choose_mul_eval_eq_zero` to the degree-$(\ell - 1)$ Pochhammer polynomial
$P(X) = X^{\underline{j}} (X + j + 2)^{\overline{\ell - j - 1}}$. -/
theorem sum_alternating_descFactorial_mul_ascFactorial_eq_zero {j ℓ : ℕ} (hjℓ : j < ℓ) :
    ∑ k ∈ Finset.range (ℓ + 1),
      (-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * (ℓ.choose k : ℝ) *
        (k.descFactorial j : ℝ) * ((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ) = 0 := by
  let P : ℝ[X] :=
    descPochhammer ℝ j * (ascPochhammer ℝ (ℓ - j - 1)).comp (X + C ((j : ℝ) + 2))
  have hdeg_comp :
      ((ascPochhammer ℝ (ℓ - j - 1)).comp (X + C ((j : ℝ) + 2))).natDegree = ℓ - j - 1 := by
    rw [natDegree_comp, ascPochhammer_natDegree, natDegree_X_add_C, mul_one]
  have hdeg : P.natDegree < ℓ := by
    refine natDegree_mul_le.trans_lt ?_
    rw [descPochhammer_natDegree, hdeg_comp]
    omega
  have heval (k : ℕ) :
      P.eval (k : ℝ) =
        (k.descFactorial j : ℝ) * ((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ) := by
    simp only [P, eval_mul, descPochhammer_eval_eq_descFactorial, eval_comp, eval_add, eval_X,
      eval_C]
    rw [show (k : ℝ) + ((j : ℝ) + 2) = ((k + j + 2 : ℕ) : ℝ) by push_cast; ring,
      ascPochhammer_nat_eq_natCast_ascFactorial]
  have hrewrite :
      ∑ k ∈ Finset.range (ℓ + 1),
        (-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * (ℓ.choose k : ℝ) *
          (k.descFactorial j : ℝ) * ((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ) =
        ((-1 : ℝ) ^ (-(ℓ : ℤ))) *
          ∑ k ∈ Finset.range (ℓ + 1), (-1 : ℝ) ^ k * (ℓ.choose k : ℝ) * P.eval (k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzpow : (-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) = (-1 : ℝ) ^ (-(ℓ : ℤ)) * (-1 : ℝ) ^ k := by
      rw [sub_eq_neg_add, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]
    rw [hzpow, heval k]
    ring
  rw [hrewrite, sum_alternating_choose_mul_eval_eq_zero hdeg, mul_zero]

private lemma eigen_mul_inv_term_of_lt {j ℓ : ℕ} (hjℓ : j < ℓ) (k : ℕ) :
    ((k.descFactorial j : ℝ) / ((k + j + 1).descFactorial j : ℝ)) *
      ((-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * ((2 * ℓ + 1 : ℝ) / (k + 1 : ℝ)) *
        ((k + ℓ).choose ℓ : ℝ) * (ℓ.choose k : ℝ)) =
      ((2 * ℓ + 1 : ℝ) / (ℓ.factorial : ℝ)) *
        ((-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * (ℓ.choose k : ℝ) *
          (k.descFactorial j : ℝ) * ((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ)) := by
  have hcomb :
      ℓ.factorial * (k + ℓ).choose ℓ =
        (k + j + 1).descFactorial j * (k + 1) * (k + j + 2).ascFactorial (ℓ - j - 1) := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose k ℓ]
    have hdesc : (k + j + 1).descFactorial j = (k + 2).ascFactorial j := by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using
        Nat.add_descFactorial_eq_ascFactorial (k + 1) j
    have hasc1 : (k + 1) * (k + 2).ascFactorial j = (k + 1).ascFactorial (1 + j) := by
      have h1 := Nat.ascFactorial_mul_ascFactorial (k + 1) 1 j
      simpa [Nat.ascFactorial_succ, Nat.ascFactorial_zero] using h1
    have hasc2 :
        (k + 1).ascFactorial (1 + j) * (k + j + 2).ascFactorial (ℓ - j - 1) =
          (k + 1).ascFactorial ℓ := by
      have h2 := Nat.ascFactorial_mul_ascFactorial (k + 1) (1 + j) (ℓ - j - 1)
      rw [show k + 1 + (1 + j) = k + j + 2 by omega,
        show 1 + j + (ℓ - j - 1) = ℓ by omega] at h2
      exact h2
    rw [hdesc, mul_comm ((k + 2).ascFactorial j) (k + 1), hasc1, hasc2]
  have hcombR :
      (ℓ.factorial : ℝ) * ((k + ℓ).choose ℓ : ℝ) =
        ((k + j + 1).descFactorial j : ℝ) * ((k : ℝ) + 1) *
          ((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ) := by exact_mod_cast hcomb
  have hden1 : ((k + j + 1).descFactorial j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hden2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hden3 : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hfrac :
      ((k + ℓ).choose ℓ : ℝ) / (((k + j + 1).descFactorial j : ℝ) * ((k : ℝ) + 1)) =
        ((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ) / (ℓ.factorial : ℝ) := by
    rw [div_eq_div_iff (mul_ne_zero hden1 hden2) hden3, mul_comm ((k + ℓ).choose ℓ : ℝ), hcombR]
    ring
  calc ((k.descFactorial j : ℝ) / ((k + j + 1).descFactorial j : ℝ)) *
        ((-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * ((2 * (ℓ : ℝ) + 1) / ((k : ℝ) + 1)) *
          ((k + ℓ).choose ℓ : ℝ) * (ℓ.choose k : ℝ))
    _ = ((-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * (ℓ.choose k : ℝ) *
          (k.descFactorial j : ℝ) * (2 * (ℓ : ℝ) + 1)) *
          (((k + ℓ).choose ℓ : ℝ) / (((k + j + 1).descFactorial j : ℝ) * ((k : ℝ) + 1))) := by
        field_simp [hden1, hden2]
    _ = ((-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * (ℓ.choose k : ℝ) *
          (k.descFactorial j : ℝ) * (2 * (ℓ : ℝ) + 1)) *
          (((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ) / (ℓ.factorial : ℝ)) := by rw [hfrac]
    _ = ((2 * (ℓ : ℝ) + 1) / (ℓ.factorial : ℝ)) *
          ((-1 : ℝ) ^ ((k : ℤ) - (ℓ : ℤ)) * (ℓ.choose k : ℝ) *
            (k.descFactorial j : ℝ) * ((k + j + 2).ascFactorial (ℓ - j - 1) : ℝ)) := by ring

/-- Right-inverse identity $A_n A_n^{-1} = I_{n + 1}$. -/
theorem bernsteinEigenMatrix_mul_invMatrix (n : ℕ) :
    bernsteinEigenMatrix n * bernsteinEigenInvMatrix n = 1 := by
  ext j ℓ
  rw [Matrix.mul_apply]
  rcases lt_trichotomy j ℓ with hjℓ | rfl | hℓj
  · rw [Matrix.one_apply_ne hjℓ.ne]
    let f : ℕ → ℝ := fun k ↦
      ((k.descFactorial (j : ℕ) : ℝ) / ((k + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) *
        ((-1 : ℝ) ^ ((k : ℤ) - ((ℓ : ℕ) : ℤ)) *
          ((2 * (ℓ : ℕ) + 1 : ℝ) / (k + 1 : ℝ)) *
          ((k + (ℓ : ℕ)).choose (ℓ : ℕ) : ℝ) * (((ℓ : ℕ).choose k) : ℝ))
    have hsum_range :
        (∑ k : Fin (n + 1), bernsteinEigenMatrix n j k * bernsteinEigenInvMatrix n k ℓ) =
          ∑ k ∈ Finset.range (n + 1), f k :=
      Fin.sum_univ_eq_sum_range f (n + 1)
    rw [hsum_range]
    have hsub :
        ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range ((ℓ : ℕ) + 1), f k := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hknot ↦ ?_
      have hℓk : (ℓ : ℕ) < k := by
        simp only [Finset.mem_range, not_lt] at hknot
        omega
      dsimp only [f]
      rw [Nat.choose_eq_zero_of_lt hℓk, Nat.cast_zero, mul_zero, mul_zero]
    rw [hsub]
    have hrew :
        ∑ k ∈ Finset.range ((ℓ : ℕ) + 1), f k =
          ((2 * (ℓ : ℕ) + 1 : ℝ) / ((ℓ : ℕ).factorial : ℝ)) *
            ∑ k ∈ Finset.range ((ℓ : ℕ) + 1),
              (-1 : ℝ) ^ ((k : ℤ) - ((ℓ : ℕ) : ℤ)) * (((ℓ : ℕ).choose k) : ℝ) *
                (k.descFactorial (j : ℕ) : ℝ) *
                ((k + (j : ℕ) + 2).ascFactorial ((ℓ : ℕ) - (j : ℕ) - 1) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ eigen_mul_inv_term_of_lt hjℓ k
    rw [hrew, sum_alternating_descFactorial_mul_ascFactorial_eq_zero hjℓ, mul_zero]
  · rw [Matrix.one_apply_eq, Finset.sum_eq_single j]
    · rw [bernsteinEigenMatrix_diag_eq_choose_inv, bernsteinEigenInvMatrix_diag]
      exact inv_mul_cancel₀
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : (j : ℕ) ≤ 2 * (j : ℕ) + 1)).ne')
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · rw [bernsteinEigenMatrix_apply_of_lt hlt, zero_mul]
      · rw [bernsteinEigenInvMatrix_apply_of_lt hgt, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rw [Matrix.one_apply_ne hℓj.ne']
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases lt_or_ge k j with hkj | hjk
    · rw [bernsteinEigenMatrix_apply_of_lt hkj, zero_mul]
    · rw [bernsteinEigenInvMatrix_apply_of_lt (hℓj.trans_le hjk), mul_zero]

/-- Explicit closed form of the nonsingular matrix inverse:
`(bernsteinEigenMatrix n)⁻¹ = bernsteinEigenInvMatrix n`. -/
theorem inv_bernsteinEigenMatrix (n : ℕ) :
    (bernsteinEigenMatrix n)⁻¹ = bernsteinEigenInvMatrix n := by
  have hdet : IsUnit (bernsteinEigenMatrix n).det :=
    IsUnit.mk0 _ (det_bernsteinEigenMatrix_ne_zero n)
  calc (bernsteinEigenMatrix n)⁻¹
    _ = (bernsteinEigenMatrix n)⁻¹ * (bernsteinEigenMatrix n * bernsteinEigenInvMatrix n) := by
        rw [bernsteinEigenMatrix_mul_invMatrix, mul_one]
    _ = ((bernsteinEigenMatrix n)⁻¹ * bernsteinEigenMatrix n) * bernsteinEigenInvMatrix n :=
        (Matrix.mul_assoc _ _ _).symm
    _ = bernsteinEigenInvMatrix n := by
        rw [Matrix.nonsing_inv_mul (bernsteinEigenMatrix n) hdet, one_mul]

/-- Left-inverse identity $A_n^{-1} A_n = I_{n + 1}$. -/
theorem bernsteinEigenInvMatrix_mul_eigenMatrix (n : ℕ) :
    bernsteinEigenInvMatrix n * bernsteinEigenMatrix n = 1 := by
  rw [← inv_bernsteinEigenMatrix]
  exact Matrix.nonsing_inv_mul (bernsteinEigenMatrix n)
    (IsUnit.mk0 _ (det_bernsteinEigenMatrix_ne_zero n))

/-! ### Composition of $r$ Operators (Theorem 4, lines 470–532) -/

/-- Agreement of `bernsteinMinDeg l` with `l.foldr min (l.head hl)` on nonempty degree lists. -/
theorem bernsteinMinDeg_eq_foldr_min {l : List ℕ} (hl : l ≠ []) :
    bernsteinMinDeg l = l.foldr min (l.head hl) := by
  obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_bernsteinMinDeg hl
  have hall : ∀ (s : List ℕ) (d a : ℕ), d ≤ a → (∀ x ∈ s, d ≤ x) → d ≤ s.foldr min a := by
    intro s d a ha hx
    induction s with
    | nil => exact ha
    | cons b rest ih =>
      simp only [List.foldr_cons, le_inf_iff]
      exact ⟨hx b List.mem_cons_self, ih fun x hx' ↦ hx x (List.mem_cons_of_mem b hx')⟩
  have hfoldr_le : ∀ (s : List ℕ) (x : ℕ), x ∈ s → ∀ a : ℕ, s.foldr min a ≤ x := by
    intro s x hx a
    induction s with
    | nil => simp at hx
    | cons b rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hmem)
  exact le_antisymm
    (hall l (bernsteinMinDeg l) (l.head hl) (bernsteinMinDeg_le_of_mem (List.head_mem hl))
      fun _ hx ↦ bernsteinMinDeg_le_of_mem hx)
    (hm_eq ▸ hfoldr_le l m hm_mem (l.head hl))

/-- For $1 \le r$ and `ns : Fin r → ℕ`, `bernsteinMinDeg (bernsteinCompList ns)` equals the tuple
minimum $\min_{i \in \mathrm{Fin}\, r} n_i$. -/
@[simp, grind =]
theorem bernsteinMinDeg_bernsteinCompList {r : ℕ} (hr : 1 ≤ r) (ns : Fin r → ℕ) :
    bernsteinMinDeg (bernsteinCompList ns) =
      Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun i _ ↦ bernsteinMinDeg_le_of_mem ?_
    rw [bernsteinCompList_def, List.mem_ofFn]
    exact ⟨i.rev, by simp⟩
  · obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_bernsteinMinDeg (bernsteinCompList_ne_nil hr ns)
    rw [bernsteinCompList_def, List.mem_ofFn] at hm_mem
    obtain ⟨i, rfl⟩ := hm_mem
    rw [hm_eq]
    exact Finset.inf'_le ns (Finset.mem_univ i.rev)

/-- Right-hand side vector $\bigl(\prod_{m \in l} m^{\underline{j}} /
(m + j + 1)^{\underline{j}}\bigr)_{j = 0, \dots, n}$ for a list $l$ of operator degrees. -/
def bernsteinCompRHSList (l : List ℕ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (l.map fun m ↦
    (m.descFactorial (j : ℕ) : ℝ) / ((m + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)).prod

/-- Unapplied unfolding of `bernsteinCompRHSList`. -/
theorem bernsteinCompRHSList_def (l : List ℕ) (n : ℕ) :
    bernsteinCompRHSList l n = fun (j : Fin (n + 1)) ↦
      (l.map fun m ↦
        (m.descFactorial (j : ℕ) : ℝ) / ((m + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)).prod := by
  rfl

/-- Coordinatewise evaluation of `bernsteinCompRHSList`. -/
@[simp, grind =]
theorem bernsteinCompRHSList_apply (l : List ℕ) (n : ℕ) (j : Fin (n + 1)) :
    bernsteinCompRHSList l n j =
      (l.map fun m ↦
        (m.descFactorial (j : ℕ) : ℝ) / ((m + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)).prod := by
  rfl

/-- Predicate stating that $c = (c_0, \dots, c_n)$ solves the list-indexed composition linear
system $\sum_{k=0}^n \frac{k^{\underline{j}}}{(k + j + 1)^{\underline{j}}} c_k =
\prod_{m \in l} \frac{m^{\underline{j}}}{(m + j + 1)^{\underline{j}}}$. -/
def IsCompCoeffSolutionList (l : List ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) : Prop :=
  ∀ j : Fin (n + 1),
    ∑ k : Fin (n + 1),
      (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
        (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
      (l.map fun m ↦
        (m.descFactorial (j : ℕ) : ℝ) / ((m + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)).prod

/-- Unapplied unfolding of `IsCompCoeffSolutionList`. -/
theorem isCompCoeffSolutionList_def (l : List ℕ) (n : ℕ) :
    IsCompCoeffSolutionList l n = fun c ↦
      ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1),
          (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
            (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
          (l.map fun m ↦
            (m.descFactorial (j : ℕ) : ℝ) /
              ((m + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)).prod := by rfl

/-- Characterization of `IsCompCoeffSolutionList`. -/
@[simp, grind =]
theorem isCompCoeffSolutionList_iff (l : List ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsCompCoeffSolutionList l n c ↔
      ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1),
          (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
            (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
          (l.map fun m ↦
            (m.descFactorial (j : ℕ) : ℝ) /
              ((m + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)).prod := Iff.rfl

/-- Matrix-vector form $A_n c = \mathrm{rhs}$ of `IsCompCoeffSolutionList`. -/
theorem isCompCoeffSolutionList_iff_mulVec (l : List ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsCompCoeffSolutionList l n c ↔ bernsteinEigenMatrix n *ᵥ c = bernsteinCompRHSList l n := by
  rw [isCompCoeffSolutionList_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Matrix.mulVec, dotProduct, bernsteinEigenMatrix_apply, bernsteinCompRHSList_apply]

/-- Explicit coefficient vector $A_n^{-1} \mathrm{rhs}$ solving `IsCompCoeffSolutionList l n`. -/
def bernsteinCompCoeffsList (l : List ℕ) (n : ℕ) : Fin (n + 1) → ℝ :=
  bernsteinEigenInvMatrix n *ᵥ bernsteinCompRHSList l n

/-- Unapplied unfolding of `bernsteinCompCoeffsList`. -/
theorem bernsteinCompCoeffsList_def (l : List ℕ) (n : ℕ) :
    bernsteinCompCoeffsList l n = bernsteinEigenInvMatrix n *ᵥ bernsteinCompRHSList l n := by rfl

/-- Coordinatewise evaluation of `bernsteinCompCoeffsList`. -/
@[simp, grind =]
theorem bernsteinCompCoeffsList_apply (l : List ℕ) (n : ℕ) (k : Fin (n + 1)) :
    bernsteinCompCoeffsList l n k =
      (bernsteinEigenInvMatrix n *ᵥ bernsteinCompRHSList l n) k := by rfl

/-- `bernsteinCompCoeffsList l n` satisfies `IsCompCoeffSolutionList l n`. -/
theorem bernsteinCompCoeffsList_spec (l : List ℕ) (n : ℕ) :
    IsCompCoeffSolutionList l n (bernsteinCompCoeffsList l n) := by
  rw [isCompCoeffSolutionList_iff_mulVec, bernsteinCompCoeffsList_def, Matrix.mulVec_mulVec,
    bernsteinEigenMatrix_mul_invMatrix, Matrix.one_mulVec]

/-- Uniqueness: every solution of `IsCompCoeffSolutionList l n` equals
`bernsteinCompCoeffsList l n`. -/
theorem eq_bernsteinCompCoeffsList {l : List ℕ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsCompCoeffSolutionList l n c) :
    c = bernsteinCompCoeffsList l n := by
  rw [isCompCoeffSolutionList_iff_mulVec] at hc
  rw [bernsteinCompCoeffsList_def, ← hc, Matrix.mulVec_mulVec,
    bernsteinEigenInvMatrix_mul_eigenMatrix, Matrix.one_mulVec]

/-- Existence and uniqueness of the coefficient vector solving `IsCompCoeffSolutionList l n`. -/
theorem existsUnique_compCoeffSolutionList (l : List ℕ) (n : ℕ) :
    ∃! c : Fin (n + 1) → ℝ, IsCompCoeffSolutionList l n c :=
  ⟨bernsteinCompCoeffsList l n, bernsteinCompCoeffsList_spec l n, fun _ hc ↦
    eq_bernsteinCompCoeffsList hc⟩

/-- Right-hand side vector $\bigl(\prod_{i=1}^r n_i^{\underline{j}} /
(n_i + j + 1)^{\underline{j}}\bigr)_{j = 0, \dots, n}$ for a tuple `ns : Fin r → ℕ`. -/
def bernsteinCompRHS {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  ∏ i : Fin r,
    (((ns i).descFactorial (j : ℕ) : ℝ) / ((ns i + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ))

/-- Unapplied unfolding of `bernsteinCompRHS`. -/
theorem bernsteinCompRHS_def {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) :
    bernsteinCompRHS ns n = fun (j : Fin (n + 1)) ↦
      ∏ i : Fin r,
        (((ns i).descFactorial (j : ℕ) : ℝ) /
          ((ns i + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) := by rfl

/-- Coordinatewise evaluation of `bernsteinCompRHS`. -/
@[simp, grind =]
theorem bernsteinCompRHS_apply {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) (j : Fin (n + 1)) :
    bernsteinCompRHS ns n j =
      ∏ i : Fin r,
        (((ns i).descFactorial (j : ℕ) : ℝ) /
          ((ns i + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) := by rfl

/-- Equality of tuple and reversed-list right-hand side vectors. -/
theorem bernsteinCompRHS_eq_list {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) :
    bernsteinCompRHS ns n = bernsteinCompRHSList (bernsteinCompList ns) n := by
  ext j
  rw [bernsteinCompRHS_apply, bernsteinCompRHSList_apply, bernsteinCompList_def, List.map_ofFn,
    List.prod_ofFn]
  exact (Equiv.prod_comp Fin.revPerm fun i : Fin r ↦
    (((ns i).descFactorial (j : ℕ) : ℝ) / ((ns i + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ))).symm

/-- Predicate stating that $c = (c_0, \dots, c_n)$ solves the composition linear system
$\sum_{k=0}^n \frac{k^{\underline{j}}}{(k + j + 1)^{\underline{j}}} c_k =
\prod_{i=1}^r \frac{n_i^{\underline{j}}}{(n_i + j + 1)^{\underline{j}}}$ for $j = 0, \dots, n$. -/
def IsCompCoeffSolution {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) : Prop :=
  ∀ j : Fin (n + 1),
    ∑ k : Fin (n + 1),
      (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
        (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
      ∏ i : Fin r,
        (((ns i).descFactorial (j : ℕ) : ℝ) / ((ns i + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ))

/-- Unapplied unfolding of `IsCompCoeffSolution`. -/
theorem isCompCoeffSolution_def {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) :
    IsCompCoeffSolution ns n = fun c ↦
      ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1),
          (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
            (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
          ∏ i : Fin r,
            (((ns i).descFactorial (j : ℕ) : ℝ) /
              ((ns i + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) := by rfl

/-- Characterization of `IsCompCoeffSolution`. -/
@[simp, grind =]
theorem isCompCoeffSolution_iff {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsCompCoeffSolution ns n c ↔
      ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1),
          (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
            (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
          ∏ i : Fin r,
            (((ns i).descFactorial (j : ℕ) : ℝ) /
              ((ns i + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) := Iff.rfl

/-- Matrix-vector form $A_n c = \mathrm{rhs}$ of `IsCompCoeffSolution`. -/
theorem isCompCoeffSolution_iff_mulVec {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsCompCoeffSolution ns n c ↔ bernsteinEigenMatrix n *ᵥ c = bernsteinCompRHS ns n := by
  rw [isCompCoeffSolution_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Matrix.mulVec, dotProduct, bernsteinEigenMatrix_apply, bernsteinCompRHS_apply]

/-- Equivalence between `IsCompCoeffSolution ns n` and
`IsCompCoeffSolutionList (bernsteinCompList ns) n`. -/
theorem isCompCoeffSolution_iff_list {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsCompCoeffSolution ns n c ↔ IsCompCoeffSolutionList (bernsteinCompList ns) n c := by
  rw [isCompCoeffSolution_iff_mulVec, isCompCoeffSolutionList_iff_mulVec,
    bernsteinCompRHS_eq_list]

/-- Explicit coefficient vector $c = A_n^{-1} \mathrm{rhs}$ solving the linear system for `ns`. -/
def bernsteinCompCoeffs {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) : Fin (n + 1) → ℝ :=
  bernsteinEigenInvMatrix n *ᵥ bernsteinCompRHS ns n

/-- Unapplied unfolding of `bernsteinCompCoeffs`. -/
theorem bernsteinCompCoeffs_def {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) :
    bernsteinCompCoeffs ns n = bernsteinEigenInvMatrix n *ᵥ bernsteinCompRHS ns n := by rfl

/-- Coordinatewise evaluation of `bernsteinCompCoeffs`. -/
@[simp, grind =]
theorem bernsteinCompCoeffs_apply {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) (k : Fin (n + 1)) :
    bernsteinCompCoeffs ns n k = (bernsteinEigenInvMatrix n *ᵥ bernsteinCompRHS ns n) k := by rfl

/-- Equality of tuple and list composition coefficient vectors. -/
theorem bernsteinCompCoeffs_eq_list {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) :
    bernsteinCompCoeffs ns n = bernsteinCompCoeffsList (bernsteinCompList ns) n := by
  rw [bernsteinCompCoeffs_def, bernsteinCompCoeffsList_def, bernsteinCompRHS_eq_list]

/-- `bernsteinCompCoeffs ns n` satisfies `IsCompCoeffSolution ns n`. -/
theorem bernsteinCompCoeffs_spec {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) :
    IsCompCoeffSolution ns n (bernsteinCompCoeffs ns n) := by
  rw [isCompCoeffSolution_iff_list, bernsteinCompCoeffs_eq_list]
  exact bernsteinCompCoeffsList_spec _ n

/-- Uniqueness: any solution of `IsCompCoeffSolution ns n` equals `bernsteinCompCoeffs ns n`. -/
theorem eq_bernsteinCompCoeffs {r : ℕ} {ns : Fin r → ℕ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsCompCoeffSolution ns n c) :
    c = bernsteinCompCoeffs ns n := by
  rw [bernsteinCompCoeffs_eq_list]
  exact eq_bernsteinCompCoeffsList ((isCompCoeffSolution_iff_list ns n c).mp hc)

/-- Unique solvability of the composition linear system for arbitrary `ns : Fin r → ℕ` and
`n : ℕ`. -/
theorem existsUnique_compCoeffSolution {r : ℕ} (ns : Fin r → ℕ) (n : ℕ) :
    ∃! c : Fin (n + 1) → ℝ, IsCompCoeffSolution ns n c :=
  ⟨bernsteinCompCoeffs ns n, bernsteinCompCoeffs_spec ns n, fun _ hc ↦ eq_bernsteinCompCoeffs hc⟩

/-- Integral operator action of a linear combination of degree-$k$ Bernstein–Durrmeyer kernels
equals $\sum_{k=0}^n c_k (M_k f)(x)$ for every $f \in L^1([0, 1])$. -/
theorem integral_mul_sum_bernsteinPolynomial_eq_sum_bernsteinDurrmeyer {n : ℕ}
    (c : Fin (n + 1) → ℝ) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    ∫ y in Set.Icc (0 : ℝ) 1,
        f y * (∑ k : Fin (n + 1), c k * (((k : ℕ) : ℝ) + 1) *
          ∑ ℓ ∈ Finset.range ((k : ℕ) + 1),
            (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval x *
              (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval y) =
      ∑ k : Fin (n + 1), c k * bernsteinDurrmeyer (k : ℕ) f x := by
  have hfun :
      (fun y : ℝ ↦
          f y * (∑ k : Fin (n + 1), c k * (((k : ℕ) : ℝ) + 1) *
            ∑ ℓ ∈ Finset.range ((k : ℕ) + 1),
              (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval x *
                (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval y)) =
        fun y : ℝ ↦
          ∑ k : Fin (n + 1), c k * (f y * bernsteinDurrmeyerKernel (k : ℕ) x y) := by
    ext y
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [bernsteinDurrmeyerKernel_apply]
    ring
  have hint (k : Fin (n + 1)) (_ : k ∈ (Finset.univ : Finset (Fin (n + 1)))) :
      IntegrableOn (fun y : ℝ ↦ c k * (f y * bernsteinDurrmeyerKernel (k : ℕ) x y))
        (Set.Icc (0 : ℝ) 1) volume :=
    (hf.mul_continuousOn (continuous_bernsteinDurrmeyerKernel_right (k : ℕ) x).continuousOn
      isCompact_Icc).const_mul _
  rw [hfun, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← bernsteinDurrmeyer_apply]

private lemma compOp_shiftedLegendreRodrigues (l : List ℕ) (j : ℕ) (x : ℝ) :
    bernsteinCompOp l (shiftedLegendreRodrigues j).eval x =
      (l.map fun m ↦ bernsteinDurrmeyerEigenval m j).prod *
        (shiftedLegendreRodrigues j).eval x := by
  induction l generalizing x with
  | nil => simp
  | cons m ns ih =>
    rw [bernsteinCompOp_cons]
    have hfun :
        bernsteinCompOp ns (shiftedLegendreRodrigues j).eval =
          (ns.map fun k ↦ bernsteinDurrmeyerEigenval k j).prod •
            (shiftedLegendreRodrigues j).eval := by
      ext y; simp [ih y]
    rw [hfun, bernsteinDurrmeyer_smul, bernsteinDurrmeyer_shiftedLegendreRodrigues]
    simp only [List.map_cons, List.prod_cons]
    ring

/-- Equivalence between agreement of $\sum_{k=0}^n c_k M_k$ with
$M_{n_r} \circ \cdots \circ M_{n_1}$ on the shifted Legendre eigenfunctions $Q_0, \dots, Q_n$ and
the linear system `IsCompCoeffSolution ns n c`. -/
theorem sum_bernsteinDurrmeyer_shiftedLegendre_eq_iff_isCompCoeffSolution {r : ℕ}
    (ns : Fin r → ℕ) (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (∀ j : Fin (n + 1), ∀ x : ℝ,
        (∑ k : Fin (n + 1),
          c k * bernsteinDurrmeyer (k : ℕ) (shiftedLegendreRodrigues j).eval x) =
          bernsteinCompOpTuple ns (shiftedLegendreRodrigues j).eval x) ↔
      IsCompCoeffSolution ns n c := by
  rw [isCompCoeffSolution_iff_list, isCompCoeffSolutionList_iff]
  refine forall_congr' fun j ↦ ?_
  constructor
  · intro hj
    have hex : ∃ x : ℝ, (shiftedLegendreRodrigues (j : ℕ)).eval x ≠ 0 := by
      by_contra! hall
      exact shiftedLegendreRodrigues_ne_zero (j : ℕ)
        (Polynomial.funext fun x ↦ by simp [hall x])
    obtain ⟨x, hx⟩ := hex
    have h1 := hj x
    simp_rw [bernsteinDurrmeyer_shiftedLegendreRodrigues, bernsteinCompOpTuple_apply,
      compOp_shiftedLegendreRodrigues, ← mul_assoc, ← Finset.sum_mul,
      bernsteinDurrmeyerEigenval_apply] at h1
    exact (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans (mul_right_cancel₀ hx h1)
  · intro hj x
    simp_rw [bernsteinDurrmeyer_shiftedLegendreRodrigues, bernsteinCompOpTuple_apply,
      compOp_shiftedLegendreRodrigues, ← mul_assoc, ← Finset.sum_mul,
      bernsteinDurrmeyerEigenval_apply]
    rw [(Finset.sum_congr rfl fun k _ ↦ mul_comm (c k) _).trans hj]

/-- List-indexed composition kernel identity: for any nonempty list $l$ of operator degrees,
`bernsteinMinDeg l ≤ n`, and solution $c$ of `IsCompCoeffSolutionList l n c`,
$K_l(x, y) = \sum_{k=0}^n c_k K_k(x, y)$. -/
theorem bernsteinCompKernel_eq_sum_bernsteinDurrmeyerKernel {l : List ℕ} (hl : l ≠ []) {n : ℕ}
    (hn : bernsteinMinDeg l ≤ n) {c : Fin (n + 1) → ℝ} (hc : IsCompCoeffSolutionList l n c)
    (x y : ℝ) :
    bernsteinCompKernel l x y =
      ∑ k : Fin (n + 1), c k * bernsteinDurrmeyerKernel (k : ℕ) x y := by
  rw [bernsteinCompKernel_eq_sum_shiftedLegendreRodrigues hl x y]
  have hext :
      ∑ j ∈ Finset.range (bernsteinMinDeg l + 1),
        (l.map fun m ↦ bernsteinDurrmeyerEigenval m j).prod *
          (shiftedLegendreRodrigues j).eval x * (shiftedLegendreRodrigues j).eval y =
        ∑ j : Fin (n + 1),
          (l.map fun m ↦ bernsteinDurrmeyerEigenval m (j : ℕ)).prod *
            (shiftedLegendreRodrigues (j : ℕ)).eval x *
            (shiftedLegendreRodrigues (j : ℕ)).eval y := by
    rw [Fin.sum_univ_eq_sum_range
      (fun j ↦ (l.map fun m ↦ bernsteinDurrmeyerEigenval m j).prod *
        (shiftedLegendreRodrigues j).eval x * (shiftedLegendreRodrigues j).eval y) (n + 1)]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun j _ hjnot ↦ ?_
    obtain ⟨m, hm_mem, hm_eq⟩ := exists_mem_eq_bernsteinMinDeg hl
    have hmj : m < j := by
      simp only [Finset.mem_range, not_lt] at hjnot
      omega
    have h0 : (l.map fun k ↦ bernsteinDurrmeyerEigenval k j).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨m, hm_mem, bernsteinDurrmeyerEigenval_of_lt hmj⟩)
    rw [h0, zero_mul, zero_mul]
  rw [hext]
  have hrhs :
      ∑ k : Fin (n + 1), c k * bernsteinDurrmeyerKernel (k : ℕ) x y =
        ∑ j : Fin (n + 1),
          (∑ k : Fin (n + 1), bernsteinDurrmeyerEigenval (k : ℕ) (j : ℕ) * c k) *
            (shiftedLegendreRodrigues (j : ℕ)).eval x *
            (shiftedLegendreRodrigues (j : ℕ)).eval y := by
    have hterm (k : Fin (n + 1)) :
        c k * bernsteinDurrmeyerKernel (k : ℕ) x y =
          ∑ j : Fin (n + 1),
            (bernsteinDurrmeyerEigenval (k : ℕ) (j : ℕ) * c k) *
              (shiftedLegendreRodrigues (j : ℕ)).eval x *
              (shiftedLegendreRodrigues (j : ℕ)).eval y := by
      rw [bernsteinDurrmeyerKernel_eq_sum_shiftedLegendreRodrigues (k : ℕ) x y, Finset.mul_sum,
        Fin.sum_univ_eq_sum_range
          (fun j ↦ (bernsteinDurrmeyerEigenval (k : ℕ) j * c k) *
            (shiftedLegendreRodrigues j).eval x *
            (shiftedLegendreRodrigues j).eval y) (n + 1)]
      symm
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)))
        fun j _ hjnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun j _ ↦ by ring)
      have hkj : (k : ℕ) < j := by
        simp only [Finset.mem_range, not_lt] at hjnot
        omega
      rw [bernsteinDurrmeyerEigenval_of_lt hkj, zero_mul, zero_mul, zero_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcj := (isCompCoeffSolutionList_iff l n c).mp hc j
  have hprod :
      (l.map fun m ↦ bernsteinDurrmeyerEigenval m (j : ℕ)).prod =
        (l.map fun m ↦
          (m.descFactorial (j : ℕ) : ℝ) /
            ((m + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)).prod := by
    congr 2; ext m; exact bernsteinDurrmeyerEigenval_apply m (j : ℕ)
  have hsum_eq :
      ∑ k : Fin (n + 1), bernsteinDurrmeyerEigenval (k : ℕ) (j : ℕ) * c k =
        (l.map fun m ↦ bernsteinDurrmeyerEigenval m (j : ℕ)).prod := by
    rw [hprod]
    simpa only [bernsteinDurrmeyerEigenval_apply] using hcj
  rw [hsum_eq]

/-- List-indexed Bernstein-basis expansion of the composed kernel $K_l(x, y)$ at
$n = \text{bernsteinMinDeg } l$. -/
theorem bernsteinCompKernel_eq_sum_bernsteinPolynomial {l : List ℕ} (hl : l ≠ [])
    {c : Fin (bernsteinMinDeg l + 1) → ℝ}
    (hc : IsCompCoeffSolutionList l (bernsteinMinDeg l) c) (x y : ℝ) :
    bernsteinCompKernel l x y =
      ∑ k : Fin (bernsteinMinDeg l + 1), c k * (((k : ℕ) : ℝ) + 1) *
        ∑ ℓ ∈ Finset.range ((k : ℕ) + 1),
          (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval x *
            (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval y := by
  rw [bernsteinCompKernel_eq_sum_bernsteinDurrmeyerKernel hl le_rfl hc x y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernsteinDurrmeyerKernel_apply, mul_assoc]

/-- List-indexed pointwise integral representation of $(M_{n_r} \circ \cdots \circ M_{n_1}) f(x)$
via the Bernstein-basis kernel expansion. -/
theorem bernsteinCompOp_eq_integral_sum_bernsteinPolynomial {l : List ℕ} (hl : l ≠ [])
    {c : Fin (bernsteinMinDeg l + 1) → ℝ}
    (hc : IsCompCoeffSolutionList l (bernsteinMinDeg l) c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinCompOp l f x =
      ∫ y in Set.Icc (0 : ℝ) 1,
        f y * (∑ k : Fin (bernsteinMinDeg l + 1), c k * (((k : ℕ) : ℝ) + 1) *
          ∑ ℓ ∈ Finset.range ((k : ℕ) + 1),
            (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval x *
              (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval y) := by
  rw [bernsteinCompOp_eq_integral hl hf x]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [bernsteinCompKernel_eq_sum_bernsteinPolynomial hl hc x y]

/-- List-indexed pointwise operator expansion
$(M_{n_r} \circ \cdots \circ M_{n_1}) f(x) = \sum_{k=0}^n c_k (M_k f)(x)$ for $f \in L^1([0, 1])$.
-/
theorem bernsteinCompOp_eq_sum_bernsteinDurrmeyer {l : List ℕ} (hl : l ≠ []) {n : ℕ}
    (hn : bernsteinMinDeg l ≤ n) {c : Fin (n + 1) → ℝ} (hc : IsCompCoeffSolutionList l n c)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinCompOp l f x = ∑ k : Fin (n + 1), c k * bernsteinDurrmeyer (k : ℕ) f x := by
  rw [bernsteinCompOp_eq_integral hl hf x,
    ← integral_mul_sum_bernsteinPolynomial_eq_sum_bernsteinDurrmeyer c hf x]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [bernsteinCompKernel_eq_sum_bernsteinDurrmeyerKernel hl hn hc x y]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernsteinDurrmeyerKernel_apply, mul_assoc]

private lemma lp_coeFn_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (∑ k ∈ s, g k : Lp ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ ∑ k ∈ s, g k x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 1 (volume.restrict (Set.Icc (0 : ℝ) 1))
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    filter_upwards [Lp.coeFn_add (g a) (∑ k ∈ s, g k), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2, Finset.sum_insert has]

/-- List-indexed Banach-algebra operator expansion on $L^1([0, 1])$. -/
theorem bernsteinCompCLM_eq_sum_bernsteinDurrmeyerCLM {l : List ℕ} (hl : l ≠ []) {n : ℕ}
    (hn : bernsteinMinDeg l ≤ n) {c : Fin (n + 1) → ℝ} (hc : IsCompCoeffSolutionList l n c) :
    bernsteinCompCLM l = ∑ k : Fin (n + 1), c k • bernsteinDurrmeyerCLM (k : ℕ) := by
  ext1 f
  rw [Lp.ext_iff, sum_apply]
  have hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := L1.integrable_coeFn f
  have hsum_ae :
      (∑ k : Fin (n + 1), (c k • bernsteinDurrmeyerCLM (k : ℕ)) f) =ᵐ[
        volume.restrict (Set.Icc (0 : ℝ) 1)]
        fun x ↦ ∑ k : Fin (n + 1), c k * bernsteinDurrmeyer (k : ℕ) f x := by
    have hall : ∀ k : Fin (n + 1),
        (c k • bernsteinDurrmeyerCLM (k : ℕ)) f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
          fun x ↦ c k * bernsteinDurrmeyer (k : ℕ) f x := fun k ↦ by
      simp only [smul_apply]
      filter_upwards [Lp.coeFn_smul (c k) (bernsteinDurrmeyerCLM (k : ℕ) f),
        coeFn_bernsteinDurrmeyerCLM (k : ℕ) f] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    filter_upwards [lp_coeFn_finset_sum (Finset.univ : Finset (Fin (n + 1)))
      (fun k ↦ (c k • bernsteinDurrmeyerCLM (k : ℕ)) f),
      Filter.eventually_all.mpr hall] with x hx_sum hx_all
    rw [hx_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hx_all k
  filter_upwards [coeFn_bernsteinCompCLM l f, hsum_ae] with x hx1 hx2
  rw [hx1, hx2, bernsteinCompOp_eq_sum_bernsteinDurrmeyer hl hn hc hf_int x]

/-- Tuple-indexed Bernstein-basis kernel representation: for $1 \le r$, `ns : Fin r → ℕ`,
$n = \min_i n_i$, and the unique solution $c$ of `IsCompCoeffSolution ns n c`,
$K_{n_r, \dots, n_1}(x, y) =
\sum_{k=0}^n c_k (k + 1) \sum_{\ell=0}^k p_{k,\ell}(x) p_{k,\ell}(y)$. -/
theorem bernsteinCompKernelTuple_eq_sum_bernsteinPolynomial {r : ℕ} (hr : 1 ≤ r)
    (ns : Fin r → ℕ)
    {c : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1) → ℝ}
    (hc : IsCompCoeffSolution ns
      (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns) c) (x y : ℝ) :
    bernsteinCompKernelTuple ns x y =
      ∑ k : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1),
        c k * (((k : ℕ) : ℝ) + 1) *
          ∑ ℓ ∈ Finset.range ((k : ℕ) + 1),
            (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval x *
              (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval y := by
  have hn : bernsteinMinDeg (bernsteinCompList ns) ≤
      Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns :=
    (bernsteinMinDeg_bernsteinCompList hr ns).le
  rw [bernsteinCompKernelTuple_apply,
    bernsteinCompKernel_eq_sum_bernsteinDurrmeyerKernel (bernsteinCompList_ne_nil hr ns) hn
      ((isCompCoeffSolution_iff_list ns _ c).mp hc) x y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernsteinDurrmeyerKernel_apply, mul_assoc]

/-- Tuple-indexed kernel representation in terms of `bernsteinDurrmeyerKernel`. -/
theorem bernsteinCompKernelTuple_eq_sum_bernsteinDurrmeyerKernel {r : ℕ} (hr : 1 ≤ r)
    (ns : Fin r → ℕ)
    {c : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1) → ℝ}
    (hc : IsCompCoeffSolution ns
      (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns) c) (x y : ℝ) :
    bernsteinCompKernelTuple ns x y =
      ∑ k : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1),
        c k * bernsteinDurrmeyerKernel (k : ℕ) x y := by
  rw [bernsteinCompKernelTuple_apply]
  exact bernsteinCompKernel_eq_sum_bernsteinDurrmeyerKernel (bernsteinCompList_ne_nil hr ns)
    (bernsteinMinDeg_bernsteinCompList hr ns).le ((isCompCoeffSolution_iff_list ns _ c).mp hc) x y

/-- Closed-form Bernstein-basis kernel expansion of `bernsteinCompKernelTuple ns` using
`bernsteinCompCoeffs`. -/
theorem bernsteinCompKernelTuple_eq_sum_bernsteinCompCoeffs {r : ℕ} (hr : 1 ≤ r)
    (ns : Fin r → ℕ) (x y : ℝ) :
    let n := Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns
    bernsteinCompKernelTuple ns x y =
      ∑ k : Fin (n + 1),
        bernsteinCompCoeffs ns n k * (((k : ℕ) : ℝ) + 1) *
          ∑ ℓ ∈ Finset.range ((k : ℕ) + 1),
            (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval x *
              (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval y :=
  bernsteinCompKernelTuple_eq_sum_bernsteinPolynomial hr ns (bernsteinCompCoeffs_spec ns _) x y

/-- Tuple-indexed pointwise integral-operator identity for $M_{n_r} \circ \cdots \circ M_{n_1}$
on $L^1([0, 1])$. -/
theorem bernsteinCompOpTuple_eq_integral_sum_bernsteinPolynomial {r : ℕ} (hr : 1 ≤ r)
    (ns : Fin r → ℕ)
    {c : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1) → ℝ}
    (hc : IsCompCoeffSolution ns
      (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns) c)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinCompOpTuple ns f x =
      ∫ y in Set.Icc (0 : ℝ) 1,
        f y * (∑ k : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1),
          c k * (((k : ℕ) : ℝ) + 1) *
            ∑ ℓ ∈ Finset.range ((k : ℕ) + 1),
              (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval x *
                (bernsteinPolynomial ℝ (k : ℕ) ℓ).eval y) := by
  rw [bernsteinCompOpTuple_apply,
    bernsteinCompOp_eq_integral (bernsteinCompList_ne_nil hr ns) hf x]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
  rw [← bernsteinCompKernelTuple_apply,
    bernsteinCompKernelTuple_eq_sum_bernsteinPolynomial hr ns hc x y]

/-- Tuple-indexed pointwise linear-combination identity
$(M_{n_r} \circ \cdots \circ M_{n_1}) f(x) = \sum_{k=0}^n c_k (M_k f)(x)$ for $f \in L^1([0, 1])$.
-/
theorem bernsteinCompOpTuple_eq_sum_bernsteinDurrmeyer {r : ℕ} (hr : 1 ≤ r)
    (ns : Fin r → ℕ)
    {c : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1) → ℝ}
    (hc : IsCompCoeffSolution ns
      (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns) c)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    bernsteinCompOpTuple ns f x =
      ∑ k : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1),
        c k * bernsteinDurrmeyer (k : ℕ) f x := by
  rw [bernsteinCompOpTuple_eq_integral_sum_bernsteinPolynomial hr ns hc hf x,
    integral_mul_sum_bernsteinPolynomial_eq_sum_bernsteinDurrmeyer c hf x]

/-- Closed-form pointwise linear-combination identity for `bernsteinCompOpTuple ns` using
`bernsteinCompCoeffs`. -/
theorem bernsteinCompOpTuple_eq_sum_bernsteinCompCoeffs {r : ℕ} (hr : 1 ≤ r)
    (ns : Fin r → ℕ) {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    let n := Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns
    bernsteinCompOpTuple ns f x =
      ∑ k : Fin (n + 1), bernsteinCompCoeffs ns n k * bernsteinDurrmeyer (k : ℕ) f x :=
  bernsteinCompOpTuple_eq_sum_bernsteinDurrmeyer hr ns (bernsteinCompCoeffs_spec ns _) hf x

/-- Tuple-indexed Banach-algebra linear-combination identity on $L^1([0, 1])$:
$M_{n_r} \circ \cdots \circ M_{n_1} = \sum_{k=0}^n c_k M_k$. -/
theorem bernsteinCompCLMTuple_eq_sum_bernsteinDurrmeyerCLM {r : ℕ} (hr : 1 ≤ r)
    (ns : Fin r → ℕ)
    {c : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1) → ℝ}
    (hc : IsCompCoeffSolution ns
      (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns) c) :
    bernsteinCompCLMTuple ns =
      ∑ k : Fin (Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns + 1),
        c k • bernsteinDurrmeyerCLM (k : ℕ) := by
  rw [bernsteinCompCLMTuple_def]
  exact bernsteinCompCLM_eq_sum_bernsteinDurrmeyerCLM (bernsteinCompList_ne_nil hr ns)
    (bernsteinMinDeg_bernsteinCompList hr ns).le ((isCompCoeffSolution_iff_list ns _ c).mp hc)

/-- Closed-form Banach-algebra linear-combination identity for `bernsteinCompCLMTuple ns` using
`bernsteinCompCoeffs`. -/
theorem bernsteinCompCLMTuple_eq_sum_bernsteinCompCoeffs {r : ℕ} (hr : 1 ≤ r) (ns : Fin r → ℕ) :
    let n := Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ ns
    bernsteinCompCLMTuple ns =
      ∑ k : Fin (n + 1), bernsteinCompCoeffs ns n k • bernsteinDurrmeyerCLM (k : ℕ) :=
  bernsteinCompCLMTuple_eq_sum_bernsteinDurrmeyerCLM hr ns (bernsteinCompCoeffs_spec ns _)

/-! ### Iterates $M_n^r$ of Bernstein–Durrmeyer Operators (Corollary 8, lines 583–594) -/

/-- Right-hand side vector $\bigl((n^{\underline{j}} /
(n + j + 1)^{\underline{j}})^r\bigr)_{j = 0, \dots, n}$ for the $r$-th iterate $M_n^r$. -/
def bernsteinIterateRHS (r n : ℕ) (j : Fin (n + 1)) : ℝ :=
  ((n.descFactorial (j : ℕ) : ℝ) / ((n + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) ^ r

/-- Unapplied unfolding of `bernsteinIterateRHS`. -/
theorem bernsteinIterateRHS_def (r n : ℕ) :
    bernsteinIterateRHS r n = fun (j : Fin (n + 1)) ↦
      ((n.descFactorial (j : ℕ) : ℝ) /
        ((n + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) ^ r := by rfl

/-- Coordinatewise evaluation of `bernsteinIterateRHS`. -/
@[simp, grind =]
theorem bernsteinIterateRHS_apply (r n : ℕ) (j : Fin (n + 1)) :
    bernsteinIterateRHS r n j =
      ((n.descFactorial (j : ℕ) : ℝ) /
        ((n + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) ^ r := by rfl

/-- Predicate stating that $c = (c_0, \dots, c_n)$ solves the iterate linear system
$\sum_{k=0}^n \frac{k^{\underline{j}}}{(k + j + 1)^{\underline{j}}} c_k =
\bigl(\frac{n^{\underline{j}}}{(n + j + 1)^{\underline{j}}}\bigr)^r$ for $j = 0, \dots, n$. -/
def IsIterateCoeffSolution (r n : ℕ) (c : Fin (n + 1) → ℝ) : Prop :=
  ∀ j : Fin (n + 1),
    ∑ k : Fin (n + 1),
      (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
        (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
      ((n.descFactorial (j : ℕ) : ℝ) / ((n + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) ^ r

/-- Unapplied unfolding of `IsIterateCoeffSolution`. -/
theorem isIterateCoeffSolution_def (r n : ℕ) :
    IsIterateCoeffSolution r n = fun c ↦
      ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1),
          (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
            (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
          ((n.descFactorial (j : ℕ) : ℝ) /
            ((n + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) ^ r := by rfl

/-- Characterization of `IsIterateCoeffSolution`. -/
@[simp, grind =]
theorem isIterateCoeffSolution_iff (r n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsIterateCoeffSolution r n c ↔
      ∀ j : Fin (n + 1),
        ∑ k : Fin (n + 1),
          (((k : ℕ).descFactorial (j : ℕ) : ℝ) /
            (((k : ℕ) + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) * c k =
          ((n.descFactorial (j : ℕ) : ℝ) /
            ((n + (j : ℕ) + 1).descFactorial (j : ℕ) : ℝ)) ^ r := Iff.rfl

/-- Matrix-vector form $A_n c = \mathrm{rhs}$ of `IsIterateCoeffSolution`. -/
theorem isIterateCoeffSolution_iff_mulVec (r n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsIterateCoeffSolution r n c ↔ bernsteinEigenMatrix n *ᵥ c = bernsteinIterateRHS r n := by
  rw [isIterateCoeffSolution_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Matrix.mulVec, dotProduct, bernsteinEigenMatrix_apply, bernsteinIterateRHS_apply]

/-- Equivalence between `IsIterateCoeffSolution r n` and
`IsCompCoeffSolutionList (List.replicate r n) n`. -/
theorem isIterateCoeffSolution_iff_list (r n : ℕ) (c : Fin (n + 1) → ℝ) :
    IsIterateCoeffSolution r n c ↔ IsCompCoeffSolutionList (List.replicate r n) n c := by
  rw [isIterateCoeffSolution_iff, isCompCoeffSolutionList_iff]
  refine forall_congr' fun j ↦ ?_
  simp [List.map_replicate, List.prod_replicate]

/-- Explicit coefficient vector $A_n^{-1} \mathrm{rhs}$ for the $r$-th iterate $M_n^r$. -/
def bernsteinIterateCoeffs (r n : ℕ) : Fin (n + 1) → ℝ :=
  bernsteinEigenInvMatrix n *ᵥ bernsteinIterateRHS r n

/-- Unapplied unfolding of `bernsteinIterateCoeffs`. -/
theorem bernsteinIterateCoeffs_def (r n : ℕ) :
    bernsteinIterateCoeffs r n = bernsteinEigenInvMatrix n *ᵥ bernsteinIterateRHS r n := by rfl

/-- Coordinatewise evaluation of `bernsteinIterateCoeffs`. -/
@[simp, grind =]
theorem bernsteinIterateCoeffs_apply (r n : ℕ) (k : Fin (n + 1)) :
    bernsteinIterateCoeffs r n k = (bernsteinEigenInvMatrix n *ᵥ bernsteinIterateRHS r n) k := by
  rfl

/-- `bernsteinIterateCoeffs r n` solves `IsIterateCoeffSolution r n`. -/
theorem bernsteinIterateCoeffs_spec (r n : ℕ) :
    IsIterateCoeffSolution r n (bernsteinIterateCoeffs r n) := by
  rw [isIterateCoeffSolution_iff_mulVec, bernsteinIterateCoeffs_def, Matrix.mulVec_mulVec,
    bernsteinEigenMatrix_mul_invMatrix, Matrix.one_mulVec]

/-- Uniqueness: any solution of `IsIterateCoeffSolution r n` equals `bernsteinIterateCoeffs r n`.
-/
theorem eq_bernsteinIterateCoeffs {r n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsIterateCoeffSolution r n c) :
    c = bernsteinIterateCoeffs r n := by
  rw [isIterateCoeffSolution_iff_mulVec] at hc
  rw [bernsteinIterateCoeffs_def, ← hc, Matrix.mulVec_mulVec,
    bernsteinEigenInvMatrix_mul_eigenMatrix, Matrix.one_mulVec]

/-- Unique solvability of the iterate linear system for all $r, n \in \mathbb{N}$. -/
theorem existsUnique_iterateCoeffSolution (r n : ℕ) :
    ∃! c : Fin (n + 1) → ℝ, IsIterateCoeffSolution r n c :=
  ⟨bernsteinIterateCoeffs r n, bernsteinIterateCoeffs_spec r n, fun _ hc ↦
    eq_bernsteinIterateCoeffs hc⟩

/-- Operator-power expansion $M_n^r = \sum_{k=0}^n c_k M_k$ in the Banach algebra of bounded
linear operators on $L^1([0, 1])$ for $1 \le r$ and any solution $c$ of
`IsIterateCoeffSolution r n c`. -/
theorem bernsteinDurrmeyerCLM_pow_eq_sum_of_isSolution {r n : ℕ} (hr : 1 ≤ r)
    {c : Fin (n + 1) → ℝ} (hc : IsIterateCoeffSolution r n c) :
    (bernsteinDurrmeyerCLM n) ^ r = ∑ k : Fin (n + 1), c k • bernsteinDurrmeyerCLM (k : ℕ) := by
  have hne : List.replicate r n ≠ [] := by
    intro h
    have := congr_arg List.length h
    simp at this
    omega
  rw [← bernsteinCompCLM_replicate r n]
  exact bernsteinCompCLM_eq_sum_bernsteinDurrmeyerCLM hne (bernsteinMinDeg_replicate hr n).le
    ((isIterateCoeffSolution_iff_list r n c).mp hc)

/-- Closed-form Banach-algebra operator-power identity $M_n^r = \sum_{k=0}^n c_k M_k$ on
$L^1([0, 1])$ for $1 \le r$. -/
theorem bernsteinDurrmeyerCLM_pow_eq_sum {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (bernsteinDurrmeyerCLM n) ^ r =
      ∑ k : Fin (n + 1), bernsteinIterateCoeffs r n k • bernsteinDurrmeyerCLM (k : ℕ) :=
  bernsteinDurrmeyerCLM_pow_eq_sum_of_isSolution hr (bernsteinIterateCoeffs_spec r n)

/-- Combined existence, uniqueness, and operator-power expansion of $M_n^r$ for $1 \le r$. -/
theorem existsUnique_iterateCoeffSolution_and_pow_eq_sum {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    ∃! c : Fin (n + 1) → ℝ,
      IsIterateCoeffSolution r n c ∧
        (bernsteinDurrmeyerCLM n) ^ r =
          ∑ k : Fin (n + 1), c k • bernsteinDurrmeyerCLM (k : ℕ) :=
  ⟨bernsteinIterateCoeffs r n,
    ⟨bernsteinIterateCoeffs_spec r n, bernsteinDurrmeyerCLM_pow_eq_sum hr n⟩,
    fun _ hc ↦ eq_bernsteinIterateCoeffs hc.1⟩

/-- Pointwise iterate expansion $(M_n^r f)(x) = \sum_{k=0}^n c_k (M_k f)(x)$ for $1 \le r$,
$f \in L^1([0, 1])$, and any solution $c$ of `IsIterateCoeffSolution r n c`. -/
theorem bernsteinDurrmeyer_iterate_eq_sum_of_isSolution {r n : ℕ} (hr : 1 ≤ r)
    {c : Fin (n + 1) → ℝ} (hc : IsIterateCoeffSolution r n c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    (bernsteinDurrmeyer n)^[r] f x = ∑ k : Fin (n + 1), c k * bernsteinDurrmeyer (k : ℕ) f x := by
  have hne : List.replicate r n ≠ [] := by
    intro h
    have := congr_arg List.length h
    simp at this
    omega
  rw [← bernsteinCompOp_replicate r n f]
  exact bernsteinCompOp_eq_sum_bernsteinDurrmeyer hne (bernsteinMinDeg_replicate hr n).le
    ((isIterateCoeffSolution_iff_list r n c).mp hc) hf x

/-- Closed-form pointwise iterate expansion $(M_n^r f)(x) = \sum_{k=0}^n c_k (M_k f)(x)$ for
$1 \le r$ and $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_iterate_eq_sum {r : ℕ} (hr : 1 ≤ r) (n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    (bernsteinDurrmeyer n)^[r] f x =
      ∑ k : Fin (n + 1), bernsteinIterateCoeffs r n k * bernsteinDurrmeyer (k : ℕ) f x :=
  bernsteinDurrmeyer_iterate_eq_sum_of_isSolution hr (bernsteinIterateCoeffs_spec r n) hf x

/-! ### Concrete Evaluation at $n = 1, r = 2$: $M_1^2 = \frac{2}{3} M_0 + \frac{1}{3} M_1$ -/

/-- Zeroth iterate coefficient $c_0 = 2 / 3$ for $M_1^2$. -/
theorem bernsteinIterateCoeffs_two_one_zero :
    bernsteinIterateCoeffs 2 1 0 = 2 / 3 := by
  rw [bernsteinIterateCoeffs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [bernsteinEigenInvMatrix_apply, bernsteinIterateRHS_apply, Fin.val_zero, Fin.val_one]
  norm_num

/-- First iterate coefficient $c_1 = 1 / 3$ for $M_1^2$. -/
theorem bernsteinIterateCoeffs_two_one_one :
    bernsteinIterateCoeffs 2 1 1 = 1 / 3 := by
  rw [bernsteinIterateCoeffs_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [bernsteinEigenInvMatrix_apply, bernsteinIterateRHS_apply, Fin.val_zero, Fin.val_one]
  norm_num

/-- Concrete Banach-algebra iterate decomposition $M_1^2 = \frac{2}{3} M_0 + \frac{1}{3} M_1$ on
$L^1([0, 1])$. -/
theorem bernsteinDurrmeyerCLM_one_sq :
    (bernsteinDurrmeyerCLM 1) ^ 2 =
      (2 / 3 : ℝ) • bernsteinDurrmeyerCLM 0 + (1 / 3 : ℝ) • bernsteinDurrmeyerCLM 1 := by
  rw [bernsteinDurrmeyerCLM_pow_eq_sum (by omega : 1 ≤ 2) 1, Fin.sum_univ_two,
    bernsteinIterateCoeffs_two_one_zero, bernsteinIterateCoeffs_two_one_one]
  rfl

/-- Concrete pointwise iterate decomposition
$(M_1^2 f)(x) = \frac{2}{3} (M_0 f)(x) + \frac{1}{3} (M_1 f)(x)$ for $f \in L^1([0, 1])$. -/
theorem bernsteinDurrmeyer_one_iterate_two {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume) (x : ℝ) :
    (bernsteinDurrmeyer 1)^[2] f x =
      (2 / 3 : ℝ) * bernsteinDurrmeyer 0 f x + (1 / 3 : ℝ) * bernsteinDurrmeyer 1 f x := by
  rw [bernsteinDurrmeyer_iterate_eq_sum (by omega : 1 ≤ 2) 1 hf x, Fin.sum_univ_two,
    bernsteinIterateCoeffs_two_one_zero, bernsteinIterateCoeffs_two_one_one]
  rfl

end Papers.arxiv_2506_23579
