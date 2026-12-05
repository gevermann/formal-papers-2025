module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghwa Kim, Jaewook Lee, Chulhee Yun,
   "Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate
   Descent", arXiv:2505.23152, https://arxiv.org/abs/2505.23152. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23152.Diagonalizability
public import Papers.arxiv_2505_23152.Operators
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Stronger RCD Lower Bound on Permutation-Invariant Hessians and Strict Asymptotic Gap

Formalizes Theorem 3 (`thm:rcdlbpi`), the invariant subspace and block-diagonal spectral analysis
in Appendix B.3 (`secb.tex:1362-1596`), the function-value corollary (`sec3.tex:126-133`), and the
strict asymptotic separation between RCD and the RPCD threshold (`sec3.tex:121-123`) of
`arXiv:2505.23152` under standard Lean axioms.

## Main declarations

- `rcdOp_piMatrix_one`, `rcdOp_piMatrix_onesMat`, `rcdMat2x2`, `rcdOp_piMatrix_span`,
  `rcdOp_pow_one_piMatrix`: invariance of $\mathrm{span}\{I, \mathbf{1}\mathbf{1}^\top\}$ under
  $\mathcal{M}_{A_n}^{\mathrm{RCD}}$ and its $2 \times 2$ coordinate matrix.
- `rcdMat2x2Printed`, `rcdMat2x2Printed_spectral_invariants`, `rcdMat2x2_printed_ne_actual`:
  erratum witness for the transposed $2 \times 2$ matrix printed in `secb.tex:1385`.
- `rcdMat2x2_nonneg`, `rcdAlpha_ge_pow`, `rcdBeta_nonneg`, `rcdMat2x2_two_pow_mulVec`,
  `rcdExpNormSq_piMatrix_two`, `mat2x2DomEig`, `rcdMat2x2_domEig_spec`, `rcdExpNormSq_piMatrix_ge`:
  spectral analysis, $n = 2$ dynamics, and finite-step lower bound for $k = n$.
- `rcdBlockMat2x2`, `IsBlockDiag`, `blockSpanMat`, `rcdOp_blockPiMatrix_isBlockDiag`,
  `rcdOp_blockPiMatrix_blocks`, `rcdOp_blockPiMatrix_blockSpanMat`, `rcdOp_pow_one_blockPiMatrix`,
  `rcdBlockMat2x2_domEig_spec`, `rcdExpNormSq_blockPiMatrix_ge`: block-diagonal reduction for
  $2 \le k \le n$ and finite-step lower bound.
- `rcd_strong_lower_bound`, `rcd_strong_lower_bound_quadObj`, `strict_gap_rcd_vs_rpcd_per_step`,
  `strict_gap_rcd_vs_rpcd_threshold`: Theorem 3 (`thm:rcdlbpi`) and strict asymptotic separation.

## Formalization Notes

Appendix B.3 (`secb.tex:1385`) prints the transpose of the basis-coordinate matrix of
$\mathcal{M}_{A_n}^{\mathrm{RCD}}|_{\mathrm{span}\{I, \mathbf{1}\mathbf{1}^\top\}}$ (propagated
to `secb.tex:1430-1445` and `secb.tex:1531`). `rcdMat2x2_printed_ne_actual` refutes the printed
formula on `piMatrix 3 (1 / 3)`, while `rcdMat2x2Printed_spectral_invariants` confirms identical
characteristic polynomial and eigenvalues, leaving `thm:rcdlbpi` unaffected.
-/

open scoped Matrix InnerProductSpace BigOperators

namespace Papers.arxiv_2505_23152

public section

/-! ### Invariant two-dimensional subspace `span{I, 1 1ᵀ}` (`secb.tex:1378-1427`) -/

private theorem rcdOp_eq_sub_add_diagPart {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnitDiag A) (hsym : A.IsHermitian) (X : Matrix (Fin n) (Fin n) ℝ) :
    rcdOp A X = X - (n : ℝ)⁻¹ • (A * X) - (n : ℝ)⁻¹ • (X * A) +
      (n : ℝ)⁻¹ • (A * diagPart X * A) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hAT : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym.eq
  rw [rcdOp_eq_of_isUnitDiag hA X]; ext r c
  simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hAT,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc]
  field_simp [hn]; ring

private theorem piMatrix_isHermitian (n : ℕ) (σ : ℝ) : (piMatrix n σ).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, piMatrix_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem piMatrix_mul_piMatrix (n : ℕ) (σ : ℝ) :
    piMatrix n σ * piMatrix n σ = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) +
      ((1 - σ) * (2 * σ + (n : ℝ) * (1 - σ))) • onesMat n := by
  rw [piMatrix_def]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, onesMat_mul_onesMat]
  ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Image of $I_n$ under $\mathcal{M}_{A_n}^{\mathrm{RCD}}$ (`secb.tex:1380`). -/
theorem rcdOp_piMatrix_one (n : ℕ) (σ : ℝ) :
    rcdOp (piMatrix n σ) 1 =
      (((n : ℝ) - 1 + (1 - σ) ^ 2) / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (((1 - σ) ^ 2 * ((n : ℝ) - 2)) / (n : ℝ)) • onesMat n := by
  by_cases hn : n = 0
  · subst hn; ext r; exact Fin.elim0 r
  · have : NeZero n := ⟨hn⟩
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [rcdOp_one_eq_of_isUnitDiag (piMatrix_isUnitDiag n σ) (piMatrix_isHermitian n σ),
      piMatrix_mul_piMatrix, piMatrix_def]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hnr]; ring

/-- Image of $\mathbf{1}_n \mathbf{1}_n^\top$ under $\mathcal{M}_{A_n}^{\mathrm{RCD}}$
(`secb.tex:1381`). -/
theorem rcdOp_piMatrix_onesMat (n : ℕ) (σ : ℝ) :
    rcdOp (piMatrix n σ) (onesMat n) =
      (σ ^ 2 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ((σ ^ 2 * ((n : ℝ) - 2)) / (n : ℝ)) • onesMat n := by
  by_cases hn : n = 0
  · subst hn; ext r; exact Fin.elim0 r
  · have : NeZero n := ⟨hn⟩
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hdiag : diagPart (onesMat n) = 1 :=
      diagPart_eq_one_of_isUnitDiag ((isUnitDiag_def _).mpr fun _ ↦ onesMat_apply _ _)
    have hAJ : piMatrix n σ * onesMat n = (σ + (n : ℝ) * (1 - σ)) • onesMat n := by
      rw [piMatrix_def]; simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        onesMat_mul_onesMat]
      ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hJA : onesMat n * piMatrix n σ = (σ + (n : ℝ) * (1 - σ)) • onesMat n := by
      rw [piMatrix_def]; simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
        onesMat_mul_onesMat]
      ext r c; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [rcdOp_eq_sub_add_diagPart (piMatrix_isUnitDiag n σ) (piMatrix_isHermitian n σ),
      hdiag, Matrix.mul_one, hAJ, hJA, piMatrix_mul_piMatrix]
    ext r c; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp [hnr]; ring

/-- The $2 \times 2$ matrix representing $\mathcal{M}_{A_n}^{\mathrm{RCD}}$ on
$\mathrm{span}\{I_n, \mathbf{1}_n \mathbf{1}_n^\top\}$ in the basis
$(I_n, \mathbf{1}_n \mathbf{1}_n^\top)$. -/
noncomputable def rcdMat2x2 (n : ℕ) (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (n : ℝ)⁻¹ • Matrix.of ![![(n : ℝ) - 1 + (1 - σ) ^ 2, σ ^ 2],
                           ![(1 - σ) ^ 2 * ((n : ℝ) - 2), σ ^ 2 * ((n : ℝ) - 2)]]

theorem rcdMat2x2_def (n : ℕ) (σ : ℝ) :
    rcdMat2x2 n σ = (n : ℝ)⁻¹ • Matrix.of ![![(n : ℝ) - 1 + (1 - σ) ^ 2, σ ^ 2],
      ![(1 - σ) ^ 2 * ((n : ℝ) - 2), σ ^ 2 * ((n : ℝ) - 2)]] := by rfl

private theorem rcdMat2x2_00 (n : ℕ) (σ : ℝ) :
    rcdMat2x2 n σ 0 0 = (n : ℝ)⁻¹ * ((n : ℝ) - 1 + (1 - σ) ^ 2) := rfl
private theorem rcdMat2x2_01 (n : ℕ) (σ : ℝ) : rcdMat2x2 n σ 0 1 = (n : ℝ)⁻¹ * σ ^ 2 := rfl
private theorem rcdMat2x2_10 (n : ℕ) (σ : ℝ) :
    rcdMat2x2 n σ 1 0 = (n : ℝ)⁻¹ * ((1 - σ) ^ 2 * ((n : ℝ) - 2)) := rfl
private theorem rcdMat2x2_11 (n : ℕ) (σ : ℝ) :
    rcdMat2x2 n σ 1 1 = (n : ℝ)⁻¹ * (σ ^ 2 * ((n : ℝ) - 2)) := rfl

private theorem rcdMat2x2_00_eq {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    rcdMat2x2 n σ 0 0 = 1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rcdMat2x2_00]; field_simp [hnr]

private theorem mat2x2_mulVec_pow_step (M : Matrix (Fin 2) (Fin 2) ℝ) (T : ℕ) :
    M *ᵥ ![(M ^ T *ᵥ ![1, 0]) 0, (M ^ T *ᵥ ![1, 0]) 1] = M ^ (T + 1) *ᵥ ![1, 0] := by
  rw [pow_succ', ← Matrix.mulVec_mulVec]; congr 1; ext i; fin_cases i <;> rfl

/-- Action of $\mathcal{M}_{A_n}^{\mathrm{RCD}}$ on
$\mathrm{span}\{I_n, \mathbf{1}_n \mathbf{1}_n^\top\}$ via `rcdMat2x2 n σ`
(`secb.tex:1391-1401`). -/
theorem rcdOp_piMatrix_span (n : ℕ) (σ a b : ℝ) :
    rcdOp (piMatrix n σ) (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • onesMat n) =
      (rcdMat2x2 n σ *ᵥ ![a, b]) 0 • 1 + (rcdMat2x2 n σ *ᵥ ![a, b]) 1 • onesMat n := by
  rw [map_add, map_smul, map_smul, rcdOp_piMatrix_one, rcdOp_piMatrix_onesMat]; ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    rcdMat2x2_00, rcdMat2x2_01, rcdMat2x2_10, rcdMat2x2_11]
  ring

/-- Iterated action $(\mathcal{M}_{A_n}^{\mathrm{RCD}})^T(I_n)$ via powers of `rcdMat2x2 n σ`
(`secb.tex:1403-1413`). -/
theorem rcdOp_pow_one_piMatrix (n : ℕ) (σ : ℝ) (T : ℕ) :
    (rcdOp (piMatrix n σ) ^ T) 1 =
      (rcdMat2x2 n σ ^ T *ᵥ ![1, 0]) 0 • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (rcdMat2x2 n σ ^ T *ᵥ ![1, 0]) 1 • onesMat n := by
  induction T with
  | zero => simp [Matrix.one_mulVec]
  | succ T ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, rcdOp_piMatrix_span, mat2x2_mulVec_pow_step]

/-- The transposed $2 \times 2$ matrix printed in `secb.tex:1385`. -/
noncomputable def rcdMat2x2Printed (n : ℕ) (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (rcdMat2x2 n σ)ᵀ

theorem rcdMat2x2Printed_def (n : ℕ) (σ : ℝ) : rcdMat2x2Printed n σ = (rcdMat2x2 n σ)ᵀ := by rfl

/-- `rcdMat2x2Printed n σ` shares the trace, determinant, and characteristic polynomial of
`rcdMat2x2 n σ`. -/
theorem rcdMat2x2Printed_spectral_invariants (n : ℕ) (σ : ℝ) :
    (rcdMat2x2Printed n σ).trace = (rcdMat2x2 n σ).trace ∧
      (rcdMat2x2Printed n σ).det = (rcdMat2x2 n σ).det ∧
      (rcdMat2x2Printed n σ).charpoly = (rcdMat2x2 n σ).charpoly :=
  ⟨Matrix.trace_transpose _, Matrix.det_transpose _, Matrix.charpoly_transpose _⟩

/-- Witness to the transpose in `secb.tex:1385`: on the unit-diagonal positive-definite Hessian
`piMatrix 3 (1 / 3)`, multiplying `rcdMat2x2Printed 3 (1 / 3)` by `![1, 0]` yields coefficient
`1 / 27` instead of `4 / 27` on `onesMat 3`. -/
theorem rcdMat2x2_printed_ne_actual :
    (piMatrix 3 (1 / 3)).PosDef ∧ IsUnitDiag (piMatrix 3 (1 / 3)) ∧
      rcdMat2x2Printed 3 (1 / 3) ≠ rcdMat2x2 3 (1 / 3) ∧
      (rcdMat2x2Printed 3 (1 / 3) *ᵥ ![1, 0]) 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (rcdMat2x2Printed 3 (1 / 3) *ᵥ ![1, 0]) 1 • onesMat 3 ≠
          rcdOp (piMatrix 3 (1 / 3)) 1 := by
  refine ⟨piMatrix_posDef (by norm_num) (by norm_num), piMatrix_isUnitDiag 3 (1 / 3), ?_, ?_⟩
  · intro heq
    have h10 := congr_fun (congr_fun heq 1) 0
    rw [rcdMat2x2Printed_def, Matrix.transpose_apply, rcdMat2x2_01, rcdMat2x2_10] at h10
    norm_num at h10
  · intro heq
    rw [rcdOp_piMatrix_one] at heq
    have h01 := congr_fun (congr_fun heq 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte, onesMat_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, rcdMat2x2Printed_def,
      Matrix.transpose_apply, rcdMat2x2_01] at h01
    norm_num at h01

/-! ### Nonnegativity, `n = 2` dynamics, and `2 × 2` spectral analysis (`secb.tex:1428-1499`) -/

theorem rcdMat2x2_nonneg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) (i j : Fin 2) :
    0 ≤ rcdMat2x2 n σ i j := by
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rcdMat2x2_00, rcdMat2x2_01, rcdMat2x2_10, rcdMat2x2_11] <;>
    positivity

private theorem mat2x2_nonneg_pow_mulVec_ge {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (T : ℕ) :
    (M 0 0) ^ T ≤ (M ^ T *ᵥ ![1, 0]) 0 ∧ 0 ≤ (M ^ T *ᵥ ![1, 0]) 1 := by
  induction T with
  | zero => simp [Matrix.one_mulVec]
  | succ T ih =>
    rw [pow_succ' M T, ← Matrix.mulVec_mulVec]
    set v := M ^ T *ᵥ ![1, 0]
    have hv0 : 0 ≤ v 0 := (pow_nonneg (hM 0 0) T).trans ih.1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨by
      calc (M 0 0) ^ (T + 1) = M 0 0 * (M 0 0) ^ T := pow_succ' _ _
        _ ≤ M 0 0 * v 0 := mul_le_mul_of_nonneg_left ih.1 (hM 0 0)
        _ ≤ M 0 0 * v 0 + M 0 1 * v 1 := le_add_of_nonneg_right (mul_nonneg (hM 0 1) ih.2),
      add_nonneg (mul_nonneg (hM 1 0) hv0) (mul_nonneg (hM 1 1) ih.2)⟩

/-- Finite-step lower bound on $\alpha_T = (M_{A_n}^T e_1)_0$ for $n \ge 2$. -/
theorem rcdAlpha_ge_pow {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) (T : ℕ) :
    (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T ≤ (rcdMat2x2 n σ ^ T *ᵥ ![1, 0]) 0 := by
  rw [← rcdMat2x2_00_eq (by omega)]
  exact (mat2x2_nonneg_pow_mulVec_ge (rcdMat2x2_nonneg hn σ) T).1

/-- Nonnegativity of $\beta_T = (M_{A_n}^T e_1)_1$ for $n \ge 2$ (`secb.tex:1423`). -/
theorem rcdBeta_nonneg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) (T : ℕ) :
    0 ≤ (rcdMat2x2 n σ ^ T *ᵥ ![1, 0]) 1 :=
  (mat2x2_nonneg_pow_mulVec_ge (rcdMat2x2_nonneg hn σ) T).2

/-- Exact recurrence for $n = 2$ (`secb.tex:1428-1446`, with upper-triangular `rcdMat2x2 2 σ`). -/
theorem rcdMat2x2_two_pow_mulVec (σ : ℝ) (T : ℕ) :
    rcdMat2x2 2 σ ^ T *ᵥ ![1, 0] = ![((1 + (1 - σ) ^ 2) / 2) ^ T, 0] := by
  induction T with
  | zero => simp [Matrix.one_mulVec]
  | succ T ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]; ext i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, rcdMat2x2_00, Nat.cast_ofNat, mul_zero, add_zero]
      rw [pow_succ']; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rcdMat2x2_10]

/-- Exact expected squared norm for $n = 2$ (`secb.tex:1447-1451`):
$\mathbb{E}[\|x_T\|^2] = \left(\frac{1 + (1 - \sigma)^2}{2}\right)^T \|x_0\|^2$. -/
theorem rcdExpNormSq_piMatrix_two (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    rcdExpNormSq (piMatrix 2 σ) x₀ T = ((1 + (1 - σ) ^ 2) / 2) ^ T * ‖x₀‖ ^ 2 := by
  rw [rcdExpNormSq_eq_dotProduct, rcdOp_pow_one_piMatrix, rcdMat2x2_two_pow_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1; rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq_abs]; simp only [sq]

/-- Dominant real root $(\mathrm{tr}(M) + \sqrt{\mathrm{tr}(M)^2 - 4 \det(M)}) / 2$ of the
characteristic polynomial of a $2 \times 2$ real matrix $M$. -/
noncomputable def mat2x2DomEig (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2

theorem mat2x2DomEig_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    mat2x2DomEig M = (M.trace + Real.sqrt (M.trace ^ 2 - 4 * M.det)) / 2 := by rfl

/-- Evaluation of the $2 \times 2$ characteristic polynomial at $M_{00}$ (`secb.tex:1488-1491`):
$p(M_{00}) = -M_{01} M_{10}$. -/
theorem mat2x2_charpoly_eval_topLeft (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly.eval (M 0 0) = -(M 0 1 * M 1 0) := by
  rw [Matrix.charpoly_fin_two]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

theorem rcdMat2x2_trace {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    (rcdMat2x2 n σ).trace = (((n : ℝ) - 1) * σ ^ 2 - 2 * σ + (n : ℝ)) / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.trace_fin_two, rcdMat2x2_00, rcdMat2x2_11]; field_simp [hnr]; ring

theorem rcdMat2x2_det {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) :
    (rcdMat2x2 n σ).det = σ ^ 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Matrix.det_fin_two, rcdMat2x2_00, rcdMat2x2_01, rcdMat2x2_10, rcdMat2x2_11]
  field_simp [hnr]; ring

private theorem mat2x2_domEig_spec {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (hdet : 0 ≤ M.det) (hgap : M 1 1 < M 0 0) :
    M 0 0 ≤ mat2x2DomEig M ∧ mat2x2DomEig M ∈ spectrum ℝ M ∧
      (∀ μ ∈ spectrum ℝ M, |μ| ≤ mat2x2DomEig M) ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 → M *ᵥ v = mat2x2DomEig M • v → ![1, 0] ⬝ᵥ v ≠ 0) ∧
      Filter.Tendsto (fun T : ℕ ↦ ((M ^ T *ᵥ ![1, 0]) 0) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds (mat2x2DomEig M)) := by
  set a := M 0 0; set b := M 0 1; set c := M 1 0; set d := M 1 1
  have htr : M.trace = a + d := Matrix.trace_fin_two M
  have hdet_eq : M.det = a * d - b * c := Matrix.det_fin_two M
  have hdisc_eq : M.trace ^ 2 - 4 * M.det = (a - d) ^ 2 + 4 * b * c := by rw [htr, hdet_eq]; ring
  have hbc_nn : 0 ≤ b * c := mul_nonneg (hM 0 1) (hM 1 0)
  have hdisc_nn : 0 ≤ M.trace ^ 2 - 4 * M.det := by rw [hdisc_eq]; nlinarith
  set s := Real.sqrt (M.trace ^ 2 - 4 * M.det)
  have hs_sq : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hdisc_nn
  have hs_ge : a - d ≤ s := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ a - d)]
    exact Real.sqrt_le_sqrt (by rw [hdisc_eq]; linarith)
  have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) hs_ge
  have hs_le_tr : s ≤ a + d := by
    rw [← Real.sqrt_sq (add_nonneg (hM 0 0) (hM 1 1))]
    exact Real.sqrt_le_sqrt (by rw [htr]; linarith)
  set lam1 := mat2x2DomEig M; set lam2 := (M.trace - s) / 2
  have hsum : lam1 + lam2 = M.trace := by dsimp [lam1, lam2, mat2x2DomEig]; ring
  have hdiff : lam1 - lam2 = s := by dsimp [lam1, lam2, mat2x2DomEig]; ring
  have hprod : lam1 * lam2 = M.det := by dsimp [lam1, lam2, mat2x2DomEig]; nlinarith [hs_sq]
  have hlam2_nn : 0 ≤ lam2 := by linarith [hsum, hdiff, htr, hs_le_tr]
  have hlam2_lt_a : lam2 < a := by linarith [hsum, hdiff, htr, hs_ge]
  have ha_le_lam1 : a ≤ lam1 := by linarith [hsum, hdiff, htr, hs_ge]
  have hlam1_pos : 0 < lam1 := lt_of_le_of_lt hlam2_nn (lt_of_lt_of_le hlam2_lt_a ha_le_lam1)
  have hchar : ∀ t : ℝ, M.charpoly.eval t = (t - lam1) * (t - lam2) := fun t ↦ by
    rw [Matrix.charpoly_fin_two]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]; rw [← hsum, ← hprod]; ring
  have hCH : M * M = (lam1 + lam2) • M - (lam1 * lam2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hsum, hprod, htr, hdet_eq]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, a, b, c, d] <;> ring
  have hMeig : ∀ u v : ℝ, u + v = lam1 + lam2 → u * v = lam1 * lam2 →
      M * (M - v • 1) = u • (M - v • 1) := fun u v huv hmul ↦ by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hCH, ← huv, ← hmul]
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hpow_decomp : ∀ T : ℕ,
      s • (M ^ T) = lam1 ^ T • (M - lam2 • 1) - lam2 ^ T • (M - lam1 • 1) := fun T ↦ by
    induction T with
    | zero =>
      simp only [pow_zero, one_smul]; ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; rw [← hdiff]; ring
    | succ T ih =>
      calc s • (M ^ (T + 1)) = M * (s • M ^ T) := by rw [pow_succ', Matrix.mul_smul]
        _ = M * (lam1 ^ T • (M - lam2 • 1) - lam2 ^ T • (M - lam1 • 1)) := by rw [ih]
        _ = lam1 ^ (T + 1) • (M - lam2 • 1) - lam2 ^ (T + 1) • (M - lam1 • 1) := by
            rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hMeig lam1 lam2 rfl rfl,
              hMeig lam2 lam1 (add_comm _ _) (mul_comm _ _), smul_smul, smul_smul,
              ← pow_succ, ← pow_succ]
  have halpha : ∀ T : ℕ, (M ^ T *ᵥ ![1, 0]) 0 =
      ((a - lam2) / s) * lam1 ^ T + ((lam1 - a) / s) * lam2 ^ T := fun T ↦ by
    have h00 := congr_fun (congr_fun (hpow_decomp T) 0) 0
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    rw [show (M ^ T *ᵥ ![1, 0]) 0 = (M ^ T) 0 0 by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    field_simp [hs_pos.ne']; linarith [h00]
  have hpow_lim : Filter.Tendsto (fun T : ℕ ↦ (lam1 ^ T) ^ ((T : ℝ)⁻¹)) Filter.atTop (nhds lam1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.eventually_ge_atTop 1] with T hT
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlam1_pos.le,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  refine ⟨ha_le_lam1,
    by rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar, sub_self, zero_mul],
    fun μ hμ ↦ ?_, fun v hv hMv horth ↦ ?_, ?_⟩
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar μ, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at hμ
    rcases hμ with rfl | rfl
    · rw [abs_of_nonneg hlam1_pos.le]
    · rw [abs_of_nonneg hlam2_nn]; linarith
  · have hv0 : v 0 = 0 := by simpa [dotProduct, Fin.sum_univ_two] using horth
    have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
    have hrow1 := congr_fun hMv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, hv0,
      mul_zero, zero_add] at hrow1
    linarith [mul_right_cancel₀ hv1 hrow1]
  · have hw2_nn : 0 ≤ (lam1 - a) / s := div_nonneg (by linarith) hs_pos.le
    refine tendsto_rpow_inv_of_const_bounds (div_pos (sub_pos.mpr hlam2_lt_a) hs_pos) zero_lt_one
      (fun T ↦ pow_nonneg hlam1_pos.le T) (fun T ↦ ?_) (fun T ↦ ?_) hpow_lim
    · rw [halpha T]; exact le_add_of_nonneg_right (mul_nonneg hw2_nn (pow_nonneg hlam2_nn T))
    · rw [halpha T, one_mul]
      have hsum_w : (a - lam2) / s + (lam1 - a) / s = 1 := by
        rw [← add_div]; field_simp [hs_pos.ne']; linarith [hdiff]
      have hterm := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlam2_nn (hlam2_lt_a.le.trans ha_le_lam1) T) hw2_nn
      linarith [show ((a - lam2) / s + (lam1 - a) / s) * lam1 ^ T = lam1 ^ T by
        rw [hsum_w, one_mul]]

/-- Nonpositivity of the characteristic polynomial of `rcdMat2x2 n σ` at
$1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}$ (`secb.tex:1487-1493`). -/
theorem rcdMat2x2_charpoly_eval_le_zero {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) :
    (rcdMat2x2 n σ).charpoly.eval (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ≤ 0 := by
  rw [← rcdMat2x2_00_eq (by omega), mat2x2_charpoly_eval_topLeft]
  have hnn := rcdMat2x2_nonneg hn σ
  linarith [mul_nonneg (hnn 0 1) (hnn 1 0)]

private theorem rcdMat2x2_diag_gap {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    rcdMat2x2 n σ 1 1 < rcdMat2x2 n σ 0 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [rcdMat2x2_11, rcdMat2x2_00]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn_pos)
  nlinarith [mul_nonneg hn2 (by nlinarith : 0 ≤ 1 - σ ^ 2), sq_nonneg (1 - σ)]

private theorem rcdMat2x2_det_nonneg {n : ℕ} (hn : 2 ≤ n) (σ : ℝ) : 0 ≤ (rcdMat2x2 n σ).det := by
  rw [rcdMat2x2_det (by omega)]
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  positivity

/-- Spectral characterization of `rcdMat2x2 n σ` (`secb.tex:1453-1498`): dominant eigenvalue,
lower bound $1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}$, non-orthogonality of dominant
eigenvectors to $[1, 0]^\top$, and $\alpha_T^{1/T} \to \lambda_+(M_{A_n})$. -/
theorem rcdMat2x2_domEig_spec {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) ≤ mat2x2DomEig (rcdMat2x2 n σ) ∧
      mat2x2DomEig (rcdMat2x2 n σ) ∈ spectrum ℝ (rcdMat2x2 n σ) ∧
      (∀ μ ∈ spectrum ℝ (rcdMat2x2 n σ), |μ| ≤ mat2x2DomEig (rcdMat2x2 n σ)) ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 →
        rcdMat2x2 n σ *ᵥ v = mat2x2DomEig (rcdMat2x2 n σ) • v → ![1, 0] ⬝ᵥ v ≠ 0) ∧
      Filter.Tendsto (fun T : ℕ ↦ ((rcdMat2x2 n σ ^ T *ᵥ ![1, 0]) 0) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds (mat2x2DomEig (rcdMat2x2 n σ))) := by
  rw [← rcdMat2x2_00_eq (by omega)]
  exact mat2x2_domEig_spec (rcdMat2x2_nonneg hn σ) (rcdMat2x2_det_nonneg hn σ)
    (rcdMat2x2_diag_gap hn hσ0 hσ1)

/-- Finite-step RCD lower bound on `piMatrix n σ` ($k = n$):
$\mathbb{E}[\|x_T\|^2] \ge \left(1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}\right)^T \|x_0\|^2$. -/
theorem rcdExpNormSq_piMatrix_ge {n : ℕ} (hn : 2 ≤ n) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T * ‖x₀‖ ^ 2 ≤
      rcdExpNormSq (piMatrix n σ) x₀ T := by
  have : NeZero n := ⟨by omega⟩
  rw [rcdExpNormSq_eq_dotProduct, rcdOp_pow_one_piMatrix]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have hnorm : WithLp.ofLp x₀ ⬝ᵥ WithLp.ofLp x₀ = ‖x₀‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [dotProduct, Real.norm_eq_abs, sq_abs]; simp only [sq]
  have hones : WithLp.ofLp x₀ ⬝ᵥ (onesMat n *ᵥ WithLp.ofLp x₀) = (∑ i : Fin n, x₀ i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, onesMat_apply, one_mul, sq, ← Finset.sum_mul]
  rw [hnorm, hones]
  linarith [mul_nonneg (rcdBeta_nonneg hn σ T) (sq_nonneg (∑ i : Fin n, x₀ i)),
    mul_le_mul_of_nonneg_right (rcdAlpha_ge_pow hn σ T) (sq_nonneg ‖x₀‖)]

/-! ### Block-diagonal reduction for $2 \le k \le n$ (`secb.tex:1502-1596`) -/

/-- The $2 \times 2$ matrix representing the $(1, 1)$-block RCD operator on
$\mathrm{span}\{I_k, \mathbf{1}_k \mathbf{1}_k^\top\}$ (`secb.tex:1527`). -/
noncomputable def rcdBlockMat2x2 (n k : ℕ) (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((k : ℝ) / (n : ℝ)) • rcdMat2x2 k σ +
    (1 - (k : ℝ) / (n : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem rcdBlockMat2x2_def (n k : ℕ) (σ : ℝ) :
    rcdBlockMat2x2 n k σ = ((k : ℝ) / (n : ℝ)) • rcdMat2x2 k σ +
      (1 - (k : ℝ) / (n : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

private theorem rcdBlockMat2x2_00_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (σ : ℝ) :
    rcdBlockMat2x2 n k σ 0 0 = 1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rcdBlockMat2x2_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, rcdMat2x2_00]
  field_simp [hnr, hkr]; ring

/-- Predicate asserting that an $n \times n$ matrix lies in $\mathcal{D}_{k, n-k}$
(`secb.tex:1504`). -/
def IsBlockDiag (n k : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ r c : Fin n, (r.val < k ∧ k ≤ c.val) ∨ (k ≤ r.val ∧ c.val < k) → X r c = 0

/-- Block-diagonal matrix with top-left block $a I_k + b \mathbf{1}_k \mathbf{1}_k^\top$ and
bottom-right block $c I_{n-k}$. -/
def blockSpanMat (n k : ℕ) (a b c : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.val < k ∧ j.val < k then (if i = j then a + b else b)
    else (if i = j then c else 0)

theorem blockSpanMat_def (n k : ℕ) (a b c : ℝ) :
    blockSpanMat n k a b c = Matrix.of fun i j ↦
      if i.val < k ∧ j.val < k then (if i = j then a + b else b)
      else (if i = j then c else 0) := by rfl

@[simp]
theorem blockSpanMat_apply (n k : ℕ) (a b c : ℝ) (i j : Fin n) :
    blockSpanMat n k a b c i j =
      if i.val < k ∧ j.val < k then (if i = j then a + b else b)
      else (if i = j then c else 0) := by rfl

theorem blockSpanMat_one (n k : ℕ) :
    blockSpanMat n k 1 0 1 = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; by_cases h : i.val < k ∧ j.val < k <;> by_cases hij : i = j <;>
    simp [h, hij, Matrix.one_apply]

private theorem blockSpanMat_isBlockDiag (n k : ℕ) (a b c : ℝ) :
    IsBlockDiag n k (blockSpanMat n k a b c) := fun r c hrc ↦ by
  have hne : r ≠ c := fun h ↦ by subst h; rcases hrc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases hrc with ⟨_, hc⟩ | ⟨hr, _⟩ <;> simp [not_lt.mpr ‹_›, hne]

private theorem blockPiMatrix_eq_blockSpanMat (n k : ℕ) (σ : ℝ) :
    blockPiMatrix n k σ = blockSpanMat n k σ (1 - σ) 1 := by
  ext i j; by_cases h : i.val < k ∧ j.val < k <;> by_cases hij : i = j <;> simp [h, hij]

private theorem isBlockDiag_mul {n k : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsBlockDiag n k X) (hY : IsBlockDiag n k Y) : IsBlockDiag n k (X * Y) := fun r c hrc ↦ by
  rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases hrc with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · by_cases hj : j.val < k
    · rw [hY j c (Or.inl ⟨hj, hc⟩), mul_zero]
    · rw [hX r j (Or.inl ⟨hr, not_lt.mp hj⟩), zero_mul]
  · by_cases hj : j.val < k
    · rw [hX r j (Or.inr ⟨hr, hj⟩), zero_mul]
    · rw [hY j c (Or.inr ⟨not_lt.mp hj, hc⟩), mul_zero]

private theorem diagPart_isBlockDiag {n k : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    IsBlockDiag n k (diagPart X) := fun r c hrc ↦ by
  have hne : r ≠ c := fun h ↦ by subst h; rcases hrc with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  simp [hne]

/-- The block-diagonal subspace $\mathcal{D}_{k, n-k}$ is invariant under
$\mathcal{M}_{\mathrm{blockPiMatrix}\, n\, k\, \sigma}^{\mathrm{RCD}}$ (`secb.tex:1504`). -/
theorem rcdOp_blockPiMatrix_isBlockDiag {n k : ℕ} (σ : ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsBlockDiag n k X) : IsBlockDiag n k (rcdOp (blockPiMatrix n k σ) X) := by
  by_cases hn : n = 0
  · subst hn; intro r; exact Fin.elim0 r
  · have : NeZero n := ⟨hn⟩
    rw [rcdOp_eq_sub_add_diagPart (blockPiMatrix_isUnitDiag n k σ)
      (blockPiMatrix_isHermitian n k σ)]
    have hA : IsBlockDiag n k (blockPiMatrix n k σ) := by
      rw [blockPiMatrix_eq_blockSpanMat]; exact blockSpanMat_isBlockDiag n k σ (1 - σ) 1
    intro r c hrc
    simp [hX r c hrc, isBlockDiag_mul hA hX r c hrc, isBlockDiag_mul hX hA r c hrc,
      isBlockDiag_mul (isBlockDiag_mul hA (diagPart_isBlockDiag X)) hA r c hrc]

private theorem sum_fin_lt_filter {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, (if i.val < k then f i else 0) = ∑ i : Fin k, f ⟨i.val, by omega⟩ := by
  rw [← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin n))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun i j _ _ h ↦ Fin.ext (by simpa using congr_arg Fin.val h))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private theorem sum_fin_of_ge_zero {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ)
    (hzero : ∀ j : Fin n, k ≤ j.val → f j = 0) :
    ∑ j : Fin n, f j = ∑ j : Fin k, f ⟨j.val, by omega⟩ := by
  rw [← sum_fin_lt_filter hkn f]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases hj : j.val < k <;> simp [hj, fun h ↦ hzero j (not_lt.mp h)]

/-- Block formulas for $\mathcal{M}_{\mathrm{blockPiMatrix}\, n\, k\, \sigma}^{\mathrm{RCD}}(X)$ on
$X \in \mathcal{D}_{k, n-k}$ (`secb.tex:1523`, `secb.tex:1542`). -/
theorem rcdOp_blockPiMatrix_blocks {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (σ : ℝ)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsBlockDiag n k X) :
    (∀ (r c : Fin n) (hr : r.val < k) (hc : c.val < k),
      rcdOp (blockPiMatrix n k σ) X r c =
        ((k : ℝ) / (n : ℝ)) *
          rcdOp (piMatrix k σ)
            (Matrix.of fun i j : Fin k ↦ X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩)
            ⟨r.val, hr⟩ ⟨c.val, hc⟩ +
          (1 - (k : ℝ) / (n : ℝ)) * X r c) ∧
    (∀ r c : Fin n, k ≤ r.val → k ≤ c.val →
      rcdOp (blockPiMatrix n k σ) X r c =
        (1 - 2 / (n : ℝ)) * X r c + (n : ℝ)⁻¹ * diagPart X r c) := by
  have : NeZero n := ⟨by omega⟩; have : NeZero k := ⟨by omega⟩
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hAbd : IsBlockDiag n k (blockPiMatrix n k σ) := by
    rw [blockPiMatrix_eq_blockSpanMat]; exact blockSpanMat_isBlockDiag n k σ (1 - σ) 1
  constructor
  · intro r c hr hc
    set X11 : Matrix (Fin k) (Fin k) ℝ :=
      Matrix.of fun i j : Fin k ↦ X ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    have hAX : (blockPiMatrix n k σ * X) r c = (piMatrix k σ * X11) ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply,
        sum_fin_of_ge_zero hkn _ (fun j hj ↦ by rw [hX j c (Or.inr ⟨hj, hc⟩), mul_zero])]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [X11, hr, j.isLt, Fin.ext_iff]
    have hXA : (X * blockPiMatrix n k σ) r c = (X11 * piMatrix k σ) ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply,
        sum_fin_of_ge_zero hkn _ (fun j hj ↦ by rw [hX r j (Or.inl ⟨hr, hj⟩), zero_mul])]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [X11, hc, j.isLt, Fin.ext_iff]
    have hADA : (blockPiMatrix n k σ * diagPart X * blockPiMatrix n k σ) r c =
        (piMatrix k σ * diagPart X11 * piMatrix k σ) ⟨r.val, hr⟩ ⟨c.val, hc⟩ := by
      rw [Matrix.mul_apply, Matrix.mul_apply,
        sum_fin_of_ge_zero hkn _ (fun j hj ↦ by rw [hAbd j c (Or.inr ⟨hj, hc⟩), mul_zero])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAD : (blockPiMatrix n k σ * diagPart X) r ⟨j.val, by omega⟩ =
          (piMatrix k σ * diagPart X11) ⟨r.val, hr⟩ j := by
        rw [Matrix.mul_apply, Matrix.mul_apply,
          sum_fin_of_ge_zero hkn _ (fun l hl ↦ by
            rw [diagPart_isBlockDiag X l ⟨j.val, by omega⟩ (Or.inr ⟨hl, j.isLt⟩), mul_zero])]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [X11, hr, l.isLt, Fin.ext_iff]
      rw [hAD]; simp [hc, j.isLt, Fin.ext_iff]
    rw [rcdOp_eq_sub_add_diagPart (blockPiMatrix_isUnitDiag n k σ)
        (blockPiMatrix_isHermitian n k σ),
      rcdOp_eq_sub_add_diagPart (piMatrix_isUnitDiag k σ) (piMatrix_isHermitian k σ)]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hAX, hXA, hADA, show X11 ⟨r.val, hr⟩ ⟨c.val, hc⟩ = X r c from rfl]
    field_simp [hnr, hkr]; ring
  · intro r c hr hc
    have hrow : ∀ (Y : Matrix (Fin n) (Fin n) ℝ) (s : Fin n),
        (blockPiMatrix n k σ * Y) r s = Y r s := fun Y s ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single r]
      · simp [not_lt.mpr hr]
      · intro j _ hjr; simp [not_lt.mpr hr, Ne.symm hjr]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    have hcol : ∀ (Y : Matrix (Fin n) (Fin n) ℝ) (s : Fin n),
        (Y * blockPiMatrix n k σ) s c = Y s c := fun Y s ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single c]
      · simp [not_lt.mpr hc]
      · intro j _ hjc; simp [not_lt.mpr hc, hjc]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [rcdOp_eq_sub_add_diagPart (blockPiMatrix_isUnitDiag n k σ)
      (blockPiMatrix_isHermitian n k σ)]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      hrow X c, hcol X r, hcol (blockPiMatrix n k σ * diagPart X) r, hrow (diagPart X) c]
    ring

/-- Action of $\mathcal{M}_{\mathrm{blockPiMatrix}\, n\, k\, \sigma}^{\mathrm{RCD}}$ on
`blockSpanMat n k a b c` (`secb.tex:1525-1545`). -/
theorem rcdOp_blockPiMatrix_blockSpanMat {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (σ a b c : ℝ) :
    rcdOp (blockPiMatrix n k σ) (blockSpanMat n k a b c) =
      blockSpanMat n k ((rcdBlockMat2x2 n k σ *ᵥ ![a, b]) 0)
        ((rcdBlockMat2x2 n k σ *ᵥ ![a, b]) 1) ((1 - 1 / (n : ℝ)) * c) := by
  have hbd := blockSpanMat_isBlockDiag n k a b c
  have hbd' := rcdOp_blockPiMatrix_isBlockDiag σ hbd
  obtain ⟨htl, hbr⟩ := rcdOp_blockPiMatrix_blocks hk hkn σ hbd
  ext r c'
  by_cases hr : r.val < k <;> by_cases hc' : c'.val < k
  · rw [htl r c' hr hc']
    have hX11 : (Matrix.of fun i j : Fin k ↦
          blockSpanMat n k a b c ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
        a • (1 : Matrix (Fin k) (Fin k) ℝ) + b • onesMat k := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show i.val ≠ j.val from fun h ↦ hij (Fin.ext h)]
    rw [hX11, rcdOp_piMatrix_span]
    simp only [blockSpanMat_apply, hr, hc', and_self, ↓reduceIte, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, onesMat_apply, mul_one, Matrix.one_apply,
      rcdBlockMat2x2_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.ext_iff]
    by_cases hrc : r.val = c'.val <;> simp [hrc]; ring
  · rw [hbd' r c' (Or.inl ⟨hr, not_lt.mp hc'⟩)]
    simp [hc', show r ≠ c' from fun h ↦ by subst h; exact hc' hr]
  · rw [hbd' r c' (Or.inr ⟨not_lt.mp hr, hc'⟩)]
    simp [hr, show r ≠ c' from fun h ↦ by subst h; exact hr hc']
  · rw [hbr r c' (not_lt.mp hr) (not_lt.mp hc')]
    by_cases hrc : r = c'
    · subst hrc; simp only [hr, and_self, ↓reduceIte, blockSpanMat_apply, diagPart_apply]; ring
    · simp [hr, hc', hrc]

/-- Iterated action $(\mathcal{M}_{\mathrm{blockPiMatrix}\, n\, k\, \sigma}^{\mathrm{RCD}})^T(I_n)$
(`secb.tex:1548-1551`, with top-left evolution governed by `rcdBlockMat2x2 n k σ`). -/
theorem rcdOp_pow_one_blockPiMatrix {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (σ : ℝ) (T : ℕ) :
    (rcdOp (blockPiMatrix n k σ) ^ T) 1 =
      blockSpanMat n k ((rcdBlockMat2x2 n k σ ^ T *ᵥ ![1, 0]) 0)
        ((rcdBlockMat2x2 n k σ ^ T *ᵥ ![1, 0]) 1) ((1 - 1 / (n : ℝ)) ^ T) := by
  induction T with
  | zero => simp [Matrix.one_mulVec, blockSpanMat_one]
  | succ T ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, rcdOp_blockPiMatrix_blockSpanMat hk hkn,
      mat2x2_mulVec_pow_step, ← pow_succ']

theorem rcdBlockMat2x2_nonneg {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (σ : ℝ) (i j : Fin 2) :
    0 ≤ rcdBlockMat2x2 n k σ i j := by
  have hkn_le : (k : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]; exact_mod_cast hkn
  rw [rcdBlockMat2x2_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  refine add_nonneg (mul_nonneg (by positivity) (rcdMat2x2_nonneg hk2 σ i j))
    (mul_nonneg (sub_nonneg.mpr hkn_le) ?_)
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

theorem rcdBlockAlpha_ge_pow {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (σ : ℝ) (T : ℕ) :
    (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T ≤
      (rcdBlockMat2x2 n k σ ^ T *ᵥ ![1, 0]) 0 := by
  rw [← rcdBlockMat2x2_00_eq (by omega) hkn]
  exact (mat2x2_nonneg_pow_mulVec_ge (rcdBlockMat2x2_nonneg hk2 hkn σ) T).1

theorem rcdBlockBeta_nonneg {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (σ : ℝ) (T : ℕ) :
    0 ≤ (rcdBlockMat2x2 n k σ ^ T *ᵥ ![1, 0]) 1 :=
  (mat2x2_nonneg_pow_mulVec_ge (rcdBlockMat2x2_nonneg hk2 hkn σ) T).2

/-- Spectral characterization of `rcdBlockMat2x2 n k σ` (`secb.tex:1578-1583`): dominant eigenvalue
$\frac{k}{n} \lambda_+(M_{A_k}) + (1 - \frac{k}{n}) \ge 1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}$
and convergence $\alpha_T^{1/T} \to \lambda_+(B_{n, k})$. -/
theorem rcdBlockMat2x2_domEig_spec {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    mat2x2DomEig (rcdBlockMat2x2 n k σ) =
        ((k : ℝ) / (n : ℝ)) * mat2x2DomEig (rcdMat2x2 k σ) + (1 - (k : ℝ) / (n : ℝ)) ∧
      1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) ≤ mat2x2DomEig (rcdBlockMat2x2 n k σ) ∧
      mat2x2DomEig (rcdBlockMat2x2 n k σ) ∈ spectrum ℝ (rcdBlockMat2x2 n k σ) ∧
      (∀ μ ∈ spectrum ℝ (rcdBlockMat2x2 n k σ), |μ| ≤ mat2x2DomEig (rcdBlockMat2x2 n k σ)) ∧
      Filter.Tendsto (fun T : ℕ ↦ ((rcdBlockMat2x2 n k σ ^ T *ᵥ ![1, 0]) 0) ^ ((T : ℝ)⁻¹))
        Filter.atTop (nhds (mat2x2DomEig (rcdBlockMat2x2 n k σ))) := by
  set c := (k : ℝ) / (n : ℝ); set M := rcdMat2x2 k σ; set B := rcdBlockMat2x2 n k σ
  have hc_pos : 0 < c := div_pos (by exact_mod_cast (by omega : 0 < k))
    (by exact_mod_cast (by omega : 0 < n))
  have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr <| by
    rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]; exact_mod_cast hkn
  have hB_eq : B = c • M + (1 - c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
  have htr_B : B.trace = c * M.trace + 2 * (1 - c) := by
    rw [Matrix.trace_fin_two, Matrix.trace_fin_two, hB_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
  have hdet_B : B.det = c ^ 2 * M.det + c * (1 - c) * M.trace + (1 - c) ^ 2 := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, hB_eq]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_one,
      mul_zero, add_zero]; ring
  have htr_M_nn : 0 ≤ M.trace := by
    rw [Matrix.trace_fin_two]
    exact add_nonneg (rcdMat2x2_nonneg hk2 σ 0 0) (rcdMat2x2_nonneg hk2 σ 1 1)
  have hdet_B_nn : 0 ≤ B.det := by
    have := rcdMat2x2_det_nonneg hk2 σ; rw [hdet_B]; positivity
  have hgap_B : B 1 1 < B 0 0 := by
    have hgap_M := rcdMat2x2_diag_gap hk2 hσ0 hσ1
    simp only [hB_eq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]; nlinarith
  have hdom_eq : mat2x2DomEig B = c * mat2x2DomEig M + (1 - c) := by
    rw [mat2x2DomEig_def, mat2x2DomEig_def,
      show B.trace ^ 2 - 4 * B.det = c ^ 2 * (M.trace ^ 2 - 4 * M.det) by rw [htr_B, hdet_B]; ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_pos.le, htr_B]; ring
  obtain ⟨hle, hmem, hdom, _, hlim⟩ :=
    mat2x2_domEig_spec (rcdBlockMat2x2_nonneg hk2 hkn σ) hdet_B_nn hgap_B
  rw [rcdBlockMat2x2_00_eq (by omega) hkn σ] at hle
  exact ⟨hdom_eq, hle, hmem, hdom, hlim⟩

/-- Finite-step RCD lower bound on `blockPiMatrix n k σ` ($2 \le k \le n$):
$\mathbb{E}[\|x_T\|^2] \ge \left(1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}\right)^T \|y_0\|^2 +
\left(1 - \frac{1}{n}\right)^T \|z_0\|^2$ (`secb.tex:1575-1576`). -/
theorem rcdExpNormSq_blockPiMatrix_ge {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (σ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T *
        (∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) +
      (1 - 1 / (n : ℝ)) ^ T * (∑ i : Fin n, if k ≤ i.val then (x₀ i) ^ 2 else 0) ≤
      rcdExpNormSq (blockPiMatrix n k σ) x₀ T := by
  have : NeZero n := ⟨by omega⟩
  rw [rcdExpNormSq_eq_dotProduct, rcdOp_pow_one_blockPiMatrix (by omega) hkn σ T]
  set α := (rcdBlockMat2x2 n k σ ^ T *ᵥ ![1, 0]) 0
  set β := (rcdBlockMat2x2 n k σ ^ T *ᵥ ![1, 0]) 1
  set γ := (1 - 1 / (n : ℝ)) ^ T
  have hrow : ∀ i : Fin n, (blockSpanMat n k α β γ *ᵥ WithLp.ofLp x₀) i =
      if i.val < k then α * x₀ i + β * ∑ j : Fin k, x₀ ⟨j.val, by omega⟩ else γ * x₀ i := by
    intro i; simp only [Matrix.mulVec, dotProduct]
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceIte]
      rw [sum_fin_of_ge_zero hkn _ (fun j hj ↦ by
        simp [not_lt.mpr hj, show i ≠ j from fun h ↦ by subst h; omega])]
      have hterm : ∀ j : Fin k,
          blockSpanMat n k α β γ i ⟨j.val, by omega⟩ * x₀ ⟨j.val, by omega⟩ =
            (if i.val = j.val then α * x₀ i else 0) + β * x₀ ⟨j.val, by omega⟩ := fun j ↦ by
        simp only [blockSpanMat_apply, hi, j.isLt, and_self, ↓reduceIte, Fin.ext_iff]
        by_cases hij : i.val = j.val
        · simp only [hij, ↓reduceIte, show (⟨j.val, by omega⟩ : Fin n) = i from Fin.ext hij.symm]
          ring
        · simp [hij]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp
      · intro j _ hji; simp [show i.val ≠ j.val from fun h ↦ hji (Fin.ext h.symm)]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · simp only [hi, ↓reduceIte]; rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji; simp [hi, Ne.symm hji]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hquad : WithLp.ofLp x₀ ⬝ᵥ (blockSpanMat n k α β γ *ᵥ WithLp.ofLp x₀) =
      α * (∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) +
        β * (∑ i : Fin k, x₀ ⟨i.val, by omega⟩) ^ 2 +
        γ * (∑ i : Fin n, if k ≤ i.val then (x₀ i) ^ 2 else 0) := by
    simp only [dotProduct, hrow]
    have hsplit : ∀ i : Fin n,
        x₀ i * (if i.val < k then α * x₀ i + β * ∑ j : Fin k, x₀ ⟨j.val, by omega⟩
          else γ * x₀ i) =
        (if i.val < k then α * (x₀ i) ^ 2 + β * (x₀ i * ∑ j : Fin k, x₀ ⟨j.val, by omega⟩)
          else 0) + (if k ≤ i.val then γ * (x₀ i) ^ 2 else 0) := fun i ↦ by
      by_cases hi : i.val < k
      · simp [hi, not_le.mpr hi, sq]; ring
      · simp [hi, le_of_not_gt hi, sq]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_lt_filter hkn, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hquad]
  have hα_le : (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ T *
      (∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) ≤ α * ∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2 :=
    mul_le_mul_of_nonneg_right (rcdBlockAlpha_ge_pow hk2 hkn σ T)
      (Finset.sum_nonneg fun (i : Fin k) _ ↦ sq_nonneg (x₀ ⟨i.val, by omega⟩))
  have hβ_nn : 0 ≤ β * (∑ i : Fin k, x₀ ⟨i.val, by omega⟩) ^ 2 :=
    mul_nonneg (rcdBlockBeta_nonneg hk2 hkn σ T) (sq_nonneg _)
  linarith

/-! ### Theorem 3 (`thm:rcdlbpi`) and strict asymptotic separation (`sec3.tex:111-133`) -/

private theorem ae_topBlock_ne_zero {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      ∃ i : Fin k, x₀ ⟨i.val, by omega⟩ ≠ 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    { carrier := {x | ∀ i : Fin k, x ⟨i.val, by omega⟩ = 0}
      add_mem' := fun {x y} hx hy i ↦ by
        change x ⟨i.val, by omega⟩ + y ⟨i.val, by omega⟩ = 0; rw [hx i, hy i, add_zero]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun c x hx i ↦ by
        change c * x ⟨i.val, by omega⟩ = 0; rw [hx i, mul_zero] }
  have hS_ne_top : S ≠ ⊤ := fun htop ↦ by
    let e0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, by omega⟩ (1 : ℝ))
    have h0 := (htop.symm ▸ Submodule.mem_top : e0 ∈ S) ⟨0, by omega⟩
    simp [e0] at h0
  rw [MeasureTheory.ae_iff]
  convert MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume S hS_ne_top using 2
  ext x
  change (¬ ∃ i : Fin k, x ⟨i.val, by omega⟩ ≠ 0) ↔ ∀ i : Fin k, x ⟨i.val, by omega⟩ = 0
  push Not; rfl

/-- Stronger RCD lower bound on $\mathcal{A}_\sigma$ (`thm:rcdlbpi`): for every Hessian
$A \in \mathcal{A}_\sigma$ ($\sigma \in (0, 1]$) and Lebesgue almost every initial point
$x_0 \in \mathbb{R}^n$, the asymptotic RCD convergence rate exists and is at least
$1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}$. -/
theorem rcd_strong_lower_bound {n : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hessianClass n σ) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ ∃ L : ℝ,
        Filter.Tendsto (fun T : ℕ ↦ (rcdExpNormSq A x₀ T / ‖x₀‖ ^ 2) ^ ((T : ℝ)⁻¹))
          Filter.atTop (nhds L) ∧
        1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) ≤ L := by
  have hA_pd : A.PosDef := posDef_of_mem_hessianClass hσ0 hσ1 hA
  rw [mem_hessianClass_iff] at hA; rcases hA with ⟨A₀, hA₀, v, hv, rfl⟩
  rw [mem_hessianClassPI_iff] at hA₀; rcases hA₀ with ⟨k, hk2, hkn, rfl⟩
  have hn : 2 ≤ n := hk2.trans hkn
  have hn_pos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have : NeZero n := ⟨hn_pos.ne'⟩
  filter_upwards [ae_topBlock_ne_zero (by omega : 1 ≤ k) hkn] with x₀ ⟨i₀, hi₀⟩
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ hi₀ (by rw [h0]; rfl)
  obtain ⟨L, _, hL⟩ := rcd_asymp_rate_exists hA_pd hx₀
  refine ⟨hx₀, L, hL, ?_⟩
  set x' : EuclideanSpace ℝ (Fin n) := (Matrix.diagonal v).toEuclideanLin x₀
  have htop_eq : ∀ i : Fin k, (x' ⟨i.val, by omega⟩) ^ 2 = (x₀ ⟨i.val, by omega⟩) ^ 2 := fun i ↦ by
    have hi : x' ⟨i.val, by omega⟩ = v ⟨i.val, by omega⟩ * x₀ ⟨i.val, by omega⟩ := by
      change (Matrix.diagonal v *ᵥ WithLp.ofLp x₀) ⟨i.val, by omega⟩ = _
      simp [Matrix.mulVec_diagonal]
    rw [hi, mul_pow, show v ⟨i.val, by omega⟩ ^ 2 = 1 by rw [sq, hv.sq_eq_one], one_mul]
  have htop_pos : 0 < ∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hnorm_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  set c := (∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) / ‖x₀‖ ^ 2
  have hc_pos : 0 < c := div_pos htop_pos hnorm_pos
  set r := 1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)
  have h1m_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn_pos)]; exact_mod_cast hn_pos
  have hr_nn : 0 ≤ r := add_nonneg h1m_nn (by positivity)
  have hc_lim : Filter.Tendsto (fun T : ℕ ↦ c ^ ((T : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
    simpa only [Real.rpow_zero, Function.comp_apply] using (tendsto_const_nhds (x := c)).rpow
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) (Or.inl hc_pos.ne')
  refine le_of_tendsto_of_tendsto (by simpa only [one_mul] using hc_lim.mul_const r) hL ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with T hT
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htail_nn : 0 ≤ (1 - 1 / (n : ℝ)) ^ T *
      ∑ i : Fin n, if k ≤ i.val then (x' i) ^ 2 else 0 :=
    mul_nonneg (pow_nonneg h1m_nn T)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
  have hstep : c * r ^ T ≤
      rcdExpNormSq (blockPiMatrix n k σ ⊙ signFlipMat v) x₀ T / ‖x₀‖ ^ 2 := by
    rw [rcdExpNormSq_hadamard_signFlip _ hv]
    have hge := rcdExpNormSq_blockPiMatrix_ge hk2 hkn σ x' T
    simp_rw [htop_eq] at hge
    calc c * r ^ T = (r ^ T * ∑ i : Fin k, (x₀ ⟨i.val, by omega⟩) ^ 2) / ‖x₀‖ ^ 2 := by
          dsimp [c]; ring
      _ ≤ rcdExpNormSq (blockPiMatrix n k σ) x' T / ‖x₀‖ ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hnorm_pos.le
  have hpow := Real.rpow_le_rpow (mul_nonneg hc_pos.le (pow_nonneg hr_nn T)) hstep
    (inv_nonneg.mpr (Nat.cast_nonneg T))
  rwa [Real.mul_rpow hc_pos.le (pow_nonneg hr_nn T), ← Real.rpow_natCast,
    ← Real.rpow_mul hr_nn, mul_inv_cancel₀ hTne, Real.rpow_one] at hpow

/-- Function-value counterpart of the stronger RCD lower bound (`thm:rcdlbpi`, `sec3.tex:126-133`):
for every $A \in \mathcal{A}_\sigma$ ($\sigma \in (0, 1]$) and Lebesgue almost every initial
point $x_0 \in \mathbb{R}^n$, the asymptotic RCD convergence rate for
$f(x_T) = \frac{1}{2} x_T^\top A x_T$ exists and is at least
$1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}$. -/
theorem rcd_strong_lower_bound_quadObj {n : ℕ} {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ hessianClass n σ) :
    ∀ᵐ x₀ : EuclideanSpace ℝ (Fin n) ∂MeasureTheory.volume,
      x₀ ≠ 0 ∧ ∃ L : ℝ,
        Filter.Tendsto (fun T : ℕ ↦ (rcdExpQuad A A x₀ T / quadObj A x₀) ^ ((T : ℝ)⁻¹))
          Filter.atTop (nhds L) ∧
        1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) ≤ L := by
  have hn : 2 ≤ n := by
    rcases mem_hessianClass_iff.mp hA with ⟨_, hA₀, _, _, _⟩
    rcases mem_hessianClassPI_iff.mp hA₀ with ⟨k, hk2, hkn, _⟩
    exact hk2.trans hkn
  have : NeZero n := ⟨(lt_of_lt_of_le (by decide : 0 < 2) hn).ne'⟩
  have hA_pd : A.PosDef := posDef_of_mem_hessianClass hσ0 hσ1 hA
  filter_upwards [rcd_strong_lower_bound hσ0 hσ1 hA] with x₀ ⟨hx₀, L, hL, hlb⟩
  exact ⟨hx₀, L, (rcd_asymp_rate_quadObj_iff hA_pd hx₀ L).mp hL, hlb⟩

/-- Per-iteration strict separation between the general RCD lower bound / RPCD threshold and the
stronger RCD lower bound on $\mathcal{A}_\sigma$ for all $n \ge 2$ and $\sigma \in (0, 1)$. -/
theorem strict_gap_rcd_vs_rpcd_per_step {n : ℕ} (hn : 2 ≤ n) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    max (1 - 1 / (n : ℝ)) ((1 - σ / (n : ℝ)) ^ 2) <
      1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [max_lt_iff]
  refine ⟨by linarith [div_pos (sq_pos_of_pos (sub_pos.mpr hσ1)) hn_pos], ?_⟩
  have hdiff : (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) - (1 - σ / (n : ℝ)) ^ 2 =
      ((n : ℝ) - 1) * σ ^ 2 / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
  linarith [show (0 : ℝ) < ((n : ℝ) - 1) * σ ^ 2 / (n : ℝ) ^ 2 by positivity]

/-- Strict per-epoch asymptotic separation (`sec3.tex:121-123`): for all $n \ge 2$ and
$\sigma \in (0, 1)$, the RPCD upper-bound threshold
$\max\{(1 - \frac{1}{n})^n, (1 - \frac{\sigma}{n})^{2n}\}$ is strictly smaller than the $n$-th
power of the stronger RCD lower bound $(1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n})^n$. -/
theorem strict_gap_rcd_vs_rpcd_threshold {n : ℕ} (hn : 2 ≤ n) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    max ((1 - 1 / (n : ℝ)) ^ n) ((1 - σ / (n : ℝ)) ^ (2 * n)) <
      (1 - 1 / (n : ℝ) + (1 - σ) ^ 2 / (n : ℝ)) ^ n := by
  have hn_ne : n ≠ 0 := by omega
  have h1_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast (by omega : 0 < n))]
    exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨h1, h2⟩ := max_lt_iff.mp (strict_gap_rcd_vs_rpcd_per_step hn hσ0 hσ1)
  rw [max_lt_iff, pow_mul]
  exact ⟨pow_lt_pow_left₀ h1 h1_nn hn_ne, pow_lt_pow_left₀ h2 (sq_nonneg _) hn_ne⟩

end

end Papers.arxiv_2505_23152
