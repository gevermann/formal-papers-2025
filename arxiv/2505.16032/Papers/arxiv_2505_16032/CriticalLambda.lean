module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "CUR Matrix
   Approximation through Convex Optimization for Feature Selection", arXiv:2505.16032v1,
   https://arxiv.org/abs/2505.16032v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16032.Defs
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Critical Regularization Bounds, Moore–Penrose Middle Factor, and Bisection

This module formalizes Section 3 of Linehan and Balan (`arXiv:2505.16032v1`, `main.tex:99-226`):
the `(ℓ_1, ℓ_∞)` dual threshold lemma, exact critical regularization parameters `criticalLambdaC`
(`λ_C^*`) and `criticalLambdaR` (`λ_R^*`), strict uniqueness of the zero minimizer above the
critical threshold, least-squares and minimum-Frobenius-norm optimality of `U = C⁺ X R⁺`, and
bisection bracket and regularization-path monotonicity invariants.

## Main declarations

* `Papers.arxiv_2505_16032.dotProduct_le_l1_mul_linfty`,
  `Papers.arxiv_2505_16032.norm_toLp_one_eq_sum_abs`,
  `Papers.arxiv_2505_16032.two_mul_l1_le_of_dotProduct_le_half_mul_linfty`,
  `Papers.arxiv_2505_16032.two_mul_norm_toLp_one_le_of_dotProduct_le_half_mul_linfty`,
  `Papers.arxiv_2505_16032.dotProduct_le_half_mul_linfty_iff`: `(ℓ_1, ℓ_∞)` pairing bound and
  sharp dual characterization of `2 ‖v‖_1 ≤ lam`.
* `Papers.arxiv_2505_16032.criticalLambdaC_eq_two_mul_sup'_row_l1`,
  `Papers.arxiv_2505_16032.criticalLambdaR_eq_two_mul_sup'_col_l1`,
  `Papers.arxiv_2505_16032.colObjective_eq_quad_expansion`,
  `Papers.arxiv_2505_16032.rowObjective_eq_quad_expansion`,
  `Papers.arxiv_2505_16032.isMinOn_colObjective_zero_iff`,
  `Papers.arxiv_2505_16032.isLeast_criticalLambdaC`,
  `Papers.arxiv_2505_16032.isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_le`,
  `Papers.arxiv_2505_16032.isMinOn_rowObjective_zero_iff`,
  `Papers.arxiv_2505_16032.isLeast_criticalLambdaR`,
  `Papers.arxiv_2505_16032.isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_le`: critical
  `λ_C^*` and `λ_R^*` formulas, quadratic expansions, `IsLeast` thresholds, and strict uniqueness.
* `Papers.arxiv_2505_16032.curResidual_sq_eq_add_sq`,
  `Papers.arxiv_2505_16032.isMinOn_curMiddleFactor_sq`,
  `Papers.arxiv_2505_16032.isMinOn_curMiddleFactor`,
  `Papers.arxiv_2505_16032.norm_curMiddleFactor_le_of_isMinOn`,
  `Papers.arxiv_2505_16032.norm_eq_norm_curMiddleFactor_iff_of_isMinOn`: Pythagorean residual
  identity and minimum-norm least-squares optimality of `curMiddleFactor C X R = C⁺ X R⁺`.
* `Papers.arxiv_2505_16032.curBisectionStep`,
  `Papers.arxiv_2505_16032.curBisectionStep_le_of_le`,
  `Papers.arxiv_2505_16032.curBisectionStep_width`,
  `Papers.arxiv_2505_16032.mem_Icc_curBisectionStep_of_antitoneOn`,
  `Papers.arxiv_2505_16032.bracket_curBisectionStep_of_antitoneOn`,
  `Papers.arxiv_2505_16032.antitoneOn_rowLinftyPenalty_of_isMinOn`,
  `Papers.arxiv_2505_16032.antitoneOn_colLinftyPenalty_of_isMinOn`,
  `Papers.arxiv_2505_16032.rowLinftyPenalty_le_of_isMinOn_colObjective`,
  `Papers.arxiv_2505_16032.residual_sq_le_of_isMinOn_colObjective`: repaired bisection bracket
  invariants and monotonicity of penalties and residuals with respect to regularization.

## Source correspondence

* Lemma 3.1 (`main.tex:130-140`): `dotProduct_le_l1_mul_linfty`,
  `norm_toLp_one_eq_sum_abs`, `two_mul_l1_le_of_dotProduct_le_half_mul_linfty`,
  `two_mul_norm_toLp_one_le_of_dotProduct_le_half_mul_linfty`,
  `dotProduct_le_half_mul_linfty_iff`.
* Theorem 3.2 (`main.tex:142-186`) and Eq. (7) (`main.tex:168-180`):
  `criticalLambdaC_eq_two_mul_sup'_row_l1`, `criticalLambdaR_eq_two_mul_sup'_col_l1`,
  `colObjective_eq_quad_expansion`, `rowObjective_eq_quad_expansion`,
  `isMinOn_colObjective_zero_of_criticalLambdaC_le`, `isMinOn_colObjective_zero_iff`,
  `isLeast_criticalLambdaC`, `isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_le`,
  `isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_lt`,
  `isMinOn_rowObjective_zero_of_criticalLambdaR_le`, `isMinOn_rowObjective_zero_iff`,
  `isLeast_criticalLambdaR`, `isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_le`,
  `isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_lt`.
* Moore–Penrose middle factor (`main.tex:76, 116, 221`) and Algorithm 1
  (`main.tex:107, 114, 188-225`): `curResidual_sq_eq_add_sq`, `isMinOn_curMiddleFactor_sq`,
  `isMinOn_curMiddleFactor`, `norm_curMiddleFactor_le_of_isMinOn`,
  `norm_eq_norm_curMiddleFactor_iff_of_isMinOn`, `curBisectionStep`, `curBisectionStep_le_of_le`,
  `curBisectionStep_width`, `mem_Icc_curBisectionStep_of_antitoneOn`,
  `bracket_curBisectionStep_of_antitoneOn`, `antitoneOn_rowLinftyPenalty_of_isMinOn`,
  `antitoneOn_colLinftyPenalty_of_isMinOn`, `rowLinftyPenalty_le_of_isMinOn_colObjective`,
  `residual_sq_le_of_isMinOn_colObjective`.

## Formalization Notes

* See `README.md#formalization-notes` for the factor-of-2 omission in Algorithm 1 lines 1 and
  15 (`main.tex:193, 207`), the inverted bisection update branches in Algorithm 1 lines 8–12
  and 22–26 (`main.tex:200-204, 214-218`) repaired by `curBisectionStep`, and the explicit
  `[Nonempty]` / nonzero (`X ≠ 0`, `Cᵀ * X ≠ 0`, i.e., `λ_C^* > 0` at `main.tex:158`) guards
  in Lemma 3.1 and Theorem 3.2.
-/

public section

namespace Papers.arxiv_2505_16032

open Matrix
open scoped InnerProductSpace Kronecker Matrix.Norms.Frobenius

/-! ### 1. Dual `(ℓ_1, ℓ_∞)` Inequality and Sharp Threshold Lemma -/

section DualL1Linfty

variable {m : Type*} [Fintype m]

/-- Standard `(ℓ_1, ℓ_∞)` Hölder inequality `v ⬝ᵥ x ≤ (∑ k, |v k|) * ‖x‖` on `ℝ^m`. -/
theorem dotProduct_le_l1_mul_linfty (v x : m → ℝ) :
    v ⬝ᵥ x ≤ (∑ k : m, |v k|) * ‖x‖ := by
  calc v ⬝ᵥ x = ∑ k : m, v k * x k := rfl
    _ ≤ ∑ k : m, |v k| * |x k| :=
        Finset.sum_le_sum fun k _ ↦ abs_mul (v k) (x k) ▸ le_abs_self (v k * x k)
    _ ≤ ∑ k : m, |v k| * ‖x‖ := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (Real.norm_eq_abs (x k) ▸ norm_le_pi_norm x k) (abs_nonneg _)
    _ = (∑ k : m, |v k|) * ‖x‖ := (Finset.sum_mul _ _ _).symm

/-- Bridge identifying the `PiLp 1` norm `‖WithLp.toLp 1 v‖` on `ℝ^m` with `∑ k, |v k|`. -/
theorem norm_toLp_one_eq_sum_abs (v : m → ℝ) :
    ‖WithLp.toLp 1 v‖ = ∑ k : m, |v k| := by
  rw [PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun k _ ↦ Real.norm_eq_abs (v k)

/-- If `v ⬝ᵥ x ≤ (lam / 2) * ‖x‖` holds for every `x : m → ℝ` on a nonempty finite index type `m`,
then `2 * ∑ k, |v k| ≤ lam`. -/
theorem two_mul_l1_le_of_dotProduct_le_half_mul_linfty [Nonempty m] (v : m → ℝ) {lam : ℝ}
    (h : ∀ x : m → ℝ, v ⬝ᵥ x ≤ (lam / 2) * ‖x‖) :
    2 * (∑ k : m, |v k|) ≤ lam := by
  let x : m → ℝ := fun k ↦ if 0 ≤ v k then 1 else -1
  have hx_abs : ∀ k : m, ‖x k‖ = 1 := fun k ↦ by dsimp only [x]; split_ifs <;> simp
  have hx_norm : ‖x‖ = 1 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ (hx_abs k).le) ?_
    obtain ⟨k₀⟩ := ‹Nonempty m›
    exact (hx_abs k₀).symm.le.trans (norm_le_pi_norm x k₀)
  have hdot : v ⬝ᵥ x = ∑ k : m, |v k| := Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [x]; split_ifs with hk
    · rw [mul_one, abs_of_nonneg hk]
    · rw [mul_neg_one, abs_of_neg (not_le.mp hk)]
  have hspec := h x
  rw [hdot, hx_norm, mul_one] at hspec
  linarith

/-- `PiLp 1` form of the dual `(ℓ_1, ℓ_∞)` lower bound: on a nonempty finite index type `m`, if
`v ⬝ᵥ x ≤ (lam / 2) * ‖x‖` for all `x : m → ℝ`, then `2 * ‖WithLp.toLp 1 v‖ ≤ lam`. -/
theorem two_mul_norm_toLp_one_le_of_dotProduct_le_half_mul_linfty [Nonempty m] (v : m → ℝ)
    {lam : ℝ} (h : ∀ x : m → ℝ, v ⬝ᵥ x ≤ (lam / 2) * ‖x‖) :
    2 * ‖WithLp.toLp 1 v‖ ≤ lam := by
  rw [norm_toLp_one_eq_sum_abs]
  exact two_mul_l1_le_of_dotProduct_le_half_mul_linfty v h

/-- Exact equivalence between `∀ x, v ⬝ᵥ x ≤ (lam / 2) * ‖x‖` and `2 * ∑ k, |v k| ≤ lam` when `m`
is nonempty. -/
theorem dotProduct_le_half_mul_linfty_iff [Nonempty m] (v : m → ℝ) (lam : ℝ) :
    (∀ x : m → ℝ, v ⬝ᵥ x ≤ (lam / 2) * ‖x‖) ↔ 2 * (∑ k : m, |v k|) ≤ lam := by
  refine ⟨two_mul_l1_le_of_dotProduct_le_half_mul_linfty v, fun hlam x ↦ ?_⟩
  have hle : ∑ k : m, |v k| ≤ lam / 2 := by linarith
  exact (dotProduct_le_l1_mul_linfty v x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg x))

end DualL1Linfty

/-! ### 2. Critical Regularization Thresholds for Row and Column Selection -/

section CriticalLambdaRow

variable {m n c : Type*} [Fintype m] [Fintype n]

/-- `rowGradientMatrix X C = Cᵀ * X * Xᵀ` vanishes if and only if `Cᵀ * X = 0`. -/
theorem rowGradientMatrix_eq_zero_iff {X : Matrix m n ℝ} {C : Matrix m c ℝ} :
    rowGradientMatrix X C = 0 ↔ Cᵀ * X = 0 := by
  rw [rowGradientMatrix_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.zero_mul]⟩
  have hgram : ((Cᵀ * X)ᵀ)ᴴ * (Cᵀ * X)ᵀ = 0 := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, transpose_mul,
      transpose_transpose]
    calc Cᵀ * X * (Xᵀ * C) = (Cᵀ * X * Xᵀ) * C := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.zero_mul]
  exact transpose_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hgram)

variable [Fintype c]

/-- Explicit columnwise `ℓ_1` supremum formula for `criticalLambdaR X C` when `m` is nonempty. -/
theorem criticalLambdaR_eq_two_mul_sup'_col_l1 [Nonempty m] (X : Matrix m n ℝ)
    (C : Matrix m c ℝ) :
    criticalLambdaR X C =
      2 * Finset.univ.sup' Finset.univ_nonempty
        (fun j : m ↦ ∑ i : c, |rowGradientMatrix X C i j|) := by
  rw [criticalLambdaR_def, l1OpNorm_eq_sup'_col_l1]

/-- `criticalLambdaR X C` vanishes if and only if `rowGradientMatrix X C = 0`. -/
@[simp]
theorem criticalLambdaR_eq_zero_iff {X : Matrix m n ℝ} {C : Matrix m c ℝ} :
    criticalLambdaR X C = 0 ↔ rowGradientMatrix X C = 0 := by
  simp [criticalLambdaR_def]

/-- Positivity characterization `0 < criticalLambdaR X C ↔ rowGradientMatrix X C ≠ 0`. -/
theorem criticalLambdaR_pos_iff {X : Matrix m n ℝ} {C : Matrix m c ℝ} :
    0 < criticalLambdaR X C ↔ rowGradientMatrix X C ≠ 0 := by
  rw [(criticalLambdaR_nonneg X C).lt_iff_ne, ne_comm, not_iff_not]
  exact criticalLambdaR_eq_zero_iff

/-- Columnwise dot-product identity
`⟪X, C * W * X⟫_ℝ = ∑ j, (rowGradientMatrix X C).col j ⬝ᵥ W.col j`. -/
theorem frobenius_inner_rowGradientMatrix_eq_sum_dotProduct (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    (W : Matrix c m ℝ) :
    ⟪X, C * W * X⟫_ℝ = ∑ j : m, (rowGradientMatrix X C).col j ⬝ᵥ W.col j := by
  have hadj : ⟪X, C * W * X⟫_ℝ = ⟪rowGradientMatrix X C, W⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, rowGradientMatrix_eq,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
    have htr : (Cᵀ * X * Xᵀ)ᵀ * W = X * (Xᵀ * C * W) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have hassoc : Xᵀ * (C * W * X) = (Xᵀ * C * W) * X := by simp only [Matrix.mul_assoc]
    rw [htr, hassoc, Matrix.trace_mul_comm (Xᵀ * C * W) X]
  rw [hadj, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]; rfl

/-- Exact quadratic expansion of `rowObjective X C lamR W` around `W = 0`. -/
theorem rowObjective_eq_quad_expansion (X : Matrix m n ℝ) (C : Matrix m c ℝ) (lamR : ℝ)
    (W : Matrix c m ℝ) :
    rowObjective X C lamR W =
      ‖C * W * X‖ ^ 2 + ‖X‖ ^ 2 + lamR * colLinftyPenalty W -
        2 * ∑ j : m, (rowGradientMatrix X C).col j ⬝ᵥ W.col j := by
  rw [rowObjective_def, norm_sub_sq_real, frobenius_inner_rowGradientMatrix_eq_sum_dotProduct]
  ring

private lemma two_mul_sum_dotProduct_le_mul_colLinftyPenalty (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    {lamR : ℝ} (hlam : criticalLambdaR X C ≤ lamR) (W : Matrix c m ℝ) :
    2 * ∑ j : m, (rowGradientMatrix X C).col j ⬝ᵥ W.col j ≤ lamR * colLinftyPenalty W := by
  rw [colLinftyPenalty_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : 2 * (∑ i : c, |rowGradientMatrix X C i j|) ≤ lamR := by
    have hle := col_l1_le_l1OpNorm (rowGradientMatrix X C) j
    rw [criticalLambdaR_def] at hlam; linarith
  have hdot := dotProduct_le_l1_mul_linfty ((rowGradientMatrix X C).col j) (W.col j)
  dsimp only [Matrix.col_apply] at hdot
  linarith [mul_le_mul_of_nonneg_right hcol (norm_nonneg (W.col j))]

/-- Sufficiency: if `criticalLambdaR X C ≤ lamR`, then `W = 0` globally minimizes
`rowObjective X C lamR` on `Set.univ`. -/
theorem isMinOn_rowObjective_zero_of_criticalLambdaR_le (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    {lamR : ℝ} (hlam : criticalLambdaR X C ≤ lamR) :
    IsMinOn (rowObjective X C lamR) Set.univ 0 := by
  rw [isMinOn_iff]; intro W _
  rw [rowObjective_zero_right, rowObjective_eq_quad_expansion]
  linarith [two_mul_sum_dotProduct_le_mul_colLinftyPenalty X C hlam W, sq_nonneg ‖C * W * X‖]

private lemma isMinOn_rowReshapedObjective_zero_iff_row (X : Matrix m n ℝ) (C : Matrix m c ℝ)
    (lamR : ℝ) :
    IsMinOn (rowReshapedObjective X C lamR) Set.univ 0 ↔
      IsMinOn (rowObjective X C lamR) Set.univ 0 := by
  rw [isMinOn_iff, isMinOn_iff]
  have hzero : (0 : Matrix c m ℝ).vec = 0 := Matrix.vec_zero
  refine ⟨fun h W _ ↦ ?_, fun h w _ ↦ ?_⟩
  · rw [← rowReshapedObjective_vec X C lamR 0, ← rowReshapedObjective_vec X C lamR W, hzero]
    exact h W.vec (Set.mem_univ _)
  · let W : Matrix c m ℝ := (Matrix.vecLinearEquiv ℝ c m).symm w
    have hw : W.vec = w := by
      rw [← Matrix.coe_vecLinearEquiv (R := ℝ)]
      exact (Matrix.vecLinearEquiv ℝ c m).apply_symm_apply w
    rw [← hzero, ← hw, rowReshapedObjective_vec, rowReshapedObjective_vec]
    exact h W (Set.mem_univ _)

/-- Sufficiency for the reshaped row objective: if `criticalLambdaR X C ≤ lamR`, then `0` globally
minimizes `rowReshapedObjective X C lamR` on `Set.univ`. -/
theorem isMinOn_rowReshapedObjective_zero_of_criticalLambdaR_le (X : Matrix m n ℝ)
    (C : Matrix m c ℝ) {lamR : ℝ} (hlam : criticalLambdaR X C ≤ lamR) :
    IsMinOn (rowReshapedObjective X C lamR) Set.univ 0 :=
  (isMinOn_rowReshapedObjective_zero_iff_row X C lamR).mpr
    (isMinOn_rowObjective_zero_of_criticalLambdaR_le X C hlam)

private lemma col_dotProduct_le_half_of_isMinOn_rowObjective_zero (X : Matrix m n ℝ)
    (C : Matrix m c ℝ) {lamR : ℝ} (hmin : IsMinOn (rowObjective X C lamR) Set.univ 0)
    (j₀ : m) (y : c → ℝ) :
    (rowGradientMatrix X C).col j₀ ⬝ᵥ y ≤ (lamR / 2) * ‖y‖ := by
  classical
  let E : Matrix c m ℝ := Matrix.of fun i j ↦ if j = j₀ then y i else 0
  have hE_col : ∀ j : m, E.col j = if j = j₀ then y else 0 := fun j ↦ by
    ext i; dsimp only [E, Matrix.col_apply, Matrix.of_apply]; split_ifs <;> rfl
  have hE_pen : ∀ {t : ℝ}, 0 < t → colLinftyPenalty (t • E) = t * ‖y‖ := fun {t} ht ↦ by
    rw [colLinftyPenalty_eq_rowLinftyPenalty_transpose, transpose_smul, rowLinftyPenalty_smul,
      abs_of_pos ht, ← colLinftyPenalty_eq_rowLinftyPenalty_transpose, colLinftyPenalty_def]
    have hsum : (∑ j : m, ‖E.col j‖) = ∑ j : m, if j = j₀ then ‖y‖ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hE_col j]; split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq' Finset.univ j₀]; simp
  have hE_dot : (∑ j : m, (rowGradientMatrix X C).col j ⬝ᵥ E.col j) =
      (rowGradientMatrix X C).col j₀ ⬝ᵥ y := by
    have hsum : (∑ j : m, (rowGradientMatrix X C).col j ⬝ᵥ E.col j) =
        ∑ j : m, if j = j₀ then (rowGradientMatrix X C).col j₀ ⬝ᵥ y else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hE_col j]; split_ifs with hj
        · subst hj; rfl
        · exact dotProduct_zero _
    rw [hsum, Finset.sum_ite_eq' Finset.univ j₀]; simp
  have ht_ineq : ∀ {t : ℝ}, 0 < t →
      2 * ((rowGradientMatrix X C).col j₀ ⬝ᵥ y) - lamR * ‖y‖ ≤ t * ‖C * E * X‖ ^ 2 := by
    intro t ht
    have hle := (isMinOn_iff.mp hmin) (t • E) (Set.mem_univ _)
    rw [rowObjective_zero_right, rowObjective_eq_quad_expansion, hE_pen ht] at hle
    have hnorm : ‖C * (t • E) * X‖ ^ 2 = t ^ 2 * ‖C * E * X‖ ^ 2 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
    have hdot_t : (∑ j : m, (rowGradientMatrix X C).col j ⬝ᵥ (t • E).col j) =
        t * ((rowGradientMatrix X C).col j₀ ⬝ᵥ y) := by
      rw [← hE_dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦
        dotProduct_smul t ((rowGradientMatrix X C).col j) (E.col j)
    rw [hnorm, hdot_t] at hle
    exact le_of_mul_le_mul_left (a := t) (by linarith) ht
  by_contra hlt; push Not at hlt
  set δ : ℝ := 2 * ((rowGradientMatrix X C).col j₀ ⬝ᵥ y) - lamR * ‖y‖
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let D : ℝ := 2 * (‖C * E * X‖ ^ 2 + 1)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hstep := ht_ineq (div_pos hδ hD)
  have h1 : (δ / D) * ‖C * E * X‖ ^ 2 < (δ / D) * (‖C * E * X‖ ^ 2 + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos hδ hD)
  have h2 : (δ / D) * (‖C * E * X‖ ^ 2 + 1) = δ / 2 := by dsimp only [D]; field_simp
  linarith

/-- Exact row critical-threshold equivalence: when `m` and `c` are nonempty, `0` globally
minimizes `rowObjective X C lamR` on `Set.univ` if and only if `criticalLambdaR X C ≤ lamR`. -/
theorem isMinOn_rowObjective_zero_iff [Nonempty m] [Nonempty c] (X : Matrix m n ℝ)
    (C : Matrix m c ℝ) (lamR : ℝ) :
    IsMinOn (rowObjective X C lamR) Set.univ 0 ↔ criticalLambdaR X C ≤ lamR := by
  refine ⟨fun hmin ↦ ?_, isMinOn_rowObjective_zero_of_criticalLambdaR_le X C⟩
  have hcol : ∀ j : m, (∑ i : c, |rowGradientMatrix X C i j|) ≤ lamR / 2 := fun j ↦ by
    have h2 := two_mul_l1_le_of_dotProduct_le_half_mul_linfty ((rowGradientMatrix X C).col j)
      (col_dotProduct_le_half_of_isMinOn_rowObjective_zero X C hmin j)
    dsimp only [Matrix.col_apply] at h2; linarith
  obtain ⟨j₀⟩ := ‹Nonempty m›
  have hj₀ : 0 ≤ lamR / 2 := (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans (hcol j₀)
  have hnorm : l1OpNorm (rowGradientMatrix X C) ≤ lamR / 2 := (l1OpNorm_le_iff hj₀).mpr hcol
  rw [criticalLambdaR_def]; linarith

/-- Reshaped row critical-threshold equivalence: when `m` and `c` are nonempty, `0` globally
minimizes `rowReshapedObjective X C lamR` on `Set.univ` if and only if
`criticalLambdaR X C ≤ lamR`. -/
theorem isMinOn_rowReshapedObjective_zero_iff [Nonempty m] [Nonempty c] (X : Matrix m n ℝ)
    (C : Matrix m c ℝ) (lamR : ℝ) :
    IsMinOn (rowReshapedObjective X C lamR) Set.univ 0 ↔ criticalLambdaR X C ≤ lamR :=
  (isMinOn_rowReshapedObjective_zero_iff_row X C lamR).trans
    (isMinOn_rowObjective_zero_iff X C lamR)

/-- `criticalLambdaR X C` is the least regularization parameter `lamR : ℝ` for which `W = 0` is a
global minimizer of `rowObjective X C lamR` when `m` and `c` are nonempty. -/
theorem isLeast_criticalLambdaR [Nonempty m] [Nonempty c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) :
    IsLeast {lamR : ℝ | IsMinOn (rowObjective X C lamR) Set.univ 0} (criticalLambdaR X C) :=
  ⟨isMinOn_rowObjective_zero_of_criticalLambdaR_le X C le_rfl,
    fun lamR hmin ↦ (isMinOn_rowObjective_zero_iff X C lamR).mp hmin⟩

/-- Strict uniqueness of the zero minimizer at and above `criticalLambdaR X C`: when
`rowGradientMatrix X C ≠ 0` and `criticalLambdaR X C ≤ lamR`, `W = 0` is the unique global
minimizer of `rowObjective X C lamR`. -/
theorem isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_le {X : Matrix m n ℝ}
    {C : Matrix m c ℝ} (hN : rowGradientMatrix X C ≠ 0) {lamR : ℝ}
    (hlam : criticalLambdaR X C ≤ lamR) (W : Matrix c m ℝ) :
    IsMinOn (rowObjective X C lamR) Set.univ W ↔ W = 0 := by
  refine ⟨fun hW ↦ ?_, fun h ↦ h ▸ isMinOn_rowObjective_zero_of_criticalLambdaR_le X C hlam⟩
  have hle := (isMinOn_iff.mp hW) 0 (Set.mem_univ 0)
  rw [rowObjective_zero_right, rowObjective_eq_quad_expansion] at hle
  have hpen := two_mul_sum_dotProduct_le_mul_colLinftyPenalty X C hlam W
  have hsq_zero : ‖C * W * X‖ ^ 2 = 0 := by linarith [sq_nonneg ‖C * W * X‖]
  have hCWX : C * W * X = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hdot_zero : (∑ j : m, (rowGradientMatrix X C).col j ⬝ᵥ W.col j) = 0 := by
    rw [← frobenius_inner_rowGradientMatrix_eq_sum_dotProduct, hCWX, inner_zero_right]
  have hlam_pen : lamR * colLinftyPenalty W = 0 := by linarith
  have hlam_pos : 0 < lamR := (criticalLambdaR_pos_iff.mpr hN).trans_le hlam
  exact colLinftyPenalty_eq_zero_iff.mp ((mul_eq_zero.mp hlam_pen).resolve_left hlam_pos.ne')

/-- Strict-threshold uniqueness of the zero minimizer strictly above `criticalLambdaR X C`:
whenever `criticalLambdaR X C < lamR` (even if `Cᵀ * X = 0`), `W = 0` is the unique global
minimizer of `rowObjective X C lamR`. -/
theorem isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_lt (X : Matrix m n ℝ)
    (C : Matrix m c ℝ) {lamR : ℝ} (hlam : criticalLambdaR X C < lamR) (W : Matrix c m ℝ) :
    IsMinOn (rowObjective X C lamR) Set.univ W ↔ W = 0 := by
  refine ⟨fun hW ↦ ?_, fun h ↦ h ▸ isMinOn_rowObjective_zero_of_criticalLambdaR_le X C hlam.le⟩
  have hle := (isMinOn_iff.mp hW) 0 (Set.mem_univ 0)
  rw [rowObjective_zero_right, rowObjective_eq_quad_expansion] at hle
  have hpen := two_mul_sum_dotProduct_le_mul_colLinftyPenalty X C le_rfl W
  have hgap : 0 < lamR - criticalLambdaR X C := sub_pos.mpr hlam
  have hdiff : (lamR - criticalLambdaR X C) * colLinftyPenalty W ≤ 0 := by
    linarith [sq_nonneg ‖C * W * X‖]
  have hpen0 : colLinftyPenalty W ≤ 0 := nonpos_of_mul_nonpos_right hdiff hgap
  exact colLinftyPenalty_eq_zero_iff.mp (le_antisymm hpen0 (colLinftyPenalty_nonneg W))

/-- When `rowGradientMatrix X C ≠ 0` and `criticalLambdaR X C ≤ lamR`, every global minimizer `W`
of `rowObjective X C lamR` selects zero rows (`nonzeroColIndices W = ∅`). -/
theorem nonzeroColIndices_eq_empty_of_isMinOn_rowObjective {X : Matrix m n ℝ}
    {C : Matrix m c ℝ} (hN : rowGradientMatrix X C ≠ 0) {lamR : ℝ}
    (hlam : criticalLambdaR X C ≤ lamR) {W : Matrix c m ℝ}
    (hW : IsMinOn (rowObjective X C lamR) Set.univ W) :
    nonzeroColIndices W = ∅ :=
  nonzeroColIndices_eq_empty_iff.mpr
    ((isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_le hN hlam W).mp hW)

end CriticalLambdaRow

section CriticalLambdaColumn

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma colObjective_eq_rowObjective_transpose (X : Matrix m n ℝ) (lamC : ℝ)
    (W : Matrix n m ℝ) :
    colObjective X lamC W = rowObjective Xᵀ Xᵀ lamC Wᵀ := by
  rw [rowObjective_eq_frobenius_transpose, transpose_transpose, transpose_transpose,
    colObjective_def]

private lemma isMinOn_colObjective_iff_rowObjective_transpose (X : Matrix m n ℝ) (lamC : ℝ)
    (W : Matrix n m ℝ) :
    IsMinOn (colObjective X lamC) Set.univ W ↔
      IsMinOn (rowObjective Xᵀ Xᵀ lamC) Set.univ Wᵀ := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun h V _ ↦ ?_, fun h V _ ↦ ?_⟩
  · have hV := h Vᵀ (Set.mem_univ _)
    rwa [colObjective_eq_rowObjective_transpose X lamC W,
      colObjective_eq_rowObjective_transpose X lamC Vᵀ, transpose_transpose] at hV
  · have hV := h Vᵀ (Set.mem_univ _)
    rwa [← colObjective_eq_rowObjective_transpose X lamC W,
      ← colObjective_eq_rowObjective_transpose X lamC V] at hV

private lemma rowGradientMatrix_transpose_self (X : Matrix m n ℝ) :
    rowGradientMatrix Xᵀ Xᵀ = (colGradientMatrix X)ᵀ := by
  rw [rowGradientMatrix_eq, colGradientMatrix_eq]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

private lemma criticalLambdaR_transpose_self (X : Matrix m n ℝ) :
    criticalLambdaR Xᵀ Xᵀ = criticalLambdaC X := by
  rw [criticalLambdaR_def, criticalLambdaC_def, l1OpNorm_def, rowGradientMatrix_transpose_self,
    transpose_transpose]

/-- Explicit rowwise `ℓ_1` supremum formula for `criticalLambdaC X` when `n` is nonempty. -/
theorem criticalLambdaC_eq_two_mul_sup'_row_l1 [Nonempty n] (X : Matrix m n ℝ) :
    criticalLambdaC X =
      2 * Finset.univ.sup' Finset.univ_nonempty
        (fun i : n ↦ ∑ j : m, |colGradientMatrix X i j|) := by
  rw [criticalLambdaC_def, linftyOpNorm_eq_sup'_row_l1]

/-- `colGradientMatrix X = Xᵀ * X * Xᵀ` vanishes if and only if `X = 0`. -/
theorem colGradientMatrix_eq_zero_iff {X : Matrix m n ℝ} :
    colGradientMatrix X = 0 ↔ X = 0 := by
  rw [← transpose_eq_zero, ← rowGradientMatrix_transpose_self, rowGradientMatrix_eq_zero_iff,
    transpose_transpose]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hXt : (Xᵀ)ᴴ * Xᵀ = 0 := by rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  exact transpose_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hXt)

/-- `criticalLambdaC 0` equals `0`. -/
@[simp]
theorem criticalLambdaC_zero : criticalLambdaC (0 : Matrix m n ℝ) = 0 := by
  simp [criticalLambdaC_def]

/-- `criticalLambdaC X` vanishes if and only if `X = 0`. -/
@[simp]
theorem criticalLambdaC_eq_zero_iff {X : Matrix m n ℝ} :
    criticalLambdaC X = 0 ↔ X = 0 := by
  rw [criticalLambdaC_def, mul_eq_zero, linftyOpNorm_eq_zero_iff, colGradientMatrix_eq_zero_iff]
  exact or_iff_right two_ne_zero

/-- Positivity characterization `0 < criticalLambdaC X ↔ X ≠ 0`. -/
theorem criticalLambdaC_pos_iff {X : Matrix m n ℝ} :
    0 < criticalLambdaC X ↔ X ≠ 0 := by
  rw [(criticalLambdaC_nonneg X).lt_iff_ne, ne_comm, not_iff_not]
  exact criticalLambdaC_eq_zero_iff

/-- Rowwise dot-product identity `⟪X, X * W * X⟫_ℝ = ∑ i, colGradientMatrix X i ⬝ᵥ W i`. -/
theorem frobenius_inner_colGradientMatrix_eq_sum_dotProduct (X : Matrix m n ℝ)
    (W : Matrix n m ℝ) :
    ⟪X, X * W * X⟫_ℝ = ∑ i : n, colGradientMatrix X i ⬝ᵥ W i := by
  have hadj : ⟪X, X * W * X⟫_ℝ = ⟪colGradientMatrix X, W⟫_ℝ := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, colGradientMatrix_eq,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
    have htr : (Xᵀ * X * Xᵀ)ᵀ * W = X * (Xᵀ * X * W) := by
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    have hassoc : Xᵀ * (X * W * X) = (Xᵀ * X * W) * X := by simp only [Matrix.mul_assoc]
    rw [htr, hassoc, Matrix.trace_mul_comm (Xᵀ * X * W) X]
  rw [hadj, Matrix.frobenius_real_inner_eq_sum_mul]; rfl

/-- Exact quadratic expansion of `colObjective X lamC W` around `W = 0`. -/
theorem colObjective_eq_quad_expansion (X : Matrix m n ℝ) (lamC : ℝ) (W : Matrix n m ℝ) :
    colObjective X lamC W =
      ‖X * W * X‖ ^ 2 + ‖X‖ ^ 2 + lamC * rowLinftyPenalty W -
        2 * ∑ i : n, colGradientMatrix X i ⬝ᵥ W i := by
  rw [colObjective_def, norm_sub_sq_real, frobenius_inner_colGradientMatrix_eq_sum_dotProduct]
  ring

/-- Sufficiency: if `criticalLambdaC X ≤ lamC`, then `W = 0` globally minimizes
`colObjective X lamC` on `Set.univ`. -/
theorem isMinOn_colObjective_zero_of_criticalLambdaC_le (X : Matrix m n ℝ) {lamC : ℝ}
    (hlam : criticalLambdaC X ≤ lamC) :
    IsMinOn (colObjective X lamC) Set.univ 0 := by
  rw [isMinOn_colObjective_iff_rowObjective_transpose, transpose_zero]
  exact isMinOn_rowObjective_zero_of_criticalLambdaR_le Xᵀ Xᵀ
    ((criticalLambdaR_transpose_self X).trans_le hlam)

private lemma isMinOn_colReshapedObjective_zero_iff_col (X : Matrix m n ℝ) (lamC : ℝ) :
    IsMinOn (colReshapedObjective X lamC) Set.univ 0 ↔
      IsMinOn (colObjective X lamC) Set.univ 0 := by
  rw [isMinOn_iff, isMinOn_iff]
  have hzero : (0 : Matrix n m ℝ).vec = 0 := Matrix.vec_zero
  refine ⟨fun h W _ ↦ ?_, fun h w _ ↦ ?_⟩
  · rw [← colReshapedObjective_vec X lamC 0, ← colReshapedObjective_vec X lamC W, hzero]
    exact h W.vec (Set.mem_univ _)
  · let W : Matrix n m ℝ := (Matrix.vecLinearEquiv ℝ n m).symm w
    have hw : W.vec = w := by
      rw [← Matrix.coe_vecLinearEquiv (R := ℝ)]
      exact (Matrix.vecLinearEquiv ℝ n m).apply_symm_apply w
    rw [← hzero, ← hw, colReshapedObjective_vec, colReshapedObjective_vec]
    exact h W (Set.mem_univ _)

/-- Sufficiency for the reshaped objective: if `criticalLambdaC X ≤ lamC`, then `0` globally
minimizes `colReshapedObjective X lamC` on `Set.univ`. -/
theorem isMinOn_colReshapedObjective_zero_of_criticalLambdaC_le (X : Matrix m n ℝ) {lamC : ℝ}
    (hlam : criticalLambdaC X ≤ lamC) :
    IsMinOn (colReshapedObjective X lamC) Set.univ 0 :=
  (isMinOn_colReshapedObjective_zero_iff_col X lamC).mpr
    (isMinOn_colObjective_zero_of_criticalLambdaC_le X hlam)

/-- Exact column critical-threshold equivalence: when `m` and `n` are nonempty, `0` globally
minimizes `colObjective X lamC` on `Set.univ` if and only if `criticalLambdaC X ≤ lamC`. -/
theorem isMinOn_colObjective_zero_iff [Nonempty m] [Nonempty n] (X : Matrix m n ℝ) (lamC : ℝ) :
    IsMinOn (colObjective X lamC) Set.univ 0 ↔ criticalLambdaC X ≤ lamC := by
  rw [isMinOn_colObjective_iff_rowObjective_transpose, transpose_zero,
    isMinOn_rowObjective_zero_iff, criticalLambdaR_transpose_self]

/-- Reshaped column critical-threshold equivalence: when `m` and `n` are nonempty, `0` globally
minimizes `colReshapedObjective X lamC` on `Set.univ` if and only if `criticalLambdaC X ≤ lamC`. -/
theorem isMinOn_colReshapedObjective_zero_iff [Nonempty m] [Nonempty n] (X : Matrix m n ℝ)
    (lamC : ℝ) :
    IsMinOn (colReshapedObjective X lamC) Set.univ 0 ↔ criticalLambdaC X ≤ lamC :=
  (isMinOn_colReshapedObjective_zero_iff_col X lamC).trans
    (isMinOn_colObjective_zero_iff X lamC)

/-- `criticalLambdaC X` is the least regularization parameter `lamC : ℝ` for which `W = 0` is a
global minimizer of `colObjective X lamC` when `m` and `n` are nonempty. -/
theorem isLeast_criticalLambdaC [Nonempty m] [Nonempty n] (X : Matrix m n ℝ) :
    IsLeast {lamC : ℝ | IsMinOn (colObjective X lamC) Set.univ 0} (criticalLambdaC X) :=
  ⟨isMinOn_colObjective_zero_of_criticalLambdaC_le X le_rfl,
    fun lamC hmin ↦ (isMinOn_colObjective_zero_iff X lamC).mp hmin⟩

/-- Strict uniqueness of the zero minimizer at and above `criticalLambdaC X`: when `X ≠ 0` and
`criticalLambdaC X ≤ lamC`, `W = 0` is the unique global minimizer of `colObjective X lamC`. -/
theorem isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_le {X : Matrix m n ℝ} (hX : X ≠ 0)
    {lamC : ℝ} (hlam : criticalLambdaC X ≤ lamC) (W : Matrix n m ℝ) :
    IsMinOn (colObjective X lamC) Set.univ W ↔ W = 0 := by
  have hN : rowGradientMatrix Xᵀ Xᵀ ≠ 0 := by
    rw [rowGradientMatrix_transpose_self, ne_eq, transpose_eq_zero, colGradientMatrix_eq_zero_iff]
    exact hX
  rw [isMinOn_colObjective_iff_rowObjective_transpose,
    isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_le hN
      ((criticalLambdaR_transpose_self X).trans_le hlam),
    transpose_eq_zero]

/-- Strict-threshold uniqueness of the zero minimizer strictly above `criticalLambdaC X`:
whenever `criticalLambdaC X < lamC` (even if `X = 0`), `W = 0` is the unique global minimizer
of `colObjective X lamC`. -/
theorem isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_lt (X : Matrix m n ℝ) {lamC : ℝ}
    (hlam : criticalLambdaC X < lamC) (W : Matrix n m ℝ) :
    IsMinOn (colObjective X lamC) Set.univ W ↔ W = 0 := by
  rw [isMinOn_colObjective_iff_rowObjective_transpose,
    isMinOn_rowObjective_iff_eq_zero_of_criticalLambdaR_lt Xᵀ Xᵀ
      ((criticalLambdaR_transpose_self X).trans_lt hlam),
    transpose_eq_zero]

/-- When `X ≠ 0` and `criticalLambdaC X ≤ lamC`, every global minimizer `W` of
`colObjective X lamC` selects zero columns (`nonzeroRowIndices W = ∅`). -/
theorem nonzeroRowIndices_eq_empty_of_isMinOn_colObjective {X : Matrix m n ℝ} (hX : X ≠ 0)
    {lamC : ℝ} (hlam : criticalLambdaC X ≤ lamC) {W : Matrix n m ℝ}
    (hW : IsMinOn (colObjective X lamC) Set.univ W) :
    nonzeroRowIndices W = ∅ :=
  nonzeroRowIndices_eq_empty_iff.mpr
    ((isMinOn_colObjective_iff_eq_zero_of_criticalLambdaC_le hX hlam W).mp hW)

end CriticalLambdaColumn

/-! ### 3. Moore–Penrose Middle Factor Optimality and Bisection Invariants -/

section MiddleFactorAndBisection

private lemma frobenius_inner_hermitian_mul_mul {p q : Type*} [Fintype p] [Fintype q]
    {P : Matrix p p ℝ} {Q : Matrix q q ℝ} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (A B : Matrix p q ℝ) :
    ⟪P * A * Q, B⟫_ℝ = ⟪A, P * B * Q⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hconj : (P * A * Q)ᴴ * B = Q * (Aᴴ * P * B) := by
    rw [conjTranspose_mul, conjTranspose_mul, hP.eq, hQ.eq]; simp only [Matrix.mul_assoc]
  rw [hconj, Matrix.trace_mul_comm Q (Aᴴ * P * B)]; simp only [Matrix.mul_assoc]

section CurMiddleFactor

variable {m n c r : Type*} [Fintype m] [Fintype n] [Fintype c] [Fintype r]

/-- The CUR residual `X - curApproximation C X R` is Frobenius-orthogonal to every matrix of the
form `C * V * R`. -/
theorem frobenius_inner_sub_curApproximation_mul_eq_zero (C : Matrix m c ℝ) (X : Matrix m n ℝ)
    (R : Matrix r n ℝ) (V : Matrix c r ℝ) :
    ⟪X - curApproximation C X R, C * V * R⟫_ℝ = 0 := by
  have hproj_approx : curApproximation C X R = (C * C.pinv) * X * (R.pinv * R) := by
    rw [curApproximation_def, curMiddleFactor_def]; simp only [Matrix.mul_assoc]
  rw [inner_sub_left, hproj_approx,
    frobenius_inner_hermitian_mul_mul C.isHermitian_mul_pinv R.isHermitian_pinv_mul]
  have hproj : (C * C.pinv) * (C * V * R) * (R.pinv * R) = C * V * R := by
    calc (C * C.pinv) * (C * V * R) * (R.pinv * R)
        = (C * C.pinv * C) * V * (R * R.pinv * R) := by simp only [Matrix.mul_assoc]
      _ = C * V * R := by rw [C.mul_pinv_mul_self, R.mul_pinv_mul_self]
  rw [hproj, sub_self]

/-- Pythagorean Frobenius-norm decomposition for any candidate middle factor `U : Matrix c r ℝ`:
the squared residual `‖X - C * U * R‖ ^ 2` equals
`‖X - curApproximation C X R‖ ^ 2 + ‖C * (curMiddleFactor C X R - U) * R‖ ^ 2`. -/
theorem curResidual_sq_eq_add_sq (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ)
    (U : Matrix c r ℝ) :
    ‖X - C * U * R‖ ^ 2 =
      ‖X - curApproximation C X R‖ ^ 2 + ‖C * (curMiddleFactor C X R - U) * R‖ ^ 2 := by
  have hsplit : X - C * U * R =
      (X - curApproximation C X R) + C * (curMiddleFactor C X R - U) * R := by
    rw [curApproximation_def, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [hsplit, norm_add_sq_real,
    frobenius_inner_sub_curApproximation_mul_eq_zero C X R (curMiddleFactor C X R - U)]
  ring

/-- `curMiddleFactor C X R = C.pinv * X * R.pinv` globally minimizes the squared Frobenius residual
`U ↦ ‖X - C * U * R‖ ^ 2` on `Set.univ`. -/
theorem isMinOn_curMiddleFactor_sq (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ) :
    IsMinOn (fun U : Matrix c r ℝ ↦ ‖X - C * U * R‖ ^ 2) Set.univ (curMiddleFactor C X R) := by
  rw [isMinOn_iff]; intro U _
  rw [← curApproximation_def, curResidual_sq_eq_add_sq]
  linarith [sq_nonneg ‖C * (curMiddleFactor C X R - U) * R‖]

/-- `curMiddleFactor C X R = C.pinv * X * R.pinv` globally minimizes the Frobenius residual
`U ↦ ‖X - C * U * R‖` on `Set.univ`. -/
theorem isMinOn_curMiddleFactor (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ) :
    IsMinOn (fun U : Matrix c r ℝ ↦ ‖X - C * U * R‖) Set.univ (curMiddleFactor C X R) := by
  rw [isMinOn_iff]; intro U hU
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((isMinOn_iff.mp (isMinOn_curMiddleFactor_sq C X R)) U hU)

/-- A middle factor `U : Matrix c r ℝ` minimizes `V ↦ ‖X - C * V * R‖` on `Set.univ` if and only if
`C * U * R = curApproximation C X R`. -/
theorem isMinOn_curResidual_iff (C : Matrix m c ℝ) (X : Matrix m n ℝ) (R : Matrix r n ℝ)
    (U : Matrix c r ℝ) :
    IsMinOn (fun V : Matrix c r ℝ ↦ ‖X - C * V * R‖) Set.univ U ↔
      C * U * R = curApproximation C X R := by
  rw [isMinOn_iff]
  refine ⟨fun hU ↦ ?_, fun hEq V hV ↦ ?_⟩
  · have hle : ‖X - C * U * R‖ ≤ ‖X - curApproximation C X R‖ := by
      rw [curApproximation_def]; exact hU (curMiddleFactor C X R) (Set.mem_univ _)
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    have hpyth := curResidual_sq_eq_add_sq C X R U
    have hdiff_sq : ‖C * (curMiddleFactor C X R - U) * R‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖C * (curMiddleFactor C X R - U) * R‖]
    have hdiff := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
    rw [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] at hdiff
    rw [curApproximation_def, hdiff]
  · rw [hEq, curApproximation_def]
    exact (isMinOn_iff.mp (isMinOn_curMiddleFactor C X R)) V hV

/-- Orthogonal Frobenius-norm decomposition among least-squares middle factors: if `U` globally
minimizes `V ↦ ‖X - C * V * R‖`, then
`‖U‖ ^ 2 = ‖curMiddleFactor C X R‖ ^ 2 + ‖U - curMiddleFactor C X R‖ ^ 2`. -/
theorem norm_sq_eq_norm_sq_curMiddleFactor_add_of_isMinOn (C : Matrix m c ℝ) (X : Matrix m n ℝ)
    (R : Matrix r n ℝ) {U : Matrix c r ℝ}
    (hU : IsMinOn (fun V : Matrix c r ℝ ↦ ‖X - C * V * R‖) Set.univ U) :
    ‖U‖ ^ 2 = ‖curMiddleFactor C X R‖ ^ 2 + ‖U - curMiddleFactor C X R‖ ^ 2 := by
  have hCUR : C * U * R = curApproximation C X R := (isMinOn_curResidual_iff C X R U).mp hU
  let U₀ : Matrix c r ℝ := curMiddleFactor C X R
  have hU₀_proj : (C.pinv * C) * U * (R * R.pinv) = U₀ := by
    calc (C.pinv * C) * U * (R * R.pinv)
        = C.pinv * (C * U * R) * R.pinv := by simp only [Matrix.mul_assoc]
      _ = (C.pinv * C * C.pinv) * X * (R.pinv * R * R.pinv) := by
          rw [hCUR, curApproximation_def, curMiddleFactor_def]; simp only [Matrix.mul_assoc]
      _ = U₀ := by rw [C.pinv_mul_self_mul_pinv, R.pinv_mul_self_mul_pinv, ← curMiddleFactor_def]
  have hU₀_idem : (C.pinv * C) * U₀ * (R * R.pinv) = U₀ := by
    calc (C.pinv * C) * U₀ * (R * R.pinv)
        = (C.pinv * C * C.pinv) * C * U * (R * (R.pinv * R * R.pinv)) := by
            rw [← hU₀_proj]; simp only [Matrix.mul_assoc]
      _ = U₀ := by rw [C.pinv_mul_self_mul_pinv, R.pinv_mul_self_mul_pinv, hU₀_proj]
  have horth : ⟪U₀, U - U₀⟫_ℝ = 0 := by
    rw [inner_sub_right]
    have hinner : ⟪U₀, U⟫_ℝ = ⟪U₀, U₀⟫_ℝ := by
      calc ⟪U₀, U⟫_ℝ = ⟪(C.pinv * C) * U₀ * (R * R.pinv), U⟫_ℝ := by rw [hU₀_idem]
        _ = ⟪U₀, (C.pinv * C) * U * (R * R.pinv)⟫_ℝ :=
            frobenius_inner_hermitian_mul_mul C.isHermitian_pinv_mul R.isHermitian_mul_pinv U₀ U
        _ = ⟪U₀, U₀⟫_ℝ := by rw [hU₀_proj]
    rw [hinner, sub_self]
  calc ‖U‖ ^ 2 = ‖U₀ + (U - U₀)‖ ^ 2 := congrArg (fun M ↦ ‖M‖ ^ 2) (add_sub_cancel U₀ U).symm
    _ = ‖U₀‖ ^ 2 + 2 * ⟪U₀, U - U₀⟫_ℝ + ‖U - U₀‖ ^ 2 := norm_add_sq_real U₀ (U - U₀)
    _ = ‖U₀‖ ^ 2 + ‖U - U₀‖ ^ 2 := by rw [horth]; ring

/-- Minimum-norm optimality of `curMiddleFactor C X R`: among all global minimizers `U` of the
CUR Frobenius residual `V ↦ ‖X - C * V * R‖`, `curMiddleFactor C X R` has minimum Frobenius
norm. -/
theorem norm_curMiddleFactor_le_of_isMinOn (C : Matrix m c ℝ) (X : Matrix m n ℝ)
    (R : Matrix r n ℝ) {U : Matrix c r ℝ}
    (hU : IsMinOn (fun V : Matrix c r ℝ ↦ ‖X - C * V * R‖) Set.univ U) :
    ‖curMiddleFactor C X R‖ ≤ ‖U‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_norm_sq_curMiddleFactor_add_of_isMinOn C X R hU]
  linarith [sq_nonneg ‖U - curMiddleFactor C X R‖]

/-- Strict uniqueness of minimum Frobenius norm among least-squares middle factors: for any global
minimizer `U` of `V ↦ ‖X - C * V * R‖`, `‖U‖ = ‖curMiddleFactor C X R‖` holds if and only if
`U = curMiddleFactor C X R`. -/
theorem norm_eq_norm_curMiddleFactor_iff_of_isMinOn (C : Matrix m c ℝ) (X : Matrix m n ℝ)
    (R : Matrix r n ℝ) {U : Matrix c r ℝ}
    (hU : IsMinOn (fun V : Matrix c r ℝ ↦ ‖X - C * V * R‖) Set.univ U) :
    ‖U‖ = ‖curMiddleFactor C X R‖ ↔ U = curMiddleFactor C X R := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg norm h⟩
  have hpyth := norm_sq_eq_norm_sq_curMiddleFactor_add_of_isMinOn C X R hU
  rw [hnorm] at hpyth
  have hdiff_sq : ‖U - curMiddleFactor C X R‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))

end CurMiddleFactor

section BisectionAndMonotonicity

/-- Single bisection bracket update `(lamMin, lamMax) ↦ (lamMin', lamMax')` comparing the number
`count` of selected nonzero rows/columns against `target` (`count = n_c` or `n_r`, antitone in
`λ`). When `count < target` (`n_c < c`), `λ` is too large so `λ_max` decreases to `mid`; when
`target < count` (`c < n_c`), `λ` is too small so `λ_min` increases to `mid`.
Repairs the inverted branch updates in Algorithm 1 lines 8–12 and 22–26 (`main.tex:200-204`,
`214-218`); see `Errata.lean` and `README.md#formalization-notes`. -/
@[nolint defsWithUnderscore]
noncomputable def curBisectionStep (target count : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (p.1 + p.2) / 2
  if count < target then (p.1, mid)
  else if target < count then (mid, p.2)
  else p

/-- Definitional unfolding of `curBisectionStep`. -/
theorem curBisectionStep_def (target count : ℕ) (p : ℝ × ℝ) :
    curBisectionStep target count p =
      if count < target then (p.1, (p.1 + p.2) / 2)
      else if target < count then ((p.1 + p.2) / 2, p.2)
      else p := by rfl

/-- When `count = target`, `curBisectionStep` leaves the bracket unchanged. -/
@[simp]
theorem curBisectionStep_eq_self (target : ℕ) (p : ℝ × ℝ) :
    curBisectionStep target target p = p := by
  simp [curBisectionStep_def]

/-- `curBisectionStep` preserves bracket validity `p.1 ≤ p.2`. -/
theorem curBisectionStep_le_of_le (target count : ℕ) {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    (curBisectionStep target count p).1 ≤ (curBisectionStep target count p).2 := by
  rw [curBisectionStep_def]; split_ifs <;> linarith

/-- Whenever `count ≠ target` and `p.1 ≤ p.2`, the midpoint `(p.1 + p.2) / 2` lies in the updated
bracket `Set.Icc (curBisectionStep target count p).1 (curBisectionStep target count p).2`. -/
theorem midpoint_mem_Icc_curBisectionStep {target count : ℕ} (hne : count ≠ target)
    {p : ℝ × ℝ} (hp : p.1 ≤ p.2) :
    (p.1 + p.2) / 2 ∈
      Set.Icc (curBisectionStep target count p).1 (curBisectionStep target count p).2 := by
  rw [Set.mem_Icc, curBisectionStep_def]
  split_ifs with hlt hgt
  · exact ⟨by linarith, le_rfl⟩
  · exact ⟨le_rfl, by linarith⟩
  · exact (hne (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt))).elim

/-- Width-halving invariant: whenever `count ≠ target`, `curBisectionStep` halves `p.2 - p.1`. -/
theorem curBisectionStep_width {target count : ℕ} (hne : count ≠ target) (p : ℝ × ℝ) :
    (curBisectionStep target count p).2 - (curBisectionStep target count p).1 =
      (p.2 - p.1) / 2 := by
  rw [curBisectionStep_def]
  split_ifs with hlt hgt
  · ring
  · ring
  · exact (hne (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt))).elim

/-- Bracket containment invariant: if `countFn : ℝ → ℕ` is antitone on `Set.Icc p.1 p.2` and
`lam ∈ Set.Icc p.1 p.2` satisfies `countFn lam = target`, then `lam` remains in the updated
bracket `curBisectionStep target (countFn ((p.1 + p.2) / 2)) p`. -/
theorem mem_Icc_curBisectionStep_of_antitoneOn {countFn : ℝ → ℕ} {target : ℕ} {p : ℝ × ℝ}
    (hp : p.1 ≤ p.2) (hanti : AntitoneOn countFn (Set.Icc p.1 p.2))
    {lam : ℝ} (hlam : lam ∈ Set.Icc p.1 p.2) (htgt : countFn lam = target) :
    lam ∈ Set.Icc (curBisectionStep target (countFn ((p.1 + p.2) / 2)) p).1
      (curBisectionStep target (countFn ((p.1 + p.2) / 2)) p).2 := by
  have hmid : (p.1 + p.2) / 2 ∈ Set.Icc p.1 p.2 := ⟨by linarith, by linarith⟩
  rw [Set.mem_Icc, curBisectionStep_def]
  split_ifs with hlt hgt
  · refine ⟨hlam.1, ?_⟩
    by_contra hnot
    have hle : countFn lam ≤ countFn ((p.1 + p.2) / 2) := hanti hmid hlam (not_le.mp hnot).le
    omega
  · refine ⟨?_, hlam.2⟩
    by_contra hnot
    have hle : countFn ((p.1 + p.2) / 2) ≤ countFn lam := hanti hlam hmid (not_le.mp hnot).le
    omega
  · exact hlam

/-- Endpoint bracket invariant: if `countFn p.2 ≤ target ≤ countFn p.1`, then the updated bracket
`next = curBisectionStep target (countFn ((p.1 + p.2) / 2)) p` preserves
`countFn next.2 ≤ target ≤ countFn next.1`. -/
theorem bracket_curBisectionStep_of_antitoneOn {countFn : ℝ → ℕ} {target : ℕ} (p : ℝ × ℝ)
    (hlo : countFn p.2 ≤ target) (hhi : target ≤ countFn p.1) :
    let next := curBisectionStep target (countFn ((p.1 + p.2) / 2)) p
    countFn next.2 ≤ target ∧ target ≤ countFn next.1 := by
  dsimp only
  rw [curBisectionStep_def]
  split_ifs with hlt hgt
  · exact ⟨Nat.le_of_lt hlt, hhi⟩
  · exact ⟨hlo, Nat.le_of_lt hgt⟩
  · exact ⟨hlo, hhi⟩

/-- Regularizer monotonicity along the row-selection regularization path: if `lam₁ < lam₂` and
`W₁`, `W₂` globally minimize `rowObjective X C lam₁` and `rowObjective X C lam₂`, respectively,
then `colLinftyPenalty W₂ ≤ colLinftyPenalty W₁`. -/
theorem colLinftyPenalty_le_of_isMinOn_rowObjective {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    {W₁ W₂ : Matrix c m ℝ} (hW₁ : IsMinOn (rowObjective X C lam₁) Set.univ W₁)
    (hW₂ : IsMinOn (rowObjective X C lam₂) Set.univ W₂) :
    colLinftyPenalty W₂ ≤ colLinftyPenalty W₁ := by
  have h1 := (isMinOn_iff.mp hW₁) W₂ (Set.mem_univ W₂)
  have h2 := (isMinOn_iff.mp hW₂) W₁ (Set.mem_univ W₁)
  rw [rowObjective_def, rowObjective_def] at h1 h2
  have hprod : (lam₂ - lam₁) * (colLinftyPenalty W₂ - colLinftyPenalty W₁) ≤ 0 := by linarith
  linarith [nonpos_of_mul_nonpos_right hprod (sub_pos.mpr hlam)]

/-- Along any regularization family `lam ↦ W_of lam` of global minimizers of `rowObjective X C lam`
on `s : Set ℝ`, the columnwise `ℓ_∞` penalty `lam ↦ colLinftyPenalty (W_of lam)` is antitone
(`AntitoneOn`). -/
theorem antitoneOn_colLinftyPenalty_of_isMinOn {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {s : Set ℝ}
    (W_of : ℝ → Matrix c m ℝ)
    (hmin : ∀ lam ∈ s, IsMinOn (rowObjective X C lam) Set.univ (W_of lam)) :
    AntitoneOn (fun lam ↦ colLinftyPenalty (W_of lam)) s := by
  intro lam₁ h₁ lam₂ h₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact colLinftyPenalty_le_of_isMinOn_rowObjective X C hlt (hmin lam₁ h₁) (hmin lam₂ h₂)

/-- Squared-residual monotonicity along the row-selection regularization path: if `0 ≤ lam₁`,
`lam₁ < lam₂`, and `W₁`, `W₂` globally minimize `rowObjective X C lam₁` and
`rowObjective X C lam₂`, then `‖X - C * W₁ * X‖ ^ 2 ≤ ‖X - C * W₂ * X‖ ^ 2`. -/
theorem residual_sq_le_of_isMinOn_rowObjective {m n c : Type*} [Fintype m] [Fintype n]
    [Fintype c] (X : Matrix m n ℝ) (C : Matrix m c ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁)
    (hlam : lam₁ < lam₂) {W₁ W₂ : Matrix c m ℝ}
    (hW₁ : IsMinOn (rowObjective X C lam₁) Set.univ W₁)
    (hW₂ : IsMinOn (rowObjective X C lam₂) Set.univ W₂) :
    ‖X - C * W₁ * X‖ ^ 2 ≤ ‖X - C * W₂ * X‖ ^ 2 := by
  have hpen := colLinftyPenalty_le_of_isMinOn_rowObjective X C hlam hW₁ hW₂
  have h1 := (isMinOn_iff.mp hW₁) W₂ (Set.mem_univ W₂)
  rw [rowObjective_def, rowObjective_def] at h1
  linarith [mul_le_mul_of_nonneg_left hpen hlam₁]

/-- Regularizer monotonicity along the column-selection regularization path: if `lam₁ < lam₂` and
`W₁`, `W₂` globally minimize `colObjective X lam₁` and `colObjective X lam₂`, respectively, then
`rowLinftyPenalty W₂ ≤ rowLinftyPenalty W₁`. -/
theorem rowLinftyPenalty_le_of_isMinOn_colObjective {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) {W₁ W₂ : Matrix n m ℝ}
    (hW₁ : IsMinOn (colObjective X lam₁) Set.univ W₁)
    (hW₂ : IsMinOn (colObjective X lam₂) Set.univ W₂) :
    rowLinftyPenalty W₂ ≤ rowLinftyPenalty W₁ := by
  have hW₂' : rowLinftyPenalty W₂ = colLinftyPenalty W₂ᵀ := by
    rw [colLinftyPenalty_eq_rowLinftyPenalty_transpose, transpose_transpose]
  have hW₁' : rowLinftyPenalty W₁ = colLinftyPenalty W₁ᵀ := by
    rw [colLinftyPenalty_eq_rowLinftyPenalty_transpose, transpose_transpose]
  rw [hW₂', hW₁']
  exact colLinftyPenalty_le_of_isMinOn_rowObjective Xᵀ Xᵀ hlam
    ((isMinOn_colObjective_iff_rowObjective_transpose X lam₁ W₁).mp hW₁)
    ((isMinOn_colObjective_iff_rowObjective_transpose X lam₂ W₂).mp hW₂)

/-- Along any regularization family `lam ↦ W_of lam` of global minimizers of `colObjective X lam`
on `s : Set ℝ`, the rowwise `ℓ_∞` penalty `lam ↦ rowLinftyPenalty (W_of lam)` is antitone
(`AntitoneOn`). -/
theorem antitoneOn_rowLinftyPenalty_of_isMinOn {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {s : Set ℝ} (W_of : ℝ → Matrix n m ℝ)
    (hmin : ∀ lam ∈ s, IsMinOn (colObjective X lam) Set.univ (W_of lam)) :
    AntitoneOn (fun lam ↦ rowLinftyPenalty (W_of lam)) s := by
  intro lam₁ h₁ lam₂ h₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact rowLinftyPenalty_le_of_isMinOn_colObjective X hlt (hmin lam₁ h₁) (hmin lam₂ h₂)

/-- Squared-residual monotonicity along the column-selection regularization path: if `0 ≤ lam₁`,
`lam₁ < lam₂`, and `W₁`, `W₂` globally minimize `colObjective X lam₁` and `colObjective X lam₂`,
then `‖X - X * W₁ * X‖ ^ 2 ≤ ‖X - X * W₂ * X‖ ^ 2`. -/
theorem residual_sq_le_of_isMinOn_colObjective {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂)
    {W₁ W₂ : Matrix n m ℝ} (hW₁ : IsMinOn (colObjective X lam₁) Set.univ W₁)
    (hW₂ : IsMinOn (colObjective X lam₂) Set.univ W₂) :
    ‖X - X * W₁ * X‖ ^ 2 ≤ ‖X - X * W₂ * X‖ ^ 2 := by
  have hpen := rowLinftyPenalty_le_of_isMinOn_colObjective X hlam hW₁ hW₂
  have h1 := (isMinOn_iff.mp hW₁) W₂ (Set.mem_univ W₂)
  rw [colObjective_def, colObjective_def] at h1
  linarith [mul_le_mul_of_nonneg_left hpen hlam₁]

end BisectionAndMonotonicity

end MiddleFactorAndBisection

end Papers.arxiv_2505_16032
