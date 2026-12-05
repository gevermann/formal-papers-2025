module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.Defs
public import Papers.arxiv_2501_15940.InvariantDirections

import Papers.arxiv_2501_15940.DominationToSingular

/-!
# Example 1 and Remark 1: Bounded $\mathrm{GL}(2, \mathbb{R})$-Sequence with (SVG) Without (FI)

This module formalizes Example `\label{example}` and the subsequent Remark 1 of
`main.tex` (`arXiv:2501.15940`, Section 1, L229–308): a bounded
invertible sequence $B(j) = D(j + 1) \Lambda(j) D(j)^{-1}$ whose invariant line sections
$E^u, E^s$ satisfy conditions (a), (b), and (d) of Definition `\label{d:domination}` and whose
singular values satisfy (SVG) with $(C, \mu) = (1, 4)$, yet whose projective separation
$d(E^u(j), E^s(j)) \le 2^{1 - \lvert j\rvert}$ tends to $0$ (condition (c) fails) and for which
(FI) and dominated splitting fail. It also characterizes the hull $\mathrm{Hull}(B)$ and formally
refutes Remark 1 (L306–308).

## Main declarations

* `Papers.«arxiv-2501.15940».exampleLambda`, `Papers.«arxiv-2501.15940».exampleD`,
  `Papers.«arxiv-2501.15940».exampleB`, `Papers.«arxiv-2501.15940».exampleEu`,
  `Papers.«arxiv-2501.15940».exampleEs`: the diagonal sequence $\Lambda$, conjugacy $D$,
  conjugated sequence $B$, and invariant line sections $E^u, E^s$.
* `exampleD_det`, `exampleD_det_ne_zero`, `exampleD_inv_eq`, `exampleB_eq`, `exampleB_det`,
  `exampleB_det_ne_zero`, `exampleB_isBoundedSeq`: closed-form entries, invertibility, and uniform
  boundedness of $B$.
* `exampleEu_isBInvariant`, `exampleEs_isBInvariant`, `exampleB_domination_step_one`,
  `exampleB_norm_ge_three`, `cp1Dist_exampleEu_exampleEs_le`,
  `not_exists_pos_le_cp1Dist_example`: verification of conditions (a), (b), (d) and failure of (c)
  in Definition `\label{d:domination}`.
* `seqProd_exampleB_eq`, `seqProd_exampleB_det_ne_zero`, `sigma1_seqProd_exampleB_ge`,
  `sigma1_seqProd_exampleB_le`, `sigma2_seqProd_exampleB_le`,
  `sigma2_seqProd_exampleB_literal_counterexample`,
  `not_forall_sigma2_seqProd_exampleB_literal`: iterated products $B_n(j)$ and two-sided singular
  value bounds.
* `sigma2_exampleB_lt`, `exampleB_hasSVGWith`, `exampleB_hasSVG`,
  `sigma1_seqProd_exampleB_ratio_le`, `exampleB_not_hasFI`,
  `exampleB_not_hasDominatedSplitting`: verification of (SVG) and failure of (FI) and dominated
  splitting.
* `exampleBInfty`, `seqHull_exampleB_eq`, `exampleBInfty_not_hasSVG`, `sLim_exampleB`,
  `uLim_exampleB`, `uLim_ne_sLim_of_mem_seqHull_exampleB_hasSVG`,
  `not_exists_mem_seqHull_exampleB_hasSVG_and_uLim_eq_sLim`: complete characterization of
  $\mathrm{Hull}(B)$ and refutation of Remark 1 (L306–308).

## Source correspondence

Citing `main.tex` (`arXiv:2501.15940`, Section 1):
* L231–235 (`\label{example}`): `exampleLambda`, `exampleD`, `exampleB`, `exampleB_eq`,
  `exampleB_isBoundedSeq`, `exampleB_det_ne_zero`.
* L238–250: `exampleEu`, `exampleEs`, `exampleEu_isBInvariant`, `exampleEs_isBInvariant`,
  `exampleB_domination_step_one`, `exampleB_norm_ge_three`, `cp1Dist_exampleEu_exampleEs_le`,
  `not_exists_pos_le_cp1Dist_example`.
* L252–272 (`\eqref{eq:sigma2_example1}`, `\eqref{eq:sigma1_example1}`): `seqProd_exampleB_eq`,
  `sigma2_seqProd_exampleB_le`, `sigma1_seqProd_exampleB_ge`, `sigma1_seqProd_exampleB_le`.
* L273–304: `sigma2_exampleB_lt`, `exampleB_hasSVGWith`, `exampleB_hasSVG`,
  `sigma1_seqProd_exampleB_ratio_le`, `exampleB_not_hasFI`,
  `exampleB_not_hasDominatedSplitting`.
* L306–308 (Remark 1): `exampleBInfty`, `seqHull_exampleB_eq`, `exampleBInfty_not_hasSVG`,
  `sLim_exampleB`, `uLim_exampleB`, `uLim_ne_sLim_of_mem_seqHull_exampleB_hasSVG`,
  `not_exists_mem_seqHull_exampleB_hasSVG_and_uLim_eq_sLim`.

-/

public section

noncomputable section

open Filter Matrix Metric Set
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2501_15940

open TauCeti.ComplexProjectiveSpace

/-! ### 1. Definitions and elementary power-of-two helpers -/

section Definitions

/-- Diagonal sequence $\Lambda(j) = \mathrm{diag}(2^{2 - \lvert j\rvert}, 2^{-\lvert j\rvert})$
of Example `\label{example}` (L231). -/
def exampleLambda (j : ℤ) : Mat2ℂ :=
  Matrix.diagonal ![((2 : ℝ) ^ (2 - |j|) : ℂ), ((2 : ℝ) ^ (-|j|) : ℂ)]

/-- Unfolding identity for `exampleLambda`. -/
theorem exampleLambda_def (j : ℤ) :
    exampleLambda j =
      Matrix.diagonal ![((2 : ℝ) ^ (2 - |j|) : ℂ), ((2 : ℝ) ^ (-|j|) : ℂ)] := by rfl

/-- Conjugacy sequence $D(j) = \begin{pmatrix} 1 & 1 \\ 0 & 2^{-\lvert j\rvert} \end{pmatrix}$
of Example `\label{example}` (L231). -/
def exampleD (j : ℤ) : Mat2ℂ :=
  Matrix.of ![![(1 : ℂ), 1], ![0, ((2 : ℝ) ^ (-|j|) : ℂ)]]

/-- Unfolding identity for `exampleD`. -/
theorem exampleD_def (j : ℤ) :
    exampleD j = Matrix.of ![![(1 : ℂ), 1], ![0, ((2 : ℝ) ^ (-|j|) : ℂ)]] := by rfl

/-- Conjugated matrix sequence $B(j) = D(j + 1) \Lambda(j) D(j)^{-1}$ of Example `\label{example}`
(L234). -/
def exampleB (j : ℤ) : Mat2ℂ :=
  exampleD (j + 1) * exampleLambda j * (exampleD j)⁻¹

/-- Unfolding identity for `exampleB`. -/
theorem exampleB_def (j : ℤ) :
    exampleB j = exampleD (j + 1) * exampleLambda j * (exampleD j)⁻¹ := by rfl

/-- Unstable invariant line section $E^u(j) = \mathrm{span}\{(1, 0)^T\} = [1 : 0]$ of Example
`\label{example}` (L240). -/
def exampleEu (_ : ℤ) : CP1 :=
  cp1Zero

/-- Unfolding identity for `exampleEu`. -/
theorem exampleEu_def (j : ℤ) : exampleEu j = cp1Zero := by rfl

/-- Stable invariant line section $E^s(j) = \mathrm{span}\{(1, 2^{-\lvert j\rvert})^T\}$ of
Example `\label{example}` (L240). -/
def exampleEs (j : ℤ) : CP1 :=
  cp1Affine (((2 : ℝ) ^ (-|j|) : ℝ) : ℂ)

/-- Unfolding identity for `exampleEs`. -/
theorem exampleEs_def (j : ℤ) :
    exampleEs j = cp1Affine (((2 : ℝ) ^ (-|j|) : ℝ) : ℂ) := by rfl

private lemma two_zpow_pos (m : ℤ) : (0 : ℝ) < (2 : ℝ) ^ m :=
  zpow_pos (by norm_num) m

private lemma two_zpow_ne_zero (m : ℤ) : ((2 : ℝ) ^ m : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_zpow]
  exact Complex.ofReal_ne_zero.2 (two_zpow_pos m).ne'

private lemma two_zpow_mul (a b : ℤ) :
    ((2 : ℝ) ^ a : ℂ) * ((2 : ℝ) ^ b : ℂ) = ((2 : ℝ) ^ (a + b) : ℂ) :=
  (zpow_add₀ (by norm_num : ((2 : ℝ) : ℂ) ≠ 0) a b).symm

private lemma norm_two_zpow_coe (m : ℤ) : ‖((2 : ℝ) ^ m : ℂ)‖ = (2 : ℝ) ^ m := by
  rw [← Complex.ofReal_zpow, Complex.norm_real, Real.norm_of_nonneg (two_zpow_pos m).le]

private lemma prod_two_zpow_coe (s : Finset ℕ) (f : ℕ → ℤ) :
    ∏ k ∈ s, ((2 : ℝ) ^ (f k) : ℂ) = ((2 : ℝ) ^ (∑ k ∈ s, f k) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, two_zpow_mul]

end Definitions

/-! ### 2. Explicit matrix formulas, invertibility, and uniform boundedness -/

section MatrixFormulas

/-- Determinant of `exampleD j`: $\det D(j) = 2^{-\lvert j\rvert}$. -/
theorem exampleD_det (j : ℤ) : (exampleD j).det = ((2 : ℝ) ^ (-|j|) : ℂ) := by
  rw [exampleD_def, Matrix.det_fin_two]
  simp

/-- Every conjugacy matrix `exampleD j` is invertible. -/
theorem exampleD_det_ne_zero (j : ℤ) : (exampleD j).det ≠ 0 := by
  rw [exampleD_det]
  exact two_zpow_ne_zero _

/-- Explicit inverse of `exampleD j`:
$D(j)^{-1} = \begin{pmatrix} 1 & -2^{\lvert j\rvert} \\ 0 & 2^{\lvert j\rvert} \end{pmatrix}$. -/
theorem exampleD_inv_eq (j : ℤ) :
    (exampleD j)⁻¹ = Matrix.of ![![(1 : ℂ), -((2 : ℝ) ^ |j| : ℂ)], ![0, ((2 : ℝ) ^ |j| : ℂ)]] := by
  apply Matrix.inv_eq_right_inv
  ext i k
  fin_cases i <;> fin_cases k
  · simp [exampleD_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [exampleD_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [exampleD_def, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [Fin.mk_one, Fin.isValue, exampleD_def, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      zero_mul, zero_add, Matrix.one_apply_eq]
    rw [two_zpow_mul, neg_add_cancel, zpow_zero]

/-- Closed-form matrix formula for `exampleB j` (L234):
$B(j) = \begin{pmatrix} 2^{2 - \lvert j\rvert} & -3 \\ 0 & 2^{-\lvert j+1\rvert} \end{pmatrix}$. -/
theorem exampleB_eq (j : ℤ) :
    exampleB j =
      Matrix.of ![![((2 : ℝ) ^ (2 - |j|) : ℂ), -3], ![0, ((2 : ℝ) ^ (-|j + 1|) : ℂ)]] := by
  rw [exampleB_def, exampleD_inv_eq, exampleD_def, exampleLambda_def]
  ext i k
  fin_cases i <;> fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, mul_zero,
      add_zero, zero_add, one_mul, mul_one]
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, add_zero, zero_add, one_mul, mul_neg]
    rw [two_zpow_mul, two_zpow_mul]
    have h1 : 2 - |j| + |j| = (2 : ℤ) := by ring
    have h2 : -|j| + |j| = (0 : ℤ) := by ring
    rw [h1, h2]
    norm_num
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true,
      one_ne_zero, mul_zero, zero_mul, add_zero, mul_one]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.diagonal_apply_ne,
      ne_eq, not_false_eq_true, one_ne_zero, Matrix.diagonal_apply_eq, mul_zero, zero_mul, zero_add]
    rw [mul_assoc, two_zpow_mul, neg_add_cancel, zpow_zero, mul_one]

/-- Determinant of `exampleB j`: $\det B(j) = 2^{2 - \lvert j\rvert - \lvert j + 1\rvert}$. -/
theorem exampleB_det (j : ℤ) :
    (exampleB j).det = ((2 : ℝ) ^ (2 - |j| - |j + 1|) : ℂ) := by
  rw [exampleB_eq, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, sub_zero]
  rw [two_zpow_mul]
  rfl

/-- Every matrix `exampleB j` is invertible ($\mathrm{GL}(2, \mathbb{R})$-valued). -/
theorem exampleB_det_ne_zero (j : ℤ) : (exampleB j).det ≠ 0 := by
  rw [exampleB_det]
  exact two_zpow_ne_zero _

/-- The sequence `exampleB` is uniformly bounded in $\ell^\infty(\mathbb{Z}, \mathrm{M}(2,
\mathbb{C}))$. -/
theorem exampleB_isBoundedSeq : IsBoundedSeq exampleB := by
  rw [isBoundedSeq_def]
  refine ⟨9, by norm_num, fun j ↦ ?_⟩
  have hmax : maxNorm (exampleB j) ≤ 4 := by
    rw [maxNorm_def, exampleB_eq]
    have h00 : ‖((2 : ℝ) ^ (2 - |j|) : ℂ)‖ ≤ 4 := by
      rw [norm_two_zpow_coe]
      calc (2 : ℝ) ^ (2 - |j|) ≤ (2 : ℝ) ^ (2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg j])
        _ = 4 := by norm_num
    have h01 : ‖(-3 : ℂ)‖ ≤ 4 := by norm_num
    have h10 : ‖(0 : ℂ)‖ ≤ 4 := by norm_num
    have h11 : ‖((2 : ℝ) ^ (-|j + 1|) : ℂ)‖ ≤ 4 := by
      rw [norm_two_zpow_coe]
      calc (2 : ℝ) ^ (-|j + 1|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg (j + 1)])
        _ ≤ 4 := by norm_num
    simpa only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using max_le (max_le h00 h01) (max_le h10 h11)
  have hnorm : ‖exampleB j‖ ≤ 8 := by
    calc ‖exampleB j‖ = sigma1 (exampleB j) := (sigma1_def _).symm
      _ ≤ 2 * maxNorm (exampleB j) := sigma1_le_two_mul_maxNorm _
      _ ≤ 8 := by linarith
  linarith

end MatrixFormulas

/-! ### 3. Conditions (a), (b), (d) and failure of (c) (`\label{d:domination}`) -/

section DominationConditions

/-- Condition (a) for $E^u$: `exampleEu` is `exampleB`-invariant (L238–241). -/
theorem exampleEu_isBInvariant : IsBInvariant exampleB exampleEu := by
  rw [isBInvariant_def]
  intro j
  rw [exampleEu_def, exampleEu_def, cp1Zero_eq_cp1Affine,
    lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (exampleB_det_ne_zero j) _)]
  have hden : exampleB j 0 0 + exampleB j 0 1 * 0 ≠ 0 := by
    rw [exampleB_eq]
    simpa using two_zpow_ne_zero (2 - |j|)
  rw [matAct_cp1Affine (exampleB j) 0 hden]
  congr 1
  rw [exampleB_eq]
  simp

/-- Condition (a) for $E^s$: `exampleEs` is `exampleB`-invariant (L238–241). -/
theorem exampleEs_isBInvariant : IsBInvariant exampleB exampleEs := by
  rw [isBInvariant_def]
  intro j
  rw [exampleEs_def, exampleEs_def, Complex.ofReal_zpow, Complex.ofReal_zpow,
    lineInvariant_iff_matAct_eq (notInKernel_of_det_ne_zero (exampleB_det_ne_zero j) _)]
  have hpow : ((2 : ℝ) ^ (2 - |j|) : ℂ) = 4 * ((2 : ℝ) ^ (-|j|) : ℂ) := by
    have hsplit : (2 : ℤ) - |j| = 2 + (-|j|) := by ring
    rw [hsplit, ← two_zpow_mul]
    norm_num
  have hden_eq : exampleB j 0 0 + exampleB j 0 1 * ((2 : ℝ) ^ (-|j|) : ℂ) =
      ((2 : ℝ) ^ (-|j|) : ℂ) := by
    rw [exampleB_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hpow]
    ring
  have hden : exampleB j 0 0 + exampleB j 0 1 * ((2 : ℝ) ^ (-|j|) : ℂ) ≠ 0 := by
    rw [hden_eq]
    exact two_zpow_ne_zero _
  rw [matAct_cp1Affine (exampleB j) _ hden]
  congr 1
  rw [hden_eq, exampleB_eq]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    zero_add]
  exact mul_div_cancel_right₀ _ (two_zpow_ne_zero _)

/-- Condition (b) at step $N = 1$ (L242–246): for every $j \in \mathbb{Z}$ and all unit vectors
$u \in E^u(j)$, $s \in E^s(j)$, $2 \|B(j) s\| < \|B(j) u\|$. -/
theorem exampleB_domination_step_one (j : ℤ) (u s : EuclideanSpace ℂ (Fin 2))
    (hu_norm : ‖u‖ = 1) (hu_mem : u ∈ lineSubmodule (exampleEu j))
    (hs_norm : ‖s‖ = 1) (hs_mem : s ∈ lineSubmodule (exampleEs j)) :
    2 * ‖(exampleB j).toEuclideanLin s‖ < ‖(exampleB j).toEuclideanLin u‖ := by
  let vu : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ (0 : ℂ)))
  let vs : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1
      (fun _ : Fin 1 ↦ ((2 : ℝ) ^ (-|j|) : ℂ)))
  let vs1 : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1
      (fun _ : Fin 1 ↦ ((2 : ℝ) ^ (-|j + 1|) : ℂ)))
  have hvu_ne : vu ≠ 0 := by
    intro h; simpa [vu] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  have hvs_ne : vs ≠ 0 := by
    intro h; simpa [vs] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
  have hvu_norm : ‖vu‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [vu]
  have hvs_0 : vs 0 = 1 := by simp [vs]
  have hvs_1 : vs 1 = ((2 : ℝ) ^ (-|j|) : ℂ) := by simp [vs]
  have hvs1_0 : vs1 0 = 1 := by simp [vs1]
  have hvs1_1 : vs1 1 = ((2 : ℝ) ^ (-|j + 1|) : ℂ) := by simp [vs1]
  have hvs_sq : ‖vs‖ ^ 2 = 1 + ((2 : ℝ) ^ (-|j|)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hvs_0, hvs_1, norm_one, one_pow,
      norm_two_zpow_coe]
  have hvs1_sq : ‖vs1‖ ^ 2 = 1 + ((2 : ℝ) ^ (-|j + 1|)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hvs1_0, hvs1_1, norm_one, one_pow,
      norm_two_zpow_coe]
  have hvs_gt_one : 1 < ‖vs‖ := by
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ (-|j|)) ^ 2 := pow_pos (two_zpow_pos _) 2
    nlinarith [hvs_sq, norm_nonneg vs]
  have hvs1_lt_two : ‖vs1‖ < 2 := by
    have hle : (2 : ℝ) ^ (-|j + 1|) ≤ 1 := by
      calc (2 : ℝ) ^ (-|j + 1|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg (j + 1)])
        _ = 1 := by norm_num
    have hsq_le : ((2 : ℝ) ^ (-|j + 1|)) ^ 2 ≤ 1 := by
      nlinarith [two_zpow_pos (-|j + 1|)]
    nlinarith [hvs1_sq, norm_nonneg vs1]
  have hline_u : lineSubmodule (exampleEu j) = ℂ ∙ vu := by
    rw [exampleEu_def, cp1Zero_eq_cp1Affine, cp1Affine_eq_ofNeZero 0, lineSubmodule_ofNeZero hvu_ne]
  have hline_s : lineSubmodule (exampleEs j) = ℂ ∙ vs := by
    rw [exampleEs_def, Complex.ofReal_zpow, cp1Affine_eq_ofNeZero, lineSubmodule_ofNeZero hvs_ne]
  rw [hline_u, Submodule.mem_span_singleton] at hu_mem
  rw [hline_s, Submodule.mem_span_singleton] at hs_mem
  rcases hu_mem with ⟨cu, rfl⟩
  rcases hs_mem with ⟨cs, rfl⟩
  have hcu_norm : ‖cu‖ = 1 := by
    rw [norm_smul, hvu_norm, mul_one] at hu_norm
    exact hu_norm
  have hcs_norm : ‖cs‖ * ‖vs‖ = 1 := by
    simpa [norm_smul] using hs_norm
  have hBvu : (exampleB j).toEuclideanLin vu = ((2 : ℝ) ^ (2 - |j|) : ℂ) • vu := by
    ext i
    fin_cases i
    · simp [vu, exampleB_eq, toEuclideanLin, dotProduct, Fin.sum_univ_two]
    · simp [vu, exampleB_eq, toEuclideanLin, dotProduct, Fin.sum_univ_two]
  have hpow : ((2 : ℝ) ^ (2 - |j|) : ℂ) = 4 * ((2 : ℝ) ^ (-|j|) : ℂ) := by
    have hsplit : (2 : ℤ) - |j| = 2 + (-|j|) := by ring
    rw [hsplit, ← two_zpow_mul]
    norm_num
  have hBvs : (exampleB j).toEuclideanLin vs = ((2 : ℝ) ^ (-|j|) : ℂ) • vs1 := by
    ext i
    fin_cases i
    · change (exampleB j *ᵥ vs.ofLp) 0 = ((2 : ℝ) ^ (-|j|) : ℂ) * vs1.ofLp 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvs_0, hvs_1, hvs1_0, exampleB_eq]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one]
      rw [hpow]
      ring
    · change (exampleB j *ᵥ vs.ofLp) 1 = ((2 : ℝ) ^ (-|j|) : ℂ) * vs1.ofLp 1
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvs_0, hvs_1, hvs1_1, exampleB_eq]
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, zero_mul, zero_add]
      ring
  have hnorm_Bu : ‖(exampleB j).toEuclideanLin (cu • vu)‖ = 4 * (2 : ℝ) ^ (-|j|) := by
    rw [map_smul, hBvu, norm_smul, norm_smul, hcu_norm, hvu_norm, one_mul, mul_one,
      norm_two_zpow_coe]
    have hsplit : (2 : ℤ) - |j| = 2 + (-|j|) := by ring
    rw [hsplit, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hnorm_Bs : ‖(exampleB j).toEuclideanLin (cs • vs)‖ =
      ‖cs‖ * ((2 : ℝ) ^ (-|j|) * ‖vs1‖) := by
    rw [map_smul, hBvs, norm_smul, norm_smul, norm_two_zpow_coe]
  rw [hnorm_Bu, hnorm_Bs]
  have hvs_pos : 0 < ‖vs‖ := by linarith
  have hcs_lt : ‖cs‖ < 1 := by nlinarith
  have hcs_nn : 0 ≤ ‖cs‖ := norm_nonneg cs
  have hprod_lt : ‖cs‖ * ‖vs1‖ < 2 := by nlinarith [norm_nonneg vs1]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-|j|) := two_zpow_pos _
  nlinarith

/-- Condition (d) at step $N = 1$ (L246): $\|B(j)\| \ge 3$ for all $j \in \mathbb{Z}$. -/
theorem exampleB_norm_ge_three (j : ℤ) : 3 ≤ ‖exampleB j‖ := by
  calc (3 : ℝ) = ‖(exampleB j) 0 1‖ := by rw [exampleB_eq]; simp
    _ ≤ ‖exampleB j‖ := Matrix.norm_apply_le_l2_opNorm (exampleB j) 0 1

/-- Projective distance decay between $E^u(j)$ and $E^s(j)$ (L248):
$d(E^u(j), E^s(j)) \le 2^{1 - \lvert j\rvert}$. -/
theorem cp1Dist_exampleEu_exampleEs_le (j : ℤ) :
    cp1Dist (exampleEu j) (exampleEs j) ≤ (2 : ℝ) ^ (1 - |j|) := by
  rw [exampleEu_def, cp1Zero_eq_cp1Affine, exampleEs_def, Complex.ofReal_zpow,
    cp1Dist_affine_affine]
  simp only [zero_sub, norm_neg, norm_zero, sq, mul_zero, add_zero, one_mul, norm_two_zpow_coe]
  have hsq : 1 ≤ 1 + (2 : ℝ) ^ (-|j|) * (2 : ℝ) ^ (-|j|) := by
    nlinarith [two_zpow_pos (-|j|)]
  have hden : 1 ≤ Real.sqrt (1 + (2 : ℝ) ^ (-|j|) * (2 : ℝ) ^ (-|j|)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (2 : ℝ) ^ (-|j|) * (2 : ℝ) ^ (-|j|)) := Real.sqrt_le_sqrt hsq
  have hnum : 2 * (2 : ℝ) ^ (-|j|) = (2 : ℝ) ^ (1 - |j|) := by
    have hsplit : (1 : ℤ) - |j| = 1 + (-|j|) := by ring
    rw [hsplit, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hnum]
  exact div_le_self (two_zpow_pos _).le hden

/-- Failure of condition (c) of Definition `\label{d:domination}` (L248–250):
$\inf_{j \in \mathbb{Z}} d(E^u(j), E^s(j)) = 0$. -/
theorem not_exists_pos_le_cp1Dist_example :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℤ, δ ≤ cp1Dist (exampleEu j) (exampleEs j) := by
  rintro ⟨δ, hδ, hle⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hj := (hle (k + 1 : ℤ)).trans (cp1Dist_exampleEu_exampleEs_le (k + 1 : ℤ))
  have habs : |(k + 1 : ℤ)| = (k : ℤ) + 1 := abs_of_nonneg (by positivity)
  have hexp : (2 : ℝ) ^ (1 - |(k + 1 : ℤ)|) = (1 / 2 : ℝ) ^ k := by
    rw [habs, show (1 : ℤ) - ((k : ℤ) + 1) = -(k : ℤ) by ring, _root_.zpow_neg, zpow_natCast,
      one_div, inv_pow]
  linarith

end DominationConditions

/-! ### 4. Iterated products `seqProd exampleB n j` and singular value bounds -/

section IteratedProducts

private lemma sum_range_eq_zero_add_Ico {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range n, f k = f 0 + ∑ k ∈ Finset.Ico 1 n, f k := by
  have hset : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma sum_Ico_shift (a b : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.Ico a b, f (k + 1) = ∑ m ∈ Finset.Ico (a + 1) (b + 1), f m := by
  refine Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Ico] at hk ⊢; omega
  · simp only [Finset.mem_Ico] at hm
    exact ⟨m - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩

private lemma sum_range_abs_shift (n : ℕ) (j : ℤ) :
    ∑ k ∈ Finset.range (n + 1), |(j + 1) + (k : ℤ)| =
      ∑ m ∈ Finset.Ico 1 (n + 2), |j + (m : ℤ)| := by
  have h0 : Finset.range (n + 1) = Finset.Ico 0 (n + 1) := by
    ext k; simp
  rw [h0, ← sum_Ico_shift 0 (n + 1) (fun m ↦ |j + (m : ℤ)|)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring_nf

private lemma sum_Ico_abs_shift (n : ℕ) (j : ℤ) :
    ∑ k ∈ Finset.Ico 1 n, |(j + 1) + (k : ℤ)| =
      ∑ m ∈ Finset.Ico 2 (n + 1), |j + (m : ℤ)| := by
  rw [← sum_Ico_shift 1 n (fun m ↦ |j + (m : ℤ)|)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring_nf

/-- Explicit formula for the iterated product $B_n(j)$ for $n \ge 2$ (L256):
$B_n(j) = 2^{-\sum_{k=1}^{n-1} \lvert j+k\rvert}
\begin{pmatrix} 2^{2n - \lvert j\rvert} & -(2^{2n} - 1) \\ 0 & 2^{-\lvert j+n\rvert}
\end{pmatrix}$. -/
theorem seqProd_exampleB_eq (n : ℕ) (hn : 2 ≤ n) (j : ℤ) :
    seqProd exampleB n j =
      (((2 : ℝ) ^ (-(∑ k ∈ Finset.Ico 1 n, |j + k|))) : ℂ) •
        Matrix.of
          ![![((2 : ℝ) ^ ((2 * n : ℤ) - |j|) : ℂ), -(((2 : ℝ) ^ (2 * n) - 1 : ℝ) : ℂ)],
            ![0, ((2 : ℝ) ^ (-|j + n|) : ℂ)]] := by
  have hconj : ∀ k : ℤ, exampleB k * exampleD k = exampleD (k + 1) * exampleLambda k := by
    intro k
    rw [exampleB_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (exampleD_det_ne_zero k)), Matrix.mul_one]
  have hprod_mul : seqProd exampleB n j =
      exampleD (j + n) * seqProd exampleLambda n j * (exampleD j)⁻¹ := by
    have h := seqProd_mul_conj hconj n j
    calc seqProd exampleB n j
        = (seqProd exampleB n j * exampleD j) * (exampleD j)⁻¹ := by
          rw [Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (exampleD_det_ne_zero j)),
            Matrix.mul_one]
      _ = exampleD (j + n) * seqProd exampleLambda n j * (exampleD j)⁻¹ := by rw [h]
  have hlam : seqProd exampleLambda n j =
      Matrix.diagonal
        ![((2 : ℝ) ^ ((2 * n : ℤ) - ∑ k ∈ Finset.range n, |j + k|) : ℂ),
          ((2 : ℝ) ^ (-(∑ k ∈ Finset.range n, |j + k|)) : ℂ)] := by
    have hdiag := seqProd_diagonal (fun k ↦ ((2 : ℝ) ^ (2 - |k|) : ℂ))
      (fun k ↦ ((2 : ℝ) ^ (-|k|) : ℂ)) n j
    have hfun : (fun k ↦ Matrix.diagonal ![((2 : ℝ) ^ (2 - |k|) : ℂ), ((2 : ℝ) ^ (-|k|) : ℂ)]) =
        exampleLambda := by
      ext k i l; rfl
    rw [hfun] at hdiag
    rw [hdiag]
    congr 1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, prod_two_zpow_coe]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        prod_two_zpow_coe]
      congr 1
      rw [Finset.sum_neg_distrib]
  set S : ℤ := ∑ k ∈ Finset.range n, |j + k|
  set T : ℤ := ∑ k ∈ Finset.Ico 1 n, |j + k|
  have hST : S = |j| + T := by
    simpa [S, T] using sum_range_eq_zero_add_Ico (by omega : 1 ≤ n) (fun k ↦ |j + (k : ℤ)|)
  rw [hprod_mul, hlam, exampleD_inv_eq, exampleD_def]
  ext i k
  fin_cases i <;> fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, mul_zero,
      add_zero, zero_add, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
    rw [two_zpow_mul, hST]
    congr 1
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
      one_ne_zero, add_zero, zero_add, one_mul, mul_neg, Matrix.smul_apply, smul_eq_mul]
    rw [two_zpow_mul, two_zpow_mul, hST]
    have h1 : (2 * n : ℤ) - (|j| + T) + |j| = -T + ((2 * n : ℕ) : ℤ) := by push_cast; ring
    have h2 : -(|j| + T) + |j| = -T := by ring
    rw [h1, h2, ← two_zpow_mul, zpow_natCast]
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, not_false_eq_true,
      one_ne_zero, mul_zero, zero_mul, add_zero, mul_one, Matrix.smul_apply, smul_eq_mul]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.diagonal_apply_ne,
      ne_eq, not_false_eq_true, one_ne_zero, Matrix.diagonal_apply_eq, mul_zero, zero_mul,
      zero_add, Matrix.smul_apply, smul_eq_mul]
    rw [two_zpow_mul, two_zpow_mul, two_zpow_mul, hST]
    congr 1
    ring

/-- Every iterated product `seqProd exampleB n j` is invertible. -/
theorem seqProd_exampleB_det_ne_zero (n : ℕ) (j : ℤ) : (seqProd exampleB n j).det ≠ 0 := by
  rw [det_seqProd]
  exact Finset.prod_ne_zero_iff.2 fun k _ ↦ exampleB_det_ne_zero _

/-- Every iterated product `seqProd exampleB n j` is nonzero. -/
theorem seqProd_exampleB_ne_zero (n : ℕ) (j : ℤ) : seqProd exampleB n j ≠ 0 := fun h ↦
  seqProd_exampleB_det_ne_zero n j (by rw [h, Matrix.det_zero])

/-- Lower bound on $\sigma_1(B_n(j))$ for $n \ge 2$ (`\eqref{eq:sigma1_example1}`, L271):
$2^{-\sum_{k=1}^{n-1} \lvert j+k\rvert} (2^{2n} - 1) \le \sigma_1(B_n(j))$. -/
theorem sigma1_seqProd_exampleB_ge (n : ℕ) (hn : 2 ≤ n) (j : ℤ) :
    (2 : ℝ) ^ (-(∑ k ∈ Finset.Ico 1 n, |j + k|)) * ((2 : ℝ) ^ (2 * n) - 1) ≤
      sigma1 (seqProd exampleB n j) := by
  rw [seqProd_exampleB_eq n hn j, sigma1_smul, norm_two_zpow_coe]
  refine mul_le_mul_of_nonneg_left ?_ (two_zpow_pos _).le
  set M : Mat2ℂ :=
    Matrix.of
      ![![((2 : ℝ) ^ ((2 * n : ℤ) - |j|) : ℂ), -(((2 : ℝ) ^ (2 * n) - 1 : ℝ) : ℂ)],
        ![0, ((2 : ℝ) ^ (-|j + n|) : ℂ)]]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have h01 : (2 : ℝ) ^ (2 * n) - 1 = ‖M 0 1‖ := by
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hpow)]
  rw [h01]
  exact (le_trans (le_max_right _ _) (le_max_left _ _)).trans
    ((maxNorm_def M).symm ▸ maxNorm_le_sigma1 M)

/-- Upper bound on $\sigma_1(B_n(j))$ for $n \ge 2$ (L297):
$\sigma_1(B_n(j)) \le 2^{-\sum_{k=1}^{n-1} \lvert j+k\rvert} \cdot 2^{2n + 1}$. -/
theorem sigma1_seqProd_exampleB_le (n : ℕ) (hn : 2 ≤ n) (j : ℤ) :
    sigma1 (seqProd exampleB n j) ≤
      (2 : ℝ) ^ (-(∑ k ∈ Finset.Ico 1 n, |j + k|)) * (2 : ℝ) ^ (2 * n + 1) := by
  rw [seqProd_exampleB_eq n hn j, sigma1_smul, norm_two_zpow_coe]
  refine mul_le_mul_of_nonneg_left ?_ (two_zpow_pos _).le
  set M : Mat2ℂ :=
    Matrix.of
      ![![((2 : ℝ) ^ ((2 * n : ℤ) - |j|) : ℂ), -(((2 : ℝ) ^ (2 * n) - 1 : ℝ) : ℂ)],
        ![0, ((2 : ℝ) ^ (-|j + n|) : ℂ)]]
  have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hmax : maxNorm M ≤ (2 : ℝ) ^ (2 * n) := by
    rw [maxNorm_def]
    have h00 : ‖M 0 0‖ ≤ (2 : ℝ) ^ (2 * n) := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, norm_two_zpow_coe]
      calc (2 : ℝ) ^ ((2 * n : ℤ) - |j|) ≤ (2 : ℝ) ^ ((2 * n : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg j])
        _ = (2 : ℝ) ^ (2 * n) := by norm_cast
    have h01 : ‖M 0 1‖ ≤ (2 : ℝ) ^ (2 * n) := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 hpow1)]
      linarith
    have h10 : ‖M 1 0‖ ≤ (2 : ℝ) ^ (2 * n) := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, norm_zero]
      positivity
    have h11 : ‖M 1 1‖ ≤ (2 : ℝ) ^ (2 * n) := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_two_zpow_coe]
      calc (2 : ℝ) ^ (-|j + n|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg (j + n)])
        _ = 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n) := hpow1
    exact max_le (max_le h00 h01) (max_le h10 h11)
  calc sigma1 M ≤ 2 * maxNorm M := sigma1_le_two_mul_maxNorm M
    _ ≤ 2 * (2 : ℝ) ^ (2 * n) := by linarith
    _ = (2 : ℝ) ^ (2 * n + 1) := by rw [pow_succ']

/-- Sharp repaired upper bound on $\sigma_2(B_n(j))$ for $n \ge 2$ (`\eqref{eq:sigma2_example1}`,
L263–267):
$\sigma_2(B_n(j)) \le \frac{2^{2n}}{2^{2n} - 1} \cdot 2^{-\sum_{k=0}^{n} \lvert j+k\rvert}$. -/
theorem sigma2_seqProd_exampleB_le (n : ℕ) (hn : 2 ≤ n) (j : ℤ) :
    sigma2 (seqProd exampleB n j) ≤
      ((2 : ℝ) ^ (2 * n) / ((2 : ℝ) ^ (2 * n) - 1)) *
        (2 : ℝ) ^ (-(∑ k ∈ Finset.range (n + 1), |j + k|)) := by
  set T : ℤ := ∑ k ∈ Finset.Ico 1 n, |j + k|
  set R : ℤ := ∑ k ∈ Finset.range (n + 1), |j + k|
  have hRT : R = |j| + T + |j + n| := by
    have h1 : R = (∑ k ∈ Finset.range n, |j + k|) + |j + n| := by
      simpa [R] using Finset.sum_range_succ (fun k ↦ |j + (k : ℤ)|) n
    have h2 : ∑ k ∈ Finset.range n, |j + k| = |j| + T := by
      simpa [T] using sum_range_eq_zero_add_Ico (by omega : 1 ≤ n) (fun k ↦ |j + (k : ℤ)|)
    omega
  have hdet : ‖(seqProd exampleB n j).det‖ =
      (2 : ℝ) ^ (-T) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (-R) := by
    rw [seqProd_exampleB_eq n hn j, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, sub_zero, norm_mul, norm_pow, norm_two_zpow_coe]
    rw [← zpow_natCast (2 : ℝ) (2 * n)]
    have h1 : ((2 : ℝ) ^ (-T)) ^ 2 = (2 : ℝ) ^ (-T) * (2 : ℝ) ^ (-T) := sq _
    rw [h1]
    have h2 : (2 : ℝ) ^ (-T) * ((2 : ℝ) ^ ((2 * n : ℤ) - |j|) * (2 : ℝ) ^ (-|j + n|)) =
        (2 : ℝ) ^ ((2 * n : ℤ)) * (2 : ℝ) ^ (-R) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    calc (2 : ℝ) ^ (-T) * (2 : ℝ) ^ (-T) *
          ((2 : ℝ) ^ ((2 * n : ℤ) - |j|) * (2 : ℝ) ^ (-|j + n|))
        = (2 : ℝ) ^ (-T) * ((2 : ℝ) ^ (-T) *
            ((2 : ℝ) ^ ((2 * n : ℤ) - |j|) * (2 : ℝ) ^ (-|j + n|))) := by ring
      _ = (2 : ℝ) ^ (-T) * ((2 : ℝ) ^ ((2 * n : ℤ)) * (2 : ℝ) ^ (-R)) := by rw [h2]
      _ = (2 : ℝ) ^ (-T) * (2 : ℝ) ^ ((2 * n : ℤ)) * (2 : ℝ) ^ (-R) := by ring
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (-T) * ((2 : ℝ) ^ (2 * n) - 1) := by
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (2 * n) := by
      have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    exact mul_pos (two_zpow_pos _) (sub_pos.2 hpow)
  have hs1 : (2 : ℝ) ^ (-T) * ((2 : ℝ) ^ (2 * n) - 1) ≤ sigma1 (seqProd exampleB n j) :=
    sigma1_seqProd_exampleB_ge n hn j
  rw [sigma2_def, ← sigma1_def, hdet]
  have hstep : (2 : ℝ) ^ (-T) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (-R) /
        sigma1 (seqProd exampleB n j) ≤
      (2 : ℝ) ^ (-T) * (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (-R) /
        ((2 : ℝ) ^ (-T) * ((2 : ℝ) ^ (2 * n) - 1)) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hs1
  refine hstep.trans_eq ?_
  have hT_ne : (2 : ℝ) ^ (-T) ≠ 0 := (two_zpow_pos _).ne'
  have hsub_ne : (2 : ℝ) ^ (2 * n) - 1 ≠ 0 := by
    have hpow : (1 : ℝ) < (2 : ℝ) ^ (2 * n) := by
      have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    linarith
  field_simp [hT_ne, hsub_ne]

/-- Counterexample to the literal inequality `\eqref{eq:sigma2_example1}`
(`main.tex`, L263–267) at $n = 2, j = 2$:
$\sigma_2(B_2(2)) > 2^{-\sum_{k=0}^{2} \lvert 2 + k\rvert} = 2^{-9}$. -/
theorem sigma2_seqProd_exampleB_literal_counterexample :
    (2 : ℝ) ^ (-(∑ k ∈ Finset.range 3, |(2 : ℤ) + k|)) < sigma2 (seqProd exampleB 2 2) := by
  have hsum_ico : ∑ k ∈ Finset.Ico (1 : ℕ) 2, |(2 : ℤ) + (k : ℤ)| = 3 := by
    rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide]
    norm_num
  have hsum_rng : ∑ k ∈ Finset.range 3, |(2 : ℤ) + k| = 9 := by
    rw [show Finset.range 3 = {0, 1, 2} by decide]
    norm_num
  set M : Mat2ℂ :=
    Matrix.of
      ![![((2 : ℝ) ^ ((2 * (2 : ℕ) : ℤ) - |(2 : ℤ)|) : ℂ), -(((2 : ℝ) ^ (2 * 2) - 1 : ℝ) : ℂ)],
        ![0, ((2 : ℝ) ^ (-|(2 : ℤ) + (2 : ℕ)|) : ℂ)]]
  have hB22 : seqProd exampleB 2 2 = (((2 : ℝ) ^ (-3 : ℤ)) : ℂ) • M := by
    simpa [hsum_ico, M] using seqProd_exampleB_eq 2 le_rfl 2
  have htr : ((Mᴴ * M).trace).re < 256 := by
    rw [re_trace_conjTranspose_mul_self_eq_sum_sq]
    have h00 : ‖M 0 0‖ = 4 := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, norm_two_zpow_coe]
      norm_num
    have h01 : ‖M 0 1‖ = 15 := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, norm_neg, Complex.norm_real]
      norm_num
    have h10 : ‖M 1 0‖ = 0 := by simp [M]
    have h11 : ‖M 1 1‖ = 1 / 16 := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_two_zpow_coe]
      norm_num
    rw [h00, h01, h10, h11]
    norm_num
  have hs1_lt : sigma1 M < 16 := by
    have hsq : sigma1 M ^ 2 + sigma2 M ^ 2 < 256 := by
      rw [← re_trace_conjTranspose_mul_self M]
      exact htr
    nlinarith [sq_nonneg (sigma2 M), sigma1_nonneg M]
  have hdetM : ‖M.det‖ = 1 / 4 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero, norm_mul, norm_two_zpow_coe]
    norm_num
  have hs1_pos : 0 < sigma1 M := by
    refine sigma1_pos_iff.2 fun h0 ↦ ?_
    rw [h0, Matrix.det_zero, norm_zero] at hdetM
    norm_num at hdetM
  have hs2M_gt : (1 / 64 : ℝ) < sigma2 M := by
    rw [sigma2_def, ← sigma1_def, hdetM, lt_div_iff₀ hs1_pos]
    linarith
  rw [hsum_rng, hB22, sigma2_smul, norm_two_zpow_coe]
  have hpow9 : (2 : ℝ) ^ (-9 : ℤ) = (2 : ℝ) ^ (-3 : ℤ) * (1 / 64 : ℝ) := by norm_num
  rw [hpow9]
  exact mul_lt_mul_of_pos_left hs2M_gt (two_zpow_pos _)

/-- The literal inequality `\eqref{eq:sigma2_example1}` fails to hold for all $n \ge 2$ and
$j \in \mathbb{Z}$. -/
theorem not_forall_sigma2_seqProd_exampleB_literal :
    ¬ ∀ (n : ℕ) (j : ℤ), 2 ≤ n →
      sigma2 (seqProd exampleB n j) ≤ (2 : ℝ) ^ (-(∑ k ∈ Finset.range (n + 1), |j + k|)) := by
  intro h
  exact not_lt_of_ge (h 2 2 le_rfl) sigma2_seqProd_exampleB_literal_counterexample

end IteratedProducts

/-! ### 5. Main claims of Example 1: (SVG) holds, while (FI) and dominated splitting fail -/

section MainClaims

/-- One-step bound on $\sigma_2(B(j))$ (L280):
$\sigma_2(B(j)) < 2^{1 - \lvert j\rvert - \lvert j + 1\rvert}$ for all $j \in \mathbb{Z}$. -/
theorem sigma2_exampleB_lt (j : ℤ) :
    sigma2 (exampleB j) < (2 : ℝ) ^ (1 - |j| - |j + 1|) := by
  rw [sigma2_def, exampleB_det, norm_two_zpow_coe]
  have hnorm : 3 ≤ ‖exampleB j‖ := exampleB_norm_ge_three j
  have hsplit : (2 : ℝ) ^ (2 - |j| - |j + 1|) = 2 * (2 : ℝ) ^ (1 - |j| - |j + 1|) := by
    have heq : (2 : ℤ) - |j| - |j + 1| = 1 + (1 - |j| - |j + 1|) := by ring
    rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hsplit, div_lt_iff₀ (by linarith)]
  nlinarith [two_zpow_pos (1 - |j| - |j + 1|)]

/-- `exampleB` satisfies (SVG) with explicit parameters $(C, \mu) = (1, 4)$ (L273–295). -/
theorem exampleB_hasSVGWith : HasSVGWith exampleB 1 4 := by
  rw [hasSVGWith_def]
  refine ⟨by norm_num, by norm_num, fun n j ↦ seqProd_exampleB_ne_zero (n + 1) j, fun n ↦ ?_⟩
  match n with
  | 0 =>
    refine ⟨1 / 3, by norm_num, fun j ↦ ?_⟩
    simp only [zero_add, seqProd_zero, seqProd_one, sigma2_one, max_self, sigma1_def]
    exact one_div_le_one_div_of_le (by norm_num) (exampleB_norm_ge_three j)
  | 1 =>
    refine ⟨2 / 15, by norm_num, fun j ↦ ?_⟩
    have hico : ∑ k ∈ Finset.Ico (1 : ℕ) 2, |j + (k : ℤ)| = |j + 1| := by
      rw [show Finset.Ico (1 : ℕ) 2 = {1} by decide]
      simp
    have hs1 : (2 : ℝ) ^ (-|j + 1|) * 15 ≤ sigma1 (seqProd exampleB 2 j) := by
      have h := sigma1_seqProd_exampleB_ge 2 le_rfl j
      rw [hico, show (2 : ℝ) ^ (2 * 2) - 1 = 15 by norm_num] at h
      exact h
    have hs1_pos : (0 : ℝ) < (2 : ℝ) ^ (-|j + 1|) * 15 := mul_pos (two_zpow_pos _) (by norm_num)
    refine max_le ?_ ?_
    · rw [seqProd_one]
      have hnum : sigma2 (exampleB j) ≤ 2 * (2 : ℝ) ^ (-|j + 1|) := by
        have hlt := (sigma2_exampleB_lt j).le
        have h1 : (2 : ℝ) ^ (1 - |j| - |j + 1|) =
            2 * (2 : ℝ) ^ (-|j|) * (2 : ℝ) ^ (-|j + 1|) := by
          have heq : (1 : ℤ) - |j| - |j + 1| = (1 + (-|j|)) + (-|j + 1|) := by ring
          rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_one]
        have hle1 : (2 : ℝ) ^ (-|j|) ≤ 1 := by
          calc (2 : ℝ) ^ (-|j|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg j])
            _ = 1 := by norm_num
        rw [h1] at hlt
        nlinarith [two_zpow_pos (-|j + 1|)]
      calc sigma2 (exampleB j) / sigma1 (seqProd exampleB 2 j)
          ≤ (2 * (2 : ℝ) ^ (-|j + 1|)) / ((2 : ℝ) ^ (-|j + 1|) * 15) :=
            div_le_div₀ (by positivity) hnum hs1_pos hs1
        _ = 2 / 15 := by
            have hne : (2 : ℝ) ^ (-|j + 1|) ≠ 0 := (two_zpow_pos _).ne'
            field_simp [hne]
    · rw [seqProd_one]
      have hnum : sigma2 (exampleB (j + 1)) ≤ 2 * (2 : ℝ) ^ (-|j + 1|) := by
        have hlt := (sigma2_exampleB_lt (j + 1)).le
        have h1 : (2 : ℝ) ^ (1 - |j + 1| - |(j + 1) + 1|) =
            2 * (2 : ℝ) ^ (-|(j + 1) + 1|) * (2 : ℝ) ^ (-|j + 1|) := by
          have heq : (1 : ℤ) - |j + 1| - |(j + 1) + 1| =
              (1 + (-|(j + 1) + 1|)) + (-|j + 1|) := by ring
          rw [heq, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
            zpow_one]
        have hle1 : (2 : ℝ) ^ (-|(j + 1) + 1|) ≤ 1 := by
          calc (2 : ℝ) ^ (-|(j + 1) + 1|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg ((j + 1) + 1)])
            _ = 1 := by norm_num
        rw [h1] at hlt
        nlinarith [two_zpow_pos (-|j + 1|)]
      calc sigma2 (exampleB (j + 1)) / sigma1 (seqProd exampleB 2 j)
          ≤ (2 * (2 : ℝ) ^ (-|j + 1|)) / ((2 : ℝ) ^ (-|j + 1|) * 15) :=
            div_le_div₀ (by positivity) hnum hs1_pos hs1
        _ = 2 / 15 := by
            have hne : (2 : ℝ) ^ (-|j + 1|) ≠ 0 := (two_zpow_pos _).ne'
            field_simp [hne]
  | n + 2 =>
    set m : ℕ := n + 2
    have hm : 2 ≤ m := by omega
    set x : ℝ := (2 : ℝ) ^ (2 * m)
    have hx_ge : 16 ≤ x := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hx_sub_pos : 0 < x - 1 := by linarith
    have hx_ratio_nn : 0 ≤ x / (x - 1) := div_nonneg (by linarith) hx_sub_pos.le
    have h4x : (2 : ℝ) ^ (2 * (m + 1)) = 4 * x := by
      dsimp [x]
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    refine ⟨x / ((x - 1) * (4 * x - 1)), ?_, fun j ↦ ?_⟩
    · have h4pow : (1 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) = x⁻¹ := by
        rw [one_mul, _root_.zpow_neg, zpow_natCast]
        congr 1
        dsimp [x]
        rw [pow_mul]
        norm_num
      rw [h4pow, div_lt_iff₀ (by nlinarith), ← div_eq_inv_mul, lt_div_iff₀ (by linarith)]
      nlinarith
    · set S : ℤ := ∑ k ∈ Finset.Ico 1 (m + 1), |j + k|
      have hs1 : (2 : ℝ) ^ (-S) * (4 * x - 1) ≤ sigma1 (seqProd exampleB (m + 1) j) := by
        simpa [S, h4x] using sigma1_seqProd_exampleB_ge (m + 1) (by omega) j
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (-S) * (4 * x - 1) :=
        mul_pos (two_zpow_pos _) (by linarith)
      have hS_ne : (2 : ℝ) ^ (-S) ≠ 0 := (two_zpow_pos _).ne'
      have hnum_nn : 0 ≤ (x / (x - 1)) * (2 : ℝ) ^ (-S) :=
        mul_nonneg hx_ratio_nn (two_zpow_pos _).le
      refine max_le ?_ ?_
      · have hsum1 : ∑ k ∈ Finset.range (m + 1), |j + k| = |j| + S := by
          simpa [S] using sum_range_eq_zero_add_Ico (by omega : 1 ≤ m + 1) (fun k ↦ |j + (k : ℤ)|)
        have hnum1 : sigma2 (seqProd exampleB m j) ≤ (x / (x - 1)) * (2 : ℝ) ^ (-S) := by
          have hle := sigma2_seqProd_exampleB_le m hm j
          rw [hsum1] at hle
          have hpow_le : (2 : ℝ) ^ (-(|j| + S)) ≤ (2 : ℝ) ^ (-S) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg j])
          exact hle.trans (mul_le_mul_of_nonneg_left hpow_le hx_ratio_nn)
        calc sigma2 (seqProd exampleB m j) / sigma1 (seqProd exampleB (m + 1) j)
            ≤ ((x / (x - 1)) * (2 : ℝ) ^ (-S)) / ((2 : ℝ) ^ (-S) * (4 * x - 1)) :=
              div_le_div₀ hnum_nn hnum1 hden_pos hs1
          _ = x / ((x - 1) * (4 * x - 1)) := by
              field_simp [hS_ne, hx_sub_pos.ne', show 4 * x - 1 ≠ 0 by linarith]
      · have hsum2 : ∑ k ∈ Finset.range (m + 1), |(j + 1) + k| = S + |j + (m + 1 : ℕ)| := by
          rw [sum_range_abs_shift m j]
          have hsplit : Finset.Ico 1 (m + 2) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
            ext k
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hsplit, Finset.sum_insert (by simp), add_comm]
        have hnum2 : sigma2 (seqProd exampleB m (j + 1)) ≤ (x / (x - 1)) * (2 : ℝ) ^ (-S) := by
          have hle := sigma2_seqProd_exampleB_le m hm (j + 1)
          rw [hsum2] at hle
          have hpow_le : (2 : ℝ) ^ (-(S + |j + (m + 1 : ℕ)|)) ≤ (2 : ℝ) ^ (-S) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg (j + (m + 1 : ℕ))])
          exact hle.trans (mul_le_mul_of_nonneg_left hpow_le hx_ratio_nn)
        calc sigma2 (seqProd exampleB m (j + 1)) / sigma1 (seqProd exampleB (m + 1) j)
            ≤ ((x / (x - 1)) * (2 : ℝ) ^ (-S)) / ((2 : ℝ) ^ (-S) * (4 * x - 1)) :=
              div_le_div₀ hnum_nn hnum2 hden_pos hs1
          _ = x / ((x - 1) * (4 * x - 1)) := by
              field_simp [hS_ne, hx_sub_pos.ne', show 4 * x - 1 ≠ 0 by linarith]

/-- `exampleB` satisfies (SVG) (L273–295). -/
theorem exampleB_hasSVG : HasSVG exampleB :=
  (hasSVG_def exampleB).2 ⟨1, 4, exampleB_hasSVGWith⟩

/-- Ratio decay for `exampleB` (L298–301): for all $n \ge 2$ and $j \in \mathbb{Z}$,
$\frac{\sigma_1(B_{n+1}(j))}{\sigma_1(B_n(j+1))} \le
2^{-\lvert j+1\rvert} \frac{2^{2n+3}}{2^{2n} - 1}$. -/
theorem sigma1_seqProd_exampleB_ratio_le (n : ℕ) (hn : 2 ≤ n) (j : ℤ) :
    sigma1 (seqProd exampleB (n + 1) j) / sigma1 (seqProd exampleB n (j + 1)) ≤
      (2 : ℝ) ^ (-|j + 1|) * ((2 : ℝ) ^ (2 * n + 3) / ((2 : ℝ) ^ (2 * n) - 1)) := by
  set U : ℤ := ∑ m ∈ Finset.Ico 2 (n + 1), |j + m|
  have hsum_top : ∑ m ∈ Finset.Ico 1 (n + 1), |j + m| = |j + 1| + U := by
    have hset : Finset.Ico 1 (n + 1) = insert 1 (Finset.Ico 2 (n + 1)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [U]
  have hsum_bot : ∑ k ∈ Finset.Ico 1 n, |(j + 1) + k| = U :=
    sum_Ico_abs_shift n j
  have htop : sigma1 (seqProd exampleB (n + 1) j) ≤
      (2 : ℝ) ^ (-|j + 1|) * (2 : ℝ) ^ (-U) * (2 : ℝ) ^ (2 * n + 3) := by
    have h := sigma1_seqProd_exampleB_le (n + 1) (by omega) j
    rw [hsum_top, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h
    exact h
  have hbot : (2 : ℝ) ^ (-U) * ((2 : ℝ) ^ (2 * n) - 1) ≤ sigma1 (seqProd exampleB n (j + 1)) := by
    have h := sigma1_seqProd_exampleB_ge n hn (j + 1)
    rw [hsum_bot] at h
    exact h
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * n) := by
    have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (-U) * ((2 : ℝ) ^ (2 * n) - 1) :=
    mul_pos (two_zpow_pos _) (sub_pos.2 hpow_gt)
  calc sigma1 (seqProd exampleB (n + 1) j) / sigma1 (seqProd exampleB n (j + 1))
      ≤ ((2 : ℝ) ^ (-|j + 1|) * (2 : ℝ) ^ (-U) * (2 : ℝ) ^ (2 * n + 3)) /
          ((2 : ℝ) ^ (-U) * ((2 : ℝ) ^ (2 * n) - 1)) :=
        div_le_div₀ (by positivity) htop hden_pos hbot
    _ = (2 : ℝ) ^ (-|j + 1|) * ((2 : ℝ) ^ (2 * n + 3) / ((2 : ℝ) ^ (2 * n) - 1)) := by
        have hU_ne : (2 : ℝ) ^ (-U) ≠ 0 := (two_zpow_pos _).ne'
        have hsub_ne : (2 : ℝ) ^ (2 * n) - 1 ≠ 0 := by linarith
        field_simp [hU_ne, hsub_ne]

/-- `exampleB` does not satisfy (FI) (L297–303). -/
theorem exampleB_not_hasFI : ¬ HasFI exampleB := by
  intro hfi
  rcases (hasFI_def exampleB).1 hfi with ⟨C, μ, ε, hfiW⟩
  rcases (hasFIWith_def exampleB C μ ε).1 hfiW with ⟨_, _, _, _, _, hbound⟩
  rcases hbound 2 (by omega) with ⟨M₂, _, hM₂⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (128 * max M₂ 0 / 15)
  have hrat : sigma1 (seqProd exampleB 3 (m : ℤ)) / sigma1 (seqProd exampleB 2 ((m : ℤ) + 1)) ≤
      (2 : ℝ) ^ (-|(m : ℤ) + 1|) * (128 / 15) := by
    have h := sigma1_seqProd_exampleB_ratio_le 2 le_rfl (m : ℤ)
    norm_num at h
    exact h
  have hupper : sigma1 (seqProd exampleB 2 ((m : ℤ) + 1)) / sigma1 (seqProd exampleB 3 (m : ℤ)) ≤
      M₂ := (le_max_right _ _).trans (hM₂ (m : ℤ))
  have hs3_pos : 0 < sigma1 (seqProd exampleB 3 (m : ℤ)) :=
    sigma1_pos_iff.2 (seqProd_exampleB_ne_zero 3 (m : ℤ))
  have hs2_pos : 0 < sigma1 (seqProd exampleB 2 ((m : ℤ) + 1)) :=
    sigma1_pos_iff.2 (seqProd_exampleB_ne_zero 2 ((m : ℤ) + 1))
  have hmul : 1 ≤ ((2 : ℝ) ^ (-|(m : ℤ) + 1|) * (128 / 15)) * M₂ := by
    have h1 : (sigma1 (seqProd exampleB 3 (m : ℤ)) / sigma1 (seqProd exampleB 2 ((m : ℤ) + 1))) *
        (sigma1 (seqProd exampleB 2 ((m : ℤ) + 1)) / sigma1 (seqProd exampleB 3 (m : ℤ))) = 1 := by
      field_simp [hs3_pos.ne', hs2_pos.ne']
    have hM₂_nn : 0 ≤ M₂ := (div_nonneg hs2_pos.le hs3_pos.le).trans hupper
    rw [← h1]
    exact mul_le_mul hrat hupper (div_nonneg hs2_pos.le hs3_pos.le) (by positivity)
  have habs : |(m : ℤ) + 1| = (m : ℤ) + 1 := abs_of_nonneg (by positivity)
  have hpow : (2 : ℝ) ^ (-|(m : ℤ) + 1|) = ((2 : ℝ) ^ (m + 1))⁻¹ := by
    rw [habs, _root_.zpow_neg]
    norm_cast
  rw [hpow] at hmul
  have h2m_gt : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
    have hnat : m < 2 ^ m := Nat.lt_two_pow_self
    have hreal : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hnat
    have hstep : (2 : ℝ) ^ m < (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ']
      linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    linarith
  have hM₂_le : M₂ ≤ max M₂ 0 := le_max_left _ _
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  have hclear : (2 : ℝ) ^ (m + 1) ≤ (128 / 15) * M₂ := by
    have h := mul_le_mul_of_nonneg_left hmul h2pow_pos.le
    rw [mul_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2pow_pos.ne', one_mul] at h
    exact h
  linarith

/-- `exampleB` does not admit a dominated splitting (immediate from uniform boundedness, failure
of (FI), and the Section 3 implication `hasSVGAndFI_of_dominatedSplitting`). -/
theorem exampleB_not_hasDominatedSplitting : ¬ HasDominatedSplitting exampleB := by
  intro hds
  have hsvgfi := hasSVGAndFI_of_dominatedSplitting exampleB_isBoundedSeq hds
  rcases (hasSVGAndFI_def exampleB).1 hsvgfi with ⟨C, μ, ε, _, hfi⟩
  exact exampleB_not_hasFI ((hasFI_def exampleB).2 ⟨C, μ, ε, hfi⟩)

end MainClaims

/-! ### 6. Hull of `exampleB` and refutation of Remark 1 (`main.tex`, L306–308) -/

section Remark1HullRefutation

/-- Constant nilpotent limit sequence $\omega_\infty(k) \equiv
\begin{pmatrix} 0 & -3 \\ 0 & 0 \end{pmatrix}$ in $\mathrm{Hull}(B)$. -/
def exampleBInfty (_ : ℤ) : Mat2ℂ :=
  Matrix.of ![![(0 : ℂ), -3], ![0, 0]]

/-- Unfolding identity for `exampleBInfty`. -/
theorem exampleBInfty_def (j : ℤ) :
    exampleBInfty j = Matrix.of ![![(0 : ℂ), -3], ![0, 0]] := by rfl

/-- Quantitative convergence rate $B(m) \to \omega_\infty(0)$ as $\lvert m\rvert \to \infty$:
$\|B(m) - \omega_\infty(m)\| \le 8 \cdot 2^{-\lvert m\rvert}$. -/
theorem norm_exampleB_sub_exampleBInfty_le (m : ℤ) :
    ‖exampleB m - exampleBInfty m‖ ≤ 8 * (1 / 2 : ℝ) ^ m.natAbs := by
  have habs : |m| = (m.natAbs : ℤ) := (Int.natCast_natAbs m).symm
  have hhalf : (2 : ℝ) ^ (-|m|) = (1 / 2 : ℝ) ^ m.natAbs := by
    rw [habs, _root_.zpow_neg, zpow_natCast, one_div, inv_pow]
  have hmax : maxNorm (exampleB m - exampleBInfty m) ≤ 4 * (1 / 2 : ℝ) ^ m.natAbs := by
    rw [maxNorm_def, exampleB_eq, exampleBInfty_def]
    have h00 : ‖((2 : ℝ) ^ (2 - |m|) : ℂ) - 0‖ ≤ 4 * (1 / 2 : ℝ) ^ m.natAbs := by
      rw [sub_zero, norm_two_zpow_coe, show (2 : ℤ) - |m| = 2 + (-|m|) by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hhalf]
      norm_num
    have h01 : ‖(-3 : ℂ) - (-3 : ℂ)‖ ≤ 4 * (1 / 2 : ℝ) ^ m.natAbs := by
      rw [sub_self, norm_zero]
      positivity
    have h10 : ‖(0 : ℂ) - 0‖ ≤ 4 * (1 / 2 : ℝ) ^ m.natAbs := by
      rw [sub_self, norm_zero]
      positivity
    have h11 : ‖((2 : ℝ) ^ (-|m + 1|) : ℂ) - 0‖ ≤ 4 * (1 / 2 : ℝ) ^ m.natAbs := by
      rw [sub_zero, norm_two_zpow_coe]
      have htri : |m| - 1 ≤ |m + 1| := by
        have h := abs_add_le (m + 1) (-1)
        simp only [add_neg_cancel_right, abs_neg, abs_one] at h
        linarith
      calc (2 : ℝ) ^ (-|m + 1|) ≤ (2 : ℝ) ^ (1 - |m|) :=
            zpow_le_zpow_right₀ (by norm_num) (by linarith)
        _ = 2 * (1 / 2 : ℝ) ^ m.natAbs := by
            rw [show (1 : ℤ) - |m| = 1 + (-|m|) by ring,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, hhalf]
        _ ≤ 4 * (1 / 2 : ℝ) ^ m.natAbs := by
            linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m.natAbs by positivity]
    simpa only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using max_le (max_le h00 h01) (max_le h10 h11)
  calc ‖exampleB m - exampleBInfty m‖ = sigma1 (exampleB m - exampleBInfty m) := (sigma1_def _).symm
    _ ≤ 2 * maxNorm (exampleB m - exampleBInfty m) := sigma1_le_two_mul_maxNorm _
    _ ≤ 8 * (1 / 2 : ℝ) ^ m.natAbs := by linarith

/-- The constant nilpotent sequence `exampleBInfty` belongs to `seqHull exampleB`. -/
theorem exampleBInfty_mem_seqHull_exampleB : exampleBInfty ∈ seqHull exampleB := by
  rw [seqHull_def]
  have hconv : Tendsto (fun n : ℕ ↦ homeoIter leftShift (n : ℤ) exampleB) atTop
      (𝓝 exampleBInfty) := by
    rw [tendsto_pi_nhds]
    intro k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun n : ℕ ↦ (8 * (2 : ℝ) ^ k.natAbs) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (8 * (2 : ℝ) ^ k.natAbs)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
    filter_upwards [eventually_ge_atTop k.natAbs] with n hn
    rw [homeoIter_leftShift_apply]
    have hle := norm_exampleB_sub_exampleBInfty_le (k + (n : ℤ))
    have hnat : n - k.natAbs ≤ (k + (n : ℤ)).natAbs := by omega
    have hpow : (1 / 2 : ℝ) ^ (k + (n : ℤ)).natAbs ≤ (2 : ℝ) ^ k.natAbs * (1 / 2 : ℝ) ^ n := by
      have h1 : (1 / 2 : ℝ) ^ (k + (n : ℤ)).natAbs ≤ (1 / 2 : ℝ) ^ (n - k.natAbs) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hnat
      have h2 : (1 / 2 : ℝ) ^ (n - k.natAbs) = (2 : ℝ) ^ k.natAbs * (1 / 2 : ℝ) ^ n := by
        have hsplit : n = (n - k.natAbs) + k.natAbs := by omega
        calc (1 / 2 : ℝ) ^ (n - k.natAbs)
            = (2 : ℝ) ^ k.natAbs * ((1 / 2 : ℝ) ^ (n - k.natAbs) * (1 / 2 : ℝ) ^ k.natAbs) := by
              rw [mul_left_comm, ← mul_pow]
              norm_num
          _ = (2 : ℝ) ^ k.natAbs * (1 / 2 : ℝ) ^ n := by rw [← pow_add, ← hsplit]
      exact h1.trans_eq h2
    calc ‖exampleB (k + (n : ℤ)) - exampleBInfty k‖
        = ‖exampleB (k + (n : ℤ)) - exampleBInfty (k + (n : ℤ))‖ := rfl
      _ ≤ 8 * (1 / 2 : ℝ) ^ (k + (n : ℤ)).natAbs := hle
      _ ≤ (8 * (2 : ℝ) ^ k.natAbs) * (1 / 2 : ℝ) ^ n := by nlinarith
  exact mem_closure_of_tendsto hconv (Eventually.of_forall fun n ↦ ⟨(n : ℤ), rfl⟩)

/-- Complete characterization of $\mathrm{Hull}(\mathrm{exampleB})$: it consists exclusively of the
integer shifts $T^m(\mathrm{exampleB})$ ($m \in \mathbb{Z}$) together with the constant nilpotent
limit sequence `exampleBInfty`. -/
theorem seqHull_exampleB_eq :
    seqHull exampleB =
      Set.range (fun m : ℤ ↦ homeoIter leftShift m exampleB) ∪ {exampleBInfty} := by
  ext ω
  constructor
  · intro hω
    by_cases hinf : ω = exampleBInfty
    · exact Or.inr hinf
    · left
      by_contra hnot
      have hne_coord : ∃ k : ℤ, ω k ≠ exampleBInfty k := by
        by_contra hall
        push Not at hall
        exact hinf (funext hall)
      rcases hne_coord with ⟨k, hk⟩
      set δ : ℝ := ‖ω k - exampleBInfty k‖
      have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hk)
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 16 by linarith)
        (by norm_num : (1 / 2 : ℝ) < 1)
      let U : Set (ℤ → Mat2ℂ) := {η | ‖η k - ω k‖ < δ / 2}
      have hU_open : IsOpen U :=
        isOpen_lt ((continuous_apply k).sub continuous_const).norm continuous_const
      have hω_U : ω ∈ U := by
        change ‖ω k - ω k‖ < δ / 2
        rw [sub_self, norm_zero]
        linarith
      let F : Set (ℤ → Mat2ℂ) :=
        (fun t : ℤ ↦ homeoIter leftShift (t - k) exampleB) ''
          (Finset.Icc (-(M : ℤ)) (M : ℤ) : Set ℤ)
      have hF_closed : IsClosed F := ((Finset.Icc (-(M : ℤ)) (M : ℤ)).finite_toSet.image _).isClosed
      have hω_not_F : ω ∉ F := by
        rintro ⟨t, _, rfl⟩
        exact hnot ⟨t - k, rfl⟩
      have hopen : IsOpen (U \ F) := hU_open.sdiff hF_closed
      have hmem_open : ω ∈ U \ F := ⟨hω_U, hω_not_F⟩
      rw [seqHull_def, _root_.mem_closure_iff] at hω
      obtain ⟨η, ⟨hη_U, hη_not_F⟩, m, rfl⟩ := hω _ hopen hmem_open
      change ‖homeoIter leftShift m exampleB k - ω k‖ < δ / 2 at hη_U
      rw [homeoIter_leftShift_apply] at hη_U
      have hclose : δ / 2 < ‖exampleB (k + m) - exampleBInfty (k + m)‖ := by
        have htri : δ ≤ ‖ω k - exampleB (k + m)‖ + ‖exampleB (k + m) - exampleBInfty k‖ :=
          norm_sub_le_norm_sub_add_norm_sub (ω k) (exampleB (k + m)) (exampleBInfty k)
        have hsym : ‖ω k - exampleB (k + m)‖ = ‖exampleB (k + m) - ω k‖ := norm_sub_rev _ _
        change δ / 2 < ‖exampleB (k + m) - exampleBInfty k‖
        linarith
      have hbound := norm_exampleB_sub_exampleBInfty_le (k + m)
      have hlt_M : (k + m).natAbs < M := by
        by_contra hge
        push Not at hge
        have hpow : (1 / 2 : ℝ) ^ (k + m).natAbs ≤ (1 / 2 : ℝ) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
        linarith
      have hm_in_F : homeoIter leftShift m exampleB ∈ F := by
        refine ⟨k + m, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]
          omega
        · dsimp only
          have hsub : k + m - k = m := by ring
          rw [hsub]
      exact hη_not_F hm_in_F
  · rintro (⟨m, rfl⟩ | rfl)
    · exact homeoIter_leftShift_mem_seqHull exampleB m
    · exact exampleBInfty_mem_seqHull_exampleB

/-- Every length-2 product of `exampleBInfty` vanishes identically:
$(\omega_\infty)_2(j) = 0$. -/
theorem seqProd_exampleBInfty_two (j : ℤ) : seqProd exampleBInfty 2 j = 0 := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [seqProd_two, exampleBInfty_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The hull limit sequence `exampleBInfty` fails (SVG) because its length-2 products vanish. -/
theorem exampleBInfty_not_hasSVG : ¬ HasSVG exampleBInfty := by
  intro hsvg
  rcases (hasSVG_def exampleBInfty).1 hsvg with ⟨C, μ, hsvgW⟩
  exact hsvgW.pos_and_ne.2.2 1 0 (seqProd_exampleBInfty_two 0)

/-- The constant section $E(j) \equiv [1 : 0]$ is `exampleBInfty`-invariant (showing why
$E^s = E^u \equiv [1 : 0]$ is invariant for $\omega_\infty$, even though `(SVG)` fails). -/
theorem exampleBInfty_cp1Zero_isBInvariant :
    IsBInvariant exampleBInfty (fun _ ↦ cp1Zero) := by
  rw [isBInvariant_def]
  intro j
  rw [lineInvariant_def]
  intro v hv
  have hline : lineSubmodule cp1Zero =
      ℂ ∙ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ (0 : ℂ))) := by
    rw [cp1Zero_eq_cp1Affine, cp1Affine_eq_ofNeZero 0,
      lineSubmodule_ofNeZero (by
        intro h; simpa using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h)]
  rw [hline] at hv ⊢
  rcases Submodule.mem_map.1 hv with ⟨w, hw, rfl⟩
  rw [Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  have hzero : (exampleBInfty j).toEuclideanLin
      (c • WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ (0 : ℂ)))) = 0 := by
    ext i
    fin_cases i <;>
      simp [exampleBInfty_def, toEuclideanLin, dotProduct, Fin.sum_univ_two]
  rw [hzero]
  exact Submodule.zero_mem _

/-- At every index $j \in \mathbb{Z}$, the invariant directions `exampleEu j` and `exampleEs j`
are distinct (with $d(E^u(j), E^s(j)) > 0$). -/
theorem exampleEu_ne_exampleEs (j : ℤ) : exampleEu j ≠ exampleEs j := by
  intro heq
  have hdist : cp1Dist (exampleEu j) (exampleEs j) = 0 := cp1Dist_eq_zero_iff.2 heq
  rw [exampleEu_def, cp1Zero_eq_cp1Affine, exampleEs_def, Complex.ofReal_zpow,
    cp1Dist_affine_affine] at hdist
  simp only [zero_sub, norm_neg, norm_zero, sq, mul_zero, add_zero, one_mul,
    norm_two_zpow_coe] at hdist
  have hpos : (0 : ℝ) <
      2 * (2 : ℝ) ^ (-|j|) / Real.sqrt (1 + (2 : ℝ) ^ (-|j|) * (2 : ℝ) ^ (-|j|)) := by
    refine div_pos (by linarith [two_zpow_pos (-|j|)]) ?_
    exact Real.sqrt_pos.2 (by nlinarith [two_zpow_pos (-|j|)])
  linarith

private lemma sigma2_seqProd_exampleB_le_two_mul (n : ℕ) (hn : 2 ≤ n) (j : ℤ) :
    sigma2 (seqProd exampleB n j) ≤
      2 * (2 : ℝ) ^ (-(∑ k ∈ Finset.Ico 1 n, |j + k|)) := by
  have hle := sigma2_seqProd_exampleB_le n hn j
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hfac : (2 : ℝ) ^ (2 * n) / ((2 : ℝ) ^ (2 * n) - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsum_le : ∑ k ∈ Finset.Ico 1 n, |j + k| ≤ ∑ k ∈ Finset.range (n + 1), |j + k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega) (fun _ _ _ ↦ abs_nonneg _)
  have hpow_le : (2 : ℝ) ^ (-(∑ k ∈ Finset.range (n + 1), |j + k|)) ≤
      (2 : ℝ) ^ (-(∑ k ∈ Finset.Ico 1 n, |j + k|)) :=
    zpow_le_zpow_right₀ (by norm_num) (by linarith)
  exact hle.trans (mul_le_mul hfac hpow_le (two_zpow_pos _).le (by norm_num))

/-- The canonical stable singular-direction limit `sLim exampleB j` equals `exampleEs j`. -/
theorem sLim_exampleB (j : ℤ) : sLim exampleB j = exampleEs j := by
  rw [sLim_def]
  have hconv : Tendsto (fun n ↦ sSeq exampleB n j) atTop (𝓝 (exampleEs j)) := by
    rw [tendsto_cp1_iff_cp1Dist]
    have hzero : Tendsto (fun n : ℕ ↦ 16 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 16
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ cp1Dist_nonneg _ _) ?_ hzero
    filter_upwards [eventually_ge_atTop 2] with n hn
    set S : ℤ := ∑ k ∈ Finset.Ico 1 n, |j + k|
    let vs : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) 0 1 (fun _ : Fin 1 ↦ ((2 : ℝ) ^ (-|j|) : ℂ)))
    have hvs_0 : vs 0 = 1 := by simp [vs]
    have hvs_1 : vs 1 = ((2 : ℝ) ^ (-|j|) : ℂ) := by simp [vs]
    have hvs_ne : vs ≠ 0 := by
      intro h; simpa [vs] using congrArg (fun x : EuclideanSpace ℂ (Fin 2) ↦ x 0) h
    have hvs_ge_one : 1 ≤ ‖vs‖ := by
      have hsq : 1 ≤ ‖vs‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hvs_0, hvs_1, norm_one, one_pow]
        nlinarith [norm_nonneg ((2 : ℝ) ^ (-|j|) : ℂ)]
      nlinarith [norm_nonneg vs]
    have hvs_pos : 0 < ‖vs‖ := by linarith
    let s : EuclideanSpace ℂ (Fin 2) := ((‖vs‖⁻¹ : ℝ) : ℂ) • vs
    have hs_norm : ‖s‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hvs_pos.le),
        inv_mul_cancel₀ hvs_pos.ne']
    have hs_mem : s ∈ lineSubmodule (exampleEs j) := by
      rw [exampleEs_def, Complex.ofReal_zpow, cp1Affine_eq_ofNeZero,
        lineSubmodule_ofNeZero hvs_ne]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hBv0 : ((seqProd exampleB n j).toEuclideanLin vs) 0 =
        ((2 : ℝ) ^ (-S) : ℂ) * ((2 : ℝ) ^ (-|j|) : ℂ) := by
      change (seqProd exampleB n j *ᵥ vs.ofLp) 0 = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvs_0, hvs_1, seqProd_exampleB_eq n hn j]
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, mul_one, S]
      have hpow : ((2 : ℝ) ^ ((2 * n : ℤ) - |j|) : ℂ) =
          (((2 : ℝ) ^ (2 * n) : ℝ) : ℂ) * ((2 : ℝ) ^ (-|j|) : ℂ) := by
        rw [show (2 * n : ℤ) - |j| = ((2 * n : ℕ) : ℤ) + (-|j|) by push_cast; ring,
          ← two_zpow_mul, zpow_natCast]
        push_cast
        rfl
      rw [hpow]
      push_cast
      ring
    have hBv1 : ((seqProd exampleB n j).toEuclideanLin vs) 1 =
        ((2 : ℝ) ^ (-S) : ℂ) * (((2 : ℝ) ^ (-|j + n|) : ℂ) * ((2 : ℝ) ^ (-|j|) : ℂ)) := by
      change (seqProd exampleB n j *ᵥ vs.ofLp) 1 = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hvs_0, hvs_1, seqProd_exampleB_eq n hn j]
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.cons_val_zero, smul_eq_mul, mul_zero, zero_mul, zero_add, S]
      ring
    have hnorm_Bv : ‖(seqProd exampleB n j).toEuclideanLin vs‖ ≤ 2 * (2 : ℝ) ^ (-S) := by
      have h0 : ‖((seqProd exampleB n j).toEuclideanLin vs) 0‖ ≤ (2 : ℝ) ^ (-S) := by
        rw [hBv0, norm_mul, norm_two_zpow_coe, norm_two_zpow_coe]
        have hle1 : (2 : ℝ) ^ (-|j|) ≤ 1 := by
          calc (2 : ℝ) ^ (-|j|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg j])
            _ = 1 := by norm_num
        nlinarith [two_zpow_pos (-S)]
      have h1 : ‖((seqProd exampleB n j).toEuclideanLin vs) 1‖ ≤ (2 : ℝ) ^ (-S) := by
        rw [hBv1, norm_mul, norm_mul, norm_two_zpow_coe, norm_two_zpow_coe, norm_two_zpow_coe]
        have hle1 : (2 : ℝ) ^ (-|j|) ≤ 1 := by
          calc (2 : ℝ) ^ (-|j|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg j])
            _ = 1 := by norm_num
        have hle2 : (2 : ℝ) ^ (-|j + n|) ≤ 1 := by
          calc (2 : ℝ) ^ (-|j + n|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg (j + n)])
            _ = 1 := by norm_num
        have hprod : (2 : ℝ) ^ (-|j + n|) * (2 : ℝ) ^ (-|j|) ≤ 1 := by
          nlinarith [two_zpow_pos (-|j|), two_zpow_pos (-|j + n|)]
        nlinarith [two_zpow_pos (-S)]
      have hsq : ‖(seqProd exampleB n j).toEuclideanLin vs‖ ^ 2 ≤ (2 * (2 : ℝ) ^ (-S)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        nlinarith [norm_nonneg (((seqProd exampleB n j).toEuclideanLin vs) 0),
          norm_nonneg (((seqProd exampleB n j).toEuclideanLin vs) 1), two_zpow_pos (-S)]
      nlinarith [norm_nonneg ((seqProd exampleB n j).toEuclideanLin vs), two_zpow_pos (-S)]
    have hnorm_Bs : ‖(seqProd exampleB n j).toEuclideanLin s‖ ≤ 2 * (2 : ℝ) ^ (-S) := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hvs_pos.le)]
      have hinv_le : ‖vs‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hvs_ge_one
      calc ‖vs‖⁻¹ * ‖(seqProd exampleB n j).toEuclideanLin vs‖
          ≤ 1 * ‖(seqProd exampleB n j).toEuclideanLin vs‖ :=
            mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
        _ ≤ 2 * (2 : ℝ) ^ (-S) := by linarith
    have hdist_le := cp1Dist_sDir_le_of_norm_apply_le (seqProd_exampleB_ne_zero n j) hs_norm hs_mem
      hnorm_Bs
    have hs1 := sigma1_seqProd_exampleB_ge n hn j
    have hs2 := sigma2_seqProd_exampleB_le_two_mul n hn j
    have hpow4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
      rw [pow_mul]
      norm_num
    have hpow_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (-S) * ((2 : ℝ) ^ (2 * n) - 1) :=
      mul_pos (two_zpow_pos _) (by linarith)
    rw [cp1Dist_comm, sSeq_def]
    calc cp1Dist (exampleEs j) (sDir (seqProd exampleB n j))
        ≤ 2 * (2 * (2 : ℝ) ^ (-S) + sigma2 (seqProd exampleB n j)) /
            sigma1 (seqProd exampleB n j) := hdist_le
      _ ≤ 2 * (2 * (2 : ℝ) ^ (-S) + 2 * (2 : ℝ) ^ (-S)) /
            ((2 : ℝ) ^ (-S) * ((2 : ℝ) ^ (2 * n) - 1)) :=
          div_le_div₀ (by positivity) (by linarith) hden_pos hs1
      _ = 8 / ((2 : ℝ) ^ (2 * n) - 1) := by
          have hS_ne : (2 : ℝ) ^ (-S) ≠ 0 := (two_zpow_pos _).ne'
          have hsub_ne : (2 : ℝ) ^ (2 * n) - 1 ≠ 0 := by linarith
          field_simp [hS_ne, hsub_ne]
          ring
      _ ≤ 16 * (1 / 4 : ℝ) ^ n := by
          rw [one_div, inv_pow, hpow4, ← div_eq_mul_inv,
            div_le_div_iff₀ (by linarith) (by positivity)]
          linarith
  exact hconv.limUnder_eq

/-- The canonical unstable singular-direction limit `uLim exampleB j` equals `exampleEu j`. -/
theorem uLim_exampleB (j : ℤ) : uLim exampleB j = exampleEu j := by
  rw [uLim_def]
  have hconv : Tendsto (fun n ↦ uSeq exampleB n j) atTop (𝓝 (exampleEu j)) := by
    rw [tendsto_cp1_iff_cp1Dist]
    have hzero : Tendsto (fun n : ℕ ↦ 12 * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul 12
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ cp1Dist_nonneg _ _) ?_ hzero
    filter_upwards [eventually_ge_atTop 2] with n hn
    set A : Mat2ℂ := seqProd exampleB n (j - n)
    set S : ℤ := ∑ k ∈ Finset.Ico 1 n, |(j - n) + k|
    have hA_ne : A ≠ 0 := seqProd_exampleB_ne_zero n (j - n)
    have hAh_ne : Aᴴ ≠ 0 := by
      intro h0
      exact hA_ne (by simpa using congrArg Matrix.conjTranspose h0)
    let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    have he1_norm : ‖e1‖ = 1 := by simp [e1]
    have he1_mem : e1 ∈ lineSubmodule cp1Infty := by
      rw [cp1Infty_eq_ofNeZero, lineSubmodule_ofNeZero]
      exact Submodule.mem_span_singleton_self _
    have hAe1_0 : (Aᴴ.toEuclideanLin e1) 0 = 0 := by
      change (Aᴴ *ᵥ e1.ofLp) 0 = 0
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [e1, A, seqProd_exampleB_eq n hn (j - n)]
    have hAe1_1 : (Aᴴ.toEuclideanLin e1) 1 = ((2 : ℝ) ^ (-S) : ℂ) * ((2 : ℝ) ^ (-|j|) : ℂ) := by
      change (Aᴴ *ᵥ e1.ofLp) 1 = _
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hjn : j - (n : ℤ) + (n : ℤ) = j := by ring
      simp [e1, A, S, seqProd_exampleB_eq n hn (j - n), hjn]
    have hnorm_Ae1 : ‖Aᴴ.toEuclideanLin e1‖ ≤ (2 : ℝ) ^ (-S) := by
      have hsq : ‖Aᴴ.toEuclideanLin e1‖ ^ 2 = ((2 : ℝ) ^ (-S) * (2 : ℝ) ^ (-|j|)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hAe1_0, hAe1_1, norm_zero,
          zero_pow two_ne_zero, zero_add, norm_mul, norm_two_zpow_coe, norm_two_zpow_coe]
      have hle1 : (2 : ℝ) ^ (-|j|) ≤ 1 := by
        calc (2 : ℝ) ^ (-|j|) ≤ (2 : ℝ) ^ (0 : ℤ) :=
              zpow_le_zpow_right₀ (by norm_num) (by linarith [abs_nonneg j])
          _ = 1 := by norm_num
      have hprod : (2 : ℝ) ^ (-S) * (2 : ℝ) ^ (-|j|) ≤ (2 : ℝ) ^ (-S) := by
        nlinarith [two_zpow_pos (-S)]
      have hsq_le : ‖Aᴴ.toEuclideanLin e1‖ ^ 2 ≤ ((2 : ℝ) ^ (-S)) ^ 2 := by
        rw [hsq]
        exact pow_le_pow_left₀ (mul_nonneg (two_zpow_pos _).le (two_zpow_pos _).le) hprod 2
      nlinarith [norm_nonneg (Aᴴ.toEuclideanLin e1), two_zpow_pos (-S)]
    have hdist_le := cp1Dist_sDir_le_of_norm_apply_le hAh_ne he1_norm he1_mem hnorm_Ae1
    have hs1 : (2 : ℝ) ^ (-S) * ((2 : ℝ) ^ (2 * n) - 1) ≤ sigma1 Aᴴ := by
      rw [sigma1_conjTranspose]
      exact sigma1_seqProd_exampleB_ge n hn (j - n)
    have hs2 : sigma2 Aᴴ ≤ 2 * (2 : ℝ) ^ (-S) := by
      rw [sigma2_conjTranspose]
      exact sigma2_seqProd_exampleB_le_two_mul n hn (j - n)
    have hpow4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
      rw [pow_mul]
      norm_num
    have hpow_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (-S) * ((2 : ℝ) ^ (2 * n) - 1) :=
      mul_pos (two_zpow_pos _) (by linarith)
    have hperp : cp1Dist (uSeq exampleB n j) (exampleEu j) = cp1Dist cp1Infty (sDir Aᴴ) := by
      rw [uSeq_def, uDir_def, exampleEu_def, ← cp1Perp_cp1Infty, cp1Dist_cp1Perp, cp1Dist_comm]
    rw [hperp]
    calc cp1Dist cp1Infty (sDir Aᴴ)
        ≤ 2 * ((2 : ℝ) ^ (-S) + sigma2 Aᴴ) / sigma1 Aᴴ := hdist_le
      _ ≤ 2 * ((2 : ℝ) ^ (-S) + 2 * (2 : ℝ) ^ (-S)) /
            ((2 : ℝ) ^ (-S) * ((2 : ℝ) ^ (2 * n) - 1)) :=
          div_le_div₀ (by positivity) (by linarith) hden_pos hs1
      _ = 6 / ((2 : ℝ) ^ (2 * n) - 1) := by
          have hS_ne : (2 : ℝ) ^ (-S) ≠ 0 := (two_zpow_pos _).ne'
          have hsub_ne : (2 : ℝ) ^ (2 * n) - 1 ≠ 0 := by linarith
          field_simp [hS_ne, hsub_ne]
          ring
      _ ≤ 12 * (1 / 4 : ℝ) ^ n := by
          rw [one_div, inv_pow, hpow4, ← div_eq_mul_inv,
            div_le_div_iff₀ (by linarith) (by positivity)]
          linarith
  exact hconv.limUnder_eq

/-- Stable singular-direction limit of every shift $T^m(\mathrm{exampleB})$. -/
theorem sLim_homeoIter_leftShift_exampleB (m j : ℤ) :
    sLim (homeoIter leftShift m exampleB) j = exampleEs (j + m) := by
  have heq : homeoIter leftShift m exampleB = fun k ↦ exampleB (k + m) :=
    funext fun k ↦ homeoIter_leftShift_apply m exampleB k
  rw [heq, sLim_shift, sLim_exampleB]

/-- Unstable singular-direction limit of every shift $T^m(\mathrm{exampleB})$. -/
theorem uLim_homeoIter_leftShift_exampleB (m j : ℤ) :
    uLim (homeoIter leftShift m exampleB) j = exampleEu (j + m) := by
  have heq : homeoIter leftShift m exampleB = fun k ↦ exampleB (k + m) :=
    funext fun k ↦ homeoIter_leftShift_apply m exampleB k
  rw [heq, uLim_shift, uLim_exampleB]

/-- Every shift $T^m(\mathrm{exampleB})$ has distinct canonical invariant directions
$E^u(j) \neq E^s(j)$ at every $j \in \mathbb{Z}$. -/
theorem uLim_ne_sLim_homeoIter_leftShift_exampleB (m j : ℤ) :
    uLim (homeoIter leftShift m exampleB) j ≠ sLim (homeoIter leftShift m exampleB) j := by
  rw [uLim_homeoIter_leftShift_exampleB, sLim_homeoIter_leftShift_exampleB]
  exact exampleEu_ne_exampleEs (j + m)

/-- Every sequence $\omega \in \mathrm{Hull}(\mathrm{exampleB})$ satisfying (SVG) has
$E^u_\omega(j) \neq E^s_\omega(j)$ for all $j \in \mathbb{Z}$. -/
theorem uLim_ne_sLim_of_mem_seqHull_exampleB_hasSVG {ω : ℤ → Mat2ℂ}
    (hω : ω ∈ seqHull exampleB) (hsvg : HasSVG ω) (j : ℤ) :
    uLim ω j ≠ sLim ω j := by
  rw [seqHull_exampleB_eq] at hω
  rcases hω with ⟨m, rfl⟩ | rfl
  · exact uLim_ne_sLim_homeoIter_leftShift_exampleB m j
  · exact (exampleBInfty_not_hasSVG hsvg).elim

/-- Formal refutation of Remark 1 (`main.tex`, L306–308):
no sequence $\omega \in \mathrm{Hull}(\mathrm{exampleB})$ satisfies both (SVG) and
$E^u_\omega(j) = E^s_\omega(j)$ at any $j \in \mathbb{Z}$. -/
theorem not_exists_mem_seqHull_exampleB_hasSVG_and_uLim_eq_sLim :
    ¬ ∃ ω ∈ seqHull exampleB, HasSVG ω ∧ ∃ j : ℤ, uLim ω j = sLim ω j := by
  rintro ⟨ω, hω, hsvg, j, heq⟩
  exact uLim_ne_sLim_of_mem_seqHull_exampleB_hasSVG hω hsvg j heq

end Remark1HullRefutation

end Papers.arxiv_2501_15940
