module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Wai Ho Mow, "Non-Orthogonal Pilot
   Sequence Design for Multi-Cells Interference Networks", arXiv:2510.16792 (v1),
   https://arxiv.org/abs/2510.16792v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2510_16792.SystemModel

/-!
# Cross-Inner Product Theorem, New Extended Welch Bound, and Interference Matrix Families

This module formalizes Section III and the theoretical matrix families and benchmark examples of
Section V of Zhi Gu and Wai Ho Mow, *Non-Orthogonal Pilot Sequence Design for Multi-Cells
Interference Networks* (`arXiv:2510.16792v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_16792.colSeq` and `Papers.arxiv_2510_16792.rowSeq`: column and row
  sequence extractors $\mathbf{a}_m \in \mathbb{C}^\tau$ and $\mathbf{a}^\mu \in \mathbb{C}^K$
  of a sequence matrix $\mathbf{A} \in \mathbb{C}^{\tau \times K}$.
- `Papers.arxiv_2510_16792.cross_inner_product_theorem`,
  `Papers.arxiv_2510_16792.cross_inner_product_theorem_re`,
  `Papers.arxiv_2510_16792.frobNormSq_conjTranspose_mul_eq_row_inner_sum`, and
  `Papers.arxiv_2510_16792.inner_product_theorem`: the Cross-inner Product Theorem relating
  column cross-correlations $\sum_{m,n} |\langle \mathbf{a}_m, \mathbf{b}_n \rangle|^2$ to row
  inner products $\sum_{\mu,\nu} \langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle
  (\langle \mathbf{b}^\mu, \mathbf{b}^\nu \rangle)^*$, and its specialization to the traditional
  Inner Product Theorem when $\mathbf{A} = \mathbf{B}$.
- `Papers.arxiv_2510_16792.unimodular_rowSeq_seqInner_self`,
  `Papers.arxiv_2510_16792.unimodular_frobNormSq_eq_welch_add_offDiag`, and
  `Papers.arxiv_2510_16792.unimodular_isWBESeqSet_iff_rows_orthogonal`: exact row energy
  $\langle \mathbf{a}^\mu, \mathbf{a}^\mu \rangle = \frac{K}{\tau}$ and row-orthogonality
  characterization of unimodular Welch-bound-equality (WBE) sequence sets.
- `Papers.arxiv_2510_16792.newExtendedWelchBound`,
  `Papers.arxiv_2510_16792.rowCorrVec`, `Papers.arxiv_2510_16792.rowQuadForm`,
  `Papers.arxiv_2510_16792.etsc_unimodular_eq_bound_add_offDiag`,
  `Papers.arxiv_2510_16792.new_extended_welch_bound`, and
  `Papers.arxiv_2510_16792.new_extended_welch_bound_eq_iff_wbe`: the New Extended Welch Bound
  $\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) \ge \frac{K^2}{\tau} \sum_{i,j} \beta_{i,j}$ for
  unimodular multi-cell pilot sequence sets, the quadratic form decomposition
  $f_{\mu,\nu}(\mathbf{B}) = \mathbf{x}^H \mathbf{B} \mathbf{x}$, and the necessary and sufficient
  condition that each cell's pilot matrix $\mathbf{S}_j$ is a WBE sequence set when $\mathbf{B}$
  is positive definite.
- `Papers.arxiv_2510_16792.truncatedFourierMatrix`,
  `Papers.arxiv_2510_16792.optimalFourierPilotSet`,
  `Papers.arxiv_2510_16792.truncatedFourierMatrix_isWBESeqSet`, and
  `Papers.arxiv_2510_16792.etsc_optimalFourierPilotSet_eq_newExtendedWelchBound`: explicit
  unimodular WBE construction via the $\tau \times K$ truncated discrete Fourier transform matrix
  achieving the New Extended Welch Bound for all $0 < \tau \le K$.
- `Papers.arxiv_2510_16792.newExtendedWelchBound_allOnesMatrix` and
  `Papers.arxiv_2510_16792.etsc_allOnesMatrix_ge_welch`: reduction of the New Extended Welch
  Bound to the traditional Welch bound $\frac{(JK)^2}{\tau}$ when
  $\mathbf{B} = \mathbf{1}_{J\times J}$.
- `Papers.arxiv_2510_16792.equicorrMatrix`,
  `Papers.arxiv_2510_16792.equicorrMatrix_posSemidef`,
  `Papers.arxiv_2510_16792.equicorrMatrix_posDef`,
  `Papers.arxiv_2510_16792.equicorrMatrix_at_one_not_posDef`,
  `Papers.arxiv_2510_16792.isRowDiagDominant_iff_of_isInterferenceMatrix`,
  `Papers.arxiv_2510_16792.isStrictlyRowDiagDominant_iff_of_isInterferenceMatrix`,
  `Papers.arxiv_2510_16792.posSemidef_of_isRowDiagDominant`,
  `Papers.arxiv_2510_16792.posDef_of_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2510_16792.posSemidef_of_isInterferenceMatrix_isRowDiagDominant`,
  `Papers.arxiv_2510_16792.posDef_of_isInterferenceMatrix_isStrictlyRowDiagDominant`,
  `Papers.arxiv_2510_16792.weaklyDiagDominant_interferenceMatrix_not_posDef`,
  `Papers.arxiv_2510_16792.exampleMatrixB1`, `Papers.arxiv_2510_16792.exampleMatrixB2`, and
  `Papers.arxiv_2510_16792.theorem2_intended_domain_nonvacuous`: positive-(semi)definiteness of
  the equicorrelation (special Toeplitz, via canonical `Matrix.equicorr`) and diagonally dominant
  (via canonical `Matrix.IsRowDiagDominant` and `Matrix.IsStrictlyRowDiagDominant`) interference
  matrix families, the boundary counterexamples at equality, plus the concrete $3 \times 3$
  benchmark matrices $\mathbf{B}_1$ and $\mathbf{B}_2$ and joint intended-domain non-vacuity for
  $J = 3, \tau = 39, K = 42$.

## Source correspondence

- Section III, Theorem 1 (`\label{Theorem_CIPT}`, Eq. 20, `Manuscript_v6.tex`, lines 327–342):
  `colSeq`, `rowSeq`, `cross_inner_product_theorem`, `cross_inner_product_theorem_re`,
  `frobNormSq_conjTranspose_mul_eq_row_inner_sum`.
- Section III, Remark 1 (Eq. 21, `Manuscript_v6.tex`, lines 344–349): `inner_product_theorem`.
- Section III, Theorem 2 (`\label{Theorem_NEWB}`, Eqs. 22–25, `Manuscript_v6.tex`, lines 352–394,
  415–428): `unimodular_rowSeq_seqInner_self`, `unimodular_frobNormSq_eq_welch_add_offDiag`,
  `unimodular_isWBESeqSet_iff_rows_orthogonal`, `newExtendedWelchBound`, `rowCorrVec`,
  `rowQuadForm`, `rowQuadForm_eq_dotProduct_mulVec`, `rowQuadForm_re_nonneg_of_posSemidef`,
  `rowQuadForm_re_nonneg_of_posDef`, `rowQuadForm_re_eq_zero_iff_of_posDef`,
  `etsc_unimodular_eq_bound_add_offDiag`, `new_extended_welch_bound_of_posSemidef`,
  `new_extended_welch_bound`, `new_extended_welch_bound_eq_iff_wbe`, `truncatedFourierMatrix`,
  `optimalFourierPilotSet`, `optimalFourierPilotSet_isUnimodular`,
  `truncatedFourierMatrix_isWBESeqSet`, `etsc_optimalFourierPilotSet_eq_newExtendedWelchBound`.
- Section III, Remark 3 (Eq. 26, `Manuscript_v6.tex`, lines 404–410):
  `newExtendedWelchBound_allOnesMatrix`, `etsc_allOnesMatrix_ge_welch`.
- Section V-A, Eqs. (51)–(52) (`Manuscript_v6.tex`, lines 686–728): `equicorrMatrix`,
  `equicorrMatrix_isInterferenceMatrix`, `equicorrMatrix_quadratic_eq`,
  `equicorrMatrix_posSemidef`, `equicorrMatrix_posDef`, `equicorrMatrix_at_one_not_posDef`,
  `isRowDiagDominant_iff_of_isInterferenceMatrix`,
  `isStrictlyRowDiagDominant_iff_of_isInterferenceMatrix`,
  `posSemidef_of_isRowDiagDominant`, `posDef_of_isStrictlyRowDiagDominant`,
  `posSemidef_of_isInterferenceMatrix_isRowDiagDominant`,
  `posDef_of_isInterferenceMatrix_isStrictlyRowDiagDominant`,
  `weaklyDiagDominant_interferenceMatrix_not_posDef`.
- Section V-B (`Manuscript_v6.tex`, lines 798–824): `exampleMatrixB1`,
  `exampleMatrixB1_isInterferenceMatrix`, `exampleMatrixB1_posDef`, `exampleMatrixB2`,
  `exampleMatrixB2_isInterferenceMatrix`, `exampleMatrixB2_not_posDef`,
  `theorem2_intended_domain_nonvacuous`.

## Formalization notes

- In Section V-A Item 1 (`Manuscript_v6.tex`, lines 707, 709–721, Eq. 51), the special Toeplitz /
  equicorrelation matrix $\mathbf{B}$ with diagonal $1$ and off-diagonal $\beta$ is stated to be
  positive definite for $0 \le \beta \le 1$; at the right endpoint $\beta = 1$ with $J \ge 2$,
  $\mathbf{B} = \mathbf{1}_{J \times J}$ is positive semidefinite (`equicorrMatrix_posSemidef`)
  with quadratic form $(1 - \beta)\sum_i x_i^2 + \beta(\sum_i x_i)^2$, and strictly positive
  definite for $0 \le \beta < 1$ (`equicorrMatrix_posDef`), whereas at $\beta = 1$ and $J = 2$ it
  has a nontrivial null vector $x = [1, -1]^T$ (`equicorrMatrix_at_one_not_posDef`).
- In Section V-A Item 2 (`Manuscript_v6.tex`, lines 707, 722–728, Eq. 52), a symmetric
  interference matrix satisfying weak row diagonal dominance
  $1 = \beta_{i,i} \ge \sum_{j \ne i} \beta_{i,j}$ for all $i$ is stated to be positive definite;
  in fact weak row diagonal dominance (`Matrix.IsRowDiagDominant`) implies positive semidefiniteness
  (`posSemidef_of_isRowDiagDominant`, `posSemidef_of_isInterferenceMatrix_isRowDiagDominant`),
  while strict row diagonal dominance (`Matrix.IsStrictlyRowDiagDominant`,
  $1 > \sum_{j \ne i} \beta_{i,j}$) guarantees strict positive definiteness
  (`posDef_of_isStrictlyRowDiagDominant`,
  `posDef_of_isInterferenceMatrix_isStrictlyRowDiagDominant`), and `allOnesMatrix 2` provides a
  direct counterexample showing weak row diagonal dominance of an interference matrix does not
  imply strict positive definiteness (`weaklyDiagDominant_interferenceMatrix_not_posDef`).
-/

@[expose] public section

namespace Papers.arxiv_2510_16792

open Complex
open scoped BigOperators Matrix ComplexOrder

private theorem sum_four_comm {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (f : α → α → β → β → γ) :
    (∑ m : α, ∑ n : α, ∑ μ : β, ∑ ν : β, f m n μ ν) =
      ∑ μ : β, ∑ ν : β, ∑ m : α, ∑ n : α, f m n μ ν := by
  calc
    (∑ m : α, ∑ n : α, ∑ μ : β, ∑ ν : β, f m n μ ν)
        = ∑ m : α, ∑ μ : β, ∑ n : α, ∑ ν : β, f m n μ ν :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    _ = ∑ μ : β, ∑ m : α, ∑ n : α, ∑ ν : β, f m n μ ν := Finset.sum_comm
    _ = ∑ μ : β, ∑ m : α, ∑ ν : β, ∑ n : α, f m n μ ν :=
          Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
    _ = ∑ μ : β, ∑ ν : β, ∑ m : α, ∑ n : α, f m n μ ν :=
          Finset.sum_congr rfl fun μ _ ↦ Finset.sum_comm

/-! ### Section III: Row and Column Sequence Accessors -/

/-- The $m$-th column sequence $\mathbf{a}_m \in \mathbb{C}^\tau$ of a matrix
$\mathbf{A} \in \mathbb{C}^{\tau \times K}$. -/
def colSeq {τ K : ℕ} (A : Matrix (Fin τ) (Fin K) ℂ) (m : Fin K) : Fin τ → ℂ :=
  fun μ ↦ A μ m

/-- The $\mu$-th row sequence $\mathbf{a}^\mu \in \mathbb{C}^K$ of a matrix
$\mathbf{A} \in \mathbb{C}^{\tau \times K}$. -/
def rowSeq {τ K : ℕ} (A : Matrix (Fin τ) (Fin K) ℂ) (μ : Fin τ) : Fin K → ℂ :=
  fun m ↦ A μ m

@[simp]
theorem colSeq_apply {τ K : ℕ} (A : Matrix (Fin τ) (Fin K) ℂ) (m : Fin K) (μ : Fin τ) :
    colSeq A m μ = A μ m :=
  rfl

@[simp]
theorem rowSeq_apply {τ K : ℕ} (A : Matrix (Fin τ) (Fin K) ℂ) (μ : Fin τ) (m : Fin K) :
    rowSeq A μ m = A μ m :=
  rfl

/-- For a multi-cell pilot sequence collection $\mathcal{S}$, the $k$-th column of cell $j$'s
pilot matrix $\mathbf{S}_j$ is the user pilot sequence $\mathbf{s}_{j,k}$. -/
theorem colSeq_userSeq {J K τ : ℕ} (S : PilotSeqSet J K τ) (j : Fin J) (k : Fin K) :
    colSeq (S j) k = userSeq S j k :=
  rfl

/-- The $(m, n)$ entry of $\mathbf{A}^H \mathbf{B}$ is the conjugate of the inner product between
the $m$-th column of $\mathbf{A}$ and the $n$-th column of $\mathbf{B}$. -/
theorem conjTranspose_mul_apply_eq_star_seqInner_colSeq {τ K : ℕ}
    (A B : Matrix (Fin τ) (Fin K) ℂ) (m n : Fin K) :
    (Aᴴ * B) m n = star (seqInner (colSeq A m) (colSeq B n)) := by
  rw [Matrix.mul_apply, seqInner_def, star_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp [mul_comm]

/-- The $(\mu, \nu)$ entry of $\mathbf{A} \mathbf{B}^H$ is the inner product between the $\mu$-th
row of $\mathbf{A}$ and the $\nu$-th row of $\mathbf{B}$. -/
theorem mul_conjTranspose_apply_eq_seqInner_rowSeq_pair {τ K : ℕ}
    (A B : Matrix (Fin τ) (Fin K) ℂ) (μ ν : Fin τ) :
    (A * Bᴴ) μ ν = seqInner (rowSeq A μ) (rowSeq B ν) := by
  rw [Matrix.mul_apply, seqInner_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rfl

/-- The $(\mu, \nu)$ entry of $\mathbf{A} \mathbf{A}^H$ is the inner product
$\langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle$ between the $\mu$-th and $\nu$-th rows of
$\mathbf{A}$. -/
theorem mul_conjTranspose_apply_eq_seqInner_rowSeq {τ K : ℕ}
    (A : Matrix (Fin τ) (Fin K) ℂ) (μ ν : Fin τ) :
    (A * Aᴴ) μ ν = seqInner (rowSeq A μ) (rowSeq A ν) :=
  mul_conjTranspose_apply_eq_seqInner_rowSeq_pair A A μ ν

/-! ### Section III: Cross-Inner Product Theorem and Traditional Inner Product Theorem -/

/-- The Cross-inner Product Theorem: for any two $\tau \times K$ complex matrices $\mathbf{A}$ and
$\mathbf{B}$ with column sequences $\mathbf{a}_m, \mathbf{b}_n \in \mathbb{C}^\tau$ and row
sequences $\mathbf{a}^\mu, \mathbf{b}^\mu \in \mathbb{C}^K$,
$$\sum_{m=0}^{K-1} \sum_{n=0}^{K-1} |\langle \mathbf{a}_m, \mathbf{b}_n \rangle|^2 =
\sum_{\mu=0}^{\tau-1} \sum_{\nu=0}^{\tau-1} \langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle
(\langle \mathbf{b}^\mu, \mathbf{b}^\nu \rangle)^*.$$ -/
theorem cross_inner_product_theorem {τ K : ℕ} (A B : Matrix (Fin τ) (Fin K) ℂ) :
    (∑ m : Fin K, ∑ n : Fin K, (‖seqInner (colSeq A m) (colSeq B n)‖ ^ 2 : ℂ)) =
      ∑ μ : Fin τ, ∑ ν : Fin τ,
        seqInner (rowSeq A μ) (rowSeq A ν) * star (seqInner (rowSeq B μ) (rowSeq B ν)) := by
  have hcol : ∀ m n : Fin K,
      (‖seqInner (colSeq A m) (colSeq B n)‖ ^ 2 : ℂ) =
        ∑ μ : Fin τ, ∑ ν : Fin τ, A μ m * star (A ν m) * star (B μ n) * B ν n := by
    intro m n
    rw [← Complex.mul_conj', ← Complex.star_def, seqInner_def, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [colSeq_apply, star_mul, star_star]
    ring
  have hrow : ∀ μ ν : Fin τ,
      seqInner (rowSeq A μ) (rowSeq A ν) * star (seqInner (rowSeq B μ) (rowSeq B ν)) =
        ∑ m : Fin K, ∑ n : Fin K, A μ m * star (A ν m) * star (B μ n) * B ν n := by
    intro μ ν
    rw [seqInner_def, seqInner_def, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [rowSeq_apply, star_mul, star_star]
    ring
  simp_rw [hcol, hrow]
  exact sum_four_comm (fun m n μ ν ↦ A μ m * star (A ν m) * star (B μ n) * B ν n)

/-- Real-valued version of the Cross-inner Product Theorem:
$$\sum_{m=0}^{K-1} \sum_{n=0}^{K-1} |\langle \mathbf{a}_m, \mathbf{b}_n \rangle|^2 =
\sum_{\mu=0}^{\tau-1} \sum_{\nu=0}^{\tau-1} \mathrm{Re}\!\left(
\langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle
(\langle \mathbf{b}^\mu, \mathbf{b}^\nu \rangle)^*\right).$$ -/
theorem cross_inner_product_theorem_re {τ K : ℕ} (A B : Matrix (Fin τ) (Fin K) ℂ) :
    (∑ m : Fin K, ∑ n : Fin K, ‖seqInner (colSeq A m) (colSeq B n)‖ ^ 2) =
      ∑ μ : Fin τ, ∑ ν : Fin τ,
        (seqInner (rowSeq A μ) (rowSeq A ν) * star (seqInner (rowSeq B μ) (rowSeq B ν))).re := by
  have h := congrArg Complex.re (cross_inner_product_theorem A B)
  have hlhs :
      (∑ m : Fin K, ∑ n : Fin K, (‖seqInner (colSeq A m) (colSeq B n)‖ ^ 2 : ℂ)).re =
        ∑ m : Fin K, ∑ n : Fin K, ‖seqInner (colSeq A m) (colSeq B n)‖ ^ 2 := by
    have hcast :
        (∑ m : Fin K, ∑ n : Fin K, (‖seqInner (colSeq A m) (colSeq B n)‖ ^ 2 : ℂ)) =
          ((∑ m : Fin K, ∑ n : Fin K, ‖seqInner (colSeq A m) (colSeq B n)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, ofReal_re]
  have hrhs :
      (∑ μ : Fin τ, ∑ ν : Fin τ,
        seqInner (rowSeq A μ) (rowSeq A ν) * star (seqInner (rowSeq B μ) (rowSeq B ν))).re =
        ∑ μ : Fin τ, ∑ ν : Fin τ,
          (seqInner (rowSeq A μ) (rowSeq A ν) *
            star (seqInner (rowSeq B μ) (rowSeq B ν))).re := by
    simp
  rw [hlhs, hrhs] at h
  exact h

/-- Frobenius-norm form of the Cross-inner Product Theorem:
$$\|\mathbf{A}^H \mathbf{B}\|_F^2 = \sum_{\mu=0}^{\tau-1} \sum_{\nu=0}^{\tau-1}
\langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle
(\langle \mathbf{b}^\mu, \mathbf{b}^\nu \rangle)^*.$$ -/
theorem frobNormSq_conjTranspose_mul_eq_row_inner_sum {τ K : ℕ}
    (A B : Matrix (Fin τ) (Fin K) ℂ) :
    (frobNormSq (Aᴴ * B) : ℂ) =
      ∑ μ : Fin τ, ∑ ν : Fin τ,
        seqInner (rowSeq A μ) (rowSeq A ν) * star (seqInner (rowSeq B μ) (rowSeq B ν)) := by
  rw [← cross_inner_product_theorem A B, frobNormSq_def]
  push_cast
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [conjTranspose_mul_apply_eq_star_seqInner_colSeq, norm_star]

/-- The traditional Inner Product Theorem (obtained when $\mathbf{A} = \mathbf{B}$): for any
$\mathbf{A} \in \mathbb{C}^{\tau \times K}$,
$$\sum_{m=0}^{K-1} \sum_{n=0}^{K-1} |\langle \mathbf{a}_m, \mathbf{a}_n \rangle|^2 =
\sum_{\mu=0}^{\tau-1} \sum_{\nu=0}^{\tau-1} |\langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle|^2.$$ -/
theorem inner_product_theorem {τ K : ℕ} (A : Matrix (Fin τ) (Fin K) ℂ) :
    (∑ m : Fin K, ∑ n : Fin K, ‖seqInner (colSeq A m) (colSeq A n)‖ ^ 2) =
      ∑ μ : Fin τ, ∑ ν : Fin τ, ‖seqInner (rowSeq A μ) (rowSeq A ν)‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  have hlhs :
      (((∑ m : Fin K, ∑ n : Fin K, ‖seqInner (colSeq A m) (colSeq A n)‖ ^ 2) : ℝ) : ℂ) =
        ∑ m : Fin K, ∑ n : Fin K, (‖seqInner (colSeq A m) (colSeq A n)‖ ^ 2 : ℂ) := by
    push_cast
    rfl
  have hrhs :
      (((∑ μ : Fin τ, ∑ ν : Fin τ, ‖seqInner (rowSeq A μ) (rowSeq A ν)‖ ^ 2) : ℝ) : ℂ) =
        ∑ μ : Fin τ, ∑ ν : Fin τ,
          seqInner (rowSeq A μ) (rowSeq A ν) * star (seqInner (rowSeq A μ) (rowSeq A ν)) := by
    push_cast
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj']
  rw [hlhs, hrhs]
  exact cross_inner_product_theorem A A

/-! ### Section III: Row Energy and Row-Orthogonality of Unimodular WBE Sequence Sets -/

/-- Every row $\mathbf{a}^\mu$ of a matrix $\mathbf{A} \in \mathbb{C}^{\tau \times K}$ with
unimodular columns satisfies $\langle \mathbf{a}^\mu, \mathbf{a}^\mu \rangle = \frac{K}{\tau}$. -/
theorem unimodular_rowSeq_seqInner_self {τ K : ℕ} {A : Matrix (Fin τ) (Fin K) ℂ}
    (hA : ∀ k : Fin K, IsUnimodularSeq (colSeq A k)) (μ : Fin τ) :
    seqInner (rowSeq A μ) (rowSeq A μ) = ((K : ℝ) / (τ : ℝ) : ℂ) := by
  rw [seqInner_self_eq_sum_norm_sq]
  have hterm : ∀ k : Fin K, (‖rowSeq A μ k‖ ^ 2 : ℂ) = (1 / (τ : ℝ) : ℂ) := by
    intro k
    have hk : ‖colSeq A k μ‖ ^ 2 = 1 / (τ : ℝ) := hA k μ
    exact_mod_cast hk
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- For any matrix $\mathbf{A} \in \mathbb{C}^{\tau \times K}$ ($\tau > 0$) with unimodular columns,
$$\|\mathbf{A}^H \mathbf{A}\|_F^2 = \frac{K^2}{\tau} +
\sum_{\mu=0}^{\tau-1} \sum_{\nu \ne \mu} |\langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle|^2.$$ -/
theorem unimodular_frobNormSq_eq_welch_add_offDiag {τ K : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin τ) (Fin K) ℂ} (hA : ∀ k : Fin K, IsUnimodularSeq (colSeq A k)) :
    frobNormSq (Aᴴ * A) =
      (K : ℝ) ^ 2 / (τ : ℝ) +
        ∑ μ : Fin τ, ∑ ν ∈ Finset.univ.erase μ, ‖seqInner (rowSeq A μ) (rowSeq A ν)‖ ^ 2 := by
  have hunit : ∀ k : Fin K, IsUnitEnergySeq (fun t ↦ A t k) :=
    fun k ↦ (hA k).isUnitEnergySeq hτ
  have hsub := frobNormSq_conjTranspose_mul_sub_welch hτ A hunit
  have hdiag : ∀ μ : Fin τ, (((A * Aᴴ) μ μ).re - (K : ℝ) / (τ : ℝ)) ^ 2 = 0 := by
    intro μ
    rw [mul_conjTranspose_apply_eq_seqInner_rowSeq, unimodular_rowSeq_seqInner_self hA μ]
    have hre : (((K : ℝ) / (τ : ℝ) : ℂ)).re = (K : ℝ) / (τ : ℝ) := by
      have hcast : ((K : ℝ) / (τ : ℝ) : ℂ) = (((K : ℝ) / (τ : ℝ) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hcast, ofReal_re]
    rw [hre, sub_self, zero_pow two_ne_zero]
  simp_rw [hdiag, Finset.sum_const_zero, zero_add,
    mul_conjTranspose_apply_eq_seqInner_rowSeq] at hsub
  linarith

/-- A matrix $\mathbf{A} \in \mathbb{C}^{\tau \times K}$ ($\tau > 0$) with unimodular columns is a
Welch-bound-equality (WBE) sequence set if and only if its distinct rows are mutually orthogonal:
$\langle \mathbf{a}^\mu, \mathbf{a}^\nu \rangle = 0$ for all $\mu \ne \nu$. -/
theorem unimodular_isWBESeqSet_iff_rows_orthogonal {τ K : ℕ} (hτ : 0 < τ)
    {A : Matrix (Fin τ) (Fin K) ℂ} (hA : ∀ k : Fin K, IsUnimodularSeq (colSeq A k)) :
    IsWBESeqSet A ↔ ∀ μ ν : Fin τ, μ ≠ ν → seqInner (rowSeq A μ) (rowSeq A ν) = 0 := by
  have hunit : ∀ k : Fin K, IsUnitEnergySeq (fun t ↦ A t k) :=
    fun k ↦ (hA k).isUnitEnergySeq hτ
  have hiff :
      IsWBESeqSet A ↔
        (∀ k : Fin K, IsUnitEnergySeq (fun t ↦ A t k)) ∧
          frobNormSq (Aᴴ * A) = (K : ℝ) ^ 2 / (τ : ℝ) :=
    Iff.rfl
  rw [hiff, and_iff_right hunit, unimodular_frobNormSq_eq_welch_add_offDiag hτ hA,
    add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h μ ν hμν
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      (h μ (Finset.mem_univ μ))
    have hν : ν ∈ Finset.univ.erase μ :=
      Finset.mem_erase.mpr ⟨Ne.symm hμν, Finset.mem_univ ν⟩
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hrow ν hν))
  · intro h μ _
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    intro ν hν
    have hμν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    rw [h μ ν hμν, norm_zero, zero_pow two_ne_zero]

/-! ### Section III: Helper Quadratic Form $f_{\mu,\nu}(\mathbf{B})$ and Extended Welch Bound -/

/-- The New Extended Welch Bound value
$\frac{K^2}{\tau} \sum_{i=0}^{J-1} \sum_{j=0}^{J-1} \beta_{i,j}$ for $J$ cells with $K$ users per
cell, pilot length $\tau$, and inter-cell interference power factor matrix $\mathbf{B}$. -/
noncomputable def newExtendedWelchBound {J : ℕ} (K τ : ℕ) (B : Matrix (Fin J) (Fin J) ℝ) : ℝ :=
  ((K : ℝ) ^ 2 / (τ : ℝ)) * ∑ i : Fin J, ∑ j : Fin J, B i j

theorem newExtendedWelchBound_def {J : ℕ} (K τ : ℕ) (B : Matrix (Fin J) (Fin J) ℝ) :
    newExtendedWelchBound K τ B = ((K : ℝ) ^ 2 / (τ : ℝ)) * ∑ i : Fin J, ∑ j : Fin J, B i j :=
  rfl

/-- The row-correlation vector
$\mathbf{x}_{\mu,\nu} = [\langle \mathbf{s}_0^\mu, \mathbf{s}_0^\nu \rangle, \dots,
\langle \mathbf{s}_{J-1}^\mu, \mathbf{s}_{J-1}^\nu \rangle]^H \in \mathbb{C}^J$ whose $i$-th entry
is $(\langle \mathbf{s}_i^\mu, \mathbf{s}_i^\nu \rangle)^*$. -/
def rowCorrVec {J K τ : ℕ} (S : PilotSeqSet J K τ) (μ ν : Fin τ) : Fin J → ℂ :=
  fun i ↦ star (seqInner (rowSeq (S i) μ) (rowSeq (S i) ν))

@[simp]
theorem rowCorrVec_apply {J K τ : ℕ} (S : PilotSeqSet J K τ) (μ ν : Fin τ) (i : Fin J) :
    rowCorrVec S μ ν i = star (seqInner (rowSeq (S i) μ) (rowSeq (S i) ν)) :=
  rfl

theorem rowCorrVec_eq_zero_iff {J K τ : ℕ} (S : PilotSeqSet J K τ) (μ ν : Fin τ) :
    rowCorrVec S μ ν = 0 ↔ ∀ i : Fin J, seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) = 0 := by
  simp only [funext_iff, rowCorrVec_apply, Pi.zero_apply, star_eq_zero]

/-- The inter-cell row-correlation quadratic form
$$f_{\mu,\nu}(\mathbf{B}) = \sum_{i=0}^{J-1} \sum_{j=0}^{J-1} \beta_{i,j}
\langle \mathbf{s}_i^\mu, \mathbf{s}_i^\nu \rangle
(\langle \mathbf{s}_j^\mu, \mathbf{s}_j^\nu \rangle)^*$$
at row pair $(\mu, \nu) \in \mathrm{Fin}\,\tau \times \mathrm{Fin}\,\tau$. -/
def rowQuadForm {J K τ : ℕ} (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ)
    (μ ν : Fin τ) : ℂ :=
  ∑ i : Fin J, ∑ j : Fin J,
    (B i j : ℂ) * seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) *
      star (seqInner (rowSeq (S j) μ) (rowSeq (S j) ν))

theorem rowQuadForm_def {J K τ : ℕ} (S : PilotSeqSet J K τ) (B : Matrix (Fin J) (Fin J) ℝ)
    (μ ν : Fin τ) :
    rowQuadForm S B μ ν =
      ∑ i : Fin J, ∑ j : Fin J,
        (B i j : ℂ) * seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) *
          star (seqInner (rowSeq (S j) μ) (rowSeq (S j) ν)) :=
  rfl

/-- Representation of $f_{\mu,\nu}(\mathbf{B})$ as the Hermitian quadratic form
$\mathbf{x}^H \mathbf{B} \mathbf{x}$ where
$\mathbf{x} = \mathrm{rowCorrVec}\,\mathcal{S}\,\mu\,\nu$. -/
theorem rowQuadForm_eq_dotProduct_mulVec {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (μ ν : Fin τ) :
    rowQuadForm S B μ ν =
      star (rowCorrVec S μ ν) ⬝ᵥ ((B.map Complex.ofReal) *ᵥ rowCorrVec S μ ν) := by
  rw [rowQuadForm_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, rowCorrVec_apply, star_star, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, rowCorrVec_apply]
  ring

/-- Decomposition of the real part of $\mathrm{rowQuadForm}\,\mathcal{S}\,\mathbf{B}\,\mu\,\nu$
into the sum of the real quadratic forms of the real and imaginary parts of
$\mathrm{rowCorrVec}\,\mathcal{S}\,\mu\,\nu$. -/
theorem rowQuadForm_re_eq_real_quadForms {J K τ : ℕ} (S : PilotSeqSet J K τ)
    (B : Matrix (Fin J) (Fin J) ℝ) (μ ν : Fin τ) :
    (rowQuadForm S B μ ν).re =
      ((fun i ↦ (rowCorrVec S μ ν i).re) ⬝ᵥ (B *ᵥ fun i ↦ (rowCorrVec S μ ν i).re)) +
        ((fun i ↦ (rowCorrVec S μ ν i).im) ⬝ᵥ (B *ᵥ fun i ↦ (rowCorrVec S μ ν i).im)) := by
  rw [rowQuadForm_def]
  simp_rw [Complex.re_sum, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) = star (rowCorrVec S μ ν i) := by
    rw [rowCorrVec_apply, star_star]
  rw [h1, ← rowCorrVec_apply, mul_assoc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- When $\mathbf{B}$ is positive semidefinite, $\mathrm{Re}\,f_{\mu,\nu}(\mathbf{B}) \ge 0$ for
all row indices $\mu, \nu$. -/
theorem rowQuadForm_re_nonneg_of_posSemidef {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : B.PosSemidef) (μ ν : Fin τ) :
    0 ≤ (rowQuadForm S B μ ν).re := by
  rw [rowQuadForm_re_eq_real_quadForms]
  exact add_nonneg
    (hB.dotProduct_mulVec_nonneg (fun i ↦ (rowCorrVec S μ ν i).re))
    (hB.dotProduct_mulVec_nonneg (fun i ↦ (rowCorrVec S μ ν i).im))

/-- When $\mathbf{B}$ is positive definite, $\mathrm{Re}\,f_{\mu,\nu}(\mathbf{B}) \ge 0$ for all
row indices $\mu, \nu$. -/
theorem rowQuadForm_re_nonneg_of_posDef {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : B.PosDef) (μ ν : Fin τ) :
    0 ≤ (rowQuadForm S B μ ν).re :=
  rowQuadForm_re_nonneg_of_posSemidef S hB.posSemidef μ ν

/-- When $\mathbf{B}$ is positive definite, $\mathrm{Re}\,f_{\mu,\nu}(\mathbf{B}) = 0$ if and only
if the row-correlation vector $\mathbf{x} = \mathrm{rowCorrVec}\,\mathcal{S}\,\mu\,\nu$ vanishes. -/
theorem rowQuadForm_re_eq_zero_iff_of_posDef {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : B.PosDef) (μ ν : Fin τ) :
    (rowQuadForm S B μ ν).re = 0 ↔ rowCorrVec S μ ν = 0 := by
  let u : Fin J → ℝ := fun i ↦ (rowCorrVec S μ ν i).re
  let v : Fin J → ℝ := fun i ↦ (rowCorrVec S μ ν i).im
  have hu_nonneg : 0 ≤ u ⬝ᵥ (B *ᵥ u) := hB.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nonneg : 0 ≤ v ⬝ᵥ (B *ᵥ v) := hB.posSemidef.dotProduct_mulVec_nonneg v
  rw [rowQuadForm_re_eq_real_quadForms]
  change u ⬝ᵥ (B *ᵥ u) + v ⬝ᵥ (B *ᵥ v) = 0 ↔ rowCorrVec S μ ν = 0
  rw [add_eq_zero_iff_of_nonneg hu_nonneg hv_nonneg]
  have hu_zero : u ⬝ᵥ (B *ᵥ u) = 0 ↔ u = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hu_ne
    exact (hB.dotProduct_mulVec_pos hu_ne).ne' h
  have hv_zero : v ⬝ᵥ (B *ᵥ v) = 0 ↔ v = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hv_ne
    exact (hB.dotProduct_mulVec_pos hv_ne).ne' h
  rw [hu_zero, hv_zero]
  constructor
  · rintro ⟨hu, hv⟩
    ext i
    apply Complex.ext
    · exact congrFun hu i
    · exact congrFun hv i
  · intro hx
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · change (rowCorrVec S μ ν i).re = 0
      rw [hx, Pi.zero_apply, Complex.zero_re]
    · change (rowCorrVec S μ ν i).im = 0
      rw [hx, Pi.zero_apply, Complex.zero_im]

/-- By the Cross-inner Product Theorem and interchanging the order of summation, ETSC equals the
sum of $\mathrm{Re}\,f_{\mu,\nu}(\mathbf{B})$ over all row pairs $(\mu, \nu)$. -/
theorem etsc_eq_sum_rowQuadForm_re {J K τ : ℕ} (S : PilotSeqSet J K τ)
    {B : Matrix (Fin J) (Fin J) ℝ} (hB_nonneg : ∀ i j, 0 ≤ B i j) :
    etsc S B = ∑ μ : Fin τ, ∑ ν : Fin τ, (rowQuadForm S B μ ν).re := by
  rw [etsc_eq_sum_seqInner S hB_nonneg]
  have hcell : ∀ i j : Fin J,
      (∑ m : Fin K, ∑ n : Fin K, ‖seqInner (userSeq S i m) (userSeq S j n)‖ ^ 2) =
        ∑ μ : Fin τ, ∑ ν : Fin τ,
          (seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) *
            star (seqInner (rowSeq (S j) μ) (rowSeq (S j) ν))).re :=
    fun i j ↦ cross_inner_product_theorem_re (S i) (S j)
  simp_rw [hcell, rowQuadForm_def, Complex.re_sum]
  have hterm : ∀ (i j : Fin J) (μ ν : Fin τ),
      ((B i j : ℂ) * seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) *
        star (seqInner (rowSeq (S j) μ) (rowSeq (S j) ν))).re =
        B i j *
          (seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) *
            star (seqInner (rowSeq (S j) μ) (rowSeq (S j) ν))).re := by
    intro i j μ ν
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [hterm, Finset.mul_sum]
  exact sum_four_comm (fun i j μ ν ↦
    B i j *
      (seqInner (rowSeq (S i) μ) (rowSeq (S i) ν) *
        star (seqInner (rowSeq (S j) μ) (rowSeq (S j) ν))).re)

/-- Exact decomposition of ETSC for unimodular pilot sequence sets into the New Extended Welch
Bound diagonal contribution ($\mu = \nu$) plus the off-diagonal row-correlation quadratic forms
($\mu \ne \nu$):
$$\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) = \frac{K^2}{\tau} \sum_{i=0}^{J-1} \sum_{j=0}^{J-1}
\beta_{i,j} + \sum_{\mu=0}^{\tau-1} \sum_{\nu \ne \mu} \mathrm{Re}\,f_{\mu,\nu}(\mathbf{B}).$$ -/
theorem etsc_unimodular_eq_bound_add_offDiag {J K τ : ℕ} (hτ : 0 < τ)
    (S : PilotSeqSet J K τ) (hS : IsUnimodularPilotSet S)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB_nonneg : ∀ i j, 0 ≤ B i j) :
    etsc S B =
      newExtendedWelchBound K τ B +
        ∑ μ : Fin τ, ∑ ν ∈ Finset.univ.erase μ, (rowQuadForm S B μ ν).re := by
  have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
  rw [etsc_eq_sum_rowQuadForm_re S hB_nonneg]
  have hsplit : ∀ μ : Fin τ,
      (∑ ν : Fin τ, (rowQuadForm S B μ ν).re) =
        (rowQuadForm S B μ μ).re + ∑ ν ∈ Finset.univ.erase μ, (rowQuadForm S B μ ν).re :=
    fun μ ↦ (Finset.add_sum_erase Finset.univ (fun ν ↦ (rowQuadForm S B μ ν).re)
      (Finset.mem_univ μ)).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  have hdiag : ∀ μ : Fin τ,
      (rowQuadForm S B μ μ).re =
        ((K : ℝ) / (τ : ℝ)) ^ 2 * ∑ i : Fin J, ∑ j : Fin J, B i j := by
    intro μ
    rw [rowQuadForm_def]
    have hrow : ∀ i : Fin J,
        seqInner (rowSeq (S i) μ) (rowSeq (S i) μ) = ((K : ℝ) / (τ : ℝ) : ℂ) :=
      fun i ↦ unimodular_rowSeq_seqInner_self (hS i) μ
    simp_rw [hrow]
    have hcast :
        (∑ i : Fin J, ∑ j : Fin J,
          (B i j : ℂ) * ((K : ℝ) / (τ : ℝ) : ℂ) * star ((K : ℝ) / (τ : ℝ) : ℂ)) =
          ((((K : ℝ) / (τ : ℝ)) ^ 2 * ∑ i : Fin J, ∑ j : Fin J, B i j : ℝ) : ℂ) := by
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcast, ofReal_re]
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    newExtendedWelchBound_def]
  field_simp [hτ_ne]

/-- The New Extended Welch Bound under positive semidefiniteness of $\mathbf{B}$: for any
unimodular multi-cell pilot sequence set $\mathcal{S}$ of length $\tau > 0$ and any entrywise
nonnegative positive semidefinite matrix $\mathbf{B}$,
$$\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) \ge \frac{K^2}{\tau} \sum_{i=0}^{J-1} \sum_{j=0}^{J-1}
\beta_{i,j}.$$ -/
theorem new_extended_welch_bound_of_posSemidef {J K τ : ℕ} (hτ : 0 < τ)
    (S : PilotSeqSet J K τ) (hS : IsUnimodularPilotSet S)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB : B.PosSemidef) :
    newExtendedWelchBound K τ B ≤ etsc S B := by
  rw [etsc_unimodular_eq_bound_add_offDiag hτ S hS B hB_nonneg]
  exact le_add_of_nonneg_right
    (Finset.sum_nonneg fun μ _ ↦
      Finset.sum_nonneg fun ν _ ↦ rowQuadForm_re_nonneg_of_posSemidef S hB μ ν)

/-! ### Section III: Optimal Truncated Fourier WBE Construction and Tightness of the Bound -/

/-- The $\tau \times K$ truncated discrete Fourier transform matrix ($\tau \le K$) whose
$(\mu, k)$ entry is $\frac{1}{\sqrt{\tau}} \zeta_K^{-\mu k}$, obtained by selecting the first
$\tau$ rows of the $K$-point Fourier basis and scaling for unimodular column energy. -/
noncomputable def truncatedFourierMatrix {τ K : ℕ} (hK : τ ≤ K) : Matrix (Fin τ) (Fin K) ℂ :=
  Matrix.of fun μ k ↦
    (1 / Real.sqrt (τ : ℝ) : ℂ) * (zeta K) ^ (-(((Fin.castLE hK μ).val * k.val : ℕ) : ℤ))

@[simp]
theorem truncatedFourierMatrix_apply {τ K : ℕ} (hK : τ ≤ K) (μ : Fin τ) (k : Fin K) :
    truncatedFourierMatrix hK μ k =
      (1 / Real.sqrt (τ : ℝ) : ℂ) * (zeta K) ^ (-((μ.val * k.val : ℕ) : ℤ)) :=
  rfl

/-- Every column of `truncatedFourierMatrix hK` ($\tau > 0$) is a unimodular sequence of length
$\tau$. -/
theorem truncatedFourierMatrix_col_isUnimodularSeq {τ K : ℕ} (hτ : 0 < τ) (hK : τ ≤ K)
    (k : Fin K) :
    IsUnimodularSeq (colSeq (truncatedFourierMatrix hK) k) := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ
  intro μ
  rw [colSeq_apply, truncatedFourierMatrix_apply, norm_mul, norm_zpow, norm_zeta, one_zpow,
    mul_one]
  have hnorm : ‖(1 / Real.sqrt (τ : ℝ) : ℂ)‖ = 1 / Real.sqrt (τ : ℝ) := by
    rw [one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]
  rw [hnorm, div_pow, one_pow, Real.sq_sqrt hτ_pos.le]

/-- Distinct rows of `truncatedFourierMatrix hK` are mutually orthogonal for $0 < \tau \le K$. -/
theorem truncatedFourierMatrix_rowSeq_orthogonal {τ K : ℕ} (hτ : 0 < τ) (hK : τ ≤ K)
    {μ ν : Fin τ} (hμν : μ ≠ ν) :
    seqInner (rowSeq (truncatedFourierMatrix hK) μ) (rowSeq (truncatedFourierMatrix hK) ν) = 0 := by
  have hK_pos : 0 < K := lt_of_lt_of_le hτ hK
  rw [seqInner_def]
  have hterm : ∀ k : Fin K,
      rowSeq (truncatedFourierMatrix hK) μ k * star (rowSeq (truncatedFourierMatrix hK) ν k) =
        ((1 / Real.sqrt (τ : ℝ) : ℂ) * (1 / Real.sqrt (τ : ℝ) : ℂ)) *
          (zeta K ^ (-(((Fin.castLE hK μ).val * k.val : ℕ) : ℤ)) *
            star (zeta K ^ (-(((Fin.castLE hK ν).val * k.val : ℕ) : ℤ)))) := by
    intro k
    rw [rowSeq_apply, rowSeq_apply, truncatedFourierMatrix_apply, truncatedFourierMatrix_apply,
      star_mul, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal, ← Complex.star_def]
    dsimp [Fin.castLE]
    ring
  simp_rw [hterm, ← Finset.mul_sum,
    sum_zeta_orthogonality hK_pos (Fin.castLE hK μ) (Fin.castLE hK ν)]
  have hne : Fin.castLE hK μ ≠ Fin.castLE hK ν :=
    fun h ↦ hμν ((Fin.castLEEmb hK).injective h)
  simp [hne]

/-- For $0 < \tau \le K$, the $\tau \times K$ truncated Fourier matrix `truncatedFourierMatrix hK`
forms a Welch-bound-equality (WBE) sequence set. -/
theorem truncatedFourierMatrix_isWBESeqSet {τ K : ℕ} (hτ : 0 < τ) (hK : τ ≤ K) :
    IsWBESeqSet (truncatedFourierMatrix hK) := by
  rw [unimodular_isWBESeqSet_iff_rows_orthogonal hτ
    (truncatedFourierMatrix_col_isUnimodularSeq hτ hK)]
  intro μ ν hμν
  exact truncatedFourierMatrix_rowSeq_orthogonal hτ hK hμν

/-- The optimal multi-cell unimodular pilot sequence set assigning `truncatedFourierMatrix hK` to
each of the $J$ cells for $0 < \tau \le K$. -/
noncomputable def optimalFourierPilotSet (J : ℕ) {τ K : ℕ} (hK : τ ≤ K) : PilotSeqSet J K τ :=
  fun _ ↦ truncatedFourierMatrix hK

@[simp]
theorem optimalFourierPilotSet_apply (J : ℕ) {τ K : ℕ} (hK : τ ≤ K) (j : Fin J) :
    optimalFourierPilotSet J hK j = truncatedFourierMatrix hK :=
  rfl

/-- For $0 < \tau \le K$, `optimalFourierPilotSet J hK` is a unimodular multi-cell pilot sequence
set. -/
theorem optimalFourierPilotSet_isUnimodular (J : ℕ) {τ K : ℕ} (hτ : 0 < τ) (hK : τ ≤ K) :
    IsUnimodularPilotSet (optimalFourierPilotSet J hK) :=
  fun _ k ↦ truncatedFourierMatrix_col_isUnimodularSeq hτ hK k

/-- For $0 < \tau \le K$ and any entrywise nonnegative matrix $\mathbf{B}$,
`optimalFourierPilotSet J hK` achieves the New Extended Welch Bound with equality:
$$\mathrm{ETSC}(\mathrm{optimalFourierPilotSet}\,J\,hK, \mathbf{B}) =
\frac{K^2}{\tau} \sum_{i=0}^{J-1} \sum_{j=0}^{J-1} \beta_{i,j}.$$ -/
theorem etsc_optimalFourierPilotSet_eq_newExtendedWelchBound {J τ K : ℕ}
    (hτ : 0 < τ) (hK : τ ≤ K) (B : Matrix (Fin J) (Fin J) ℝ) (hB_nonneg : ∀ i j, 0 ≤ B i j) :
    etsc (optimalFourierPilotSet J hK) B = newExtendedWelchBound K τ B := by
  rw [etsc_unimodular_eq_bound_add_offDiag hτ (optimalFourierPilotSet J hK)
    (optimalFourierPilotSet_isUnimodular J hτ hK) B hB_nonneg, add_eq_left]
  refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun ν hν ↦ ?_
  have hμν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
  rw [rowQuadForm_def]
  simp_rw [optimalFourierPilotSet_apply, truncatedFourierMatrix_rowSeq_orthogonal hτ hK hμν]
  simp

/-- For $0 < \tau \le K$, any unimodular multi-cell pilot sequence set $\mathcal{S}$, and any
entrywise nonnegative positive definite matrix $\mathbf{B}$, `optimalFourierPilotSet J hK` minimizes
ETSC among all unimodular multi-cell pilot sequence sets. -/
theorem etsc_optimalFourierPilotSet_le_etsc {J K τ : ℕ} (hτ : 0 < τ) (hK : τ ≤ K)
    (S : PilotSeqSet J K τ) (hS : IsUnimodularPilotSet S)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB : B.PosDef) :
    etsc (optimalFourierPilotSet J hK) B ≤ etsc S B := by
  rw [etsc_optimalFourierPilotSet_eq_newExtendedWelchBound hτ hK B hB_nonneg]
  exact new_extended_welch_bound_of_posSemidef hτ S hS B hB_nonneg hB.posSemidef

/-- The New Extended Welch Bound: for $0 < \tau \le K$, any unimodular multi-cell pilot sequence
set $\mathcal{S}$, and any entrywise nonnegative positive definite inter-cell interference power
factor matrix $\mathbf{B}$,
$$\mathrm{ETSC}(\mathcal{S}, \mathbf{B}) \ge \frac{K^2}{\tau} \sum_{i=0}^{J-1} \sum_{j=0}^{J-1}
\beta_{i,j}.$$ -/
theorem new_extended_welch_bound {J K τ : ℕ} (hτ : 0 < τ) (hK : τ ≤ K)
    (S : PilotSeqSet J K τ) (hS : IsUnimodularPilotSet S)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB : B.PosDef) :
    newExtendedWelchBound K τ B ≤ etsc S B := by
  rw [← etsc_optimalFourierPilotSet_eq_newExtendedWelchBound hτ hK B hB_nonneg]
  exact etsc_optimalFourierPilotSet_le_etsc hτ hK S hS B hB_nonneg hB

/-- A unimodular multi-cell pilot sequence set $\mathcal{S}$ ($0 < \tau \le K$) matches the ETSC of
`optimalFourierPilotSet J hK` under a positive definite interference matrix $\mathbf{B}$ if and
only if every cell's pilot matrix $\mathbf{S}_j$ is a WBE sequence set. -/
theorem etsc_eq_etsc_optimalFourierPilotSet_iff_wbe {J K τ : ℕ} (hτ : 0 < τ) (hK : τ ≤ K)
    (S : PilotSeqSet J K τ) (hS : IsUnimodularPilotSet S)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB : B.PosDef) :
    etsc S B = etsc (optimalFourierPilotSet J hK) B ↔ ∀ j : Fin J, IsWBESeqSet (S j) := by
  rw [etsc_optimalFourierPilotSet_eq_newExtendedWelchBound hτ hK B hB_nonneg,
    etsc_unimodular_eq_bound_add_offDiag hτ S hS B hB_nonneg, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg
      (fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ rowQuadForm_re_nonneg_of_posDef S hB μ ν)]
  simp_rw [Finset.sum_eq_zero_iff_of_nonneg (fun ν _ ↦ rowQuadForm_re_nonneg_of_posDef S hB _ ν),
    rowQuadForm_re_eq_zero_iff_of_posDef S hB, rowCorrVec_eq_zero_iff,
    unimodular_isWBESeqSet_iff_rows_orthogonal hτ (hS _)]
  constructor
  · intro h j μ ν hμν
    have hν : ν ∈ Finset.univ.erase μ :=
      Finset.mem_erase.mpr ⟨Ne.symm hμν, Finset.mem_univ ν⟩
    exact h μ (Finset.mem_univ μ) ν hν j
  · intro h μ _ ν hν j
    have hμν : μ ≠ ν := (Finset.mem_erase.mp hν).1.symm
    exact h j μ ν hμν

/-- Necessary and sufficient condition for equality in the New Extended Welch Bound when
$\mathbf{B}$ is positive definite: for $0 < \tau \le K$ and a unimodular multi-cell pilot sequence
set $\mathcal{S}$, $\mathrm{ETSC}(\mathcal{S}, \mathbf{B})$ achieves
$\frac{K^2}{\tau} \sum_{i,j} \beta_{i,j}$ if and only if every cell's pilot sequence matrix
$\mathbf{S}_j$ is a Welch-bound-equality (WBE) sequence set. -/
theorem new_extended_welch_bound_eq_iff_wbe {J K τ : ℕ} (hτ : 0 < τ) (hK : τ ≤ K)
    (S : PilotSeqSet J K τ) (hS : IsUnimodularPilotSet S)
    (B : Matrix (Fin J) (Fin J) ℝ) (hB_nonneg : ∀ i j, 0 ≤ B i j) (hB : B.PosDef) :
    etsc S B = newExtendedWelchBound K τ B ↔ ∀ j : Fin J, IsWBESeqSet (S j) := by
  rw [← etsc_optimalFourierPilotSet_eq_newExtendedWelchBound hτ hK B hB_nonneg]
  exact etsc_eq_etsc_optimalFourierPilotSet_iff_wbe hτ hK S hS B hB_nonneg hB

/-! ### Section III, Remark 3: Reduction to Traditional Welch Bound for All-Ones $\mathbf{B}$ -/

/-- When $\mathbf{B} = \mathbf{1}_{J \times J}$ is the all-ones matrix, the New Extended Welch
Bound expression reduces to the traditional $JK$-sequence Welch bound $\frac{(JK)^2}{\tau}$. -/
theorem newExtendedWelchBound_allOnesMatrix (J K τ : ℕ) :
    newExtendedWelchBound K τ (allOnesMatrix J) = (((J * K : ℕ) : ℝ) ^ 2) / (τ : ℝ) := by
  rw [newExtendedWelchBound_def]
  simp only [allOnesMatrix_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]
  ring

/-- The all-ones matrix $\mathbf{1}_{J \times J}$ is positive semidefinite. -/
theorem allOnesMatrix_posSemidef (J : ℕ) : (allOnesMatrix J).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    exact (allOnesMatrix_isInterferenceMatrix J).isSymm
  · have hsq : star x ⬝ᵥ (allOnesMatrix J *ᵥ x) = (∑ i : Fin J, x i) ^ 2 := by
      change x ⬝ᵥ (allOnesMatrix J *ᵥ x) = (∑ i : Fin J, x i) ^ 2
      rw [dotProduct]
      have hrow : ∀ i : Fin J, (allOnesMatrix J *ᵥ x) i = ∑ j : Fin J, x j := by
        intro i
        rw [Matrix.mulVec, dotProduct]
        simp [allOnesMatrix_apply]
      simp_rw [hrow, ← Finset.sum_mul, sq]
    rw [hsq]
    exact sq_nonneg _

/-- For $\mathbf{B} = \mathbf{1}_{J \times J}$ and any unimodular multi-cell pilot sequence set
$\mathcal{S}$ of length $\tau > 0$, ETSC satisfies the traditional Welch bound
$\mathrm{ETSC}(\mathcal{S}, \mathbf{1}_{J \times J}) \ge \frac{(JK)^2}{\tau}$. -/
theorem etsc_allOnesMatrix_ge_welch {J K τ : ℕ} (hτ : 0 < τ)
    (S : PilotSeqSet J K τ) (hS : IsUnimodularPilotSet S) :
    (((J * K : ℕ) : ℝ) ^ 2) / (τ : ℝ) ≤ etsc S (allOnesMatrix J) := by
  rw [← newExtendedWelchBound_allOnesMatrix J K τ]
  exact new_extended_welch_bound_of_posSemidef hτ S hS (allOnesMatrix J)
    (allOnesMatrix_isInterferenceMatrix J).entry_nonneg (allOnesMatrix_posSemidef J)

/-! ### Section V-A: Positive Definite Interference Matrix Families -/

/-- The $J \times J$ special Toeplitz (equicorrelation) interference matrix with diagonal entries
$1$ and off-diagonal entries $\beta$:
$$[\mathbf{B}]_{i,j} = \begin{cases} 1, & i = j, \\ \beta, & i \ne j, \end{cases}$$
defined transparently via the canonical `Matrix.equicorr` carrier. -/
noncomputable abbrev equicorrMatrix (J : ℕ) (β : ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.equicorr (Fin J) β

theorem equicorrMatrix_apply (J : ℕ) (β : ℝ) (i j : Fin J) :
    equicorrMatrix J β i j = if i = j then 1 else β :=
  Matrix.equicorr_apply β i j

theorem equicorrMatrix_isSymm (J : ℕ) (β : ℝ) : (equicorrMatrix J β).IsSymm :=
  Matrix.isSymm_equicorr (Fin J) β

/-- For $\beta \in [0, 1]$, `equicorrMatrix J β` satisfies all standing properties of an
inter-cell interference power factor matrix. -/
theorem equicorrMatrix_isInterferenceMatrix {J : ℕ} {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    IsInterferenceMatrix (equicorrMatrix J β) := by
  rw [isInterferenceMatrix_iff]
  refine ⟨equicorrMatrix_isSymm J β, fun m n ↦ ?_, fun m ↦ by simp⟩
  rw [equicorrMatrix_apply]
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hβ

/-- Exact quadratic-form decomposition for the equicorrelation matrix: for any $x \in \mathbb{R}^J$,
$$x^T \mathbf{B}(\beta) x = (1 - \beta) \sum_{i=0}^{J-1} x_i^2 +
\beta \left(\sum_{i=0}^{J-1} x_i\right)^2.$$ -/
theorem equicorrMatrix_quadratic_eq {J : ℕ} (β : ℝ) (x : Fin J → ℝ) :
    x ⬝ᵥ (equicorrMatrix J β *ᵥ x) =
      (1 - β) * (∑ i : Fin J, x i ^ 2) + β * (∑ i : Fin J, x i) ^ 2 := by
  have hof : Matrix.of (fun _ _ : Fin J ↦ (1 : ℝ)) *ᵥ x = fun _ ↦ ∑ j : Fin J, x j := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  change x ⬝ᵥ (Matrix.equicorr (Fin J) β *ᵥ x) = _
  rw [Matrix.equicorr_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, hof, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  have h1 : x ⬝ᵥ x = ∑ i : Fin J, x i ^ 2 := by simp [dotProduct, sq]
  have h2 : x ⬝ᵥ (fun _ ↦ ∑ j : Fin J, x j) = (∑ i : Fin J, x i) ^ 2 := by
    simp only [dotProduct, ← Finset.sum_mul, sq]
  rw [h1, h2]

/-- For $0 \le \beta \le 1$, the equicorrelation matrix `equicorrMatrix J β` is positive
semidefinite. -/
theorem equicorrMatrix_posSemidef {J : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    (equicorrMatrix J β).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_equicorr (Fin J) β) fun x ↦ ?_
  change 0 ≤ x ⬝ᵥ (equicorrMatrix J β *ᵥ x)
  rw [equicorrMatrix_quadratic_eq]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr hβ₁) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hβ₀ (sq_nonneg _))

/-- For $0 \le \beta < 1$, the equicorrelation matrix `equicorrMatrix J β` is strictly positive
definite. -/
theorem equicorrMatrix_posDef {J : ℕ} {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    (equicorrMatrix J β).PosDef := by
  rcases J with _ | n
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_equicorr (Fin 0) β) fun x hx ↦ ?_
    exact (hx (Subsingleton.elim x 0)).elim
  · change (Matrix.equicorr (Fin (n + 1)) β).PosDef
    rw [Matrix.posDef_equicorr_iff]
    refine Or.inr ⟨hβ₁, ?_⟩
    rw [Fintype.card_fin]
    have hnonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    nlinarith

/-- At the boundary $\beta = 1$ with $J = 2$, `equicorrMatrix 2 1` equals the all-ones matrix
$\mathbf{1}_{2 \times 2}$, which is positive semidefinite but not strictly positive definite. -/
theorem equicorrMatrix_at_one_not_posDef : ¬ (equicorrMatrix 2 1).PosDef := by
  change ¬ (Matrix.equicorr (Fin 2) 1).PosDef
  rw [Matrix.posDef_equicorr_iff]
  norm_num

/-- For an interference matrix $\mathbf{B}$ ($\beta_{i,j} \ge 0$ and $\beta_{i,i} = 1$), weak row
diagonal dominance coincides with $\sum_{j \ne i} \beta_{i,j} \le 1$ for all $i$. -/
theorem isRowDiagDominant_iff_of_isInterferenceMatrix {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hB : IsInterferenceMatrix B) :
    B.IsRowDiagDominant ↔ ∀ i : Fin J, ∑ j ∈ Finset.univ.erase i, B i j ≤ 1 := by
  rw [Matrix.isRowDiagDominant_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.offDiagRowSum_def, hB.diag_eq_one i, Real.norm_eq_abs, abs_one]
  have hsum :
      (∑ j ∈ Finset.univ.erase i, ‖B i j‖) = ∑ j ∈ Finset.univ.erase i, B i j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB.entry_nonneg i j)]
  rw [hsum]

/-- For an interference matrix $\mathbf{B}$ ($\beta_{i,j} \ge 0$ and $\beta_{i,i} = 1$), strict
row diagonal dominance coincides with $\sum_{j \ne i} \beta_{i,j} < 1$ for all $i$. -/
theorem isStrictlyRowDiagDominant_iff_of_isInterferenceMatrix {J : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : IsInterferenceMatrix B) :
    B.IsStrictlyRowDiagDominant ↔ ∀ i : Fin J, ∑ j ∈ Finset.univ.erase i, B i j < 1 := by
  rw [Matrix.isStrictlyRowDiagDominant_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.offDiagRowSum_def, hB.diag_eq_one i, Real.norm_eq_abs, abs_one]
  have hsum :
      (∑ j ∈ Finset.univ.erase i, ‖B i j‖) = ∑ j ∈ Finset.univ.erase i, B i j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hB.entry_nonneg i j)]
  rw [hsum]

/-- Every symmetric real matrix with nonnegative diagonal entries that is weakly row diagonally
dominant is positive semidefinite. -/
theorem posSemidef_of_isRowDiagDominant {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hSymm : B.IsSymm) (hDiag : ∀ i, 0 ≤ B i i) (hDom : B.IsRowDiagDominant) :
    B.PosSemidef :=
  (Matrix.isHermitian_iff_isSymm.mpr hSymm).posSemidef_of_isRowDiagDominant hDiag hDom

/-- Every symmetric real matrix with nonnegative diagonal entries that is strictly row diagonally
dominant is strictly positive definite. -/
theorem posDef_of_isStrictlyRowDiagDominant {J : ℕ} {B : Matrix (Fin J) (Fin J) ℝ}
    (hSymm : B.IsSymm) (hDiag : ∀ i, 0 ≤ B i i) (hDom : B.IsStrictlyRowDiagDominant) :
    B.PosDef :=
  (Matrix.isHermitian_iff_isSymm.mpr hSymm).posDef_of_isStrictlyRowDiagDominant hDiag hDom

/-- Every weakly row diagonally dominant interference matrix is positive semidefinite. -/
theorem posSemidef_of_isInterferenceMatrix_isRowDiagDominant {J : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : IsInterferenceMatrix B)
    (hDom : B.IsRowDiagDominant) : B.PosSemidef :=
  (Matrix.isHermitian_iff_isSymm.mpr hB.isSymm).posSemidef_of_isRowDiagDominant
    (fun i ↦ hB.entry_nonneg i i) hDom

/-- Every strictly row diagonally dominant interference matrix is strictly positive definite. -/
theorem posDef_of_isInterferenceMatrix_isStrictlyRowDiagDominant {J : ℕ}
    {B : Matrix (Fin J) (Fin J) ℝ} (hB : IsInterferenceMatrix B)
    (hDom : B.IsStrictlyRowDiagDominant) : B.PosDef :=
  (Matrix.isHermitian_iff_isSymm.mpr hB.isSymm).posDef_of_isStrictlyRowDiagDominant
    (fun i ↦ hB.entry_nonneg i i) hDom

/-- Counterexample showing that weak row diagonal dominance ($1 = \beta_{i,i} \ge
\sum_{j \ne i} \beta_{i,j}$ for all $i$) of a symmetric interference matrix does not imply strict
positive definiteness: the $2 \times 2$ all-ones matrix satisfies `IsInterferenceMatrix` and
`Matrix.IsRowDiagDominant`, yet fails `Matrix.PosDef`. -/
theorem weaklyDiagDominant_interferenceMatrix_not_posDef :
    IsInterferenceMatrix (allOnesMatrix 2) ∧
      (allOnesMatrix 2).IsRowDiagDominant ∧
      ¬ (allOnesMatrix 2).PosDef := by
  have hB : IsInterferenceMatrix (allOnesMatrix 2) := allOnesMatrix_isInterferenceMatrix 2
  refine ⟨hB, ?_, ?_⟩
  · rw [isRowDiagDominant_iff_of_isInterferenceMatrix hB]
    intro i
    fin_cases i <;> simp [allOnesMatrix_apply]
  · have heq : allOnesMatrix 2 = equicorrMatrix 2 1 := by
      ext i j
      simp [allOnesMatrix_apply]
    rw [heq]
    exact equicorrMatrix_at_one_not_posDef

/-! ### Section V-B: Concrete $3 \times 3$ Benchmark Matrices $\mathbf{B}_1$ and $\mathbf{B}_2$ -/

/-- The positive definite $3 \times 3$ inter-cell interference power factor matrix
$$\mathbf{B}_1 = \begin{bmatrix} 1 & 0.8 & 0.2 \\ 0.8 & 1 & 0.6 \\ 0.2 & 0.6 & 1 \end{bmatrix}$$
from Section V-B. -/
noncomputable def exampleMatrixB1 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 4 / 5, 1 / 5;
     4 / 5, 1, 3 / 5;
     1 / 5, 3 / 5, 1]

/-- The non-positive-definite $3 \times 3$ inter-cell interference power factor matrix
$$\mathbf{B}_2 = \begin{bmatrix} 1 & 1 & 0 \\ 1 & 1 & 0.6 \\ 0 & 0.6 & 1 \end{bmatrix}$$
from Section V-B. -/
noncomputable def exampleMatrixB2 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0;
     1, 1, 3 / 5;
     0, 3 / 5, 1]

theorem exampleMatrixB1_isSymm : exampleMatrixB1.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The benchmark matrix $\mathbf{B}_1$ satisfies `IsInterferenceMatrix`. -/
theorem exampleMatrixB1_isInterferenceMatrix : IsInterferenceMatrix exampleMatrixB1 := by
  rw [isInterferenceMatrix_iff]
  refine ⟨exampleMatrixB1_isSymm, fun m n ↦ ?_, fun m ↦ ?_⟩
  · fin_cases m <;> fin_cases n <;>
      simp [exampleMatrixB1] <;> norm_num
  · fin_cases m <;> rfl

/-- Sum-of-squares completion of the quadratic form $x^T \mathbf{B}_1 x$ for $x \in \mathbb{R}^3$:
$$x^T \mathbf{B}_1 x = \left(x_0 + \frac{4}{5} x_1 + \frac{1}{5} x_2\right)^2 +
\frac{9}{25}\left(x_1 + \frac{11}{9} x_2\right)^2 + \frac{19}{45} x_2^2.$$ -/
theorem exampleMatrixB1_quadratic_eq (x : Fin 3 → ℝ) :
    x ⬝ᵥ (exampleMatrixB1 *ᵥ x) =
      (x 0 + (4 / 5 : ℝ) * x 1 + (1 / 5 : ℝ) * x 2) ^ 2 +
        (9 / 25 : ℝ) * (x 1 + (11 / 9 : ℝ) * x 2) ^ 2 +
        (19 / 45 : ℝ) * (x 2) ^ 2 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, exampleMatrixB1, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The benchmark matrix $\mathbf{B}_1$ is strictly positive definite. -/
theorem exampleMatrixB1_posDef : exampleMatrixB1.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr exampleMatrixB1_isSymm) fun x hx ↦ ?_
  change 0 < x ⬝ᵥ (exampleMatrixB1 *ᵥ x)
  rw [exampleMatrixB1_quadratic_eq]
  have h1 : 0 ≤ (x 0 + (4 / 5 : ℝ) * x 1 + (1 / 5 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x 1 + (11 / 9 : ℝ) * x 2) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (x 2) ^ 2 := sq_nonneg _
  by_contra hle
  push Not at hle
  have hz3 : (x 2) ^ 2 = 0 := by nlinarith
  have hz2 : (x 1 + (11 / 9 : ℝ) * x 2) ^ 2 = 0 := by nlinarith
  have hz1 : (x 0 + (4 / 5 : ℝ) * x 1 + (1 / 5 : ℝ) * x 2) ^ 2 = 0 := by nlinarith
  have hx2 : x 2 = 0 := sq_eq_zero_iff.mp hz3
  have hx1 : x 1 = 0 := by
    have h := sq_eq_zero_iff.mp hz2
    linarith
  have hx0 : x 0 = 0 := by
    have h := sq_eq_zero_iff.mp hz1
    linarith
  apply hx
  ext i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2

theorem exampleMatrixB2_isSymm : exampleMatrixB2.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The benchmark matrix $\mathbf{B}_2$ satisfies `IsInterferenceMatrix`. -/
theorem exampleMatrixB2_isInterferenceMatrix : IsInterferenceMatrix exampleMatrixB2 := by
  rw [isInterferenceMatrix_iff]
  refine ⟨exampleMatrixB2_isSymm, fun m n ↦ ?_, fun m ↦ ?_⟩
  · fin_cases m <;> fin_cases n <;>
      simp [exampleMatrixB2] <;> norm_num
  · fin_cases m <;> rfl

/-- The benchmark matrix $\mathbf{B}_2$ is not positive semidefinite (witnessed by
$x = [1, -1, 1/2]^T$, for which $x^T \mathbf{B}_2 x = -7/20 < 0$). -/
theorem exampleMatrixB2_not_posSemidef : ¬ exampleMatrixB2.PosSemidef := by
  intro hpsd
  let x : Fin 3 → ℝ := ![1, -1, 1 / 2]
  have hquad := hpsd.dotProduct_mulVec_nonneg x
  change 0 ≤ x ⬝ᵥ (exampleMatrixB2 *ᵥ x) at hquad
  rw [dotProduct, Fin.sum_univ_three] at hquad
  simp only [x, Matrix.mulVec, dotProduct, Fin.sum_univ_three, exampleMatrixB2, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hquad
  norm_num at hquad

/-- The benchmark matrix $\mathbf{B}_2$ is not positive definite. -/
theorem exampleMatrixB2_not_posDef : ¬ exampleMatrixB2.PosDef :=
  fun hpd ↦ exampleMatrixB2_not_posSemidef hpd.posSemidef

/-- Joint intended-domain non-vacuity of the New Extended Welch Bound on the concrete Section V-B
multi-cell system parameters $J = 3$ cells, pilot length $\tau = 39$, $K = 42$ users per cell, and
interference power factor matrix $\mathbf{B}_1$: there exists an explicit multi-cell pilot sequence
set $\mathcal{S}$ satisfying all hypotheses of the bound and achieving equality
$\mathrm{ETSC}(\mathcal{S}, \mathbf{B}_1) = \frac{42^2}{39} \sum_{i,j} [\mathbf{B}_1]_{i,j} =
\frac{18228}{65}$. -/
theorem theorem2_intended_domain_nonvacuous :
    ∃ (S : PilotSeqSet 3 42 39),
      (0 < 39) ∧
      (39 ≤ 42) ∧
      IsUnimodularPilotSet S ∧
      IsInterferenceMatrix exampleMatrixB1 ∧
      exampleMatrixB1.PosDef ∧
      (∀ j : Fin 3, IsWBESeqSet (S j)) ∧
      etsc S exampleMatrixB1 = newExtendedWelchBound 42 39 exampleMatrixB1 ∧
      newExtendedWelchBound 42 39 exampleMatrixB1 = 18228 / 65 := by
  have hτ : 0 < 39 := by decide
  have hK : 39 ≤ 42 := by decide
  refine ⟨optimalFourierPilotSet 3 hK, hτ, hK,
    optimalFourierPilotSet_isUnimodular 3 hτ hK,
    exampleMatrixB1_isInterferenceMatrix,
    exampleMatrixB1_posDef,
    fun _ ↦ truncatedFourierMatrix_isWBESeqSet hτ hK,
    etsc_optimalFourierPilotSet_eq_newExtendedWelchBound hτ hK exampleMatrixB1
      exampleMatrixB1_isInterferenceMatrix.entry_nonneg,
    ?_⟩
  rw [newExtendedWelchBound_def]
  simp [Fin.sum_univ_three, exampleMatrixB1]
  norm_num

end Papers.arxiv_2510_16792
