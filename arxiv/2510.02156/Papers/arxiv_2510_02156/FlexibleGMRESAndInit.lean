module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvendu Kar, Murugesan Venkatapathi, "A
   fast solver for ill-conditioned linear systems using randomized stable solutions of its
   blocks", arXiv:2510.02156, https://arxiv.org/abs/2510.02156. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.FlexibleGMRES
public import Papers.arxiv_2510_02156.BlockRegularization

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Preconditioned Flexible AB-GMRES with ROR-BK and Row-Sum Initial Solutions

This module formalizes under standard Lean axioms the outer flexible Krylov acceleration and
row-sum initialization procedures for general rectangular Euclidean linear systems `A x = b`
(`A : Matrix m n ℝ`, `b : EuclideanSpace ℝ m`, `x : EuclideanSpace ℝ n`):

1. **ROR-BK inner preconditioner, inner stopping tolerance, and FAB-GMRES search space**:
   inner ROR-BK preconditioner evaluation `rorBkInnerSolve` solving `A z ≈ v` from an inner initial
   guess `z₀`, relative inner residual tolerance `IsWithinInnerTol` (`‖v - A z‖₂ ≤ η ‖v‖₂`),
   search-direction matrix `fabgmresSearchMatrix`, linear combination `fabgmresComb`, affine outer
   iterate `fabgmresIterate`, minimum-norm Hessenberg least-squares coefficient `fabgmresCoeff`,
   and canonical FAB-GMRES output `fabgmresSol`.
2. **Rectangular flexible Arnoldi decompositions and Modified Gram–Schmidt subscript audit**:
   rectangular flexible Arnoldi predicate `IsRectFlexibleArnoldi` (`Vᵀ V = I_{s+1}`, rectangular
   upper Hessenberg `H`, and `A Z = V H` for `A : Matrix m n ℝ`), exact equivalence with
   `Matrix.IsFlexibleArnoldi` in the square case `m = n`, Hessenberg Galerkin compression
   `Vᵀ (A Z) = H` (`h_{i,p} = ⟪v_i, A z_p⟫_ℝ`), prefix restriction closure, and a `Fin 3`
   counterexample showing that the swapped subscript `w_iᵀ v_k` fails orthogonality at step `2`.
3. **Row-space invariance, minimal-residual optimality, and minimum-norm recovery for FAB-GMRES**:
   preservation of `LinearMap.range Aᵀ.toEuclideanLin = (LinearMap.ker A.toEuclideanLin)ᗮ` across
   `rorBkInnerSolve`, `fabgmresComb`, `fabgmresIterate`, and `fabgmresSol`; exact Euclidean
   residual factorization `‖b - A (x₀ + Z y)‖₂ = ‖β e₀ - H y‖₂`; global `IsLeast` residual
   optimality of `fabgmresSol` over `{x | ∃ y, x = fabgmresIterate x₀ z y}` with monotone residual
   decrease `‖b - A x_s‖₂ ≤ ‖b - A x₀‖₂`; exact identification `fabgmresSol x₀ z H β =
   minNormSol A b` whenever `fabgmresSol` is a least-squares solution; and a concrete rectangular
   `3 × 2` witness with an inexact ROR-BK inner solve accelerated to exactness by FAB-GMRES.
4. **Row-sum initial solution procedure, Pythagorean decomposition, and constructive existence**:
   row-sum vector `initialRowSum`, projected right-hand side `initialProjectedRhs`, and scaled
   initial guess `initialSolution`; unconditional membership in `LinearMap.range Aᵀ.toEuclideanLin`;
   orthogonal right-hand-side splitting and Pythagorean identity `‖b‖₂² = ‖A x₀‖₂² + ‖b - A x₀‖₂²`;
   unconditional relative residual bound `relResidualNorm A b (initialSolution A b S) ≤ 1` with
   strict contraction `< 1` if and only if `⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0` (for `b ≠ 0`);
   constructive singleton existence `exists_singleton_initialSolution_lt_one` whenever `Aᵀ b ≠ 0`
   (hence for every nonzero consistent right-hand side `b ∈ range A`); and end-to-end composition
   of `initialSolution` with ROR-BK preconditioned `fabgmresSol`.

## Main declarations

- `Papers.«arxiv-2510.02156».rorBkInnerSolve`, `Papers.«arxiv-2510.02156».IsWithinInnerTol`,
  `Papers.«arxiv-2510.02156».fabgmresSearchMatrix`, `Papers.«arxiv-2510.02156».fabgmresComb`,
  `Papers.«arxiv-2510.02156».fabgmresIterate`, `Papers.«arxiv-2510.02156».fabgmresCoeff`,
  `Papers.«arxiv-2510.02156».fabgmresSol`.
- `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi`,
  `Papers.«arxiv-2510.02156».isRectFlexibleArnoldi_iff_isFlexibleArnoldi`,
  `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi.transpose_mul_mul`,
  `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi.inner_colVec_toEuclideanLin_eq`,
  `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi.prefix`,
  `Papers.«arxiv-2510.02156».not_orthogonal_literal_mgs_subscripts_fin_three`.
- `Papers.«arxiv-2510.02156».rorBkInnerSolve_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».fabgmresComb_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».fabgmresIterate_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».fabgmresSol_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi.linearResidual_eq`,
  `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi.norm_linearResidual_eq`,
  `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi.isLeast_norm_linearResidual_fabgmresSol`,
  `Papers.«arxiv-2510.02156».IsRectFlexibleArnoldi.norm_linearResidual_fabgmresSol_le_initial`,
  `Papers.«arxiv-2510.02156».eq_minNormSol_of_isLeastSquaresSol_of_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».fabgmresSol_eq_minNormSol_of_isLeastSquaresSol`,
  `Papers.«arxiv-2510.02156».fabgmres_rorBk_rect_witness_fin_three_two`.
- `Papers.«arxiv-2510.02156».initialRowSum`, `Papers.«arxiv-2510.02156».initialProjectedRhs`,
  `Papers.«arxiv-2510.02156».initialSolution`,
  `Papers.«arxiv-2510.02156».initialRowSum_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».initialSolution_mem_range_transpose`,
  `Papers.«arxiv-2510.02156».decomp_rhs_initialSolution`,
  `Papers.«arxiv-2510.02156».inner_linearResidual_initialProjectedRhs_eq_zero`,
  `Papers.«arxiv-2510.02156».inner_toEuclideanLin_initialSolution_linearResidual_eq_zero`,
  `Papers.«arxiv-2510.02156».norm_rhs_sq_eq_initialSolution`,
  `Papers.«arxiv-2510.02156».norm_linearResidual_initialSolution_sq`,
  `Papers.«arxiv-2510.02156».norm_linearResidual_initialSolution_le`,
  `Papers.«arxiv-2510.02156».relResidualNorm_initialSolution_le_one`,
  `Papers.«arxiv-2510.02156».relResidualNorm_initialSolution_lt_one`,
  `Papers.«arxiv-2510.02156».exists_singleton_initialSolution_lt_one`,
  `Papers.«arxiv-2510.02156».exists_singleton_initialSolution_lt_one_of_consistent`.

## Source correspondence

- `manuscript.tex`, Section 2 (`\label{sec:methods}`), Algorithm
  `\label{algo:fabgmres_dobk}` (lines 333–357): `rorBkInnerSolve`, `IsWithinInnerTol`,
  `fabgmresSearchMatrix`, `fabgmresComb`, `fabgmresIterate`, `fabgmresCoeff`, `fabgmresSol`,
  `IsRectFlexibleArnoldi`, `IsRectFlexibleArnoldi.transpose_mul_mul`,
  `IsRectFlexibleArnoldi.inner_colVec_toEuclideanLin_eq`,
  `not_orthogonal_literal_mgs_subscripts_fin_three`.
- Section 2, Remark following `\label{algo:fabgmres_dobk}` (lines 359–367):
  `rorBkInnerSolve_mem_range_transpose`, `fabgmresComb_mem_range_transpose`,
  `fabgmresIterate_mem_range_transpose`, `fabgmresSol_mem_range_transpose`,
  `IsRectFlexibleArnoldi.linearResidual_eq`, `IsRectFlexibleArnoldi.norm_linearResidual_eq`,
  `IsRectFlexibleArnoldi.isLeast_norm_linearResidual_fabgmresSol`,
  `IsRectFlexibleArnoldi.norm_linearResidual_fabgmresSol_le_initial`,
  `eq_minNormSol_of_isLeastSquaresSol_of_mem_range_transpose`,
  `fabgmresSol_eq_minNormSol_of_isLeastSquaresSol`,
  `fabgmresSol_eq_minNormSol_of_toEuclideanLin_eq`,
  `fabgmres_rorBk_rect_witness_fin_three_two`.
- Appendix Subsection 5.1 (`\label{sec:appendix}`), Algorithm `\label{algo:initial_solution}`
  (lines 614–629), Remark `\label{thm:initial_solution}` and display `\label{eq:decomp_b}`
  (lines 631–647), and Note (line 649): `initialRowSum`, `initialProjectedRhs`, `initialSolution`,
  `initialRowSum_mem_range_transpose`, `initialSolution_mem_range_transpose`,
  `decomp_rhs_initialSolution`, `inner_linearResidual_initialProjectedRhs_eq_zero`,
  `inner_toEuclideanLin_initialSolution_linearResidual_eq_zero`,
  `norm_rhs_sq_eq_initialSolution`, `norm_linearResidual_initialSolution_sq`,
  `norm_linearResidual_initialSolution_le`, `relResidualNorm_initialSolution_le_one`,
  `relResidualNorm_initialSolution_lt_one`, `exists_singleton_initialSolution_lt_one`,
  `exists_singleton_initialSolution_lt_one_of_consistent`.

## Formalization notes

- In Algorithm `\label{algo:fabgmres_dobk}`, line 350 of `arXiv:2510.02156` prints the Modified
  Gram–Schmidt inner product with swapped subscripts `h_{i,k} = w_i^T v_k` instead of
  `h_{i,k} = v_i^T w_k` (equivalently `w_k^T v_i`); at step `k = 2` on `ℝ³`, the literal swapped
  subscripts fail to orthogonalize `w_2` against `v_1` under either pre-sweep or post-sweep
  readings of `w_1` (`not_orthogonal_literal_mgs_subscripts_fin_three`), whereas standard Modified
  Gram–Schmidt satisfies `Vᵀ (A Z) = H` (`IsRectFlexibleArnoldi.transpose_mul_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2510_02156

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. ROR-BK Inner Preconditioner, Inner Tolerance, and FAB-GMRES Search Space -/

section RorBkInner

variable {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype τ]
  {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]

/-- Inner ROR-BK preconditioner evaluation $z = B^{(\ell)}(v) \in \mathbb{R}^n$ applying `ℓ` outer
ROR-BK iterations to `A z = v` starting from inner initial guess `z₀`. -/
noncomputable def rorBkInnerSolve (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) (z₀ : EuclideanSpace ℝ n) {ℓ l : ℕ} (τs : Fin ℓ → Fin l → τ) :
    EuclideanSpace ℝ n :=
  rorBkIter A v ι lam z₀ τs
/-- Definitional expansion of `rorBkInnerSolve`. -/
theorem rorBkInnerSolve_def (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) (z₀ : EuclideanSpace ℝ n) {ℓ l : ℕ} (τs : Fin ℓ → Fin l → τ) :
    rorBkInnerSolve A v ι lam z₀ τs = rorBkIter A v ι lam z₀ τs := rfl
/-- Zero inner ROR-BK iterations return `z₀`. -/
@[simp, grind =] theorem rorBkInnerSolve_zero (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (z₀ : EuclideanSpace ℝ n) {l : ℕ} (τs : Fin 0 → Fin l → τ) :
    rorBkInnerSolve A v ι lam z₀ τs = z₀ := by rw [rorBkInnerSolve_def, rorBkIter_zero]
/-- Step recursion for `rorBkInnerSolve` at `ℓ + 1` outer ROR-BK iterations. -/
@[simp, grind =] theorem rorBkInnerSolve_succ (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) (z₀ : EuclideanSpace ℝ n) {ℓ l : ℕ}
    (τs : Fin (ℓ + 1) → Fin l → τ) :
    rorBkInnerSolve A v ι lam z₀ τs =
      rorBkOuterStep A v ι lam (τs (Fin.last ℓ))
        (rorBkInnerSolve A v ι lam z₀ (fun t : Fin ℓ ↦ τs t.castSucc)) := by
  rw [rorBkInnerSolve_def, rorBkIter_succ, ← rorBkInnerSolve_def]

omit [Fintype τ] in
private lemma regBlockInnerLoop_zero_rhs_zero_init (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) {l : ℕ} (τs : Fin l → τ) : regBlockInnerLoop A 0 ι lam τs 0 = 0 := by
  induction l with
  | zero => rw [regBlockInnerLoop_zero]
  | succ l ih =>
    rw [regBlockInnerLoop_succ, ih (fun j ↦ τs j.castSucc), rowSubvec_zero]
    exact regBlockStep_of_toEuclideanLin_eq lam (map_zero _)

/-- With `v = 0` and `z₀ = 0`, `rorBkInnerSolve` returns `0` for every schedule `τs`. -/
@[simp, grind =] theorem rorBkInnerSolve_zero_rhs_zero_init (A : Matrix m n ℝ) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) {ℓ l : ℕ} (τs : Fin ℓ → Fin l → τ) : rorBkInnerSolve A 0 ι lam 0 τs = 0 := by
  induction ℓ with
  | zero => rw [rorBkInnerSolve_zero]
  | succ ℓ ih =>
    rw [rorBkInnerSolve_succ, ih (fun t ↦ τs t.castSucc), rorBkOuterStep_def,
      regBlockInnerLoop_zero_rhs_zero_init, greedyResidualStep_def, rowSubvec_zero]
    exact regBlockStep_of_toEuclideanLin_eq lam (map_zero _)

end RorBkInner

section InnerTol

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Relative inner residual tolerance predicate `‖v - A.toEuclideanLin z‖ ≤ η * ‖v‖` for an
inexact inner preconditioner solve `A z ≈ v` at tolerance `η : ℝ`. -/
def IsWithinInnerTol (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ n)
    (η : ℝ) : Prop :=
  ‖v - A.toEuclideanLin z‖ ≤ η * ‖v‖
/-- Definitional expansion of `IsWithinInnerTol`. -/
theorem isWithinInnerTol_def (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ n)
    (η : ℝ) : IsWithinInnerTol A v z η ↔ ‖v - A.toEuclideanLin z‖ ≤ η * ‖v‖ := Iff.rfl
/-- Simplification characterization of `IsWithinInnerTol`. -/
@[simp, grind =] theorem isWithinInnerTol_iff {A : Matrix m n ℝ} {v : EuclideanSpace ℝ m}
    {z : EuclideanSpace ℝ n} {η : ℝ} :
    IsWithinInnerTol A v z η ↔ ‖v - A.toEuclideanLin z‖ ≤ η * ‖v‖ := Iff.rfl
/-- Reformulation of `IsWithinInnerTol` via `Matrix.linearResidual`. -/
theorem isWithinInnerTol_iff_linearResidual {A : Matrix m n ℝ} {v : EuclideanSpace ℝ m}
    {z : EuclideanSpace ℝ n} {η : ℝ} :
    IsWithinInnerTol A v z η ↔ ‖A.linearResidual v z‖ ≤ η * ‖v‖ := by
  rw [isWithinInnerTol_iff, A.linearResidual_def]
/-- For `v ≠ 0`, `IsWithinInnerTol A v z η` is equivalent to `relResidualNorm A v z ≤ η`. -/
theorem isWithinInnerTol_iff_relResidualNorm_le {A : Matrix m n ℝ} {v : EuclideanSpace ℝ m}
    (hv : v ≠ 0) {z : EuclideanSpace ℝ n} {η : ℝ} :
    IsWithinInnerTol A v z η ↔ relResidualNorm A v z ≤ η := by
  rw [isWithinInnerTol_iff_linearResidual, relResidualNorm_def, div_le_iff₀ (norm_pos_iff.mpr hv)]
/-- Monotonicity of `IsWithinInnerTol` in `η`. -/
theorem IsWithinInnerTol.mono {A : Matrix m n ℝ} {v : EuclideanSpace ℝ m} {z : EuclideanSpace ℝ n}
    {η₁ η₂ : ℝ} (h : IsWithinInnerTol A v z η₁) (hη : η₁ ≤ η₂) : IsWithinInnerTol A v z η₂ :=
  (isWithinInnerTol_iff.mp h).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg v))
/-- An exact inner solution `A.toEuclideanLin z = v` satisfies `IsWithinInnerTol` for `0 ≤ η`. -/
theorem isWithinInnerTol_of_toEuclideanLin_eq {A : Matrix m n ℝ} {v : EuclideanSpace ℝ m}
    {z : EuclideanSpace ℝ n} (hz : A.toEuclideanLin z = v) {η : ℝ} (hη : 0 ≤ η) :
    IsWithinInnerTol A v z η := by
  rw [isWithinInnerTol_iff, hz, sub_self, norm_zero]; exact mul_nonneg hη (norm_nonneg v)

end InnerTol

section SearchSpace

variable {n : Type*} {s : ℕ}

/-- Search-direction matrix $Z_s = [z_0, \dots, z_{s-1}] \in M_{n \times s}(\mathbb{R})$ assembled
columnwise from `z : Fin s → EuclideanSpace ℝ n`. -/
def fabgmresSearchMatrix (z : Fin s → EuclideanSpace ℝ n) : Matrix n (Fin s) ℝ :=
  Matrix.of fun j p ↦ (z p).ofLp j
/-- Definitional expansion of `fabgmresSearchMatrix`. -/
theorem fabgmresSearchMatrix_def (z : Fin s → EuclideanSpace ℝ n) :
    fabgmresSearchMatrix z = Matrix.of fun j p ↦ (z p).ofLp j := rfl
/-- Entry `(j, p)` of `fabgmresSearchMatrix z` equals `(z p).ofLp j`. -/
@[simp, grind =] theorem fabgmresSearchMatrix_apply (z : Fin s → EuclideanSpace ℝ n) (j : n)
    (p : Fin s) : fabgmresSearchMatrix z j p = (z p).ofLp j := rfl
/-- The search-direction matrix of the zero family is `0`. -/
@[simp, grind =] theorem fabgmresSearchMatrix_zero :
    fabgmresSearchMatrix (0 : Fin s → EuclideanSpace ℝ n) = 0 := by ext j p; simp
/-- Column `p` of `fabgmresSearchMatrix z` recovers `z p`. -/
@[simp, grind =] theorem colVec_fabgmresSearchMatrix (z : Fin s → EuclideanSpace ℝ n)
    (p : Fin s) : colVec (fabgmresSearchMatrix z) p = z p := WithLp.ofLp_injective 2 rfl
/-- Restricting `fabgmresSearchMatrix z` to `k ≤ s` columns matches the restricted family. -/
theorem submatrix_fabgmresSearchMatrix {k : ℕ} (hks : k ≤ s) (z : Fin s → EuclideanSpace ℝ n) :
    (fabgmresSearchMatrix z).submatrix id (Fin.castLE hks) =
      fabgmresSearchMatrix (fun p : Fin k ↦ z (Fin.castLE hks p)) := by ext j p; rfl

/-- Linear combination $u_s = Z_s y = \sum_{p < s} y_p z_p \in \mathbb{R}^n$ of search directions
`z` with coefficients `y : EuclideanSpace ℝ (Fin s)`. -/
noncomputable def fabgmresComb (z : Fin s → EuclideanSpace ℝ n) (y : EuclideanSpace ℝ (Fin s)) :
    EuclideanSpace ℝ n :=
  (fabgmresSearchMatrix z).toEuclideanLin y
/-- Definitional expansion of `fabgmresComb`. -/
theorem fabgmresComb_def (z : Fin s → EuclideanSpace ℝ n) (y : EuclideanSpace ℝ (Fin s)) :
    fabgmresComb z y = (fabgmresSearchMatrix z).toEuclideanLin y := rfl
/-- `fabgmresComb` at zero coefficients vanishes. -/
@[simp, grind =] theorem fabgmresComb_zero_right (z : Fin s → EuclideanSpace ℝ n) :
    fabgmresComb z 0 = 0 := by simp [fabgmresComb_def]
/-- `fabgmresComb` of zero search directions vanishes. -/
@[simp, grind =] theorem fabgmresComb_zero_left (y : EuclideanSpace ℝ (Fin s)) :
    fabgmresComb (0 : Fin s → EuclideanSpace ℝ n) y = 0 := by simp [fabgmresComb_def]
/-- Explicit finite-sum expansion `fabgmresComb z y = ∑ p : Fin s, y.ofLp p • z p`. -/
theorem fabgmresComb_eq_sum (z : Fin s → EuclideanSpace ℝ n) (y : EuclideanSpace ℝ (Fin s)) :
    fabgmresComb z y = ∑ p : Fin s, y.ofLp p • z p := by
  apply WithLp.ofLp_injective 2; ext j
  simp [fabgmresComb_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
    mul_comm]
/-- Evaluating `fabgmresComb z` on `EuclideanSpace.single p c` yields `c • z p`. -/
@[simp, grind =] theorem fabgmresComb_single (z : Fin s → EuclideanSpace ℝ n) (p : Fin s)
    (c : ℝ) : fabgmresComb z (EuclideanSpace.single p c) = c • z p := by
  rw [fabgmresComb_eq_sum, Finset.sum_eq_single p]
  · simp [EuclideanSpace.single]
  · intro q _ hqp; simp [EuclideanSpace.single, hqp]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- Candidate outer FAB-GMRES iterate $x = x_0 + Z_s y \in \mathbb{R}^n$ in the affine search space
generated from `x₀` and `z`. -/
noncomputable def fabgmresIterate (x₀ : EuclideanSpace ℝ n) (z : Fin s → EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ (Fin s)) : EuclideanSpace ℝ n :=
  x₀ + fabgmresComb z y
/-- Definitional expansion of `fabgmresIterate`. -/
theorem fabgmresIterate_def (x₀ : EuclideanSpace ℝ n) (z : Fin s → EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ (Fin s)) : fabgmresIterate x₀ z y = x₀ + fabgmresComb z y := rfl
/-- At `y = 0`, `fabgmresIterate x₀ z 0` equals `x₀`. -/
@[simp, grind =] theorem fabgmresIterate_zero_right (x₀ : EuclideanSpace ℝ n)
    (z : Fin s → EuclideanSpace ℝ n) : fabgmresIterate x₀ z 0 = x₀ := by simp [fabgmresIterate_def]
/-- For zero search directions, `fabgmresIterate x₀ 0 y` equals `x₀`. -/
@[simp, grind =] theorem fabgmresIterate_zero_dirs (x₀ : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ (Fin s)) :
    fabgmresIterate x₀ (0 : Fin s → EuclideanSpace ℝ n) y = x₀ := by simp [fabgmresIterate_def]
/-- Explicit affine sum expansion `fabgmresIterate x₀ z y = x₀ + ∑ p, y.ofLp p • z p`. -/
theorem fabgmresIterate_eq_add_sum (x₀ : EuclideanSpace ℝ n) (z : Fin s → EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ (Fin s)) :
    fabgmresIterate x₀ z y = x₀ + ∑ p : Fin s, y.ofLp p • z p := by
  rw [fabgmresIterate_def, fabgmresComb_eq_sum]

/-- Minimum-norm Hessenberg least-squares coefficient vector
$y_s = \tilde{H}_s^\dagger (\beta e_0) \in \mathbb{R}^s$ minimizing
$\|\beta e_0 - \tilde{H}_s y\|_2$. -/
noncomputable def fabgmresCoeff (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    EuclideanSpace ℝ (Fin s) :=
  Matrix.fgmresCoeff H β
/-- Definitional expansion of `fabgmresCoeff`. -/
theorem fabgmresCoeff_def (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresCoeff H β = Matrix.fgmresCoeff H β := rfl
/-- Explicit Moore–Penrose pseudoinverse formula for `fabgmresCoeff`. -/
theorem fabgmresCoeff_eq_pinv (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresCoeff H β = H.pinv.toEuclideanLin (β • EuclideanSpace.single 0 1) := by
  rw [fabgmresCoeff_def, Matrix.fgmresCoeff_def]
/-- At `β = 0`, `fabgmresCoeff H 0` vanishes. -/
@[simp, grind =] theorem fabgmresCoeff_zero_right (H : Matrix (Fin (s + 1)) (Fin s) ℝ) :
    fabgmresCoeff H 0 = 0 := by rw [fabgmresCoeff_def, Matrix.fgmresCoeff_zero]
/-- On the zero Hessenberg matrix, `fabgmresCoeff 0 β` vanishes. -/
@[simp, grind =] theorem fabgmresCoeff_zero_left (β : ℝ) :
    fabgmresCoeff (0 : Matrix (Fin (s + 1)) (Fin s) ℝ) β = 0 := by
  rw [fabgmresCoeff_def, Matrix.fgmresCoeff_zero_matrix]
/-- `fabgmresCoeff H β` solves `min_y ‖H y - β e₀‖₂`. -/
theorem isLeastSquaresSol_fabgmresCoeff (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) (fabgmresCoeff H β) := by
  rw [fabgmresCoeff_def]; exact Matrix.isLeastSquaresSol_fgmresCoeff H β
/-- Among all minimizers of `‖H y - β e₀‖₂`, `fabgmresCoeff H β` has minimal Euclidean norm. -/
theorem norm_fabgmresCoeff_le {H : Matrix (Fin (s + 1)) (Fin s) ℝ} {β : ℝ}
    {y : EuclideanSpace ℝ (Fin s)}
    (hy : H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) y) :
    ‖fabgmresCoeff H β‖ ≤ ‖y‖ := by
  rw [fabgmresCoeff_def]; exact Matrix.norm_fgmresCoeff_le hy

/-- Canonical FAB-GMRES output $x_s = x_0 + Z_s y_s \in \mathbb{R}^n$ with
$y_s = \mathrm{fabgmresCoeff}(H, \beta)$. -/
noncomputable def fabgmresSol (x₀ : EuclideanSpace ℝ n) (z : Fin s → EuclideanSpace ℝ n)
    (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) : EuclideanSpace ℝ n :=
  fabgmresIterate x₀ z (fabgmresCoeff H β)
/-- Definitional expansion of `fabgmresSol`. -/
theorem fabgmresSol_def (x₀ : EuclideanSpace ℝ n) (z : Fin s → EuclideanSpace ℝ n)
    (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresSol x₀ z H β = fabgmresIterate x₀ z (fabgmresCoeff H β) := rfl
/-- Bridge equating `fabgmresSol` to `Matrix.fgmresUpdate x₀ (fabgmresSearchMatrix z) H β`. -/
theorem fabgmresSol_eq_fgmresUpdate (x₀ : EuclideanSpace ℝ n) (z : Fin s → EuclideanSpace ℝ n)
    (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresSol x₀ z H β = Matrix.fgmresUpdate x₀ (fabgmresSearchMatrix z) H β := by
  rw [fabgmresSol_def, fabgmresIterate_def, fabgmresComb_def, fabgmresCoeff_def,
    Matrix.fgmresUpdate_def]
/-- At `β = 0`, `fabgmresSol x₀ z H 0` leaves `x₀` unchanged. -/
@[simp, grind =] theorem fabgmresSol_zero_beta (x₀ : EuclideanSpace ℝ n)
    (z : Fin s → EuclideanSpace ℝ n) (H : Matrix (Fin (s + 1)) (Fin s) ℝ) :
    fabgmresSol x₀ z H 0 = x₀ := by simp [fabgmresSol_def]
/-- With zero search directions, `fabgmresSol x₀ 0 H β` leaves `x₀` unchanged. -/
@[simp, grind =] theorem fabgmresSol_zero_dirs (x₀ : EuclideanSpace ℝ n)
    (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresSol x₀ (0 : Fin s → EuclideanSpace ℝ n) H β = x₀ := by simp [fabgmresSol_def]

end SearchSpace

/-! ### 2. Rectangular Flexible Arnoldi Decompositions & MGS Subscript Audit -/

section RectFlexibleArnoldi

variable {m n : Type*} [Fintype m] [Fintype n]

/-- An $s$-step *rectangular flexible Arnoldi decomposition* `A * Z = V * H` for rectangular
`A : Matrix m n ℝ`, `Z : Matrix n (Fin s) ℝ`, orthonormal-column `V : Matrix m (Fin (s + 1)) ℝ`,
and rectangular upper Hessenberg `H : Matrix (Fin (s + 1)) (Fin s) ℝ`. -/
def IsRectFlexibleArnoldi (A : Matrix m n ℝ) {s : ℕ} (Z : Matrix n (Fin s) ℝ)
    (V : Matrix m (Fin (s + 1)) ℝ) (H : Matrix (Fin (s + 1)) (Fin s) ℝ) : Prop :=
  V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Z = V * H
/-- Definitional expansion of `IsRectFlexibleArnoldi`. -/
theorem isRectFlexibleArnoldi_def (A : Matrix m n ℝ) {s : ℕ} (Z : Matrix n (Fin s) ℝ)
    (V : Matrix m (Fin (s + 1)) ℝ) (H : Matrix (Fin (s + 1)) (Fin s) ℝ) :
    IsRectFlexibleArnoldi A Z V H ↔
      V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Z = V * H := Iff.rfl
/-- Simplification characterization of `IsRectFlexibleArnoldi`. -/
@[simp, grind =] theorem isRectFlexibleArnoldi_iff {A : Matrix m n ℝ} {s : ℕ}
    {Z : Matrix n (Fin s) ℝ} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ} :
    IsRectFlexibleArnoldi A Z V H ↔
      V.IsUnitaryCols ∧ H.IsRectUpperHessenberg ∧ A * Z = V * H := Iff.rfl

omit [Fintype n] in
/-- For square matrices `A : Matrix m m ℝ`, `IsRectFlexibleArnoldi` coincides with
`Matrix.IsFlexibleArnoldi`. -/
theorem isRectFlexibleArnoldi_iff_isFlexibleArnoldi {A : Matrix m m ℝ} {s : ℕ}
    {Z : Matrix m (Fin s) ℝ} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ} :
    IsRectFlexibleArnoldi A Z V H ↔ A.IsFlexibleArnoldi Z V H := by
  rw [isRectFlexibleArnoldi_iff, Matrix.isFlexibleArnoldi_iff]

/-- Hessenberg Galerkin compression identity: `Vᵀ * (A * Z) = H`. -/
theorem IsRectFlexibleArnoldi.transpose_mul_mul {A : Matrix m n ℝ} {s : ℕ}
    {Z : Matrix n (Fin s) ℝ} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ} (h : IsRectFlexibleArnoldi A Z V H) :
    Vᵀ * (A * Z) = H := by
  have hVV : Vᵀ * V = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp h.1
  rw [h.2.2, ← Matrix.mul_assoc, hVV, Matrix.one_mul]

/-- Entrywise Modified Gram–Schmidt inner-product formula `H i p = ⟪colVec V i, A z_p⟫_ℝ`. -/
theorem IsRectFlexibleArnoldi.inner_colVec_toEuclideanLin_eq [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {z : Fin s → EuclideanSpace ℝ n} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H) (i : Fin (s + 1)) (p : Fin s) :
    ⟪colVec V i, A.toEuclideanLin (z p)⟫_ℝ = H i p := by
  have hentry := congr_fun (congr_fun h.transpose_mul_mul i) p
  rw [← hentry, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, colVec_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    fabgmresSearchMatrix_apply]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Columnwise Arnoldi expansion `A.toEuclideanLin (z p) = ∑ i, H i p • colVec V i`. -/
theorem IsRectFlexibleArnoldi.toEuclideanLin_eq_sum_colVec [DecidableEq n]
    {A : Matrix m n ℝ} {s : ℕ} {z : Fin s → EuclideanSpace ℝ n} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H) (p : Fin s) :
    A.toEuclideanLin (z p) = ∑ i : Fin (s + 1), H i p • colVec V i := by
  apply WithLp.ofLp_injective 2; ext r
  have hrp := congr_fun (congr_fun h.2.2 r) p
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, colVec_apply, smul_eq_mul]
  simpa [Matrix.mul_apply, mul_comm] using hrp

/-- Leading-prefix closure of `IsRectFlexibleArnoldi` for `k ≤ s`. -/
theorem IsRectFlexibleArnoldi.prefix {A : Matrix m n ℝ} {k s : ℕ} (hks : k ≤ s)
    {Z : Matrix n (Fin s) ℝ} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ} (h : IsRectFlexibleArnoldi A Z V H) :
    IsRectFlexibleArnoldi A (Z.submatrix id (Fin.castLE hks))
      (V.submatrix id (Fin.castLE (Nat.succ_le_succ hks)))
      (H.submatrix (Fin.castLE (Nat.succ_le_succ hks)) (Fin.castLE hks)) := by
  rcases h with ⟨hV, hH, hAZ⟩
  have hH' := Matrix.isRectUpperHessenberg_iff.mp hH
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isUnitaryCols_iff]; ext p q
    have hVV := congr_fun (congr_fun (Matrix.isUnitaryCols_iff.mp hV)
      (Fin.castLE (Nat.succ_le_succ hks) p)) (Fin.castLE (Nat.succ_le_succ hks) q)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hVV
  · rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij
    exact hH' (Fin.castLE (Nat.succ_le_succ hks) i) (Fin.castLE hks j) (by simpa using hij)
  · ext r j
    have hrj := congr_fun (congr_fun hAZ r) (Fin.castLE hks j)
    rw [Matrix.mul_apply, Matrix.mul_apply] at hrj ⊢
    have hleft : ∑ c : n, A r c * (Z.submatrix id (Fin.castLE hks)) c j =
        ∑ c : n, A r c * Z c (Fin.castLE hks j) := rfl
    rw [hleft, hrj]; symm
    refine Finset.sum_of_injOn (Fin.castLE (Nat.succ_le_succ hks))
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun _ _ ↦ rfl)
    have hlt : k + 1 ≤ (l : ℕ) := by
      by_contra hnot; push Not at hnot
      exact hl ⟨⟨l.1, hnot⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hH' l (Fin.castLE hks j) (by simp; omega), mul_zero]

omit [Fintype n] in
/-- Standard Gram–Schmidt orthogonality: for orthonormal `v : Fin k → EuclideanSpace ℝ m` and `w`,
`w - ∑ i, ⟪v i, w⟫_ℝ • v i` is orthogonal to every `v j`. -/
theorem inner_sub_sum_inner_smul_eq_zero {k : ℕ} {v : Fin k → EuclideanSpace ℝ m}
    (hv : Orthonormal ℝ v) (w : EuclideanSpace ℝ m) (j : Fin k) :
    ⟪v j, w - ∑ i : Fin k, ⟪v i, w⟫_ℝ • v i⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, hv.1 j, one_pow, mul_one, sub_self]
  · intro i _ hij; rw [inner_smul_right, hv.2 hij.symm, mul_zero]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

end RectFlexibleArnoldi

/-- Concrete `Fin 3` audit of the swapped Modified Gram–Schmidt subscripts `h_{i,k} = w_i^T v_k`:
at step `k = 2`, both pre-sweep (`w₁_init`) and post-sweep (`w₁_post`) readings of `w₁` fail
`⟪v 0, w₂_lit⟫_ℝ = 0`, whereas standard projection `w₂ - ∑ i, ⟪v i, w₂⟫_ℝ • v i` is orthogonal
to every `v i`. -/
theorem not_orthogonal_literal_mgs_subscripts_fin_three :
    let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
    let w₁_init : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let w₁_post : EuclideanSpace ℝ (Fin 3) := w₁_init - ⟪w₁_init, v 0⟫_ℝ • v 0
    let w₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 1]
    let w₂_after_i0_init := w₂ - ⟪w₁_init, v 1⟫_ℝ • v 0
    let w₂_lit_init := w₂_after_i0_init - ⟪w₂_after_i0_init, v 1⟫_ℝ • v 1
    let w₂_after_i0_post := w₂ - ⟪w₁_post, v 1⟫_ℝ • v 0
    let w₂_lit_post := w₂_after_i0_post - ⟪w₂_after_i0_post, v 1⟫_ℝ • v 1
    let w₂_mgs := w₂ - ∑ i : Fin 2, ⟪v i, w₂⟫_ℝ • v i
    Orthonormal ℝ v ∧
      w₁_post = v 1 ∧
      (∀ i : Fin 2, ⟪v i, w₂_mgs⟫_ℝ = 0) ∧
      ⟪v 0, w₂_lit_init⟫_ℝ ≠ 0 ∧
      ⟪v 0, w₂_lit_post⟫_ℝ ≠ 0 := by
  dsimp only
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0]]
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply]
    fin_cases i <;> fin_cases j <;> simp [v, Fin.sum_univ_three]
  refine ⟨hv_ortho, ?_, inner_sub_sum_inner_smul_eq_zero hv_ortho _, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2; ext r
    fin_cases r <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-! ### 3. Row-Space Invariance, Minimal-Residual Optimality, and Minimum-Norm Recovery -/

section FABGMRESOptimalityAndRange

section RangeInvariance

variable {m n τ : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Row-space invariance of `rorBkInnerSolve`**: if `z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`,
then `rorBkInnerSolve A v ι lam z₀ τs ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem rorBkInnerSolve_mem_range_transpose [Fintype τ] {r : τ → Type*} [∀ t, Fintype (r t)]
    [∀ t, DecidableEq (r t)] (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) (ι : ∀ t, r t ↪ m)
    (lam : ℝ) {z₀ : EuclideanSpace ℝ n} (hz₀ : z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {ℓ l : ℕ} (τs : Fin ℓ → Fin l → τ) :
    rorBkInnerSolve A v ι lam z₀ τs ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [rorBkInnerSolve_def]; exact rorBkIter_mem_range_transpose A v ι lam hz₀ τs

/-- Starting from `z₀ = 0`, every inner ROR-BK iterate lies in
`LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem rorBkInnerSolve_zero_init_mem_range_transpose [Fintype τ] {r : τ → Type*}
    [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)] (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {ℓ l : ℕ} (τs : Fin ℓ → Fin l → τ) :
    rorBkInnerSolve A v ι lam 0 τs ∈ LinearMap.range Aᵀ.toEuclideanLin :=
  rorBkInnerSolve_mem_range_transpose A v ι lam (Submodule.zero_mem _) τs

omit [Fintype n] [DecidableEq n] in
/-- If `∀ p, z p ∈ LinearMap.range Aᵀ.toEuclideanLin`, then `fabgmresComb z y` lies in
`LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem fabgmresComb_mem_range_transpose {A : Matrix m n ℝ} {s : ℕ}
    {z : Fin s → EuclideanSpace ℝ n}
    (hz : ∀ p : Fin s, z p ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (y : EuclideanSpace ℝ (Fin s)) :
    fabgmresComb z y ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [fabgmresComb_eq_sum]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (y.ofLp p) (hz p)

omit [Fintype n] [DecidableEq n] in
/-- If `x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin` and `∀ p, z p ∈ LinearMap.range Aᵀ.toEuclideanLin`,
then `fabgmresIterate x₀ z y ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem fabgmresIterate_mem_range_transpose {A : Matrix m n ℝ} {s : ℕ}
    {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {z : Fin s → EuclideanSpace ℝ n}
    (hz : ∀ p : Fin s, z p ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (y : EuclideanSpace ℝ (Fin s)) :
    fabgmresIterate x₀ z y ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [fabgmresIterate_def]; exact Submodule.add_mem _ hx₀ (fabgmresComb_mem_range_transpose hz y)

omit [Fintype n] [DecidableEq n] in
/-- If `x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin` and `∀ p, z p ∈ LinearMap.range Aᵀ.toEuclideanLin`,
then `fabgmresSol x₀ z H β ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem fabgmresSol_mem_range_transpose {A : Matrix m n ℝ} {s : ℕ}
    {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {z : Fin s → EuclideanSpace ℝ n}
    (hz : ∀ p : Fin s, z p ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresSol x₀ z H β ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [fabgmresSol_def]; exact fabgmresIterate_mem_range_transpose hx₀ hz (fabgmresCoeff H β)

/-- When `x₀` and `z₀` lie in `LinearMap.range Aᵀ.toEuclideanLin` and each `z p` is produced by
`rorBkInnerSolve`, `fabgmresSol` lies in `LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem fabgmresSol_rorBkInnerSolve_mem_range_transpose [Fintype τ] {r : τ → Type*}
    [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)] {A : Matrix m n ℝ} {s l : ℕ}
    {x₀ z₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hz₀ : z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (v : Fin s → EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {ℓ : Fin s → ℕ} (τs : ∀ p : Fin s, Fin (ℓ p) → Fin l → τ)
    (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresSol x₀ (fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p)) H β ∈
      LinearMap.range Aᵀ.toEuclideanLin :=
  fabgmresSol_mem_range_transpose hx₀
    (fun p ↦ rorBkInnerSolve_mem_range_transpose A (v p) ι lam hz₀ (τs p)) H β

/-- Null-space orthogonality of `fabgmresSol` when `x₀` and all `z p` lie in `range Aᵀ`. -/
theorem fabgmresSol_mem_ker_orthogonal {A : Matrix m n ℝ} {s : ℕ}
    {x₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    {z : Fin s → EuclideanSpace ℝ n}
    (hz : ∀ p : Fin s, z p ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (H : Matrix (Fin (s + 1)) (Fin s) ℝ) (β : ℝ) :
    fabgmresSol x₀ z H β ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [← range_transpose_eq_ker_orthogonal A]; exact fabgmresSol_mem_range_transpose hx₀ hz H β

end RangeInvariance

section ResidualOptimalityAndMinNorm

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] [Fintype n] [DecidableEq n] in
private lemma toEuclideanLin_single_zero_eq {s : ℕ} (V : Matrix m (Fin (s + 1)) ℝ) :
    V.toEuclideanLin (EuclideanSpace.single (0 : Fin (s + 1)) (1 : ℝ)) =
      WithLp.toLp 2 (fun i ↦ V i 0) := by
  apply WithLp.ofLp_injective 2; ext i
  simp [Matrix.toLpLin_apply, EuclideanSpace.single]

/-- Unit residual normalization for outer Arnoldi initialization (`β = ‖r₀‖₂`, `v₀ = r₀ / β`). -/
theorem linearResidual_eq_norm_smul_col_zero {A : Matrix m n ℝ} {s : ℕ}
    {V : Matrix m (Fin (s + 1)) ℝ} {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n}
    (hcol₀ : A.linearResidual b x₀ ≠ 0 →
      WithLp.toLp 2 (fun i ↦ V i 0) =
        (‖A.linearResidual b x₀‖)⁻¹ • A.linearResidual b x₀) :
    A.linearResidual b x₀ = ‖A.linearResidual b x₀‖ • WithLp.toLp 2 (fun i ↦ V i 0) := by
  by_cases hr₀ : A.linearResidual b x₀ = 0
  · simp [hr₀]
  · rw [hcol₀ hr₀, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr₀), one_smul]

/-- **Exact rectangular FAB-GMRES residual factorization**:
`A.linearResidual b (fabgmresIterate x₀ z y) = V (β e₀ - H y)`. -/
theorem IsRectFlexibleArnoldi.linearResidual_eq {A : Matrix m n ℝ} {s : ℕ}
    {z : Fin s → EuclideanSpace ℝ n} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0))
    (y : EuclideanSpace ℝ (Fin s)) :
    A.linearResidual b (fabgmresIterate x₀ z y) =
      V.toEuclideanLin (β • EuclideanSpace.single (0 : Fin (s + 1)) (1 : ℝ) -
        H.toEuclideanLin y) := by
  have hAZ : A.toEuclideanLin (fabgmresComb z y) = V.toEuclideanLin (H.toEuclideanLin y) := by
    apply WithLp.ofLp_injective 2
    change A *ᵥ ((fabgmresSearchMatrix z) *ᵥ y.ofLp) = V *ᵥ (H *ᵥ y.ofLp)
    rw [Matrix.mulVec_mulVec, h.2.2, ← Matrix.mulVec_mulVec]
  calc A.linearResidual b (fabgmresIterate x₀ z y)
      = A.linearResidual b x₀ - A.toEuclideanLin (fabgmresComb z y) := by
        rw [A.linearResidual_def, A.linearResidual_def, fabgmresIterate_def, map_add,
          sub_add_eq_sub_sub]
    _ = V.toEuclideanLin (β • EuclideanSpace.single (0 : Fin (s + 1)) (1 : ℝ) -
          H.toEuclideanLin y) := by
        rw [hres₀, ← toEuclideanLin_single_zero_eq V, hAZ, map_sub, map_smul]

/-- **Exact rectangular FAB-GMRES residual norm identity**:
`‖A.linearResidual b (fabgmresIterate x₀ z y)‖ = ‖β e₀ - H y‖`. -/
theorem IsRectFlexibleArnoldi.norm_linearResidual_eq {A : Matrix m n ℝ} {s : ℕ}
    {z : Fin s → EuclideanSpace ℝ n} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0))
    (y : EuclideanSpace ℝ (Fin s)) :
    ‖A.linearResidual b (fabgmresIterate x₀ z y)‖ =
      ‖β • EuclideanSpace.single (0 : Fin (s + 1)) (1 : ℝ) - H.toEuclideanLin y‖ := by
  rw [h.linearResidual_eq hres₀ y, h.1.norm_toEuclideanLin]

/-- Under `hres₀`, the initial residual norm equals `|β|`. -/
theorem IsRectFlexibleArnoldi.norm_linearResidual_initial {A : Matrix m n ℝ} {s : ℕ}
    {z : Fin s → EuclideanSpace ℝ n} {V : Matrix m (Fin (s + 1)) ℝ}
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0)) :
    ‖A.linearResidual b x₀‖ = |β| := by
  simpa [norm_smul, Real.norm_eq_abs] using h.norm_linearResidual_eq hres₀ 0

/-- Equivalence between outer residual minimization and `H.IsLeastSquaresSol (β • e₀) y`. -/
theorem IsRectFlexibleArnoldi.forall_norm_linearResidual_le_iff_isLeastSquaresSol
    {A : Matrix m n ℝ} {s : ℕ} {z : Fin s → EuclideanSpace ℝ n}
    {V : Matrix m (Fin (s + 1)) ℝ} {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0))
    (y : EuclideanSpace ℝ (Fin s)) :
    (∀ y' : EuclideanSpace ℝ (Fin s),
      ‖A.linearResidual b (fabgmresIterate x₀ z y)‖ ≤
        ‖A.linearResidual b (fabgmresIterate x₀ z y')‖) ↔
      H.IsLeastSquaresSol (β • EuclideanSpace.single (0 : Fin (s + 1)) (1 : ℝ)) y := by
  simp only [h.norm_linearResidual_eq hres₀, Matrix.isLeastSquaresSol_iff, norm_sub_rev]

/-- **Minimal-residual inequality for `fabgmresSol`**:
`‖A.linearResidual b (fabgmresSol x₀ z H β)‖ ≤ ‖A.linearResidual b (fabgmresIterate x₀ z y)‖`. -/
theorem IsRectFlexibleArnoldi.norm_linearResidual_fabgmresSol_le
    {A : Matrix m n ℝ} {s : ℕ} {z : Fin s → EuclideanSpace ℝ n}
    {V : Matrix m (Fin (s + 1)) ℝ} {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0))
    (y : EuclideanSpace ℝ (Fin s)) :
    ‖A.linearResidual b (fabgmresSol x₀ z H β)‖ ≤
      ‖A.linearResidual b (fabgmresIterate x₀ z y)‖ := by
  rw [fabgmresSol_def]
  exact (h.forall_norm_linearResidual_le_iff_isLeastSquaresSol hres₀ (fabgmresCoeff H β)).mpr
    (isLeastSquaresSol_fabgmresCoeff H β) y

/-- **Global `IsLeast` minimal-residual optimality of `fabgmresSol`** over the affine search space
`{x | ∃ y, x = fabgmresIterate x₀ z y}`. -/
theorem IsRectFlexibleArnoldi.isLeast_norm_linearResidual_fabgmresSol
    {A : Matrix m n ℝ} {s : ℕ} {z : Fin s → EuclideanSpace ℝ n}
    {V : Matrix m (Fin (s + 1)) ℝ} {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0)) :
    IsLeast
      ((fun x : EuclideanSpace ℝ n ↦ ‖A.linearResidual b x‖) ''
        {x : EuclideanSpace ℝ n | ∃ y : EuclideanSpace ℝ (Fin s), x = fabgmresIterate x₀ z y})
      ‖A.linearResidual b (fabgmresSol x₀ z H β)‖ := by
  refine ⟨⟨fabgmresSol x₀ z H β, ⟨fabgmresCoeff H β, rfl⟩, rfl⟩, ?_⟩
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact h.norm_linearResidual_fabgmresSol_le hres₀ y

/-- **Outer residual non-increase**:
`‖A.linearResidual b (fabgmresSol x₀ z H β)‖ ≤ ‖A.linearResidual b x₀‖`. -/
theorem IsRectFlexibleArnoldi.norm_linearResidual_fabgmresSol_le_initial
    {A : Matrix m n ℝ} {s : ℕ} {z : Fin s → EuclideanSpace ℝ n}
    {V : Matrix m (Fin (s + 1)) ℝ} {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0)) :
    ‖A.linearResidual b (fabgmresSol x₀ z H β)‖ ≤ ‖A.linearResidual b x₀‖ := by
  simpa using h.norm_linearResidual_fabgmresSol_le hres₀ 0

/-- **Prefix monotonicity of `fabgmresSol`** across `k ≤ s` steps. -/
theorem IsRectFlexibleArnoldi.norm_linearResidual_fabgmresSol_le_prefix
    {A : Matrix m n ℝ} {k s : ℕ} (hks : k ≤ s) {z : Fin s → EuclideanSpace ℝ n}
    {V : Matrix m (Fin (s + 1)) ℝ} {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0)) :
    ‖A.linearResidual b (fabgmresSol x₀ z H β)‖ ≤
      ‖A.linearResidual b
        (fabgmresSol x₀ (fun p : Fin k ↦ z (Fin.castLE hks p))
          (H.submatrix (Fin.castLE (Nat.succ_le_succ hks)) (Fin.castLE hks)) β)‖ := by
  let y_k := fabgmresCoeff (H.submatrix (Fin.castLE (Nat.succ_le_succ hks)) (Fin.castLE hks)) β
  let y_pad : EuclideanSpace ℝ (Fin s) :=
    WithLp.toLp 2 fun j : Fin s ↦ if hj : (j : ℕ) < k then y_k.ofLp ⟨j.1, hj⟩ else 0
  have hcomb : fabgmresComb z y_pad =
      fabgmresComb (fun p : Fin k ↦ z (Fin.castLE hks p)) y_k := by
    rw [fabgmresComb_eq_sum, fabgmresComb_eq_sum]; symm
    refine Finset.sum_of_injOn (Fin.castLE hks)
      (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
      (fun _ _ ↦ Finset.mem_univ _) (fun j _ hj ↦ ?_) (fun j _ ↦ ?_)
    · have hnot : ¬ (j : ℕ) < k := fun hlt ↦ hj ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [y_pad, hnot]
    · simp [y_pad, j.isLt]
  rw [fabgmresSol_def x₀ (fun p : Fin k ↦ z (Fin.castLE hks p)), fabgmresIterate_def, ← hcomb,
    ← fabgmresIterate_def]
  exact h.norm_linearResidual_fabgmresSol_le hres₀ y_pad

/-- Exactness criterion for rectangular FAB-GMRES: `A.linearResidual b (fabgmresSol x₀ z H β) = 0`
iff `β • e₀ ∈ LinearMap.range H.toEuclideanLin`. -/
theorem IsRectFlexibleArnoldi.linearResidual_fabgmresSol_eq_zero_iff
    {A : Matrix m n ℝ} {s : ℕ} {z : Fin s → EuclideanSpace ℝ n}
    {V : Matrix m (Fin (s + 1)) ℝ} {H : Matrix (Fin (s + 1)) (Fin s) ℝ}
    (h : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H)
    {b : EuclideanSpace ℝ m} {x₀ : EuclideanSpace ℝ n} {β : ℝ}
    (hres₀ : A.linearResidual b x₀ = β • WithLp.toLp 2 (fun i ↦ V i 0)) :
    A.linearResidual b (fabgmresSol x₀ z H β) = 0 ↔
      ∃ y : EuclideanSpace ℝ (Fin s),
        H.toEuclideanLin y = β • EuclideanSpace.single (0 : Fin (s + 1)) (1 : ℝ) := by
  constructor
  · intro hzero
    refine ⟨fabgmresCoeff H β, ?_⟩
    have hnorm := h.norm_linearResidual_eq hres₀ (fabgmresCoeff H β)
    rw [← fabgmresSol_def, hzero, norm_zero] at hnorm
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)).symm
  · rintro ⟨y, hy⟩
    have hle := h.norm_linearResidual_fabgmresSol_le hres₀ y
    rw [h.norm_linearResidual_eq hres₀ y, hy, sub_self, norm_zero] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **Unique minimum-norm characterization on the row space**: any least-squares solution
`x ∈ LinearMap.range Aᵀ.toEuclideanLin` of `(A, b)` equals `minNormSol A b` ($A^\dagger b$). -/
theorem eq_minNormSol_of_isLeastSquaresSol_of_mem_range_transpose [DecidableEq m]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hls : A.IsLeastSquaresSol b x) (hx : x ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    x = minNormSol A b := by
  have hAx := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls
  have hpinv : A.pinv.toEuclideanLin ((A * A.pinv).toEuclideanLin b) = minNormSol A b := by
    rw [minNormSol_def]; apply WithLp.ofLp_injective 2
    change A.pinv *ᵥ ((A * A.pinv) *ᵥ b.ofLp) = A.pinv *ᵥ b.ofLp
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  calc x = A.pinv.toEuclideanLin (A.toEuclideanLin x) :=
        (pinv_toEuclideanLin_toEuclideanLin_of_mem_range_transpose hx).symm
    _ = A.pinv.toEuclideanLin ((A * A.pinv).toEuclideanLin b) := by rw [hAx]
    _ = minNormSol A b := hpinv

/-- **Minimum-norm least-squares recovery for ROR-BK preconditioned FAB-GMRES**: when
`x₀, z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin` and `fabgmresSol` is a least-squares minimizer of
`(A, b)`, `fabgmresSol` equals `minNormSol A b` ($A^\dagger b$). -/
theorem fabgmresSol_eq_minNormSol_of_isLeastSquaresSol [DecidableEq m] {τ : Type*} [Fintype τ]
    {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {s l : ℕ}
    {x₀ z₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hz₀ : z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (v : Fin s → EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {ℓ : Fin s → ℕ} (τs : ∀ p : Fin s, Fin (ℓ p) → Fin l → τ)
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ} {β : ℝ}
    (hls : A.IsLeastSquaresSol b
      (fabgmresSol x₀ (fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p)) H β)) :
    fabgmresSol x₀ (fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p)) H β = minNormSol A b :=
  eq_minNormSol_of_isLeastSquaresSol_of_mem_range_transpose hls
    (fabgmresSol_rorBkInnerSolve_mem_range_transpose hx₀ hz₀ v ι lam τs H β)

/-- **Consistent exact-solve specialization**: when `x₀, z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin`
and ROR-BK preconditioned `fabgmresSol` satisfies `A x_s = b`, `x_s = minNormSol A b`. -/
theorem fabgmresSol_eq_minNormSol_of_toEuclideanLin_eq [DecidableEq m] {τ : Type*} [Fintype τ]
    {r : τ → Type*} [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)]
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {s l : ℕ}
    {x₀ z₀ : EuclideanSpace ℝ n} (hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin)
    (hz₀ : z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (v : Fin s → EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {ℓ : Fin s → ℕ} (τs : ∀ p : Fin s, Fin (ℓ p) → Fin l → τ)
    {H : Matrix (Fin (s + 1)) (Fin s) ℝ} {β : ℝ}
    (hsol : A.toEuclideanLin
      (fabgmresSol x₀ (fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p)) H β) = b) :
    fabgmresSol x₀ (fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p)) H β = minNormSol A b :=
  fabgmresSol_eq_minNormSol_of_isLeastSquaresSol hx₀ hz₀ v ι lam τs
    (Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hsol)

end ResidualOptimalityAndMinNorm

/-- Concrete non-degenerate rectangular (`3 × 2`) witness instantiating `IsRectFlexibleArnoldi`
with `rorBkInnerSolve` (`lam = 1 > 0`): the inner ROR-BK iteration solves `A z ≈ v₀` inexactly
(`A (z 0) ≠ v₀`, meeting `IsWithinInnerTol` at `η = 1 / 4 < 1`), while outer `fabgmresSol`
recovers `minNormSol A b` with zero residual. -/
theorem fabgmres_rorBk_rect_witness_fin_three_two :
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let ι : Fin 3 → (Fin 1 ↪ Fin 3) := fun t ↦ ⟨fun _ ↦ t, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let τs : Fin 1 → Fin 1 → Fin 1 → Fin 3 := fun _ _ _ ↦ 0
    let z : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun p ↦ rorBkInnerSolve A v₀ ι 1 0 (τs p)
    let V : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 4 else 0
    A ≠ 0 ∧ b ≠ 0 ∧
      z 0 = WithLp.toLp 2 ![3 / 4, 0] ∧
      A.toEuclideanLin (z 0) ≠ v₀ ∧
      IsWithinInnerTol A v₀ (z 0) (1 / 4) ∧
      IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H ∧
      A.linearResidual b 0 = (2 : ℝ) • WithLp.toLp 2 (fun i ↦ V i 0) ∧
      A.linearResidual b (fabgmresSol 0 z H 2) = 0 ∧
      fabgmresSol 0 z H 2 = minNormSol A b := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  let ι : Fin 3 → (Fin 1 ↪ Fin 3) := fun t ↦ ⟨fun _ ↦ t, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let τs : Fin 1 → Fin 1 → Fin 1 → Fin 3 := fun _ _ _ ↦ 0
  let z : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun p ↦ rorBkInnerSolve A v₀ ι 1 0 (τs p)
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 3 / 4 else 0
  have hι0 : ∀ q : Fin 1, ι 0 q = 0 := fun _ ↦ rfl
  have hA_app : ∀ c₀ c₁ : ℝ,
      A.toEuclideanLin (WithLp.toLp 2 ![c₀, c₁]) = WithLp.toLp 2 ![c₀, c₁, 0] := by
    intro c₀ c₁; apply WithLp.ofLp_injective 2; ext i
    change ∑ j : Fin 2, A i j * ![c₀, c₁] j = ![c₀, c₁, 0] i
    fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hA_ne : A ≠ 0 := fun h0 ↦ by have h00 := congr_fun (congr_fun h0 0) 0; simp [A] at h00
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h0) 0; simp [b] at h00
  let G₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  have hG₂_inv : G₂⁻¹ =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 / 2 else if i = 1 ∧ j = 1 then 1 else 0 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₂, Matrix.mul_apply]
  let B₀ : Matrix (Fin 1) (Fin 2) ℝ := A.rowSubmatrix (ι 0)
  have hB₀_gram : B₀ᵀ * B₀ + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = G₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B₀, G₂, A, hι0, Matrix.rowSubmatrix_apply, Matrix.mul_apply]; norm_num
  let z_mid : EuclideanSpace ℝ (Fin 2) := regBlockInnerLoop A v₀ ι 1 (τs 0 (Fin.last 0)) 0
  have hz_mid : z_mid = WithLp.toLp 2 ![1 / 2, 0] := by
    dsimp [z_mid]
    rw [regBlockStep_eq_gram_inv _ _ zero_lt_one]
    change (0 : EuclideanSpace ℝ (Fin 2)) +
      ((B₀ᵀ * B₀ + (1 : ℝ) • 1)⁻¹ * B₀ᵀ).toEuclideanLin
        (rowSubvec v₀ (ι 0) - B₀.toEuclideanLin 0) = _
    rw [hB₀_gram, hG₂_inv, map_zero, sub_zero, zero_add]
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec]; ext j
    fin_cases j <;>
      simp [B₀, A, v₀, hι0, Matrix.rowSubmatrix_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hres_mid : A.linearResidual v₀ z_mid = WithLp.toLp 2 ![1 / 2, 0, 0] := by
    rw [A.linearResidual_def, hz_mid, hA_app]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [v₀]; norm_num
  have htop : topResidualBlock A v₀ z_mid 1 = {0} := by
    have hspec := topResidualBlock_spec A v₀ z_mid (by decide : 1 ≤ Fintype.card (Fin 3))
    rw [isTopResidualBlock_iff] at hspec
    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hspec.1
    have hle := hspec.2 {0} (Finset.card_singleton 0)
    rw [ht, Finset.sum_singleton, Finset.sum_singleton, hres_mid] at hle
    by_contra hne
    have ht0 : t ≠ 0 := fun h ↦ hne (ht.trans (by rw [h]))
    fin_cases t
    · exact ht0 rfl
    · simp at hle
    · simp at hle
  have hz0 : z 0 = WithLp.toLp 2 ![3 / 4, 0] := by
    dsimp [z]
    rw [rorBkInnerSolve_succ, rorBkInnerSolve_zero, rorBkOuterStep_def]
    change greedyResidualStep A v₀ 1 1 z_mid = _
    rw [greedyResidualStep_def, regBlockStep_eq_gram_inv _ _ zero_lt_one]
    let emb := topResidualEmbed A v₀ z_mid 1
    let B_g := A.rowSubmatrix emb
    have hBg_gram : B_gᵀ * B_g + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = G₂ := by
      ext i j
      have hsum : (B_gᵀ * B_g) i j = A 0 i * A 0 j := by
        rw [Matrix.mul_apply, Finset.univ_eq_attach]
        have hatt : (∑ q ∈ (topResidualBlock A v₀ z_mid 1).attach, B_gᵀ i q * B_g q j) =
            ∑ x ∈ topResidualBlock A v₀ z_mid 1, A x i * A x j := by
          simp only [B_g, Matrix.transpose_apply, Matrix.rowSubmatrix_apply, emb,
            topResidualEmbed_apply]
          exact Finset.sum_attach (topResidualBlock A v₀ z_mid 1) fun x ↦ A x i * A x j
        rw [hatt, htop, Finset.sum_singleton]
      rw [Matrix.add_apply, hsum]
      fin_cases i <;> fin_cases j <;> simp [G₂, A]; norm_num
    have hsub_res : rowSubvec v₀ emb - B_g.toEuclideanLin z_mid =
        rowSubvec (A.linearResidual v₀ z_mid) emb := by
      rw [toEuclideanLin_rowSubmatrix, ← rowSubvec_sub, ← A.linearResidual_def]
    change z_mid +
      ((B_gᵀ * B_g + (1 : ℝ) • 1)⁻¹ * B_gᵀ).toEuclideanLin
        (rowSubvec v₀ emb - B_g.toEuclideanLin z_mid) = _
    rw [hBg_gram, hG₂_inv, hsub_res, hres_mid]
    conv_lhs => enter [1]; rw [hz_mid]
    have hBt_vec : B_gᵀ *ᵥ (rowSubvec (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]) emb).ofLp =
        ![1 / 2, 0] := by
      ext k; rw [Matrix.mulVec, dotProduct, Finset.univ_eq_attach]
      have hsum_k : (∑ q ∈ (topResidualBlock A v₀ z_mid 1).attach,
          B_gᵀ k q * (rowSubvec (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]) emb).ofLp q) =
          ∑ x ∈ topResidualBlock A v₀ z_mid 1,
            A x k * (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]).ofLp x := by
        simp only [B_g, Matrix.transpose_apply, Matrix.rowSubmatrix_apply, rowSubvec_apply, emb,
          topResidualEmbed_apply]
        exact Finset.sum_attach (topResidualBlock A v₀ z_mid 1)
          fun x ↦ A x k * (WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]).ofLp x
      rw [hsum_k, htop, Finset.sum_singleton]
      fin_cases k <;> simp [A]
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_add, Matrix.toLpLin_apply, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec, hBt_vec]
    ext j
    change ![1 / 2, 0] j + ∑ k : Fin 2,
      (Matrix.of fun r s : Fin 2 ↦
        if r = 0 ∧ s = 0 then (1 / 2 : ℝ) else if r = 1 ∧ s = 1 then 1 else 0) j k *
        ![1 / 2, 0] k = ![3 / 4, 0] j
    fin_cases j <;> simp; norm_num
  have hAz_ne : A.toEuclideanLin (z 0) ≠ v₀ := by
    rw [hz0, hA_app]; intro h
    have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2)) h) 0
    simp [v₀] at h0; norm_num at h0
  have htol : IsWithinInnerTol A v₀ (z 0) (1 / 4) := by
    rw [isWithinInnerTol_iff, hz0, hA_app]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [v₀, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    norm_num
  have hflex : IsRectFlexibleArnoldi A (fabgmresSearchMatrix z) V H := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.isUnitaryCols_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
    · rw [Matrix.isRectUpperHessenberg_iff]
      intro i j hij; fin_cases i <;> fin_cases j <;> omega
    · ext i j; fin_cases j; fin_cases i <;>
        simp [A, V, H, fabgmresSearchMatrix_apply, hz0, Matrix.mul_apply, Fin.sum_univ_two]
  have hres₀ : A.linearResidual b 0 = (2 : ℝ) • WithLp.toLp 2 (fun i ↦ V i 0) := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b, V]
  have hzero : A.linearResidual b (fabgmresSol 0 z H 2) = 0 := by
    refine (hflex.linearResidual_fabgmresSol_eq_zero_iff hres₀).mpr ⟨WithLp.toLp 2 ![8 / 3], ?_⟩
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; ext i
    change ∑ j : Fin 1, H i j * ![8 / 3] j = ((2 : ℝ) • EuclideanSpace.single 0 1).ofLp i
    fin_cases i <;> simp [H, EuclideanSpace.single]; norm_num
  have hmin : fabgmresSol 0 z H 2 = minNormSol A b :=
    fabgmresSol_eq_minNormSol_of_toEuclideanLin_eq (Submodule.zero_mem _) (Submodule.zero_mem _)
      (fun _ ↦ v₀) ι 1 τs (A.linearResidual_eq_zero_iff.mp hzero)
  exact ⟨hA_ne, hb_ne, hz0, hAz_ne, htol, hflex, hres₀, hzero, hmin⟩

end FABGMRESOptimalityAndRange

/-! ### 4. Appendix §5.1 — Row-Sum Initial Solution Procedure & Constructive Existence -/

section InitialSolutionProcedure

section RowSumBasic

variable {m n : Type*}

/-- Row-sum vector $y = \sum_{i \in S} A_{(i)} \in \mathbb{R}^n$ over `S : Finset m`. -/
noncomputable def initialRowSum (A : Matrix m n ℝ) (S : Finset m) : EuclideanSpace ℝ n :=
  ∑ i ∈ S, rowVec A i
/-- Definitional expansion of `initialRowSum`. -/
theorem initialRowSum_def (A : Matrix m n ℝ) (S : Finset m) :
    initialRowSum A S = ∑ i ∈ S, rowVec A i := rfl
/-- Over `∅`, `initialRowSum A ∅` vanishes. -/
@[simp, grind =] theorem initialRowSum_empty (A : Matrix m n ℝ) :
    initialRowSum A (∅ : Finset m) = 0 := by simp [initialRowSum_def]
/-- Over `{i}`, `initialRowSum A {i}` equals `rowVec A i`. -/
@[simp, grind =] theorem initialRowSum_singleton (A : Matrix m n ℝ) (i : m) :
    initialRowSum A ({i} : Finset m) = rowVec A i := by simp [initialRowSum_def]
/-- For the zero matrix, `initialRowSum 0 S` vanishes. -/
@[simp, grind =] theorem initialRowSum_zero_matrix (S : Finset m) :
    initialRowSum (0 : Matrix m n ℝ) S = 0 := by simp [initialRowSum_def]
/-- Coordinate `j` of `initialRowSum A S` equals `∑ i ∈ S, A i j`. -/
@[simp, grind =] theorem initialRowSum_apply (A : Matrix m n ℝ) (S : Finset m) (j : n) :
    (initialRowSum A S).ofLp j = ∑ i ∈ S, A i j := by
  rw [initialRowSum_def, WithLp.ofLp_sum]
  simpa only [ofLp_rowVec] using Finset.sum_apply j S (fun i ↦ A i)
/-- When `S = Finset.univ.map ι` for `ι : r ↪ m`, `initialRowSum A S = blockCentroid A ι`. -/
theorem initialRowSum_map_eq_blockCentroid {r : Type*} [Fintype r] (A : Matrix m n ℝ)
    (ι : r ↪ m) : initialRowSum A (Finset.univ.map ι) = blockCentroid A ι := by
  rw [initialRowSum_def, blockCentroid_def, Finset.sum_map]

end RowSumBasic

section ProjectedRhsAndInit

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
/-- Projected right-hand side $\tilde{b} = A y \in \mathbb{R}^m$ of `initialRowSum A S`. -/
noncomputable def initialProjectedRhs (A : Matrix m n ℝ) (S : Finset m) : EuclideanSpace ℝ m :=
  A.toEuclideanLin (initialRowSum A S)
omit [Fintype m] in
/-- Definitional expansion of `initialProjectedRhs`. -/
theorem initialProjectedRhs_def (A : Matrix m n ℝ) (S : Finset m) :
    initialProjectedRhs A S = A.toEuclideanLin (initialRowSum A S) := rfl
omit [Fintype m] in
/-- Over `∅`, `initialProjectedRhs A ∅` vanishes. -/
@[simp, grind =] theorem initialProjectedRhs_empty (A : Matrix m n ℝ) :
    initialProjectedRhs A (∅ : Finset m) = 0 := by simp [initialProjectedRhs_def]
omit [Fintype m] in
/-- Over `{i}`, `initialProjectedRhs A {i}` equals `A.toEuclideanLin (rowVec A i)`. -/
@[simp, grind =] theorem initialProjectedRhs_singleton (A : Matrix m n ℝ) (i : m) :
    initialProjectedRhs A ({i} : Finset m) = A.toEuclideanLin (rowVec A i) := by
  simp [initialProjectedRhs_def]
omit [Fintype m] in
/-- For the zero matrix, `initialProjectedRhs 0 S` vanishes. -/
@[simp, grind =] theorem initialProjectedRhs_zero_matrix (S : Finset m) :
    initialProjectedRhs (0 : Matrix m n ℝ) S = 0 := by simp [initialProjectedRhs_def]
omit [Fintype m] in
/-- `initialProjectedRhs A S` belongs to `LinearMap.range A.toEuclideanLin`. -/
theorem initialProjectedRhs_mem_range (A : Matrix m n ℝ) (S : Finset m) :
    initialProjectedRhs A S ∈ LinearMap.range A.toEuclideanLin := ⟨initialRowSum A S, rfl⟩

/-- Scaled row-sum initial solution
$x_0 = \frac{\langle b, \tilde{b}\rangle}{\|\tilde{b}\|_2^2} y \in \mathbb{R}^n$, where
$y = \mathrm{initialRowSum}(A, S)$ and $\tilde{b} = \mathrm{initialProjectedRhs}(A, S)$. -/
noncomputable def initialSolution (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (S : Finset m) :
    EuclideanSpace ℝ n :=
  (⟪b, initialProjectedRhs A S⟫_ℝ / ‖initialProjectedRhs A S‖ ^ 2) • initialRowSum A S
/-- Definitional expansion of `initialSolution`. -/
theorem initialSolution_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (S : Finset m) :
    initialSolution A b S =
      (⟪b, initialProjectedRhs A S⟫_ℝ / ‖initialProjectedRhs A S‖ ^ 2) • initialRowSum A S := rfl
/-- At `b = 0`, `initialSolution A 0 S` vanishes. -/
@[simp, grind =] theorem initialSolution_zero_rhs (A : Matrix m n ℝ) (S : Finset m) :
    initialSolution A 0 S = 0 := by simp [initialSolution_def]
/-- Over `S = ∅`, `initialSolution A b ∅` vanishes. -/
@[simp, grind =] theorem initialSolution_empty (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    initialSolution A b (∅ : Finset m) = 0 := by simp [initialSolution_def]
/-- For the zero matrix, `initialSolution 0 b S` vanishes. -/
@[simp, grind =] theorem initialSolution_zero_matrix (b : EuclideanSpace ℝ m) (S : Finset m) :
    initialSolution (0 : Matrix m n ℝ) b S = 0 := by simp [initialSolution_def]
/-- Image of `initialSolution A b S` under `A.toEuclideanLin`. -/
theorem toEuclideanLin_initialSolution (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    A.toEuclideanLin (initialSolution A b S) =
      (⟪b, initialProjectedRhs A S⟫_ℝ / ‖initialProjectedRhs A S‖ ^ 2) •
        initialProjectedRhs A S := by
  rw [initialSolution_def, map_smul, ← initialProjectedRhs_def]
/-- Residual of `initialSolution A b S` expressed via `initialProjectedRhs A S`. -/
theorem linearResidual_initialSolution (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    A.linearResidual b (initialSolution A b S) =
      b - (⟪b, initialProjectedRhs A S⟫_ℝ / ‖initialProjectedRhs A S‖ ^ 2) •
        initialProjectedRhs A S := by
  rw [A.linearResidual_def, toEuclideanLin_initialSolution]

end ProjectedRhsAndInit

section DecompAndBounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Unconditional row-space membership: `initialRowSum A S ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem initialRowSum_mem_range_transpose (A : Matrix m n ℝ) (S : Finset m) :
    initialRowSum A S ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [initialRowSum_def]; exact Submodule.sum_mem _ fun i _ ↦ rowVec_mem_range_transpose A i

/-- **Unconditional row-space membership of `initialSolution`**:
`initialSolution A b S ∈ LinearMap.range Aᵀ.toEuclideanLin`. -/
theorem initialSolution_mem_range_transpose (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    initialSolution A b S ∈ LinearMap.range Aᵀ.toEuclideanLin := by
  rw [initialSolution_def]; exact Submodule.smul_mem _ _ (initialRowSum_mem_range_transpose A S)

omit [DecidableEq m] in
/-- Null-space orthogonality: `initialSolution A b S ∈ (LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem initialSolution_mem_ker_orthogonal (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    initialSolution A b S ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  classical
  rw [← range_transpose_eq_ker_orthogonal A]
  exact initialSolution_mem_range_transpose A b S

omit [DecidableEq m] in
/-- Additive decomposition `b = A x₀ + (b - A x₀)` for `x₀ = initialSolution A b S`. -/
theorem decomp_rhs_initialSolution (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (S : Finset m) :
    b = A.toEuclideanLin (initialSolution A b S) + A.linearResidual b (initialSolution A b S) := by
  rw [A.linearResidual_def, add_sub_cancel]

omit [DecidableEq m] in
/-- Unconditional orthogonality `⟪A.linearResidual b (initialSolution A b S), b̃⟫_ℝ = 0`. -/
theorem inner_linearResidual_initialProjectedRhs_eq_zero (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (S : Finset m) :
    ⟪A.linearResidual b (initialSolution A b S), initialProjectedRhs A S⟫_ℝ = 0 := by
  let b_tilde := initialProjectedRhs A S
  rw [linearResidual_initialSolution]
  change ⟪b - (⟪b, b_tilde⟫_ℝ / ‖b_tilde‖ ^ 2) • b_tilde, b_tilde⟫_ℝ = 0
  by_cases hb : b_tilde = 0
  · simp [hb]
  · have hnorm : ‖b_tilde‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm, sub_self]

omit [DecidableEq m] in
/-- **Orthogonality of the right-hand-side decomposition**: `⟪A x₀, b - A x₀⟫_ℝ = 0`. -/
theorem inner_toEuclideanLin_initialSolution_linearResidual_eq_zero (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (S : Finset m) :
    ⟪A.toEuclideanLin (initialSolution A b S),
      A.linearResidual b (initialSolution A b S)⟫_ℝ = 0 := by
  rw [toEuclideanLin_initialSolution, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (A.linearResidual b (initialSolution A b S)) (initialProjectedRhs A S),
    inner_linearResidual_initialProjectedRhs_eq_zero, mul_zero]

omit [DecidableEq m] in
/-- **Pythagorean norm identity**: `‖b‖ ^ 2 = ‖A x₀‖ ^ 2 + ‖b - A x₀‖ ^ 2`. -/
theorem norm_rhs_sq_eq_initialSolution (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    ‖b‖ ^ 2 = ‖A.toEuclideanLin (initialSolution A b S)‖ ^ 2 +
      ‖A.linearResidual b (initialSolution A b S)‖ ^ 2 := by
  conv_lhs => rw [decomp_rhs_initialSolution A b S]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
    (inner_toEuclideanLin_initialSolution_linearResidual_eq_zero A b S), ← sq, ← sq]

omit [DecidableEq m] in
/-- Squared norm formula
`‖A x₀‖ ^ 2 = ⟪b, initialProjectedRhs A S⟫_ℝ ^ 2 / ‖initialProjectedRhs A S‖ ^ 2`. -/
theorem norm_toEuclideanLin_initialSolution_sq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    ‖A.toEuclideanLin (initialSolution A b S)‖ ^ 2 =
      ⟪b, initialProjectedRhs A S⟫_ℝ ^ 2 / ‖initialProjectedRhs A S‖ ^ 2 := by
  let b_tilde := initialProjectedRhs A S
  rw [toEuclideanLin_initialSolution]
  change ‖(⟪b, b_tilde⟫_ℝ / ‖b_tilde‖ ^ 2) • b_tilde‖ ^ 2 = ⟪b, b_tilde⟫_ℝ ^ 2 / ‖b_tilde‖ ^ 2
  by_cases hb : b_tilde = 0
  · simp [hb]
  · have hnorm : ‖b_tilde‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, sq (‖b_tilde‖ ^ 2),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hnorm]

omit [DecidableEq m] in
/-- Exact squared residual norm formula
`‖b - A x₀‖ ^ 2 = ‖b‖ ^ 2 - ⟪b, initialProjectedRhs A S⟫_ℝ ^ 2 / ‖initialProjectedRhs A S‖ ^ 2`. -/
theorem norm_linearResidual_initialSolution_sq (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    ‖A.linearResidual b (initialSolution A b S)‖ ^ 2 =
      ‖b‖ ^ 2 - ⟪b, initialProjectedRhs A S⟫_ℝ ^ 2 / ‖initialProjectedRhs A S‖ ^ 2 := by
  linarith [norm_rhs_sq_eq_initialSolution A b S, norm_toEuclideanLin_initialSolution_sq A b S]

omit [DecidableEq m] in
/-- Variational optimality of `initialSolution` over scalar multiples `c • initialRowSum A S`. -/
theorem isLeast_norm_linearResidual_smul_initialRowSum (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    IsLeast
      (Set.range fun c : ℝ ↦ ‖A.linearResidual b (c • initialRowSum A S)‖)
      ‖A.linearResidual b (initialSolution A b S)‖ := by
  refine ⟨⟨⟪b, initialProjectedRhs A S⟫_ℝ / ‖initialProjectedRhs A S‖ ^ 2, rfl⟩, ?_⟩
  rintro _ ⟨c, rfl⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let r₀ := A.linearResidual b (initialSolution A b S)
  let α := ⟪b, initialProjectedRhs A S⟫_ℝ / ‖initialProjectedRhs A S‖ ^ 2
  have hsplit : A.linearResidual b (c • initialRowSum A S) =
      r₀ + (α - c) • initialProjectedRhs A S := by
    dsimp [r₀, α]
    rw [linearResidual_initialSolution, A.linearResidual_def, map_smul, ← initialProjectedRhs_def,
      sub_smul]
    abel
  have horth : ⟪r₀, (α - c) • initialProjectedRhs A S⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_linearResidual_initialProjectedRhs_eq_zero, mul_zero]
  have hpyth : ‖A.linearResidual b (c • initialRowSum A S)‖ ^ 2 =
      ‖r₀‖ ^ 2 + ‖(α - c) • initialProjectedRhs A S‖ ^ 2 := by
    rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq]
  rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _)

omit [DecidableEq m] in
/-- **Unconditional residual norm bound**: `‖A.linearResidual b (initialSolution A b S)‖ ≤ ‖b‖`. -/
theorem norm_linearResidual_initialSolution_le (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    ‖A.linearResidual b (initialSolution A b S)‖ ≤ ‖b‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_rhs_sq_eq_initialSolution A b S]; exact le_add_of_nonneg_left (sq_nonneg _)

omit [DecidableEq m] in
/-- Strict residual norm contraction when `⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0`. -/
theorem norm_linearResidual_initialSolution_lt {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {S : Finset m} (hinner : ⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0) :
    ‖A.linearResidual b (initialSolution A b S)‖ < ‖b‖ := by
  have hb_tilde : initialProjectedRhs A S ≠ 0 := fun h0 ↦ hinner (by simp [h0])
  have hpos : 0 < ⟪b, initialProjectedRhs A S⟫_ℝ ^ 2 / ‖initialProjectedRhs A S‖ ^ 2 :=
    div_pos (sq_pos_of_ne_zero hinner) (sq_pos_of_pos (norm_pos_iff.mpr hb_tilde))
  have hsq : ‖A.linearResidual b (initialSolution A b S)‖ ^ 2 < ‖b‖ ^ 2 := by
    rw [norm_linearResidual_initialSolution_sq]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq

omit [DecidableEq m] in
/-- **Unconditional relative residual bound**: `relResidualNorm A b (initialSolution A b S) ≤ 1`. -/
theorem relResidualNorm_initialSolution_le_one (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (S : Finset m) :
    relResidualNorm A b (initialSolution A b S) ≤ 1 := by
  rw [relResidualNorm_def]
  by_cases hb : b = 0
  · simp [hb]
  · exact (div_le_one (norm_pos_iff.mpr hb)).mpr (norm_linearResidual_initialSolution_le A b S)

omit [DecidableEq m] in
/-- **Strict relative residual contraction**: when `⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0`,
`relResidualNorm A b (initialSolution A b S) < 1`. -/
theorem relResidualNorm_initialSolution_lt_one {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    {S : Finset m} (hinner : ⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0) :
    relResidualNorm A b (initialSolution A b S) < 1 := by
  have hb : b ≠ 0 := fun h0 ↦ hinner (by simp [h0])
  rw [relResidualNorm_def, div_lt_one (norm_pos_iff.mpr hb)]
  exact norm_linearResidual_initialSolution_lt hinner

omit [DecidableEq m] in
/-- For `b ≠ 0`, `relResidualNorm A b (initialSolution A b S) < 1 ↔
⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0`. -/
theorem relResidualNorm_initialSolution_lt_one_iff {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hb : b ≠ 0) (S : Finset m) :
    relResidualNorm A b (initialSolution A b S) < 1 ↔
      ⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0 := by
  refine ⟨fun hlt hzero ↦ ?_, relResidualNorm_initialSolution_lt_one⟩
  rw [relResidualNorm_def, linearResidual_initialSolution, hzero, zero_div, zero_smul, sub_zero,
    div_self (norm_ne_zero_iff.mpr hb)] at hlt
  exact lt_irrefl 1 hlt

private lemma inner_transpose_toEuclideanLin_eq (A : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) : ⟪Aᵀ.toEuclideanLin y, x⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Boundary sharpness: when `Aᵀ.toEuclideanLin b = 0`, every `S : Finset m` satisfies
`⟪b, initialProjectedRhs A S⟫_ℝ = 0` and `initialSolution A b S = 0`. -/
theorem initialSolution_eq_zero_of_transpose_toEuclideanLin_eq_zero {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (hAtb : Aᵀ.toEuclideanLin b = 0) (S : Finset m) :
    ⟪b, initialProjectedRhs A S⟫_ℝ = 0 ∧ initialSolution A b S = 0 := by
  have hinner : ⟪b, initialProjectedRhs A S⟫_ℝ = 0 := by
    rw [initialProjectedRhs_def, ← inner_transpose_toEuclideanLin_eq, hAtb, inner_zero_left]
  exact ⟨hinner, by simp [initialSolution_def, hinner]⟩

/-- **Constructive singleton existence for `initialSolution`**: whenever
`Aᵀ.toEuclideanLin b ≠ 0`, some row index `i : m` satisfies `initialProjectedRhs A {i} ≠ 0`,
`⟪b, initialProjectedRhs A {i}⟫_ℝ ≠ 0`,
`initialSolution A b {i} ∈ LinearMap.range Aᵀ.toEuclideanLin`, and
`relResidualNorm A b (initialSolution A b {i}) < 1`. -/
theorem exists_singleton_initialSolution_lt_one {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (hAtb : Aᵀ.toEuclideanLin b ≠ 0) :
    ∃ i : m,
      initialProjectedRhs A {i} ≠ 0 ∧
        ⟪b, initialProjectedRhs A {i}⟫_ℝ ≠ 0 ∧
        initialSolution A b {i} ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
        relResidualNorm A b (initialSolution A b {i}) < 1 := by
  have hAAtb_ne : A.toEuclideanLin (Aᵀ.toEuclideanLin b) ≠ 0 := fun h0 ↦ by
    have hself : ⟪Aᵀ.toEuclideanLin b, Aᵀ.toEuclideanLin b⟫_ℝ = 0 := by
      rw [inner_transpose_toEuclideanLin_eq, h0, inner_zero_right]
    exact hAtb (inner_self_eq_zero (𝕜 := ℝ).mp hself)
  have hex : ∃ i : m, (A.toEuclideanLin (Aᵀ.toEuclideanLin b)).ofLp i ≠ 0 := by
    by_contra! hall; exact hAAtb_ne (WithLp.ofLp_injective 2 (funext hall))
  obtain ⟨i, hi⟩ := hex
  have hinner : ⟪b, initialProjectedRhs A {i}⟫_ℝ ≠ 0 := by
    rw [initialProjectedRhs_singleton, ← inner_transpose_toEuclideanLin_eq, real_inner_comm,
      inner_rowVec_eq_toEuclideanLin_apply]
    exact hi
  exact ⟨i, fun h0 ↦ hinner (by simp [h0]), hinner, initialSolution_mem_range_transpose A b {i},
    relResidualNorm_initialSolution_lt_one hinner⟩

/-- **Consistent linear system corollary**: for every nonzero
`b ∈ LinearMap.range A.toEuclideanLin`, there exists `i : m` with
`initialSolution A b {i} ∈ LinearMap.range Aᵀ.toEuclideanLin` and
`relResidualNorm A b (initialSolution A b {i}) < 1`. -/
theorem exists_singleton_initialSolution_lt_one_of_consistent {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} (hb : b ∈ LinearMap.range A.toEuclideanLin) (hb0 : b ≠ 0) :
    ∃ i : m,
      initialProjectedRhs A {i} ≠ 0 ∧
        ⟪b, initialProjectedRhs A {i}⟫_ℝ ≠ 0 ∧
        initialSolution A b {i} ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
        relResidualNorm A b (initialSolution A b {i}) < 1 := by
  refine exists_singleton_initialSolution_lt_one fun hAtb ↦ hb0 ?_
  obtain ⟨x, rfl⟩ := hb
  have hself : ⟪A.toEuclideanLin x, A.toEuclideanLin x⟫_ℝ = 0 := by
    rw [← inner_transpose_toEuclideanLin_eq, hAtb, inner_zero_left]
  exact inner_self_eq_zero (𝕜 := ℝ).mp hself

/-- **End-to-end guarantee for `initialSolution`-initialized ROR-BK FAB-GMRES**: starting outer
FAB-GMRES from `x₀ = initialSolution A b S` and inner ROR-BK from `z₀ ∈ range Aᵀ` preserves
`LinearMap.range Aᵀ.toEuclideanLin`, achieves
`relResidualNorm A b x_s ≤ relResidualNorm A b x₀ ≤ 1` (strictly `< 1` when
`⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0`), and recovers `minNormSol A b` whenever `x_s` is a
least-squares solution. -/
theorem fabgmresSol_initialSolution_end_to_end {τ : Type*} [Fintype τ] {r : τ → Type*}
    [∀ t, Fintype (r t)] [∀ t, DecidableEq (r t)] {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m}
    (S : Finset m) {s l : ℕ} {z₀ : EuclideanSpace ℝ n}
    (hz₀ : z₀ ∈ LinearMap.range Aᵀ.toEuclideanLin) (v : Fin s → EuclideanSpace ℝ m)
    (ι : ∀ t, r t ↪ m) (lam : ℝ) {ℓ : Fin s → ℕ} (τs : ∀ p : Fin s, Fin (ℓ p) → Fin l → τ)
    {V : Matrix m (Fin (s + 1)) ℝ} {H : Matrix (Fin (s + 1)) (Fin s) ℝ} {β : ℝ}
    (hflex : IsRectFlexibleArnoldi A
      (fabgmresSearchMatrix (fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p))) V H)
    (hres₀ : A.linearResidual b (initialSolution A b S) =
      β • WithLp.toLp 2 (fun i ↦ V i 0)) :
    let z := fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p)
    let x_s := fabgmresSol (initialSolution A b S) z H β
    x_s ∈ LinearMap.range Aᵀ.toEuclideanLin ∧
      relResidualNorm A b x_s ≤ relResidualNorm A b (initialSolution A b S) ∧
      relResidualNorm A b x_s ≤ 1 ∧
      (⟪b, initialProjectedRhs A S⟫_ℝ ≠ 0 → relResidualNorm A b x_s < 1) ∧
      (A.IsLeastSquaresSol b x_s → x_s = minNormSol A b) := by
  dsimp only
  let z := fun p ↦ rorBkInnerSolve A (v p) ι lam z₀ (τs p)
  let x₀ := initialSolution A b S
  have hx₀ : x₀ ∈ LinearMap.range Aᵀ.toEuclideanLin := initialSolution_mem_range_transpose A b S
  have hres_le : ‖A.linearResidual b (fabgmresSol x₀ z H β)‖ ≤ ‖A.linearResidual b x₀‖ :=
    hflex.norm_linearResidual_fabgmresSol_le_initial hres₀
  have hrel_le : relResidualNorm A b (fabgmresSol x₀ z H β) ≤ relResidualNorm A b x₀ := by
    rw [relResidualNorm_def, relResidualNorm_def]
    exact div_le_div_of_nonneg_right hres_le (norm_nonneg b)
  refine ⟨fabgmresSol_rorBkInnerSolve_mem_range_transpose hx₀ hz₀ v ι lam τs H β,
    hrel_le, hrel_le.trans (relResidualNorm_initialSolution_le_one A b S),
    fun hinner ↦ hrel_le.trans_lt (relResidualNorm_initialSolution_lt_one hinner),
    fun hls ↦ fabgmresSol_eq_minNormSol_of_isLeastSquaresSol hx₀ hz₀ v ι lam τs hls⟩

end DecompAndBounds

end InitialSolutionProcedure

end Papers.arxiv_2510_02156

end
