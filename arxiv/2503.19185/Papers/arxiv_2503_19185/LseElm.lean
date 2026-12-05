module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Elia De Falco, Enrico Schiassi,
   Francesco Calabrò, "Least Squares with Equality constraints Extreme Learning Machines for
   the resolution of PDEs", arXiv:2503.19185, https://arxiv.org/abs/2503.19185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2503_19185.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# LSE-ELM Orthogonal Kernel Decomposition, Spectral Conditioning, and Gauss–Newton Updates

This module formalizes the Least Squares with Equality constraints Extreme Learning Machine
(LSE-ELM) reduction, optimality theory, projected basis equivalence, spectral conditioning bounds,
and nonlinear Gauss–Newton update geometry:

1. **Orthogonal kernel decomposition (`ℝ^L = ker C ⊕ (ker C)⊥`)**: `MatrixSvd.vNull` and
   `MatrixSvd.vActive` induce isometric embeddings onto `LinearMap.ker C.toEuclideanLin` and
   `(LinearMap.ker C.toEuclideanLin)ᗮ`, yielding a complementary orthogonal splitting and the
   Pythagorean norm identity `‖svd.reconstruct y z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2`.
2. **Constraint equation reduction (`C β = g`)**: `C.toEuclideanLin (svd.reconstruct y z)` reduces
   to `(svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin y`, characterizing exact boundary
   satisfaction for consistent `g` and unconstrained least-squares boundary satisfaction
   unconditionally by `y = svd.reducedUnknown g`.
3. **Interior residual reduction and LSE equivalence**: `A.toEuclideanLin (svd.reconstruct y z) - f`
   equals `(svd.reducedMatrix A).toEuclideanLin z - svd.reducedRhs A f g`, establishing exact
   equivalence between constrained minimization (and two-stage least-squares minimization) and
   unconstrained least squares on `svd.reducedMatrix A`.
4. **Closed-form solution, minimum-norm uniqueness, and KKT saddle-point bridge**:
   `svd.solveConstrained A f g` achieves the constrained minimum, is the unique minimum-norm
   constrained minimizer, is the unique constrained minimizer whenever
   `ker A ⊓ ker C = ⊥`, coincides with the block-elimination pseudoinverse formula, and satisfies
   the `2 × 2` block KKT saddle-point system when `C` has full row rank.
5. **Projected feature basis equivalence**: defining `projectedBasisFn` (`σ̂_k`) and
   `particularBoundaryFn` (`u_B`) shows that `σ̂_k` satisfies homogeneous boundary conditions at
   all boundary collocation nodes, `u_B` interpolates consistent boundary data `g`, and solving the
   reduced LSE-ELM system is identical to collocating on `{σ̂_k}` with shifted forcing `f - D[u_B]`.
6. **Spectral conditioning improvement**: `svd.reducedMatrix A` has the exact same singular values
   as `A * C.nullSpaceProj`, satisfies the Cauchy-type interlacing inequalities against
   `Matrix.fromRows C A`, and achieves an Euclidean spectral condition number no larger than that of
   the stacked PIELM system `Matrix.fromRows C A`.
7. **Nonlinear Gauss–Newton chain rule and feasible update invariance**: the Fréchet derivative of
   `z ↦ R (svd.reconstruct y z)` is `J ∘L svd.vNull.toEuclideanLin.toContinuousLinearMap` (with
   matrix representation `J_mat * svd.vNull`), and updates `β + svd.vNull.toEuclideanLin dz`
   preserve `C β = g`.
8. **Compiled source erratum counterexample (`erratum_lse_missing_matrix_counterexample`)**: a
   concrete `Fin 2` counterexample demonstrating that omitting the matrix factor `A` in `f - V_r y`
   in `LSE.tex` produces a strictly suboptimal feasible candidate even when `N_I = L = 2`.

## Main declarations

- `Papers.arxiv_2503_19185.MatrixSvd.range_vNull_eq_ker`,
  `Papers.arxiv_2503_19185.MatrixSvd.range_vActive_eq_orthogonal`,
  `Papers.arxiv_2503_19185.MatrixSvd.isCompl_range_vActive_vNull`,
  `Papers.arxiv_2503_19185.MatrixSvd.norm_sq_reconstruct`: orthogonal kernel decomposition.
- `Papers.arxiv_2503_19185.MatrixSvd.toEuclideanLin_reconstruct`,
  `Papers.arxiv_2503_19185.MatrixSvd.reconstruct_eq_iff_of_mem_range`,
  `Papers.arxiv_2503_19185.MatrixSvd.isLeastSquaresSol_constraint_iff`: constraint reduction.
- `Papers.arxiv_2503_19185.MatrixSvd.interior_residual_reconstruct`,
  `Papers.arxiv_2503_19185.MatrixSvd.isConstrainedMinimizer_iff`,
  `Papers.arxiv_2503_19185.MatrixSvd.isTwoStageMinimizer_iff`: interior residual reduction.
- `Papers.arxiv_2503_19185.MatrixSvd.solveConstrained_isMin`,
  `Papers.arxiv_2503_19185.MatrixSvd.solveConstrained_minNorm`,
  `Papers.arxiv_2503_19185.MatrixSvd.existsUnique_constrainedMinimizer_of_ker_disjoint`,
  `Papers.arxiv_2503_19185.MatrixSvd.solveConstrained_eq_pinv_fromRows`,
  `Papers.arxiv_2503_19185.MatrixSvd.solveConstrained_kkt`: closed-form optimality and KKT bridge.
- `Papers.arxiv_2503_19185.projectedBasisFn`,
  `Papers.arxiv_2503_19185.particularBoundaryFn`,
  `Papers.arxiv_2503_19185.bc_projectedBasisFn_eq_zero`,
  `Papers.arxiv_2503_19185.bc_particularBoundaryFn_eq`,
  `Papers.arxiv_2503_19185.reducedMatrix_eq_colloc_projectedBasisFn`,
  `Papers.arxiv_2503_19185.reducedRhs_eq_colloc_particularBoundaryFn`,
  `Papers.arxiv_2503_19185.eval_reconstruct_eq_add_projected`: projected basis equivalence.
- `Papers.arxiv_2503_19185.MatrixSvd.singularValues_reducedMatrix_eq`,
  `Papers.arxiv_2503_19185.MatrixSvd.singularValues_reducedMatrix_interlaces`,
  `Papers.arxiv_2503_19185.MatrixSvd.cond_reducedMatrix_le`: spectral conditioning improvement.
- `Papers.arxiv_2503_19185.MatrixSvd.hasFDerivAt_reducedResidual`,
  `Papers.arxiv_2503_19185.MatrixSvd.feasible_update_invariant`: nonlinear Gauss–Newton updates.
- `Papers.arxiv_2503_19185.erratum_lse_missing_matrix_counterexample`: `LSE.tex` counterexample.

## Source correspondence

- `LSE.tex` (`\label{Sect:Constrained}`, Eqs. (19)–(26)): `MatrixSvd.range_vNull_eq_ker`,
  `MatrixSvd.range_vActive_eq_orthogonal`, `MatrixSvd.isCompl_range_vActive_vNull`,
  `MatrixSvd.norm_sq_reconstruct`, `MatrixSvd.toEuclideanLin_reconstruct`,
  `MatrixSvd.reconstruct_eq_iff_of_mem_range`, `MatrixSvd.isLeastSquaresSol_constraint_iff`,
  `MatrixSvd.interior_residual_reconstruct`, `MatrixSvd.isConstrainedMinimizer_iff`,
  `MatrixSvd.isTwoStageMinimizer_iff`, `MatrixSvd.solveConstrained_isMin`,
  `MatrixSvd.solveConstrained_minNorm`,
  `MatrixSvd.existsUnique_constrainedMinimizer_of_ker_disjoint`,
  `MatrixSvd.solveConstrained_eq_pinv_fromRows`, `MatrixSvd.solveConstrained_kkt`.
- `LSE.tex` (line 6 & Fig. `\ref{fig:projected_outputs}`): `projectedBasisFn`,
  `particularBoundaryFn`, `bc_projectedBasisFn_eq_zero`, `bc_particularBoundaryFn_eq`,
  `reducedMatrix_eq_colloc_projectedBasisFn`, `reducedRhs_eq_colloc_particularBoundaryFn`,
  `eval_reconstruct_eq_add_projected`.
- `LSE.tex` (Eqs. (27)–(28)): `MatrixSvd.hasFDerivAt_reducedResidual`,
  `MatrixSvd.feasible_update_invariant`.
- `confronti.tex` (`\label{sect:COMPARISON}`, Fig. `\ref{fig:singular_tutti}`):
  `MatrixSvd.singularValues_reducedMatrix_eq`,
  `MatrixSvd.singularValues_reducedMatrix_interlaces`, `MatrixSvd.cond_reducedMatrix_le`.

## Formalization Notes

- `LSE.tex` (line 75): In the expansion
  `\bm{A\beta} - \bm{f} = \bm{AV}_\perp\bm{z} - (\bm{f} - \bm{V}_r\bm{y})`,
  the matrix factor `\bm{A}` is omitted in front of `\bm{V}_r\bm{y}` (the true reduced right-hand
  side is `\bm{\tilde{f}} = \bm{f} - \bm{AV}_r\bm{y}`, which also resolves the dimensional
  mismatch between `\bm{f} \in \mathbb{R}^{N_I}` and `\bm{V}_r\bm{y} \in \mathbb{R}^L` when
  `N_I \neq L`). Theorem `erratum_lse_missing_matrix_counterexample` constructs an explicit `Fin 2`
  instance (`N_I = L = 2`, `N_B = 1`) where `f - V_r y` is dimensionally conformant yet yields a
  strictly suboptimal candidate (`‖A β_err - f‖^2 = 13/2 > 9/2 = ‖A β* - f‖^2`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2503_19185

namespace MatrixSvd

variable {m n p : ℕ} {C : Matrix (Fin m) (Fin n) ℝ}

/-! ### 1. Orthogonal Kernel Decomposition (`ℝ^L = ker C ⊕ (ker C)⊥`) -/

section KernelDecomposition

private lemma toEuclideanLin_mul_apply {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) (x : EuclideanSpace ℝ (Fin c)) :
    M.toEuclideanLin (N.toEuclideanLin x) = (M * N).toEuclideanLin x := by
  rw [Matrix.toEuclideanLin, Matrix.toEuclideanLin, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same]

private lemma inner_toEuclideanLin_eq_transpose_mul {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (u v : EuclideanSpace ℝ (Fin b)) :
    ⟪M.toEuclideanLin u, M.toEuclideanLin v⟫_ℝ = ⟪u, (Mᵀ * M).toEuclideanLin v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_mul_apply]

/-- `svd.vActive.toEuclideanLin` preserves inner products. -/
theorem inner_vActive (svd : MatrixSvd C) (y₁ y₂ : EuclideanSpace ℝ (Fin svd.rank)) :
    ⟪svd.vActive.toEuclideanLin y₁, svd.vActive.toEuclideanLin y₂⟫_ℝ = ⟪y₁, y₂⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_transpose_mul, svd.vActive_orth, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- `svd.vNull.toEuclideanLin` preserves inner products. -/
theorem inner_vNull (svd : MatrixSvd C) (z₁ z₂ : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    ⟪svd.vNull.toEuclideanLin z₁, svd.vNull.toEuclideanLin z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_transpose_mul, svd.vNull_orth, Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Active and null-space right singular vectors are mutually orthogonal. -/
theorem inner_vActive_vNull (svd : MatrixSvd C) (y : EuclideanSpace ℝ (Fin svd.rank))
    (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    ⟪svd.vActive.toEuclideanLin y, svd.vNull.toEuclideanLin z⟫_ℝ = 0 := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, toEuclideanLin_mul_apply,
    svd.vNull_mul_vActive, map_zero, LinearMap.zero_apply, inner_zero_left]

/-- `svd.vActive.toEuclideanLin` preserves Euclidean norms. -/
@[simp]
theorem norm_vActive (svd : MatrixSvd C) (y : EuclideanSpace ℝ (Fin svd.rank)) :
    ‖svd.vActive.toEuclideanLin y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, svd.inner_vActive]

/-- `svd.vNull.toEuclideanLin` preserves Euclidean norms. -/
@[simp]
theorem norm_vNull (svd : MatrixSvd C) (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    ‖svd.vNull.toEuclideanLin z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, svd.inner_vNull]

/-- `svd.vActive.toEuclideanLin` is injective. -/
theorem vActive_injective (svd : MatrixSvd C) :
    Function.Injective svd.vActive.toEuclideanLin := by
  intro y₁ y₂ h
  rw [← sub_eq_zero, ← norm_eq_zero, ← svd.norm_vActive, map_sub, h, sub_self, norm_zero]

/-- `svd.vNull.toEuclideanLin` is injective. -/
theorem vNull_injective (svd : MatrixSvd C) :
    Function.Injective svd.vNull.toEuclideanLin := by
  intro z₁ z₂ h
  rw [← sub_eq_zero, ← norm_eq_zero, ← svd.norm_vNull, map_sub, h, sub_self, norm_zero]

/-- Pythagorean norm identity `‖svd.reconstruct y z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2`. -/
theorem norm_sq_reconstruct (svd : MatrixSvd C) (y : EuclideanSpace ℝ (Fin svd.rank))
    (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    ‖svd.reconstruct y z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [reconstruct_def, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _
      (svd.inner_vActive_vNull y z),
    ← sq, ← sq, svd.norm_vActive, svd.norm_vNull]

/-- `svd.reconstruct` is jointly injective in `(y, z)`. -/
theorem reconstruct_injective (svd : MatrixSvd C)
    {y₁ y₂ : EuclideanSpace ℝ (Fin svd.rank)}
    {z₁ z₂ : EuclideanSpace ℝ (Fin (n - svd.rank))}
    (h : svd.reconstruct y₁ z₁ = svd.reconstruct y₂ z₂) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  have hsub : svd.reconstruct (y₁ - y₂) (z₁ - z₂) = 0 := by
    rw [reconstruct_def, map_sub, map_sub]
    have h' : svd.reconstruct y₁ z₁ - svd.reconstruct y₂ z₂ = 0 := sub_eq_zero.mpr h
    rw [reconstruct_def, reconstruct_def] at h'
    calc svd.vActive.toEuclideanLin y₁ - svd.vActive.toEuclideanLin y₂ +
          (svd.vNull.toEuclideanLin z₁ - svd.vNull.toEuclideanLin z₂)
        = (svd.vActive.toEuclideanLin y₁ + svd.vNull.toEuclideanLin z₁) -
            (svd.vActive.toEuclideanLin y₂ + svd.vNull.toEuclideanLin z₂) := by abel
      _ = 0 := h'
  have hnorm : ‖y₁ - y₂‖ ^ 2 + ‖z₁ - z₂‖ ^ 2 = 0 := by
    rw [← svd.norm_sq_reconstruct, hsub, norm_zero, zero_pow two_ne_zero]
  have hy : ‖y₁ - y₂‖ = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖y₁ - y₂‖, sq_nonneg ‖z₁ - z₂‖]) (norm_nonneg _)
  have hz : ‖z₁ - z₂‖ = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖y₁ - y₂‖, sq_nonneg ‖z₁ - z₂‖]) (norm_nonneg _)
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hy), sub_eq_zero.mp (norm_eq_zero.mp hz)⟩

/-- The columns of `svd.vNull` span `LinearMap.ker C.toEuclideanLin`. -/
theorem range_vNull_eq_ker (svd : MatrixSvd C) :
    LinearMap.range svd.vNull.toEuclideanLin = LinearMap.ker C.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hx ↦ ⟨svd.vNullᵀ.toEuclideanLin x, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    rw [toEuclideanLin_mul_apply, svd.mul_vNull_eq_zero, map_zero, LinearMap.zero_apply]
  · have hsplit : (C.pinv * C + C.nullSpaceProj).toEuclideanLin x = x := by
      rw [Matrix.pinv_mul_add_nullSpaceProj, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hker : (C.pinv * C).toEuclideanLin x = 0 := by
      rw [← toEuclideanLin_mul_apply, hx, map_zero]
    have hproj : C.nullSpaceProj.toEuclideanLin x =
        svd.vNull.toEuclideanLin (svd.vNullᵀ.toEuclideanLin x) := by
      rw [svd.nullSpaceProj_eq, toEuclideanLin_mul_apply]
    rw [← hproj, ← zero_add (C.nullSpaceProj.toEuclideanLin x), ← hker, ← LinearMap.add_apply,
      ← map_add, hsplit]

/-- The columns of `svd.vActive` span `(LinearMap.ker C.toEuclideanLin)ᗮ`. -/
theorem range_vActive_eq_orthogonal (svd : MatrixSvd C) :
    LinearMap.range svd.vActive.toEuclideanLin = (LinearMap.ker C.toEuclideanLin)ᗮ := by
  ext x
  rw [Submodule.mem_orthogonal, ← svd.range_vNull_eq_ker]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩ z ⟨w, rfl⟩
    rw [real_inner_comm]
    exact svd.inner_vActive_vNull y w
  · have hnull : svd.vNull.toEuclideanLin (svd.vNullᵀ.toEuclideanLin x) = 0 := by
      have horth := hx (svd.vNull.toEuclideanLin (svd.vNullᵀ.toEuclideanLin x)) ⟨_, rfl⟩
      have hdecomp := svd.reconstruct_vActive_vNull x
      rw [reconstruct_def] at hdecomp
      let u := svd.vActive.toEuclideanLin (svd.vActiveᵀ.toEuclideanLin x)
      let v := svd.vNull.toEuclideanLin (svd.vNullᵀ.toEuclideanLin x)
      have hinner : ⟪v, v⟫_ℝ = 0 := by
        have hadd : ⟪u + v, v⟫_ℝ = ⟪u, v⟫_ℝ + ⟪v, v⟫_ℝ :=
          inner_add_left (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) u v v
        calc ⟪v, v⟫_ℝ
            = ⟪u, v⟫_ℝ + ⟪v, v⟫_ℝ := by rw [svd.inner_vActive_vNull, zero_add]
          _ = ⟪u + v, v⟫_ℝ := hadd.symm
          _ = ⟪x, v⟫_ℝ := by rw [show u + v = x from hdecomp]
          _ = 0 := by rw [real_inner_comm]; exact horth
      exact inner_self_eq_zero.mp hinner
    refine ⟨svd.vActiveᵀ.toEuclideanLin x, ?_⟩
    have hdecomp := svd.reconstruct_vActive_vNull x
    rw [reconstruct_def, hnull, add_zero] at hdecomp
    exact hdecomp

/-- Orthogonal complement decomposition
`IsCompl (LinearMap.range svd.vActive.toEuclideanLin) (LinearMap.range svd.vNull.toEuclideanLin)`.
-/
theorem isCompl_range_vActive_vNull (svd : MatrixSvd C) :
    IsCompl (LinearMap.range svd.vActive.toEuclideanLin)
      (LinearMap.range svd.vNull.toEuclideanLin) := by
  rw [svd.range_vActive_eq_orthogonal, svd.range_vNull_eq_ker]
  exact (LinearMap.ker C.toEuclideanLin).isCompl_orthogonal.symm

end KernelDecomposition

/-! ### 2. Constraint Equation Reduction (`C β = g`) -/

section ConstraintReduction

/-- Range projector identity `C * C.pinv = svd.uActive * svd.uActiveᵀ`. -/
theorem mul_pinv_eq (svd : MatrixSvd C) :
    C * C.pinv = svd.uActive * svd.uActiveᵀ := by
  let D : Matrix (Fin svd.rank) (Fin svd.rank) ℝ := Matrix.diagonal svd.sigma
  let Dinv : Matrix (Fin svd.rank) (Fin svd.rank) ℝ := Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (svd.sigma_pos i).ne')
  calc C * C.pinv
      = (svd.uActive * D * svd.vActiveᵀ) * (svd.vActive * Dinv * svd.uActiveᵀ) := by
          rw [svd.pinv_eq]; exact congrArg (· * _) svd.factorization
    _ = svd.uActive * D * (svd.vActiveᵀ * svd.vActive) * Dinv * svd.uActiveᵀ := by
          simp only [Matrix.mul_assoc]
    _ = svd.uActive * (D * Dinv) * svd.uActiveᵀ := by
          rw [svd.vActive_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = svd.uActive * svd.uActiveᵀ := by rw [hDDinv, Matrix.mul_one]

/-- Active right-singular component recovers `C.pinv.toEuclideanLin g`. -/
theorem vActive_reducedUnknown_eq_pinv (svd : MatrixSvd C) (g : EuclideanSpace ℝ (Fin m)) :
    svd.vActive.toEuclideanLin (svd.reducedUnknown g) = C.pinv.toEuclideanLin g := by
  rw [reducedUnknown_def, svd.pinv_eq, toEuclideanLin_mul_apply, Matrix.mul_assoc]

/-- Evaluating `C.toEuclideanLin` on `svd.reconstruct y z` annihilates `z` and reduces to
`(svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin y`. -/
theorem toEuclideanLin_reconstruct (svd : MatrixSvd C) (y : EuclideanSpace ℝ (Fin svd.rank))
    (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    C.toEuclideanLin (svd.reconstruct y z) =
      (svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin y := by
  have hCvA : C * svd.vActive = svd.uActive * Matrix.diagonal svd.sigma := by
    calc C * svd.vActive
        = (svd.uActive * Matrix.diagonal svd.sigma * svd.vActiveᵀ) * svd.vActive :=
            congrArg (· * svd.vActive) svd.factorization
      _ = svd.uActive * Matrix.diagonal svd.sigma * (svd.vActiveᵀ * svd.vActive) := by
            simp only [Matrix.mul_assoc]
      _ = svd.uActive * Matrix.diagonal svd.sigma := by rw [svd.vActive_orth, Matrix.mul_one]
  rw [reconstruct_def, map_add, toEuclideanLin_mul_apply, hCvA, toEuclideanLin_mul_apply,
    svd.mul_vNull_eq_zero, map_zero, LinearMap.zero_apply, add_zero]

/-- Applying `svd.uActive * Matrix.diagonal svd.sigma` to `svd.reducedUnknown g` yields
`(C * C.pinv).toEuclideanLin g`. -/
theorem uActive_mul_diagonal_sigma_reducedUnknown (svd : MatrixSvd C)
    (g : EuclideanSpace ℝ (Fin m)) :
    (svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin (svd.reducedUnknown g) =
      (C * C.pinv).toEuclideanLin g := by
  have hcomp : (svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin (svd.reducedUnknown g) =
      C.toEuclideanLin (svd.vActive.toEuclideanLin (svd.reducedUnknown g)) := by
    have h := svd.toEuclideanLin_reconstruct (svd.reducedUnknown g) 0
    rw [reconstruct_def, map_zero, add_zero] at h
    exact h.symm
  rw [hcomp, svd.vActive_reducedUnknown_eq_pinv, toEuclideanLin_mul_apply]

/-- `(svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin` is injective. -/
theorem uActive_mul_diagonal_sigma_injective (svd : MatrixSvd C) :
    Function.Injective (svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin := by
  let L : Matrix (Fin svd.rank) (Fin m) ℝ :=
    Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * svd.uActiveᵀ
  have hleft : L * (svd.uActive * Matrix.diagonal svd.sigma) = 1 := by
    have hinv : Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * Matrix.diagonal svd.sigma = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (svd.sigma_pos i).ne')
    calc L * (svd.uActive * Matrix.diagonal svd.sigma)
        = Matrix.diagonal (fun i ↦ (svd.sigma i)⁻¹) * (svd.uActiveᵀ * svd.uActive) *
            Matrix.diagonal svd.sigma := by
              dsimp [L]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [svd.uActive_orth, Matrix.mul_one, hinv]
  intro y₁ y₂ hy
  have h := congrArg L.toEuclideanLin hy
  have h1 : L.toEuclideanLin
      ((svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin y₁) = y₁ := by
    rw [toEuclideanLin_mul_apply, hleft, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply]
  have h2 : L.toEuclideanLin
      ((svd.uActive * Matrix.diagonal svd.sigma).toEuclideanLin y₂) = y₂ := by
    rw [toEuclideanLin_mul_apply, hleft, Matrix.toEuclideanLin, Matrix.toLpLin_one,
      LinearMap.id_apply]
  rwa [h1, h2] at h

/-- When `g ∈ LinearMap.range C.toEuclideanLin`, `C.toEuclideanLin (svd.reconstruct y z) = g` if
and only if `y = svd.reducedUnknown g`. -/
theorem reconstruct_eq_iff_of_mem_range (svd : MatrixSvd C) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) (y : EuclideanSpace ℝ (Fin svd.rank))
    (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    C.toEuclideanLin (svd.reconstruct y z) = g ↔ y = svd.reducedUnknown g := by
  obtain ⟨beta₀, rfl⟩ := hg
  have hproj : (C * C.pinv).toEuclideanLin (C.toEuclideanLin beta₀) = C.toEuclideanLin beta₀ := by
    rw [toEuclideanLin_mul_apply, Matrix.mul_pinv_mul_self]
  rw [svd.toEuclideanLin_reconstruct]
  conv_lhs =>
    enter [2]
    rw [← hproj, ← svd.uActive_mul_diagonal_sigma_reducedUnknown (C.toEuclideanLin beta₀)]
  exact svd.uActive_mul_diagonal_sigma_injective.eq_iff

/-- Unconditionally (even if `g ∉ LinearMap.range C.toEuclideanLin`), `svd.reconstruct y z` is a
Euclidean least-squares minimizer of `C β ≈ g` if and only if `y = svd.reducedUnknown g`. -/
theorem isLeastSquaresSol_constraint_iff (svd : MatrixSvd C) (g : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin svd.rank)) (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    C.IsLeastSquaresSol g (svd.reconstruct y z) ↔ y = svd.reducedUnknown g := by
  rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq, svd.toEuclideanLin_reconstruct,
    ← svd.uActive_mul_diagonal_sigma_reducedUnknown g]
  exact svd.uActive_mul_diagonal_sigma_injective.eq_iff

end ConstraintReduction

/-! ### 3. Interior Residual Reduction and LSE Equivalence (`A β - f = Ã z - f̃`) -/

section InteriorResidualReduction

/-- Exact interior residual identity:
`A.toEuclideanLin (svd.reconstruct (svd.reducedUnknown g) z) - f =
  (svd.reducedMatrix A).toEuclideanLin z - svd.reducedRhs A f g`. -/
theorem interior_residual_reconstruct (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    A.toEuclideanLin (svd.reconstruct (svd.reducedUnknown g) z) - f =
      (svd.reducedMatrix A).toEuclideanLin z - svd.reducedRhs A f g := by
  rw [reconstruct_def, reducedMatrix_def, reducedRhs_def, map_add, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply]
  abel

/-- Unconditional two-stage least-squares equivalence: `beta` minimizes `‖A β' - f‖` over all
boundary least-squares minimizers `C.IsLeastSquaresSol g β'` if and only if
`beta = svd.reconstruct (svd.reducedUnknown g) z` for some least-squares minimizer `z` of
`(svd.reducedMatrix A, svd.reducedRhs A f g)`. -/
theorem isTwoStageMinimizer_iff (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m))
    (beta : EuclideanSpace ℝ (Fin n)) :
    (C.IsLeastSquaresSol g beta ∧
        ∀ beta' : EuclideanSpace ℝ (Fin n),
          C.IsLeastSquaresSol g beta' →
            ‖A.toEuclideanLin beta - f‖ ≤ ‖A.toEuclideanLin beta' - f‖) ↔
      ∃ z : EuclideanSpace ℝ (Fin (n - svd.rank)),
        beta = svd.reconstruct (svd.reducedUnknown g) z ∧
          (svd.reducedMatrix A).IsLeastSquaresSol (svd.reducedRhs A f g) z := by
  constructor
  · rintro ⟨hC, hmin⟩
    have hdecomp := (svd.reconstruct_vActive_vNull beta).symm
    set y := svd.vActiveᵀ.toEuclideanLin beta
    set z := svd.vNullᵀ.toEuclideanLin beta
    rw [hdecomp, svd.isLeastSquaresSol_constraint_iff] at hC
    rw [hC] at hdecomp
    refine ⟨z, hdecomp, fun z' ↦ ?_⟩
    have hz' : C.IsLeastSquaresSol g (svd.reconstruct (svd.reducedUnknown g) z') :=
      (svd.isLeastSquaresSol_constraint_iff g (svd.reducedUnknown g) z').mpr rfl
    have hle := hmin (svd.reconstruct (svd.reducedUnknown g) z') hz'
    rwa [hdecomp, svd.interior_residual_reconstruct A f g z,
      svd.interior_residual_reconstruct A f g z'] at hle
  · rintro ⟨z, rfl, hz⟩
    refine ⟨(svd.isLeastSquaresSol_constraint_iff g (svd.reducedUnknown g) z).mpr rfl,
      fun beta' hbeta' ↦ ?_⟩
    have hdecomp := (svd.reconstruct_vActive_vNull beta').symm
    set y' := svd.vActiveᵀ.toEuclideanLin beta'
    set z' := svd.vNullᵀ.toEuclideanLin beta'
    rw [hdecomp, svd.isLeastSquaresSol_constraint_iff] at hbeta'
    rw [hbeta'] at hdecomp
    rw [svd.interior_residual_reconstruct A f g z, hdecomp,
      svd.interior_residual_reconstruct A f g z']
    exact hz z'

/-- Equality-constrained least-squares equivalence: when `g ∈ LinearMap.range C.toEuclideanLin`,
`beta` minimizes `‖A β' - f‖` subject to `C.toEuclideanLin β' = g` if and only if
`beta = svd.reconstruct (svd.reducedUnknown g) z` for some least-squares minimizer `z` of
`(svd.reducedMatrix A, svd.reducedRhs A f g)`. -/
theorem isConstrainedMinimizer_iff (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) (beta : EuclideanSpace ℝ (Fin n)) :
    (C.toEuclideanLin beta = g ∧
        ∀ beta' : EuclideanSpace ℝ (Fin n),
          C.toEuclideanLin beta' = g →
            ‖A.toEuclideanLin beta - f‖ ≤ ‖A.toEuclideanLin beta' - f‖) ↔
      ∃ z : EuclideanSpace ℝ (Fin (n - svd.rank)),
        beta = svd.reconstruct (svd.reducedUnknown g) z ∧
          (svd.reducedMatrix A).IsLeastSquaresSol (svd.reducedRhs A f g) z := by
  obtain ⟨beta₀, rfl⟩ := hg
  have hiff : ∀ beta' : EuclideanSpace ℝ (Fin n),
      C.IsLeastSquaresSol (C.toEuclideanLin beta₀) beta' ↔
        C.toEuclideanLin beta' = C.toEuclideanLin beta₀ := by
    intro beta'
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq, toEuclideanLin_mul_apply,
      Matrix.mul_pinv_mul_self]
  simpa only [hiff] using svd.isTwoStageMinimizer_iff A f (C.toEuclideanLin beta₀) beta

end InteriorResidualReduction

/-! ### 4. Closed-Form Solution, Minimum-Norm Uniqueness, and KKT Bridge -/

section ClosedFormAndKKT

/-- Unconditionally, `svd.solveConstrained A f g` achieves the two-stage least-squares minimum. -/
theorem solveConstrained_isTwoStageMin (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m)) :
    C.IsLeastSquaresSol g (svd.solveConstrained A f g) ∧
      ∀ beta' : EuclideanSpace ℝ (Fin n),
        C.IsLeastSquaresSol g beta' →
          ‖A.toEuclideanLin (svd.solveConstrained A f g) - f‖ ≤ ‖A.toEuclideanLin beta' - f‖ :=
  (svd.isTwoStageMinimizer_iff A f g (svd.solveConstrained A f g)).mpr
    ⟨_, rfl, Matrix.isLeastSquaresSol_pinv (svd.reducedMatrix A) (svd.reducedRhs A f g)⟩

/-- When `g ∈ LinearMap.range C.toEuclideanLin`, `svd.solveConstrained A f g` satisfies the
equality constraint `C β = g` and minimizes `‖A β - f‖` over all feasible vectors. -/
theorem solveConstrained_isMin (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) :
    C.toEuclideanLin (svd.solveConstrained A f g) = g ∧
      ∀ beta' : EuclideanSpace ℝ (Fin n),
        C.toEuclideanLin beta' = g →
          ‖A.toEuclideanLin (svd.solveConstrained A f g) - f‖ ≤
            ‖A.toEuclideanLin beta' - f‖ :=
  (svd.isConstrainedMinimizer_iff A f hg (svd.solveConstrained A f g)).mpr
    ⟨_, rfl, Matrix.isLeastSquaresSol_pinv (svd.reducedMatrix A) (svd.reducedRhs A f g)⟩

/-- `svd.solveConstrained A f g` has minimal Euclidean norm among all constrained minimizers. -/
theorem solveConstrained_norm_le (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) {beta : EuclideanSpace ℝ (Fin n)}
    (hbeta : C.toEuclideanLin beta = g ∧
      ∀ beta' : EuclideanSpace ℝ (Fin n),
        C.toEuclideanLin beta' = g →
          ‖A.toEuclideanLin beta - f‖ ≤ ‖A.toEuclideanLin beta' - f‖) :
    ‖svd.solveConstrained A f g‖ ≤ ‖beta‖ := by
  obtain ⟨z, rfl, hz⟩ := (svd.isConstrainedMinimizer_iff A f hg beta).mp hbeta
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [solveConstrained_def, svd.norm_sq_reconstruct, svd.norm_sq_reconstruct]
  have hle := Matrix.norm_pinv_toEuclideanLin_le hz
  have hsq : ‖(svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g)‖ ^ 2 ≤
      ‖z‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  linarith

/-- Any constrained minimizer with Euclidean norm at most `‖svd.solveConstrained A f g‖` equals
`svd.solveConstrained A f g`. -/
theorem eq_solveConstrained_of_isMin_norm_le (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) {beta : EuclideanSpace ℝ (Fin n)}
    (hbeta : C.toEuclideanLin beta = g ∧
      ∀ beta' : EuclideanSpace ℝ (Fin n),
        C.toEuclideanLin beta' = g →
          ‖A.toEuclideanLin beta - f‖ ≤ ‖A.toEuclideanLin beta' - f‖)
    (hnorm : ‖beta‖ ≤ ‖svd.solveConstrained A f g‖) :
    beta = svd.solveConstrained A f g := by
  obtain ⟨z, rfl, hz⟩ := (svd.isConstrainedMinimizer_iff A f hg beta).mp hbeta
  have hsq : ‖z‖ ^ 2 ≤
      ‖(svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g)‖ ^ 2 := by
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    rw [solveConstrained_def, svd.norm_sq_reconstruct, svd.norm_sq_reconstruct] at hle
    linarith
  have hnorm_z : ‖z‖ = ‖(svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g)‖ :=
    le_antisymm ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
      (Matrix.norm_pinv_toEuclideanLin_le hz)
  rw [solveConstrained_def, (Matrix.norm_eq_norm_pinv_iff_eq hz).mp hnorm_z]

/-- When `g ∈ LinearMap.range C.toEuclideanLin`, `svd.solveConstrained A f g` is the unique
minimum-norm constrained least-squares minimizer. -/
theorem solveConstrained_minNorm (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) :
    ∃! beta : EuclideanSpace ℝ (Fin n),
      (C.toEuclideanLin beta = g ∧
        ∀ beta' : EuclideanSpace ℝ (Fin n),
          C.toEuclideanLin beta' = g →
            ‖A.toEuclideanLin beta - f‖ ≤ ‖A.toEuclideanLin beta' - f‖) ∧
      ∀ beta' : EuclideanSpace ℝ (Fin n),
        (C.toEuclideanLin beta' = g ∧
          ∀ beta'' : EuclideanSpace ℝ (Fin n),
            C.toEuclideanLin beta'' = g →
              ‖A.toEuclideanLin beta' - f‖ ≤ ‖A.toEuclideanLin beta'' - f‖) →
          ‖beta‖ ≤ ‖beta'‖ := by
  refine ⟨svd.solveConstrained A f g,
    ⟨svd.solveConstrained_isMin A f hg,
      fun beta' hbeta' ↦ svd.solveConstrained_norm_le A f hg hbeta'⟩,
    fun beta ⟨hbeta, hmin⟩ ↦ ?_⟩
  exact svd.eq_solveConstrained_of_isMin_norm_le A f hg hbeta
    (hmin (svd.solveConstrained A f g) (svd.solveConstrained_isMin A f hg))

/-- When `ker A ⊓ ker C = ⊥`, `(svd.reducedMatrix A).toEuclideanLin` is injective. -/
theorem injective_reducedMatrix_of_ker_disjoint (svd : MatrixSvd C)
    {A : Matrix (Fin p) (Fin n) ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥) :
    Function.Injective (svd.reducedMatrix A).toEuclideanLin := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hv : svd.vNull.toEuclideanLin z ∈
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, toEuclideanLin_mul_apply]
      exact hz
    · rw [← svd.range_vNull_eq_ker]
      exact ⟨z, rfl⟩
  rw [hker, Submodule.mem_bot] at hv
  exact svd.vNull_injective (hv.trans (map_zero svd.vNull.toEuclideanLin).symm)

/-- When `ker A ⊓ ker C = ⊥` and `g ∈ LinearMap.range C.toEuclideanLin`, every constrained
minimizer equals `svd.solveConstrained A f g`. -/
theorem eq_solveConstrained_of_ker_disjoint (svd : MatrixSvd C)
    {A : Matrix (Fin p) (Fin n) ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) {beta : EuclideanSpace ℝ (Fin n)}
    (hbeta : C.toEuclideanLin beta = g ∧
      ∀ beta' : EuclideanSpace ℝ (Fin n),
        C.toEuclideanLin beta' = g →
          ‖A.toEuclideanLin beta - f‖ ≤ ‖A.toEuclideanLin beta' - f‖) :
    beta = svd.solveConstrained A f g := by
  obtain ⟨z, rfl, hz⟩ := (svd.isConstrainedMinimizer_iff A f hg beta).mp hbeta
  have hinj := svd.injective_reducedMatrix_of_ker_disjoint hker
  have hz_eq : z = (svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g) := by
    apply hinj
    rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hz, toEuclideanLin_mul_apply]
  rw [solveConstrained_def, hz_eq]

/-- Whenever `LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥` and
`g ∈ LinearMap.range C.toEuclideanLin`, `svd.solveConstrained A f g` is the unique constrained
minimizer without norm tie-breaking. -/
theorem existsUnique_constrainedMinimizer_of_ker_disjoint (svd : MatrixSvd C)
    {A : Matrix (Fin p) (Fin n) ℝ}
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) :
    ∃! beta : EuclideanSpace ℝ (Fin n),
      C.toEuclideanLin beta = g ∧
        ∀ beta' : EuclideanSpace ℝ (Fin n),
          C.toEuclideanLin beta' = g →
            ‖A.toEuclideanLin beta - f‖ ≤ ‖A.toEuclideanLin beta' - f‖ :=
  ⟨svd.solveConstrained A f g, svd.solveConstrained_isMin A f hg,
    fun _ hbeta ↦ svd.eq_solveConstrained_of_ker_disjoint hker f hg hbeta⟩

/-- Null-space projected pseudoinverse factorization:
`(A * C.nullSpaceProj).pinv = svd.vNull * (svd.reducedMatrix A).pinv`. -/
theorem pinv_mul_nullSpaceProj_eq (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ) :
    (A * C.nullSpaceProj).pinv = svd.vNull * (svd.reducedMatrix A).pinv := by
  let M := svd.reducedMatrix A
  have hAC : A * C.nullSpaceProj = M * svd.vNullᵀ := by
    rw [svd.nullSpaceProj_eq, ← Matrix.mul_assoc]
    rfl
  rw [hAC]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (M * svd.vNullᵀ) * (svd.vNull * M.pinv) * (M * svd.vNullᵀ)
        = M * (svd.vNullᵀ * svd.vNull) * M.pinv * M * svd.vNullᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (M * M.pinv * M) * svd.vNullᵀ := by
            rw [svd.vNull_orth, Matrix.mul_one]
      _ = M * svd.vNullᵀ := by rw [Matrix.mul_pinv_mul_self]
  · calc (svd.vNull * M.pinv) * (M * svd.vNullᵀ) * (svd.vNull * M.pinv)
        = svd.vNull * M.pinv * M * (svd.vNullᵀ * svd.vNull) * M.pinv := by
            simp only [Matrix.mul_assoc]
      _ = svd.vNull * (M.pinv * M * M.pinv) := by
            rw [svd.vNull_orth, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = svd.vNull * M.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have hprod : (M * svd.vNullᵀ) * (svd.vNull * M.pinv) = M * M.pinv := by
      calc (M * svd.vNullᵀ) * (svd.vNull * M.pinv)
          = M * (svd.vNullᵀ * svd.vNull) * M.pinv := by simp only [Matrix.mul_assoc]
        _ = M * M.pinv := by rw [svd.vNull_orth, Matrix.mul_one]
    rw [hprod]
    exact Matrix.isHermitian_mul_pinv M
  · change (svd.vNull * M.pinv * (M * svd.vNullᵀ))ᴴ = svd.vNull * M.pinv * (M * svd.vNullᵀ)
    have hprod : svd.vNull * M.pinv * (M * svd.vNullᵀ) =
        svd.vNull * (M.pinv * M) * svd.vNullᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hHerm : (M.pinv * M)ᵀ = M.pinv * M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.isHermitian_pinv_mul M).eq
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hHerm]
    simp only [Matrix.mul_assoc]

/-- Unconditional block-elimination pseudoinverse formula for `svd.solveConstrained`. -/
theorem solveConstrained_eq_pinv (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m)) :
    svd.solveConstrained A f g =
      C.pinv.toEuclideanLin g +
        (A * C.nullSpaceProj).pinv.toEuclideanLin
          (f - A.toEuclideanLin (C.pinv.toEuclideanLin g)) := by
  rw [solveConstrained_def, reconstruct_def, svd.vActive_reducedUnknown_eq_pinv]
  have hrhs : svd.reducedRhs A f g = f - A.toEuclideanLin (C.pinv.toEuclideanLin g) := by
    rw [reducedRhs_def, ← svd.vActive_reducedUnknown_eq_pinv, toEuclideanLin_mul_apply]
  rw [hrhs, svd.pinv_mul_nullSpaceProj_eq, toEuclideanLin_mul_apply]

/-- When `g ∈ LinearMap.range C.toEuclideanLin`, `svd.solveConstrained A f g` equals the
block-elimination pseudoinverse formula
`C.pinv.toEuclideanLin g + (A * C.nullSpaceProj).pinv.toEuclideanLin (f - A (C.pinv g))`. -/
theorem solveConstrained_eq_pinv_fromRows (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) {g : EuclideanSpace ℝ (Fin m)}
    (hg : g ∈ LinearMap.range C.toEuclideanLin) :
    svd.solveConstrained A f g =
      C.pinv.toEuclideanLin g +
        (A * C.nullSpaceProj).pinv.toEuclideanLin
          (f - A.toEuclideanLin (C.pinv.toEuclideanLin g)) := by
  obtain ⟨beta₀, rfl⟩ := hg
  exact svd.solveConstrained_eq_pinv A f (C.toEuclideanLin beta₀)

/-- When both `C β = g` and `A β = f` are consistent, `svd.solveConstrained A f g` coincides
with `(Matrix.fromRows C A).pinv *ᵥ Sum.elim g.ofLp f.ofLp`. -/
theorem solveConstrained_eq_fromRows_pinv_of_consistent (svd : MatrixSvd C)
    (A : Matrix (Fin p) (Fin n) ℝ) {f : EuclideanSpace ℝ (Fin p)} {g : EuclideanSpace ℝ (Fin m)}
    (hcons : ∃ beta : EuclideanSpace ℝ (Fin n),
      C.toEuclideanLin beta = g ∧ A.toEuclideanLin beta = f) :
    svd.solveConstrained A f g =
      WithLp.toLp 2 ((Matrix.fromRows C A).pinv *ᵥ Sum.elim g.ofLp f.ofLp) := by
  have hcons_vec : ∃ x : Fin n → ℝ, Matrix.fromRows C A *ᵥ x = Sum.elim g.ofLp f.ofLp := by
    obtain ⟨beta, hCg, hAf⟩ := hcons
    refine ⟨beta.ofLp, ?_⟩
    rw [Matrix.fromRows_mulVec]
    have h1 : C *ᵥ beta.ofLp = g.ofLp := congrArg WithLp.ofLp hCg
    have h2 : A *ᵥ beta.ofLp = f.ofLp := congrArg WithLp.ofLp hAf
    rw [h1, h2]
  have hpinv := Matrix.pinv_mulVec_fromRows_of_consistent hcons_vec
  rw [svd.solveConstrained_eq_pinv]
  ext j
  have hj := congrFun hpinv j
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hj.symm

private lemma isUnit_mul_transpose_of_surjective {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : Function.Surjective M.toEuclideanLin) :
    IsUnit (M * (1 : Matrix (Fin n) (Fin n) ℝ) * Mᵀ) := by
  rw [Matrix.mul_one]
  have hinj : Function.Injective M.vecMul := by
    intro v₁ v₂ hv
    have hsub : Mᵀ *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_transpose, Matrix.sub_vecMul, sub_eq_zero]
      exact hv
    let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (v₁ - v₂)
    have hMw : Mᵀ.toEuclideanLin w = 0 := by
      ext j
      exact congrFun hsub j
    obtain ⟨x, hx⟩ := hM w
    have hinner : ⟪w, w⟫_ℝ = 0 := by
      calc ⟪w, w⟫_ℝ
          = ⟪M.toEuclideanLin x, w⟫_ℝ := by rw [hx]
        _ = ⟪x, M.toEuclideanLin.adjoint w⟫_ℝ :=
            (LinearMap.adjoint_inner_right M.toEuclideanLin x w).symm
        _ = ⟪x, Mᵀ.toEuclideanLin w⟫_ℝ := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = 0 := by rw [hMw, inner_zero_right]
    have hw0 : w = 0 := inner_self_eq_zero.mp hinner
    exact sub_eq_zero.mp (congrArg WithLp.ofLp hw0)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mpr hinj

private lemma nullSpaceProj_mulVec_transpose_residual_eq_zero (svd : MatrixSvd C)
    (A : Matrix (Fin p) (Fin n) ℝ) (f : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin m)) :
    let beta := svd.solveConstrained A f g
    C.nullSpaceProj *ᵥ (Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp)) = 0 := by
  intro beta
  set zStar := (svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g)
  have hres : f - A.toEuclideanLin beta =
      svd.reducedRhs A f g - (svd.reducedMatrix A).toEuclideanLin zStar := by
    have h := svd.interior_residual_reconstruct A f g zStar
    rw [← solveConstrained_def] at h
    calc f - A.toEuclideanLin beta
        = -(A.toEuclideanLin beta - f) := by abel
      _ = -((svd.reducedMatrix A).toEuclideanLin zStar - svd.reducedRhs A f g) := by rw [h]
      _ = svd.reducedRhs A f g - (svd.reducedMatrix A).toEuclideanLin zStar := by abel
  have hnorm : (svd.reducedMatrix A)ᵀ.toEuclideanLin (f - A.toEuclideanLin beta) = 0 := by
    rw [hres, map_sub]
    have hls := Matrix.isLeastSquaresSol_iff_normal_eq.mp
      (Matrix.isLeastSquaresSol_pinv (svd.reducedMatrix A) (svd.reducedRhs A f g))
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hls
    rw [toEuclideanLin_mul_apply, hls, sub_self]
  have hproj : C.nullSpaceProj.toEuclideanLin (Aᵀ.toEuclideanLin (f - A.toEuclideanLin beta)) =
      0 := by
    rw [svd.nullSpaceProj_eq, toEuclideanLin_mul_apply, Matrix.mul_assoc, ← Matrix.transpose_mul,
      ← reducedMatrix_def, ← toEuclideanLin_mul_apply, hnorm, map_zero]
  ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hproj
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using hj

/-- Bridge to `Matrix.kkt_mulVec_iff`: when `C` has full row rank
(`Function.Surjective C.toEuclideanLin`), `IsUnit (C * 1 * Cᵀ)` holds and
`beta = svd.solveConstrained A f g` solves the `2 × 2` block KKT saddle-point system with unit
primal metric `W = 1`. -/
theorem solveConstrained_kkt (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m))
    (hC : Function.Surjective C.toEuclideanLin) :
    let beta := svd.solveConstrained A f g
    IsUnit (C * (1 : Matrix (Fin n) (Fin n) ℝ) * Cᵀ) ∧
      ∃ lam : Fin m → ℝ,
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) Cᵀ C 0 *ᵥ Sum.elim beta.ofLp lam =
          Sum.elim (beta.ofLp + Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp)) g.ofLp := by
  intro beta
  have hCW : IsUnit (C * (1 : Matrix (Fin n) (Fin n) ℝ) * Cᵀ) :=
    isUnit_mul_transpose_of_surjective hC
  refine ⟨hCW, ?_⟩
  let rhs₁ : Fin n → ℝ := beta.ofLp + Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp)
  let lam : Fin m → ℝ := (C * (1 : Matrix (Fin n) (Fin n) ℝ) * Cᵀ)⁻¹ *ᵥ
    (C *ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ rhs₁) - g.ofLp)
  refine ⟨lam, ?_⟩
  have hkkt := (Matrix.kkt_mulVec_iff (Matrix.PosDef.one (R := ℝ) (n := Fin n)) hCW rhs₁ g.ofLp
    beta.ofLp lam).mpr ?_
  · simpa only [inv_one] using hkkt
  · refine ⟨?_, rfl⟩
    have hinj : Function.Injective C.vecMul :=
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective C).mp
        (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using hCW)
    have hpinv : C.pinv = Cᵀ * (C * (1 : Matrix (Fin n) (Fin n) ℝ) * Cᵀ)⁻¹ := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
        Matrix.pinv_eq_of_vecMul_injective hinj
    have hweighted : Matrix.weightedMinNormSol 1 C g.ofLp = C.pinv *ᵥ g.ofLp := by
      rw [Matrix.weightedMinNormSol_def, Matrix.one_mul, hpinv]
    have hCbeta : C *ᵥ beta.ofLp = g.ofLp := by
      have hmin := (svd.solveConstrained_isMin A f (hC g)).1
      exact congrArg WithLp.ofLp hmin
    have hproj0 := svd.nullSpaceProj_mulVec_transpose_residual_eq_zero A f g
    dsimp only at hproj0
    have hmul_rhs : ((1 : Matrix (Fin n) (Fin n) ℝ) * Cᵀ *
        (C * (1 : Matrix (Fin n) (Fin n) ℝ) * Cᵀ)⁻¹) *ᵥ
        (C *ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ rhs₁)) =
        C.pinv *ᵥ g.ofLp + (C.pinv * C) *ᵥ (Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp)) := by
      rw [Matrix.one_mul, ← hpinv, Matrix.one_mulVec]
      dsimp [rhs₁]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, hCbeta, Matrix.mulVec_mulVec]
    rw [hweighted, hmul_rhs, Matrix.one_mulVec]
    dsimp [rhs₁]
    have hsub : C.pinv *ᵥ g.ofLp + (beta.ofLp + Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp)) -
        (C.pinv *ᵥ g.ofLp + (C.pinv * C) *ᵥ (Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp))) =
        beta.ofLp + C.nullSpaceProj *ᵥ (Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp)) := by
      rw [Matrix.nullSpaceProj_def, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    rw [hsub, hproj0, add_zero]

/-- Classical constrained least-squares KKT saddle-point system: when `C` has full row rank
(`Function.Surjective C.toEuclideanLin`), `beta = svd.solveConstrained A f g` satisfies
`Matrix.fromBlocks (Aᵀ * A) Cᵀ C 0 *ᵥ Sum.elim beta.ofLp lam = Sum.elim (Aᵀ *ᵥ f.ofLp) g.ofLp`.
-/
theorem solveConstrained_kkt_saddle (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin m))
    (hC : Function.Surjective C.toEuclideanLin) :
    let beta := svd.solveConstrained A f g
    ∃ lam : Fin m → ℝ,
      Matrix.fromBlocks (Aᵀ * A) Cᵀ C 0 *ᵥ Sum.elim beta.ofLp lam =
        Sum.elim (Aᵀ *ᵥ f.ofLp) g.ofLp := by
  intro beta
  obtain ⟨_, lam, hkkt⟩ := svd.solveConstrained_kkt A f g hC
  refine ⟨lam, ?_⟩
  rw [Matrix.fromBlocks_mulVec] at hkkt ⊢
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec,
    Matrix.zero_mulVec, add_zero] at hkkt ⊢
  have htop : beta.ofLp + Cᵀ *ᵥ lam = beta.ofLp + Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp) :=
    congrArg (fun v ↦ v ∘ Sum.inl) hkkt
  have hbot : C *ᵥ beta.ofLp = g.ofLp := congrArg (fun v ↦ v ∘ Sum.inr) hkkt
  have htop' : (Aᵀ * A) *ᵥ beta.ofLp + Cᵀ *ᵥ lam = Aᵀ *ᵥ f.ofLp := by
    have hcancel : Cᵀ *ᵥ lam = Aᵀ *ᵥ (f.ofLp - A *ᵥ beta.ofLp) := add_left_cancel htop
    rw [hcancel, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  ext (i | j)
  · exact congrFun htop' i
  · exact congrFun hbot j

end ClosedFormAndKKT

end MatrixSvd

/-! ### 5. Projected Feature Basis Equivalence (`LSE.tex` line 6 & Fig. 1) -/

section ProjectedBasis

/-- Projected hidden-layer basis function `σ̂_k(x) = ∑ j, (V_⊥)_{jk} σ_j(x)` spanning `ker C`. -/
noncomputable def projectedBasisFn {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (k : Fin (L - svd.rank))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin L, svd.vNull j k * elm.basisFn j x

theorem projectedBasisFn_def {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (k : Fin (L - svd.rank)) :
    projectedBasisFn svd elm k = fun x ↦ ∑ j : Fin L, svd.vNull j k * elm.basisFn j x :=
  rfl

@[simp, grind =]
theorem projectedBasisFn_apply {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (k : Fin (L - svd.rank))
    (x : EuclideanSpace ℝ (Fin d)) :
    projectedBasisFn svd elm k x = ∑ j : Fin L, svd.vNull j k * elm.basisFn j x :=
  rfl

/-- `projectedBasisFn svd elm k` is the ELM realization of the `k`-th column of `svd.vNull`. -/
theorem projectedBasisFn_eq_eval {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (k : Fin (L - svd.rank)) :
    projectedBasisFn svd elm k = elm.eval (WithLp.toLp 2 fun j ↦ svd.vNull j k) :=
  rfl

/-- Particular boundary-interpolating function `u_B(x) = elm.eval (V_r * y) x`. -/
noncomputable def particularBoundaryFn {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (g : EuclideanSpace ℝ (Fin N_B))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  elm.eval (svd.vActive.toEuclideanLin (svd.reducedUnknown g)) x

theorem particularBoundaryFn_def {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (g : EuclideanSpace ℝ (Fin N_B)) :
    particularBoundaryFn svd elm g =
      elm.eval (svd.vActive.toEuclideanLin (svd.reducedUnknown g)) :=
  rfl

@[simp, grind =]
theorem particularBoundaryFn_apply {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (g : EuclideanSpace ℝ (Fin N_B))
    (x : EuclideanSpace ℝ (Fin d)) :
    particularBoundaryFn svd elm g x =
      elm.eval (svd.vActive.toEuclideanLin (svd.reducedUnknown g)) x :=
  rfl

/-- `particularBoundaryFn svd elm g` equals `elm.eval (C.pinv.toEuclideanLin g)`. -/
theorem particularBoundaryFn_eq_eval_pinv {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (g : EuclideanSpace ℝ (Fin N_B)) :
    particularBoundaryFn svd elm g = elm.eval (C.pinv.toEuclideanLin g) := by
  rw [particularBoundaryFn_def, svd.vActive_reducedUnknown_eq_pinv]

private lemma linearOp_eval_eq {d L : ℕ}
    (op : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (elm : ElmAnsatz d L) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) :
    op (elm.eval beta) x = ∑ j : Fin L, op (elm.basisFn j) x * beta j := by
  have heval : elm.eval beta = ∑ j : Fin L, beta j • elm.basisFn j := by
    ext y
    simp only [ElmAnsatz.eval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heval, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- For any linear boundary operator `B`, every projected feature basis function `σ̂_k` satisfies
homogeneous boundary conditions at all boundary collocation nodes `ptsB i`. -/
theorem bc_projectedBasisFn_eq_zero {d N_B L : ℕ}
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (elm : ElmAnsatz d L) (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (svd : MatrixSvd (collocBoundaryMatrix B elm ptsB))
    (k : Fin (L - svd.rank)) (i : Fin N_B) :
    B (projectedBasisFn svd elm k) (ptsB i) = 0 := by
  rw [projectedBasisFn_eq_eval, linearOp_eval_eq]
  have hmul : (∑ j : Fin L, B (elm.basisFn j) (ptsB i) * svd.vNull j k) =
      (collocBoundaryMatrix B elm ptsB * svd.vNull) i k := by
    simp [Matrix.mul_apply, collocBoundaryMatrix_apply]
  rw [hmul, svd.mul_vNull_eq_zero, Matrix.zero_apply]

/-- When `g ∈ LinearMap.range (collocBoundaryMatrix B elm ptsB).toEuclideanLin`,
`particularBoundaryFn svd elm g` satisfies `B (particularBoundaryFn svd elm g) (ptsB i) = g i` at
every boundary collocation node. -/
theorem bc_particularBoundaryFn_eq {d N_B L : ℕ}
    (B : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (elm : ElmAnsatz d L) (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (svd : MatrixSvd (collocBoundaryMatrix B elm ptsB))
    {g : EuclideanSpace ℝ (Fin N_B)}
    (hg : g ∈ LinearMap.range (collocBoundaryMatrix B elm ptsB).toEuclideanLin)
    (i : Fin N_B) :
    B (particularBoundaryFn svd elm g) (ptsB i) = g i := by
  rw [particularBoundaryFn_def, linearOp_eval_eq]
  have hcolloc : (∑ j : Fin L, B (elm.basisFn j) (ptsB i) *
      svd.vActive.toEuclideanLin (svd.reducedUnknown g) j) =
      (collocBoundaryMatrix B elm ptsB).toEuclideanLin
        (svd.vActive.toEuclideanLin (svd.reducedUnknown g)) i := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      collocBoundaryMatrix_apply]
  have hrec : (collocBoundaryMatrix B elm ptsB).toEuclideanLin
      (svd.vActive.toEuclideanLin (svd.reducedUnknown g)) = g := by
    have h := (svd.reconstruct_eq_iff_of_mem_range hg (svd.reducedUnknown g) 0).mpr rfl
    rwa [MatrixSvd.reconstruct_def, map_zero, add_zero] at h
  rw [hcolloc, hrec]

/-- The reduced interior collocation matrix `svd.reducedMatrix (collocInteriorMatrix D elm ptsI)`
coincides entrywise with collocating the linear differential operator `D` on the projected feature
basis functions `projectedBasisFn svd elm k`. -/
theorem reducedMatrix_eq_colloc_projectedBasisFn {d N_I N_B L : ℕ}
    (D : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (elm : ElmAnsatz d L) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    {C : Matrix (Fin N_B) (Fin L) ℝ} (svd : MatrixSvd C) :
    svd.reducedMatrix (collocInteriorMatrix D elm ptsI) =
      Matrix.of fun i k ↦ D (projectedBasisFn svd elm k) (ptsI i) := by
  ext i k
  rw [MatrixSvd.reducedMatrix_apply, Matrix.of_apply, projectedBasisFn_eq_eval, linearOp_eval_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [collocInteriorMatrix_apply, mul_comm]

/-- The reduced interior right-hand side `svd.reducedRhs (collocInteriorMatrix D elm ptsI) f g`
coincides with the shifted forcing `f i - D (particularBoundaryFn svd elm g) (ptsI i)`. -/
theorem reducedRhs_eq_colloc_particularBoundaryFn {d N_I N_B L : ℕ}
    (D : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ))
    (elm : ElmAnsatz d L) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    {C : Matrix (Fin N_B) (Fin L) ℝ} (svd : MatrixSvd C)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B)) :
    svd.reducedRhs (collocInteriorMatrix D elm ptsI) f g =
      WithLp.toLp 2 fun i ↦ f i - D (particularBoundaryFn svd elm g) (ptsI i) := by
  ext i
  rw [MatrixSvd.reducedRhs_apply]
  change f.ofLp i - ∑ k : Fin svd.rank,
      (∑ j : Fin L, collocInteriorMatrix D elm ptsI i j * svd.vActive j k) *
        svd.reducedUnknown g k =
    f i - D (particularBoundaryFn svd elm g) (ptsI i)
  rw [particularBoundaryFn_def, linearOp_eval_eq]
  simp only [collocInteriorMatrix_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Exact ansatz decomposition `ũ(x) = u_B(x) + ∑ k, z_k σ̂_k(x)` for any `z`. -/
theorem eval_reconstruct_eq_add_projected {d N_B L : ℕ} {C : Matrix (Fin N_B) (Fin L) ℝ}
    (svd : MatrixSvd C) (elm : ElmAnsatz d L) (g : EuclideanSpace ℝ (Fin N_B))
    (z : EuclideanSpace ℝ (Fin (L - svd.rank))) (x : EuclideanSpace ℝ (Fin d)) :
    elm.eval (svd.reconstruct (svd.reducedUnknown g) z) x =
      particularBoundaryFn svd elm g x +
        ∑ k : Fin (L - svd.rank), z k * projectedBasisFn svd elm k x := by
  simp only [ElmAnsatz.eval_apply, MatrixSvd.reconstruct_apply, particularBoundaryFn_apply,
    projectedBasisFn_apply]
  have h1 : (∑ j : Fin L, ((∑ k : Fin svd.rank, svd.vActive j k * svd.reducedUnknown g k) +
      ∑ k : Fin (L - svd.rank), svd.vNull j k * z k) * elm.basisFn j x) =
      (∑ j : Fin L, (∑ k : Fin svd.rank, svd.vActive j k * svd.reducedUnknown g k) *
        elm.basisFn j x) +
      ∑ j : Fin L, (∑ k : Fin (L - svd.rank), svd.vNull j k * z k) * elm.basisFn j x := by
    simp only [add_mul, Finset.sum_add_distrib]
  have h2 : (∑ j : Fin L, (∑ k : Fin svd.rank, svd.vActive j k * svd.reducedUnknown g k) *
      elm.basisFn j x) =
      ∑ j : Fin L, svd.vActive.toEuclideanLin (svd.reducedUnknown g) j * elm.basisFn j x := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have h3 : (∑ j : Fin L, (∑ k : Fin (L - svd.rank), svd.vNull j k * z k) * elm.basisFn j x) =
      ∑ k : Fin (L - svd.rank), z k * ∑ j : Fin L, svd.vNull j k * elm.basisFn j x := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2, h3]

/-- The closed-form LSE-ELM solution `svd.solveConstrained A f g` realizes as
`u_B(x) + ∑ k, z*_k σ̂_k(x)` where `z*` is the minimum-norm least-squares solution of the
projected collocation system. -/
theorem eval_solveConstrained_eq_add_projected {d N_I N_B L : ℕ}
    {C : Matrix (Fin N_B) (Fin L) ℝ} (svd : MatrixSvd C) (elm : ElmAnsatz d L)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (f : EuclideanSpace ℝ (Fin N_I))
    (g : EuclideanSpace ℝ (Fin N_B)) (x : EuclideanSpace ℝ (Fin d)) :
    let zStar := (svd.reducedMatrix A).pinv.toEuclideanLin (svd.reducedRhs A f g)
    elm.eval (svd.solveConstrained A f g) x =
      particularBoundaryFn svd elm g x +
        ∑ k : Fin (L - svd.rank), zStar k * projectedBasisFn svd elm k x := by
  intro zStar
  rw [MatrixSvd.solveConstrained_def]
  exact eval_reconstruct_eq_add_projected svd elm g zStar x

end ProjectedBasis

/-! ### 6. Spectral Conditioning Improvement (`confronti.tex`) -/

namespace MatrixSvd

section SpectralConditioning

variable {m n p : ℕ} {C : Matrix (Fin m) (Fin n) ℝ}

/-- The reduced matrix `svd.reducedMatrix A` has the exact same singular values as
`A * C.nullSpaceProj`. -/
theorem singularValues_reducedMatrix_eq (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ) :
    (svd.reducedMatrix A).toEuclideanLin.singularValues =
      (A * C.nullSpaceProj).toEuclideanLin.singularValues := by
  have hAC : A * C.nullSpaceProj = svd.reducedMatrix A * svd.vNullᵀ := by
    rw [svd.nullSpaceProj_eq, ← Matrix.mul_assoc, reducedMatrix_def]
  let W : EuclideanSpace ℝ (Fin (n - svd.rank)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := svd.vNull.toEuclideanLin
      norm_map' := svd.norm_vNull }
  have hadj : LinearMap.adjoint W.toLinearMap = svd.vNullᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  have hcomp : (A * C.nullSpaceProj).toEuclideanLin =
      (svd.reducedMatrix A).toEuclideanLin ∘ₗ LinearMap.adjoint W.toLinearMap := by
    ext z
    rw [hAC, hadj, LinearMap.comp_apply, toEuclideanLin_mul_apply]
  rw [hcomp, LinearMap.singularValues_comp_adjoint_linearIsometry]

/-- Cauchy-type singular-value interlacing for LSE-ELM against the stacked PIELM matrix:
`σ_{i + svd.rank}(fromRows C A) ≤ σ_i(svd.reducedMatrix A) ≤ σ_i(fromRows C A)`. -/
theorem singularValues_reducedMatrix_interlaces (svd : MatrixSvd C)
    (A : Matrix (Fin p) (Fin n) ℝ) (i : ℕ) :
    (Matrix.fromRows C A).toEuclideanLin.singularValues (i + svd.rank) ≤
        (svd.reducedMatrix A).toEuclideanLin.singularValues i ∧
      (svd.reducedMatrix A).toEuclideanLin.singularValues i ≤
        (Matrix.fromRows C A).toEuclideanLin.singularValues i := by
  rw [svd.singularValues_reducedMatrix_eq, svd.rank_eq]
  exact Matrix.singularValues_mul_nullSpaceProj_interlaces C A i

private lemma mul_nullSpaceProj_ne_zero_iff (svd : MatrixSvd C)
    (A : Matrix (Fin p) (Fin n) ℝ) :
    A * C.nullSpaceProj ≠ 0 ↔ svd.reducedMatrix A ≠ 0 := by
  have hAC : A * C.nullSpaceProj = svd.reducedMatrix A * svd.vNullᵀ := by
    rw [svd.nullSpaceProj_eq, ← Matrix.mul_assoc, reducedMatrix_def]
  have hred : svd.reducedMatrix A = (A * C.nullSpaceProj) * svd.vNull := by
    rw [hAC, Matrix.mul_assoc, svd.vNull_orth, Matrix.mul_one]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hred, h, Matrix.zero_mul]
  · rw [hAC, h, Matrix.zero_mul]

private lemma rank_reducedMatrix_eq (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ) :
    (svd.reducedMatrix A).rank = (A * C.nullSpaceProj).rank := by
  have hAC : A * C.nullSpaceProj = svd.reducedMatrix A * svd.vNullᵀ := by
    rw [svd.nullSpaceProj_eq, ← Matrix.mul_assoc, reducedMatrix_def]
  have hred : svd.reducedMatrix A = (A * C.nullSpaceProj) * svd.vNull := by
    rw [hAC, Matrix.mul_assoc, svd.vNull_orth, Matrix.mul_one]
  exact le_antisymm (hred ▸ Matrix.rank_mul_le_left _ _) (hAC ▸ Matrix.rank_mul_le_left _ _)

/-- The smallest positive singular value of `svd.reducedMatrix A` equals that of
`A * C.nullSpaceProj`. -/
theorem minPosSingularValue_reducedMatrix_eq (svd : MatrixSvd C)
    (A : Matrix (Fin p) (Fin n) ℝ) :
    (svd.reducedMatrix A).minPosSingularValue = (A * C.nullSpaceProj).minPosSingularValue := by
  rw [Matrix.minPosSingularValue_def, Matrix.minPosSingularValue_def,
    svd.rank_reducedMatrix_eq, svd.singularValues_reducedMatrix_eq]

/-- Whenever `svd.reducedMatrix A ≠ 0`, `(Matrix.fromRows C A).minPosSingularValue ≤
(svd.reducedMatrix A).minPosSingularValue`. -/
theorem minPosSingularValue_fromRows_le_reducedMatrix (svd : MatrixSvd C)
    (A : Matrix (Fin p) (Fin n) ℝ) (hA : svd.reducedMatrix A ≠ 0) :
    (Matrix.fromRows C A).minPosSingularValue ≤ (svd.reducedMatrix A).minPosSingularValue := by
  rw [svd.minPosSingularValue_reducedMatrix_eq]
  exact Matrix.minPosSingularValue_fromRows_le_mul_nullSpaceProj C A
    ((svd.mul_nullSpaceProj_ne_zero_iff A).mpr hA)

open scoped Matrix.Norms.L2Operator in
/-- The Euclidean operator norm of `svd.reducedMatrix A` equals that of `A * C.nullSpaceProj`. -/
theorem l2_opNorm_reducedMatrix_eq (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ) :
    ‖svd.reducedMatrix A‖ = ‖A * C.nullSpaceProj‖ := by
  rw [Matrix.l2_opNorm_eq_singularValues_zero, Matrix.l2_opNorm_eq_singularValues_zero,
    svd.singularValues_reducedMatrix_eq]

open scoped Matrix.Norms.L2Operator in
/-- Subspace elimination does not increase the Euclidean spectral operator norm:
`‖svd.reducedMatrix A‖ ≤ ‖Matrix.fromRows C A‖`. -/
theorem l2_opNorm_reducedMatrix_le (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ) :
    ‖svd.reducedMatrix A‖ ≤ ‖Matrix.fromRows C A‖ := by
  rw [svd.l2_opNorm_reducedMatrix_eq]
  exact Matrix.l2_opNorm_mul_nullSpaceProj_le C A

open scoped Matrix.Norms.L2Operator in
/-- **Spectral conditioning improvement**: whenever `svd.reducedMatrix A ≠ 0`, the Euclidean
spectral condition number of the reduced LSE-ELM matrix `svd.reducedMatrix A` is at most that of
the stacked PIELM matrix `Matrix.fromRows C A`. -/
theorem cond_reducedMatrix_le (svd : MatrixSvd C) (A : Matrix (Fin p) (Fin n) ℝ)
    (hA : svd.reducedMatrix A ≠ 0) :
    ‖svd.reducedMatrix A‖ / (svd.reducedMatrix A).minPosSingularValue ≤
      ‖Matrix.fromRows C A‖ / (Matrix.fromRows C A).minPosSingularValue := by
  rw [svd.l2_opNorm_reducedMatrix_eq, svd.minPosSingularValue_reducedMatrix_eq]
  exact Matrix.l2_opNorm_div_minPosSingularValue_mul_nullSpaceProj_le C A
    ((svd.mul_nullSpaceProj_ne_zero_iff A).mpr hA)

end SpectralConditioning

/-! ### 7. Nonlinear Gauss–Newton Chain Rule and Feasible Update Invariance -/

section NonlinearGaussNewton

variable {m n p : ℕ} {C : Matrix (Fin m) (Fin n) ℝ}

/-- **Nonlinear Gauss–Newton chain rule**: if `R : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin p)` has Fréchet derivative `J` at `svd.reconstruct y z`, then
`z' ↦ R (svd.reconstruct y z')` has Fréchet derivative
`J ∘L svd.vNull.toEuclideanLin.toContinuousLinearMap` at `z`. -/
theorem hasFDerivAt_reducedResidual (svd : MatrixSvd C)
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {y : EuclideanSpace ℝ (Fin svd.rank)} {z : EuclideanSpace ℝ (Fin (n - svd.rank))}
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hR : HasFDerivAt R J (svd.reconstruct y z)) :
    HasFDerivAt (fun z' ↦ R (svd.reconstruct y z'))
      (J.comp svd.vNull.toEuclideanLin.toContinuousLinearMap) z := by
  have hinner : HasFDerivAt (fun z' ↦ svd.reconstruct y z')
      svd.vNull.toEuclideanLin.toContinuousLinearMap z :=
    svd.vNull.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.const_add
      (svd.vActive.toEuclideanLin y)
  exact hR.comp z hinner

/-- Matrix-Jacobian form of the nonlinear Gauss–Newton chain rule: if `R` has Jacobian matrix
`J_mat` at `svd.reconstruct y z`, then `z' ↦ R (svd.reconstruct y z')` has Jacobian matrix
`J_mat * svd.vNull` (with entry `(i, k)` equal to `∑ j, J_mat i j * svd.vNull j k`). -/
theorem hasFDerivAt_reducedResidual_matrix (svd : MatrixSvd C)
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)}
    {y : EuclideanSpace ℝ (Fin svd.rank)} {z : EuclideanSpace ℝ (Fin (n - svd.rank))}
    {J_mat : Matrix (Fin p) (Fin n) ℝ}
    (hR : HasFDerivAt R J_mat.toEuclideanLin.toContinuousLinearMap (svd.reconstruct y z)) :
    HasFDerivAt (fun z' ↦ R (svd.reconstruct y z'))
      (J_mat * svd.vNull).toEuclideanLin.toContinuousLinearMap z ∧
      ∀ i k, (J_mat * svd.vNull) i k = ∑ j : Fin n, J_mat i j * svd.vNull j k := by
  refine ⟨?_, fun i k ↦ by simp [Matrix.mul_apply]⟩
  have hcomp : J_mat.toEuclideanLin.toContinuousLinearMap.comp
      svd.vNull.toEuclideanLin.toContinuousLinearMap =
      (J_mat * svd.vNull).toEuclideanLin.toContinuousLinearMap := by
    ext dz i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [← hcomp]
  exact svd.hasFDerivAt_reducedResidual hR

/-- Adding a null-space update `svd.vNull.toEuclideanLin dz` to `svd.reconstruct y z` updates `z`
to `z + dz` while leaving `y` unchanged. -/
theorem reconstruct_add_vNull (svd : MatrixSvd C) (y : EuclideanSpace ℝ (Fin svd.rank))
    (z dz : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    svd.reconstruct y z + svd.vNull.toEuclideanLin dz = svd.reconstruct y (z + dz) := by
  rw [reconstruct_def, reconstruct_def, map_add, add_assoc]

/-- **Feasible update invariance**: adding any null-space step `δβ = svd.vNull.toEuclideanLin dz`
preserves `C.toEuclideanLin β`. -/
theorem feasible_update_invariant (svd : MatrixSvd C) (beta : EuclideanSpace ℝ (Fin n))
    (dz : EuclideanSpace ℝ (Fin (n - svd.rank))) :
    C.toEuclideanLin (beta + svd.vNull.toEuclideanLin dz) = C.toEuclideanLin beta := by
  rw [map_add, toEuclideanLin_mul_apply, svd.mul_vNull_eq_zero, map_zero,
    LinearMap.zero_apply, add_zero]

end NonlinearGaussNewton

end MatrixSvd

/-! ### 8. Compiled Source Erratum Counterexample (`LSE.tex` line 75) -/

section ErratumCounterexample

private lemma erratum_C_pinv :
    (Matrix.of ![![(1 : ℝ), 0]]).pinv = Matrix.of ![![(1 : ℝ)], ![0]] := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j <;> simp [Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma erratum_A_nullSpaceProj :
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![0, 1]]
    A * C.nullSpaceProj = Matrix.of ![![(0 : ℝ), 1], ![0, 1]] := by
  intro C A
  rw [Matrix.nullSpaceProj_def, show C = Matrix.of ![![(1 : ℝ), 0]] from rfl, erratum_C_pinv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]

private lemma erratum_A_nullSpaceProj_pinv :
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![0, 1]]
    (A * C.nullSpaceProj).pinv = Matrix.of ![![(0 : ℝ), 0], ![1 / 2, 1 / 2]] := by
  intro C A
  rw [erratum_A_nullSpaceProj]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **Compiled source erratum counterexample (`LSE.tex` line 75)**:
Even when `N_I = L = 2` makes `f - V_r y` dimensionally conformant, omitting the factor `A` in
`f - A * V_r * y` produces a strictly suboptimal feasible candidate: for `C = ![![1, 0]]`,
`A = ![![3, 1], ![0, 1]]`, `f = 0`, and `g = ![1]`, the true constrained minimizer
`β* = ![1, -3/2]` satisfies `‖A β* - f‖^2 = 9/2`, whereas using `f - V_r y` yields
`β_err = ![1, -1/2]` with `‖A β_err - f‖^2 = 13/2 > 9/2` for every `svd : MatrixSvd C`. -/
theorem erratum_lse_missing_matrix_counterexample :
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 1], ![0, 1]]
    let f : EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ∀ svd : MatrixSvd C,
      let y := svd.reducedUnknown g
      let betaStar := svd.solveConstrained A f g
      let zErr := (svd.reducedMatrix A).pinv.toEuclideanLin (f - svd.vActive.toEuclideanLin y)
      let betaErr := svd.reconstruct y zErr
      C.toEuclideanLin betaStar = g ∧
        C.toEuclideanLin betaErr = g ∧
        betaStar = WithLp.toLp 2 ![1, -3 / 2] ∧
        betaErr = WithLp.toLp 2 ![1, -1 / 2] ∧
        ‖A.toEuclideanLin betaStar - f‖ ^ 2 = 9 / 2 ∧
        ‖A.toEuclideanLin betaErr - f‖ ^ 2 = 13 / 2 ∧
        ‖A.toEuclideanLin betaStar - f‖ < ‖A.toEuclideanLin betaErr - f‖ := by
  intro C A f g svd y betaStar zErr betaErr
  have hbetaStar : betaStar = WithLp.toLp 2 ![1, -3 / 2] := by
    dsimp [betaStar]
    rw [svd.solveConstrained_eq_pinv, erratum_A_nullSpaceProj_pinv, erratum_C_pinv]
    ext i
    fin_cases i
    · simp [A, f, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    · simp [A, f, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num
  have hbetaErr : betaErr = WithLp.toLp 2 ![1, -1 / 2] := by
    have h1 : svd.vActive.toEuclideanLin y = C.pinv.toEuclideanLin g :=
      svd.vActive_reducedUnknown_eq_pinv g
    have h2 : svd.vNull.toEuclideanLin zErr =
        (A * C.nullSpaceProj).pinv.toEuclideanLin (f - C.pinv.toEuclideanLin g) := by
      dsimp [zErr]
      rw [h1, svd.pinv_mul_nullSpaceProj_eq, MatrixSvd.toEuclideanLin_mul_apply]
    dsimp [betaErr]
    rw [MatrixSvd.reconstruct_def, h1, h2, erratum_A_nullSpaceProj_pinv, erratum_C_pinv]
    ext i
    fin_cases i
    · simp [f, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
    · simp [f, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num
  have hCstar : C.toEuclideanLin betaStar = g := by
    rw [hbetaStar]
    ext i
    fin_cases i
    simp [C, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hCerr : C.toEuclideanLin betaErr = g := by
    rw [hbetaErr]
    ext i
    fin_cases i
    simp [C, g, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hnormStar : ‖A.toEuclideanLin betaStar - f‖ ^ 2 = 9 / 2 := by
    rw [hbetaStar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, f, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    norm_num
  have hnormErr : ‖A.toEuclideanLin betaErr - f‖ ^ 2 = 13 / 2 := by
    rw [hbetaErr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, f, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    norm_num
  have hlt : ‖A.toEuclideanLin betaStar - f‖ < ‖A.toEuclideanLin betaErr - f‖ := by
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnormStar, hnormErr]
    norm_num
  exact ⟨hCstar, hCerr, hbetaStar, hbetaErr, hnormStar, hnormErr, hlt⟩

/-- Existential form of the `LSE.tex` line 75 erratum counterexample, witnessing non-vacuity via
`exists_matrixSvd`. -/
theorem exists_erratum_lse_missing_matrix_counterexample :
    ∃ (C : Matrix (Fin 1) (Fin 2) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 1)) (svd : MatrixSvd C),
      let y := svd.reducedUnknown g
      let betaStar := svd.solveConstrained A f g
      let zErr := (svd.reducedMatrix A).pinv.toEuclideanLin (f - svd.vActive.toEuclideanLin y)
      let betaErr := svd.reconstruct y zErr
      C.toEuclideanLin betaStar = g ∧
        C.toEuclideanLin betaErr = g ∧
        ‖A.toEuclideanLin betaStar - f‖ < ‖A.toEuclideanLin betaErr - f‖ := by
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0]]
  obtain ⟨svd⟩ := exists_matrixSvd C
  have h := erratum_lse_missing_matrix_counterexample svd
  exact ⟨C, _, _, _, svd, h.1, h.2.1, h.2.2.2.2.2.2⟩

end ErratumCounterexample

end Papers.arxiv_2503_19185
