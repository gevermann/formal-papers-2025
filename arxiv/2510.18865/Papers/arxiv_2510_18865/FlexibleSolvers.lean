module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Silvia Gazzola, "New
   flexible and inexact Golub-Kahan algorithms for inverse problems", arXiv:2510.18865 (v1),
   https://arxiv.org/abs/2510.18865. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2510_18865.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Flexible APD, ADP, and PAD Krylov Solvers and Functional Inexactness Bounds

Formalizes the flexible Krylov solver framework (APD, ADP, and PAD), iteration-dependent inexact
quadratic functionals, rank and singularity of the aggregated preconditioner, projected optimality
and Eiermann-Ernst characterizations, variational definiteness analysis (with a rational
$2 \times 2$ counterexample to unconditional positive semidefiniteness and convexity), and
functional inexactness bounds from `arXiv:2510.18865v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.18865».weightedQuadFunctional_aggPrecMatrix_eq_symmPart`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_aggPrecMatrix_expand`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_symmPart_aggPrecMatrix_expand`,
  `Papers.«arxiv-2510.18865».restrictedQuadFunctional_symmPart_aggPrecMatrix_expand`.
- `Papers.«arxiv-2510.18865».rank_aggPrecMatrix_le`,
  `Papers.«arxiv-2510.18865».rank_symmPart_aggPrecMatrix_le`,
  `Papers.«arxiv-2510.18865».not_isUnit_symmPart_aggPrecMatrix`,
  `Papers.«arxiv-2510.18865».det_symmPart_aggPrecMatrix_eq_zero`.
- `Papers.«arxiv-2510.18865».IsFlexibleGK2.flexibleSolvers_tfae`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.isMinimalResUpdate_sqrt_iff_isFlexibleProjectedSol`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.isFlexibleProjectedSol_of_forall_le`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.forall_restrictedQuadFunctional_le_iff`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.existsUnique_minimizer_of_posDef`.
- `Papers.«arxiv-2510.18865».pos_inner_symmPart_aggPrecMatrix_of_posDef`,
  `Papers.«arxiv-2510.18865».posDef_compressed_symmPart_aggPrecMatrix_of_drift_lt`,
  `Papers.«arxiv-2510.18865».fgkCex_isFlexibleGK`,
  `Papers.«arxiv-2510.18865».fgkCex_inner_neg`,
  `Papers.«arxiv-2510.18865».fgkCex_not_convexOn`.
- `Papers.«arxiv-2510.18865».IsFlexibleGK2.residual_eq_toEuclideanLin`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.restrictedQuadFunctional_last_eq`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.abs_restrictedQuadFunctional_sub_eq`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.abs_restrictedQuadFunctional_sub_le_sum_abs`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK2.abs_restrictedQuadFunctional_sub_le_opNorm`.

## Source correspondence

- `main_arXive.tex` (`arXiv:2510.18865v1`):
  Subsection `\label{sect: inexact2}`, equations `\label{def:itdep_obj}`,
  `\label{def:xsubspflex}`, `\label{eq:skminbargk}`, `\label{eq: gkbars}`, `\label{eq: NE2}`,
  `\label{eq:res_norm}`, and Table `\label{tab:meth_summary}` (rows 7–8).

## Formalization notes

Even when each $R_i^{-1}$ is diagonal SPD and $U_{k+1}$ has orthonormal columns satisfying
`IsFlexibleGK1` and `IsFlexibleGK2`, $\bar{R}_{k+1}^{(S)}$ need not be positive semidefinite on
$\mathcal{R}(U_{k+1})$ and $\bar{g}^{(k)}$ need not be convex (`fgkCex_inner_neg`,
`fgkCex_not_convexOn`); variational minimization and square-root residual characterizations are
proved under explicit positive semidefiniteness or small-drift hypotheses. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_18865

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

section Helpers
variable {I J K : Type*} [Fintype J] [DecidableEq J]

private lemma toEuclideanLin_mul_apply [Fintype K] [DecidableEq K] (A : Matrix I J ℝ)
    (B : Matrix J K ℝ) (v : EuclideanSpace ℝ K) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
private lemma toEuclideanLin_smul_apply (c : ℝ) (A : Matrix I J ℝ) (v : EuclideanSpace ℝ J) :
    (c • A).toEuclideanLin v = c • A.toEuclideanLin v := by rw [map_smul, LinearMap.smul_apply]
private lemma toEuclideanLin_sub_apply (A B : Matrix I J ℝ) (v : EuclideanSpace ℝ J) :
    (A - B).toEuclideanLin v = A.toEuclideanLin v - B.toEuclideanLin v := by
  rw [map_sub, LinearMap.sub_apply]
private lemma inner_toEuclideanLin_left [Fintype I] [DecidableEq I] (B : Matrix I J ℝ)
    (u : EuclideanSpace ℝ I) (v : EuclideanSpace ℝ J) :
    ⟪u, B.toEuclideanLin v⟫_ℝ = ⟪Bᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [toEuclideanLin, toLpLin_apply, dotProduct_mulVec, vecMul_transpose]
private lemma inner_eq_dotProduct_mulVec (M : Matrix J J ℝ) (u : EuclideanSpace ℝ J) :
    ⟪u, M.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
private lemma toEuclideanLin_eq_sum_colVec (M : Matrix I J ℝ) (c : EuclideanSpace ℝ J) :
    M.toEuclideanLin c = ∑ j : J, c.ofLp j • colVec M j := by
  apply WithLp.ofLp_injective 2; ext i
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, colVec_ofLp_apply, mul_comm]
end Helpers

private lemma inner_colVec_toEuclideanLin {m : Type*} [Fintype m] {k : ℕ}
    {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    (c : EuclideanSpace ℝ (Fin (k + 1))) (i : Fin (k + 1)) :
    ⟪colVec U i, U.toEuclideanLin c⟫_ℝ = c.ofLp i := by
  classical
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hU
  have h1 : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ).toEuclideanLin
      (EuclideanSpace.single i 1) = EuclideanSpace.single i 1 := by
    apply WithLp.ofLp_injective 2; ext j; simp [toEuclideanLin]
  rw [← toEuclideanLin_single_eq_colVec, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply,
    hUtU, h1, EuclideanSpace.inner_eq_star_dotProduct]; simp [EuclideanSpace.single]

private lemma abs_inner_precError_colVec_le {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (Rinv : Fin (k + 1) → Matrix m m ℝ) {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    (u : EuclideanSpace ℝ m) (i : Fin (k + 1)) :
    open scoped Matrix.Norms.L2Operator in
    |⟪u, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ| ≤
      ‖u‖ * ‖precErrorMatrix Rinv i‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    (Matrix.l2_opNorm_mulVec (precErrorMatrix Rinv i) (colVec U i)) (norm_nonneg u)).trans_eq ?_)
  rw [norm_colVec_eq_one_of_isUnitaryCols hU i, mul_one]

/-! ### 1. Iteration-dependent objective functional, rank bounds, and singularity -/

section ObjectiveExpansions
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ}
  (A : Matrix m n ℝ) (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)
  (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n)

/-- Evaluating `weightedQuadFunctional` with `aggPrecMatrix Rinv U` agrees with `symmPart`. -/
theorem weightedQuadFunctional_aggPrecMatrix_eq_symmPart :
    weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ x =
      weightedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ x :=
  (weightedQuadFunctional_symmPart A (aggPrecMatrix Rinv U) r₀ x).symm

private lemma weightedQuadFunctional_expand_aux (W : Matrix m m ℝ) :
    weightedQuadFunctional A W r₀ x = (1 / 2 : ℝ) * (⟪x, (Aᵀ * W * A).toEuclideanLin x⟫_ℝ -
      ⟪x, (Aᵀ * W).toEuclideanLin r₀⟫_ℝ - ⟪x, (Aᵀ * Wᵀ).toEuclideanLin r₀⟫_ℝ +
      ⟪r₀, W.toEuclideanLin r₀⟫_ℝ) := by
  rw [weightedQuadFunctional_apply]; congr 1
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : ⟪A.toEuclideanLin x, W.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Aᵀ * W * A).toEuclideanLin x⟫_ℝ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.inner_toEuclideanLin_toEuclideanLin A W x
  have h2 : ⟪A.toEuclideanLin x, W.toEuclideanLin r₀⟫_ℝ = ⟪x, (Aᵀ * W).toEuclideanLin r₀⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm, ← toEuclideanLin_mul_apply]
  have h3 : ⟪r₀, W.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Aᵀ * Wᵀ).toEuclideanLin r₀⟫_ℝ := by
    rw [← toEuclideanLin_mul_apply W A, inner_toEuclideanLin_left, transpose_mul, real_inner_comm]
  linarith

/-- Asymmetric four-term expansion of the iteration-dependent objective functional. -/
theorem weightedQuadFunctional_aggPrecMatrix_expand :
    weightedQuadFunctional A (aggPrecMatrix Rinv U) r₀ x = (1 / 2 : ℝ) *
      (⟪x, (Aᵀ * aggPrecMatrix Rinv U * A).toEuclideanLin x⟫_ℝ -
        ⟪x, (Aᵀ * aggPrecMatrix Rinv U).toEuclideanLin r₀⟫_ℝ -
        ⟪x, (Aᵀ * (aggPrecMatrix Rinv U)ᵀ).toEuclideanLin r₀⟫_ℝ +
        ⟪r₀, (aggPrecMatrix Rinv U).toEuclideanLin r₀⟫_ℝ) :=
  weightedQuadFunctional_expand_aux A r₀ x (aggPrecMatrix Rinv U)

/-- Symmetric three-term expansion of the iteration-dependent objective functional. -/
theorem weightedQuadFunctional_symmPart_aggPrecMatrix_expand :
    weightedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ x = (1 / 2 : ℝ) *
      (⟪x, (Aᵀ * symmPart (aggPrecMatrix Rinv U) * A).toEuclideanLin x⟫_ℝ -
        2 * ⟪x, (Aᵀ * symmPart (aggPrecMatrix Rinv U)).toEuclideanLin r₀⟫_ℝ +
        ⟪r₀, (symmPart (aggPrecMatrix Rinv U)).toEuclideanLin r₀⟫_ℝ) := by
  rw [weightedQuadFunctional_expand_aux, (isSymm_symmPart (aggPrecMatrix Rinv U)).eq]; ring

/-- Subspace-restricted three-term expansion of `restrictedQuadFunctional`. -/
theorem restrictedQuadFunctional_symmPart_aggPrecMatrix_expand (Vk : Matrix n (Fin k) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ Vk s = (1 / 2 : ℝ) *
      (⟪s, (Vkᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U) * A * Vk).toEuclideanLin s⟫_ℝ -
        2 * ⟪s, (Vkᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U)).toEuclideanLin r₀⟫_ℝ +
        ⟪r₀, (symmPart (aggPrecMatrix Rinv U)).toEuclideanLin r₀⟫_ℝ) := by
  have hComp : restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ Vk s =
      weightedQuadFunctional (A * Vk) (symmPart (aggPrecMatrix Rinv U)) r₀ s := by
    rw [restrictedQuadFunctional_apply, weightedQuadFunctional_apply,
      weightedQuadFunctional_apply, toEuclideanLin_mul_apply]
  rw [hComp, weightedQuadFunctional_symmPart_aggPrecMatrix_expand]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma restrictedQuadFunctional_sub_eq {W : Matrix m m ℝ} (hW : W.IsSymm)
    (Vk : Matrix n (Fin k) ℝ) (s s' : EuclideanSpace ℝ (Fin k)) :
    restrictedQuadFunctional A W r₀ Vk s' - restrictedQuadFunctional A W r₀ Vk s =
      ⟪gradient (restrictedQuadFunctional A W r₀ Vk) s, s' - s⟫_ℝ +
        (1 / 2 : ℝ) * ⟪s' - s, (Vkᵀ * Aᵀ * W * A * Vk).toEuclideanLin (s' - s)⟫_ℝ := by
  let u := A.toEuclideanLin (Vk.toEuclideanLin s) - r₀
  let d := A.toEuclideanLin (Vk.toEuclideanLin (s' - s))
  have hs' : A.toEuclideanLin (Vk.toEuclideanLin s') - r₀ = u + d := by
    dsimp only [u, d]; rw [map_sub, map_sub]; abel
  rw [restrictedQuadFunctional_apply, restrictedQuadFunctional_apply,
    weightedQuadFunctional_apply, weightedQuadFunctional_apply, hs',
    gradient_restrictedQuadFunctional_of_isSymm A hW]
  have hSym : ⟪u, W.toEuclideanLin d⟫_ℝ = ⟪d, W.toEuclideanLin u⟫_ℝ := by
    rw [inner_toEuclideanLin_left, hW.eq, real_inner_comm]
  have hGrad : ⟪(Vkᵀ * Aᵀ * W).toEuclideanLin u, s' - s⟫_ℝ = ⟪d, W.toEuclideanLin u⟫_ℝ := by
    dsimp only [d]; rw [real_inner_comm, inner_toEuclideanLin_left, inner_toEuclideanLin_left,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq, Matrix.mul_assoc]
  have hQuad : ⟪s' - s, (Vkᵀ * Aᵀ * W * A * Vk).toEuclideanLin (s' - s)⟫_ℝ =
      ⟪d, W.toEuclideanLin d⟫_ℝ := by
    have h := (Matrix.inner_toEuclideanLin_toEuclideanLin (A * Vk) W (s' - s)).symm
    rw [toEuclideanLin_mul_apply A Vk, conjTranspose_eq_transpose_of_trivial, transpose_mul] at h
    simpa only [d, Matrix.mul_assoc] using h
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hSym, hGrad, hQuad]; ring
end ObjectiveExpansions

section RankBounds
variable {m : Type*} [Fintype m] {k : ℕ}
  (Rinv : Fin (k + 1) → Matrix m m ℝ) (U : Matrix m (Fin (k + 1)) ℝ)

/-- Outer-product factorization $\bar{R}_{k+1} = Y_{k+1} U_{k+1}^\top$. -/
theorem aggPrecMatrix_eq_precondCols_mul_transpose :
    aggPrecMatrix Rinv U = precondCols Rinv U * Uᵀ := by
  ext r s; rw [aggPrecMatrix_def, Matrix.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, precondCols_apply, Matrix.transpose_apply,
    mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The aggregated preconditioner `aggPrecMatrix Rinv U` has rank at most $k + 1$. -/
theorem rank_aggPrecMatrix_le : (aggPrecMatrix Rinv U).rank ≤ k + 1 :=
  aggPrecMatrix_eq_precondCols_mul_transpose Rinv U ▸ (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (Fintype.card_fin (k + 1)).le)

/-- The symmetrized preconditioner `symmPart (aggPrecMatrix Rinv U)` has rank at most $2k + 2$. -/
theorem rank_symmPart_aggPrecMatrix_le : (symmPart (aggPrecMatrix Rinv U)).rank ≤ 2 * k + 2 := by
  let M := aggPrecMatrix Rinv U
  have hsmul : ((1 / 2 : ℝ) • (M + Mᵀ)).rank ≤ (M + Mᵀ).rank := by
    refine Submodule.finrank_mono ?_; rintro _ ⟨v, rfl⟩; refine ⟨(1 / 2 : ℝ) • v, ?_⟩
    change (M + Mᵀ) *ᵥ ((1 / 2 : ℝ) • v) = ((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ v
    rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  rw [symmPart_def]; change ((1 / 2 : ℝ) • (M + Mᵀ)).rank ≤ 2 * k + 2
  have h1 := hsmul.trans (Matrix.rank_add_le M Mᵀ); rw [Matrix.rank_transpose] at h1
  have h2 : M.rank ≤ k + 1 := rank_aggPrecMatrix_le Rinv U; omega

/-- Whenever $2k + 2 < m$, `symmPart (aggPrecMatrix Rinv U)` is not invertible. -/
theorem not_isUnit_symmPart_aggPrecMatrix [DecidableEq m] (hm : 2 * k + 2 < Fintype.card m) :
    ¬ IsUnit (symmPart (aggPrecMatrix Rinv U)) := fun hUnit ↦ by
  have hEq := Matrix.rank_of_isUnit _ hUnit
  have hLe := rank_symmPart_aggPrecMatrix_le Rinv U; omega

/-- Whenever $2k + 2 < m$, `symmPart (aggPrecMatrix Rinv U)` has zero determinant. -/
theorem det_symmPart_aggPrecMatrix_eq_zero [DecidableEq m] (hm : 2 * k + 2 < Fintype.card m) :
    (symmPart (aggPrecMatrix Rinv U)).det = 0 := by
  simpa [Matrix.isUnit_iff_isUnit_det] using not_isUnit_symmPart_aggPrecMatrix Rinv U hm
end RankBounds

/-! ### 2. APD, ADP, and PAD algebraic equivalence and Eiermann-Ernst projections -/

section Compression
variable {m n : Type*} [Fintype m] [Fintype n] {k : ℕ}
  {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rinv : Fin (k + 1) → Matrix m m ℝ}
  {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
  {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

/-- Under `IsFlexibleGK2`, $U_{k+1}^\top A V_k = M_k$. -/
theorem IsFlexibleGK2.transpose_mul_mul_firstCols (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) :
    Uᵀ * A * V.firstCols = M := by
  obtain ⟨_, hU, _, _, _, hAV, _⟩ := (isFlexibleGK2_def A r₀ Rinv U V M T).mp hFGK
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hU
  rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hUtU, Matrix.one_mul]

/-- Projected Hessian compression for `symmPart (aggPrecMatrix Rinv U)`. -/
theorem IsFlexibleGK2.two_smul_compressed_symmPart_aggPrecMatrix
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) :
    (2 : ℝ) • (V.firstColsᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U) * A * V.firstCols) =
      firstRows T * M + (firstRows T * M)ᵀ := by
  obtain ⟨_, _, hV, _, _, hAV, hAtRU⟩ := (isFlexibleGK2_def A r₀ Rinv U V M T).mp hFGK
  let Rbar := aggPrecMatrix Rinv U
  have hAsymm : V.firstColsᵀ * Aᵀ * Rbar * A * V.firstCols = firstRows T * M := by
    rw [Matrix.mul_assoc _ _ V.firstCols, hAV, show V.firstColsᵀ * Aᵀ * Rbar * (U * M) =
      (V.firstColsᵀ * (Aᵀ * Rbar * U)) * M by simp only [Matrix.mul_assoc], hAtRU,
      firstCols_transpose_mul_eq_firstRows hV T]
  have hTrans : V.firstColsᵀ * Aᵀ * Rbarᵀ * A * V.firstCols = (firstRows T * M)ᵀ := by
    rw [← hAsymm]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [symmPart_def]
  change (2 : ℝ) • (V.firstColsᵀ * Aᵀ * ((1 / 2 : ℝ) • (Rbar + Rbarᵀ)) * A * V.firstCols) = _
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    one_smul, Matrix.mul_add, Matrix.add_mul, hAsymm, hTrans]

/-- Projected right-hand side compression for `symmPart (aggPrecMatrix Rinv U)`. -/
theorem IsFlexibleGK2.two_smul_compressed_rhs_symmPart_aggPrecMatrix [DecidableEq m] [NeZero k]
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm) :
    (2 : ℝ) • (V.firstColsᵀ * Aᵀ * symmPart (aggPrecMatrix Rinv U)).toEuclideanLin r₀ =
      (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 +
        (Mᵀ * (precondCols Rinv U)ᵀ).toEuclideanLin r₀ := by
  have hM := hFGK.transpose_mul_mul_firstCols
  obtain ⟨hr0, _, hV, _, hTri, _, hAtRU⟩ := (isFlexibleGK2_def A r₀ Rinv U V M T).mp hFGK
  let Rbar := aggPrecMatrix Rinv U
  have hSplit : (2 : ℝ) • (V.firstColsᵀ * Aᵀ * symmPart Rbar).toEuclideanLin r₀ =
      (V.firstColsᵀ * Aᵀ * Rbar).toEuclideanLin r₀ +
        (V.firstColsᵀ * Aᵀ * Rbarᵀ).toEuclideanLin r₀ := by
    rw [symmPart_def, Matrix.mul_smul, toEuclideanLin_smul_apply, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, Matrix.mul_add, map_add,
      LinearMap.add_apply]
  have hTerm1 : (V.firstColsᵀ * Aᵀ * Rbar).toEuclideanLin r₀ =
      (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 := by
    conv_lhs => rw [show r₀ = ‖r₀‖ • U.toEuclideanLin (EuclideanSpace.single 0 1) by
      rw [toEuclideanLin_single_eq_colVec, hr0]]
    have hMat : V.firstColsᵀ * Aᵀ * Rbar * U = firstRows T := by
      rw [show V.firstColsᵀ * Aᵀ * Rbar * U = V.firstColsᵀ * (Aᵀ * Rbar * U) by
        simp only [Matrix.mul_assoc], hAtRU, firstCols_transpose_mul_eq_firstRows hV T]
    rw [map_smul, ← toEuclideanLin_mul_apply, hMat, toEuclideanLin_single_eq_colVec]
    apply WithLp.ofLp_injective 2; ext i
    simp only [PiLp.smul_apply, colVec_ofLp_apply, firstRows_apply, smul_eq_mul]
    change ‖r₀‖ * T i.castSucc 0 =
      (‖r₀‖ * T 0 0) * (EuclideanSpace.single (0 : Fin k) (1 : ℝ)).ofLp i
    by_cases hi : i = 0
    · subst hi; simp [EuclideanSpace.single,
        show (0 : Fin k).castSucc = (0 : Fin (k + 1)) from Fin.ext (Fin.val_zero k)]
    · simp [EuclideanSpace.single, hi, show T i.castSucc 0 = 0 from hTri (Fin.lt_def.mpr
        (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext (h.trans (Fin.val_zero k).symm))))]
  rw [hSplit, hTerm1, aggPrecMatrix_transpose hSymm U, ← Matrix.mul_assoc,
    show V.firstColsᵀ * Aᵀ * U = Mᵀ by
      rw [← hM]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]]
end Compression

section EquivalenceAndVariational
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : ℕ} [NeZero k]
  {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rinv : Fin (k + 1) → Matrix m m ℝ}
  {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
  {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

/-- Equivalence between APD/PAD first-order optimality and `IsFlexibleProjectedSol`. -/
theorem IsFlexibleGK2.gradient_restricted_eq_zero_iff_isFlexibleProjectedSol
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm)
    (s : EuclideanSpace ℝ (Fin k)) :
    gradient (restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols) s = 0 ↔
      IsFlexibleProjectedSol r₀ Rinv U M T s := by
  rw [gradient_restrictedQuadFunctional_of_isSymm A (isSymm_symmPart _),
    isFlexibleProjectedSol_def, map_sub, sub_eq_zero, ← toEuclideanLin_mul_apply _ A,
    ← toEuclideanLin_mul_apply _ V.firstCols]
  refine ⟨fun hEq ↦ ?_, fun hSol ↦ smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) ?_⟩
  · have h2 := congr_arg ((2 : ℝ) • ·) hEq
    rwa [← toEuclideanLin_smul_apply, hFGK.two_smul_compressed_symmPart_aggPrecMatrix,
      hFGK.two_smul_compressed_rhs_symmPart_aggPrecMatrix hSymm] at h2
  · dsimp only; rw [← toEuclideanLin_smul_apply, hFGK.two_smul_compressed_symmPart_aggPrecMatrix,
      hFGK.two_smul_compressed_rhs_symmPart_aggPrecMatrix hSymm, hSol]

/-- Equivalence between the ADP Galerkin condition and `IsFlexibleProjectedSol`. -/
theorem IsFlexibleGK2.adp_galerkin_iff_isFlexibleProjectedSol
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm)
    (s : EuclideanSpace ℝ (Fin k)) :
    (∀ z ∈ colRange V.firstCols, ⟪gradient (weightedQuadFunctional A
        (symmPart (aggPrecMatrix Rinv U)) r₀) (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0) ↔
      IsFlexibleProjectedSol r₀ Rinv U M T s := by
  have hW : (symmPart (aggPrecMatrix Rinv U)).IsSymm := isSymm_symmPart _
  rw [orthog_colRange_iff, gradient_weightedQuadFunctional_of_isSymm A hW,
    ← toEuclideanLin_mul_apply V.firstColsᵀ, ← Matrix.mul_assoc,
    ← gradient_restrictedQuadFunctional_of_isSymm A hW,
    hFGK.gradient_restricted_eq_zero_iff_isFlexibleProjectedSol hSymm s]

/-- Four-way equivalence for APD/PAD, ADP Galerkin, projected system, and oblique update. -/
theorem IsFlexibleGK2.flexibleSolvers_tfae (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T)
    (hSymm : ∀ i, (Rinv i).IsSymm) (s : EuclideanSpace ℝ (Fin k)) :
    List.TFAE [gradient (restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀
        V.firstCols) s = 0,
      ∀ z ∈ colRange V.firstCols, ⟪gradient (weightedQuadFunctional A
        (symmPart (aggPrecMatrix Rinv U)) r₀) (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0,
      IsFlexibleProjectedSol r₀ Rinv U M T s,
      IsObliqueResUpdate
        ((colRange V.firstCols).map (Aᵀ * symmPart (aggPrecMatrix Rinv U) * A).toEuclideanLin)
        (colRange V.firstCols) ((Aᵀ * symmPart (aggPrecMatrix Rinv U)).toEuclideanLin r₀)
        ((Aᵀ * symmPart (aggPrecMatrix Rinv U) * A).toEuclideanLin
          (V.firstCols.toEuclideanLin s))] := by
  let W := symmPart (aggPrecMatrix Rinv U)
  have h24 : (∀ z ∈ colRange V.firstCols,
        ⟪gradient (weightedQuadFunctional A W r₀) (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0) ↔
      IsObliqueResUpdate ((colRange V.firstCols).map (Aᵀ * W * A).toEuclideanLin)
        (colRange V.firstCols) ((Aᵀ * W).toEuclideanLin r₀)
        ((Aᵀ * W * A).toEuclideanLin (V.firstCols.toEuclideanLin s)) := by
    rw [isObliqueResUpdate_iff,
      and_iff_right (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨s, rfl⟩))]
    refine forall₂_congr fun z _ ↦ ?_
    rw [gradient_weightedQuadFunctional_of_isSymm A (isSymm_symmPart _), map_sub,
      ← toEuclideanLin_mul_apply (Aᵀ * W) A, show (Aᵀ * W).toEuclideanLin r₀ -
        (Aᵀ * W * A).toEuclideanLin (V.firstCols.toEuclideanLin s) = -((Aᵀ * W * A).toEuclideanLin
          (V.firstCols.toEuclideanLin s) - (Aᵀ * W).toEuclideanLin r₀) by abel,
      inner_neg_left, neg_eq_zero]
  tfae_have 1 ↔ 3 := hFGK.gradient_restricted_eq_zero_iff_isFlexibleProjectedSol hSymm s
  tfae_have 2 ↔ 3 := hFGK.adp_galerkin_iff_isFlexibleProjectedSol hSymm s
  tfae_have 2 ↔ 4 := h24; tfae_finish

/-- Matrix-square-root `IsMinimalResUpdate` characterization under `PosSemidef`. -/
theorem IsFlexibleGK2.isMinimalResUpdate_sqrt_iff_isFlexibleProjectedSol
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hPSD : (symmPart (aggPrecMatrix Rinv U)).PosSemidef) (s : EuclideanSpace ℝ (Fin k)) :
    open scoped MatrixOrder in
    IsMinimalResUpdate ((colRange V.firstCols).map
        (CFC.sqrt (symmPart (aggPrecMatrix Rinv U)) * A).toEuclideanLin)
      ((CFC.sqrt (symmPart (aggPrecMatrix Rinv U))).toEuclideanLin r₀)
      ((CFC.sqrt (symmPart (aggPrecMatrix Rinv U)) * A).toEuclideanLin
        (V.firstCols.toEuclideanLin s)) ↔ IsFlexibleProjectedSol r₀ Rinv U M T s := by
  open scoped MatrixOrder in
  let S := symmPart (aggPrecMatrix Rinv U)
  have hSqrtSymm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
  have hSqrtSq : (CFC.sqrt S)ᵀ * CFC.sqrt S = S := by
    have h := hPSD.sqrt_mul_transpose_sqrt; rw [hSqrtSymm] at h; rw [hSqrtSymm, h]
  have hKey (z : EuclideanSpace ℝ n) : ⟪(CFC.sqrt S).toEuclideanLin r₀ -
        (CFC.sqrt S * A).toEuclideanLin (V.firstCols.toEuclideanLin s),
      (CFC.sqrt S * A).toEuclideanLin z⟫_ℝ = 0 ↔
      ⟪gradient (weightedQuadFunctional A S r₀) (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0 := by
    rw [toEuclideanLin_mul_apply (CFC.sqrt S) A, toEuclideanLin_mul_apply (CFC.sqrt S) A,
      ← map_sub, inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hSqrtSq,
      inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply Aᵀ S,
      gradient_weightedQuadFunctional_of_isSymm A (isSymm_symmPart _),
      show (Aᵀ * S).toEuclideanLin (r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s)) =
        -(Aᵀ * S).toEuclideanLin (A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀) by
        rw [← map_neg]; congr 1; abel, inner_neg_left, neg_eq_zero]
  rw [isMinimalResUpdate_iff_isObliqueResUpdate_self, isObliqueResUpdate_iff,
    and_iff_right (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨s, rfl⟩)),
    ← hFGK.adp_galerkin_iff_isFlexibleProjectedSol hSymm s]
  refine ⟨fun h z hz ↦ (hKey z).mp (h _ (Submodule.mem_map_of_mem hz)), fun h v hv ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hv; exact (hKey z).mpr (h z hz)

/-! ### 3. Variational minimization, subspace definiteness, and rational counterexample -/

/-- Unconditional Fermat stationarity: any global minimizer solves `IsFlexibleProjectedSol`. -/
theorem IsFlexibleGK2.isFlexibleProjectedSol_of_forall_le
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm)
    {s : EuclideanSpace ℝ (Fin k)}
    (hMin : ∀ s', restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s ≤
      restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s') :
    IsFlexibleProjectedSol r₀ Rinv U M T s := by
  rw [← hFGK.gradient_restricted_eq_zero_iff_isFlexibleProjectedSol hSymm s]
  let W := symmPart (aggPrecMatrix Rinv U)
  let g := gradient (restrictedQuadFunctional A W r₀ V.firstCols) s
  let H := V.firstColsᵀ * Aᵀ * W * A * V.firstCols
  by_contra hg; have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hStep (t : ℝ) : 0 ≤ -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪g, H.toEuclideanLin g⟫_ℝ := by
    have hDiff := sub_nonneg.mpr (hMin (s + (-t) • g))
    rw [restrictedQuadFunctional_sub_eq A r₀ (isSymm_symmPart _) V.firstCols s (s + (-t) • g),
      show s + (-t) • g - s = (-t) • g by abel, inner_smul_right, real_inner_self_eq_norm_sq,
      map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hDiff
    change 0 ≤ -t * ‖g‖ ^ 2 + 1 / 2 * (-t * (-t * ⟪g, H.toEuclideanLin g⟫_ℝ)) at hDiff; linarith
  by_cases hH : ⟪g, H.toEuclideanLin g⟫_ℝ ≤ 0
  · linarith [hStep 1]
  · push Not at hH; let t := ‖g‖ ^ 2 / ⟪g, H.toEuclideanLin g⟫_ℝ
    have hCalc : -t * ‖g‖ ^ 2 + (1 / 2 : ℝ) * t ^ 2 * ⟪g, H.toEuclideanLin g⟫_ℝ =
        -(‖g‖ ^ 4 / (2 * ⟪g, H.toEuclideanLin g⟫_ℝ)) := by dsimp [t]; field_simp [hH.ne']; ring
    have hPos : 0 < ‖g‖ ^ 4 / (2 * ⟪g, H.toEuclideanLin g⟫_ℝ) := by positivity
    linarith [hStep t]

/-- Global minimization equivalence under `(firstRows T * M + (firstRows T * M)ᵀ).PosSemidef`. -/
theorem IsFlexibleGK2.forall_restrictedQuadFunctional_le_iff
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hPSD : (firstRows T * M + (firstRows T * M)ᵀ).PosSemidef) (s : EuclideanSpace ℝ (Fin k)) :
    (∀ s', restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s ≤
        restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s') ↔
      IsFlexibleProjectedSol r₀ Rinv U M T s := by
  let W := symmPart (aggPrecMatrix Rinv U)
  refine ⟨hFGK.isFlexibleProjectedSol_of_forall_le hSymm, fun hSol s' ↦ ?_⟩
  have hGrad0 := (hFGK.gradient_restricted_eq_zero_iff_isFlexibleProjectedSol hSymm s).mpr hSol
  suffices 0 ≤ restrictedQuadFunctional A W r₀ V.firstCols s' -
      restrictedQuadFunctional A W r₀ V.firstCols s by linarith
  rw [restrictedQuadFunctional_sub_eq A r₀ (isSymm_symmPart _) V.firstCols s s', hGrad0,
    inner_zero_left, zero_add]
  have hTwo : ⟪s' - s, (firstRows T * M + (firstRows T * M)ᵀ).toEuclideanLin (s' - s)⟫_ℝ =
      2 * ⟪s' - s, (V.firstColsᵀ * Aᵀ * W * A * V.firstCols).toEuclideanLin (s' - s)⟫_ℝ := by
    rw [← hFGK.two_smul_compressed_symmPart_aggPrecMatrix, toEuclideanLin_smul_apply,
      inner_smul_right]
  have hNonneg := hPSD.dotProduct_mulVec_nonneg (s' - s).ofLp
  rw [← inner_eq_dotProduct_mulVec] at hNonneg; linarith

/-- Unique global minimizer under `(firstRows T * M + (firstRows T * M)ᵀ).PosDef`. -/
theorem IsFlexibleGK2.existsUnique_minimizer_of_posDef (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T)
    (hSymm : ∀ i, (Rinv i).IsSymm) (hPD : (firstRows T * M + (firstRows T * M)ᵀ).PosDef) :
    ∃! s : EuclideanSpace ℝ (Fin k), ∀ s',
      restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s ≤
        restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s' := by
  let P := firstRows T * M + (firstRows T * M)ᵀ
  have hInj : Function.Injective P.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hPD.mulVec_injective (congr_arg (WithLp.ofLp (p := 2)) hxy))
  obtain ⟨s, hs⟩ := LinearMap.surjective_of_injective hInj
    ((‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 + (Mᵀ * (precondCols Rinv U)ᵀ).toEuclideanLin r₀)
  refine ⟨s, (hFGK.forall_restrictedQuadFunctional_le_iff hSymm hPD.posSemidef s).mpr
    ((isFlexibleProjectedSol_def ..).mpr hs), fun s' hs' ↦ hInj
      (((isFlexibleProjectedSol_def ..).mp
        (hFGK.isFlexibleProjectedSol_of_forall_le hSymm hs')).trans hs.symm)⟩
end EquivalenceAndVariational

section SubspaceDefiniteness
variable {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}

private lemma inner_aggPrecMatrix_sub_last_of_mem_colRange_aux
    (Rinv : Fin (k + 1) → Matrix m m ℝ) {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    {u : EuclideanSpace ℝ m} (hu : u ∈ colRange U) :
    ⟪u, (aggPrecMatrix Rinv U - Rinv (Fin.last k)).toEuclideanLin u⟫_ℝ = ∑ i : Fin (k + 1),
      ⟪u, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ * ⟪colVec U i, u⟫_ℝ := by
  obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hu
  have hCol : (aggPrecMatrix Rinv U - Rinv (Fin.last k)).toEuclideanLin (U.toEuclideanLin c) =
      ∑ i : Fin (k + 1), c.ofLp i • (precErrorMatrix Rinv i).toEuclideanLin (colVec U i) := by
    rw [toEuclideanLin_sub_apply, ← toEuclideanLin_mul_apply (aggPrecMatrix Rinv U) U,
      aggPrecMatrix_mul_eq_precondCols Rinv hU,
      toEuclideanLin_eq_sum_colVec (precondCols Rinv U) c, toEuclideanLin_eq_sum_colVec U c,
      map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [colVec_precondCols, map_smul, ← smul_sub, ← toEuclideanLin_sub_apply,
        ← precErrorMatrix_def]
  rw [hCol, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_smul_right, inner_colVec_toEuclideanLin hU c i, mul_comm]

/-- Strict positivity on nonzero vectors in `colRange U` under compressed `PosDef`. -/
theorem pos_inner_symmPart_aggPrecMatrix_of_posDef
    {Rinv : Fin (k + 1) → Matrix m m ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
    (hPD : (Uᵀ * symmPart (aggPrecMatrix Rinv U) * U).PosDef)
    {u : EuclideanSpace ℝ m} (hu_mem : u ∈ colRange U) (hu_ne : u ≠ 0) :
    0 < ⟪u, (symmPart (aggPrecMatrix Rinv U)).toEuclideanLin u⟫_ℝ := by
  obtain ⟨c, rfl⟩ := mem_colRange_iff.mp hu_mem
  have hc : c.ofLp ≠ 0 := fun h0 ↦ hu_ne (by simp [WithLp.ofLp_injective 2 h0])
  have hPull : ⟪U.toEuclideanLin c,
        (symmPart (aggPrecMatrix Rinv U)).toEuclideanLin (U.toEuclideanLin c)⟫_ℝ =
      ⟪c, (Uᵀ * symmPart (aggPrecMatrix Rinv U) * U).toEuclideanLin c⟫_ℝ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.inner_toEuclideanLin_toEuclideanLin U (symmPart (aggPrecMatrix Rinv U)) c
  rw [hPull, inner_eq_dotProduct_mulVec]; exact hPD.dotProduct_mulVec_pos hc

/-- Small-drift positive definiteness criterion for `Uᵀ * symmPart (aggPrecMatrix Rinv U) * U`. -/
theorem posDef_compressed_symmPart_aggPrecMatrix_of_drift_lt
    {Rinv : Fin (k + 1) → Matrix m m ℝ} {U : Matrix m (Fin (k + 1)) ℝ} (hU : U.IsUnitaryCols)
    {μ : ℝ} (hCoercive : ∀ u : EuclideanSpace ℝ m,
      μ * ‖u‖ ^ 2 ≤ ⟪u, (Rinv (Fin.last k)).toEuclideanLin u⟫_ℝ)
    (hDrift : (open scoped Matrix.Norms.L2Operator in
      ∑ i : Fin (k + 1), ‖precErrorMatrix Rinv i‖) < μ) :
    (Uᵀ * symmPart (aggPrecMatrix Rinv U) * U).PosDef := by
  open scoped Matrix.Norms.L2Operator in
  let S := symmPart (aggPrecMatrix Rinv U)
  have hHerm : (Uᵀ * S * U).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_mul U (isSymm_symmPart (aggPrecMatrix Rinv U))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  let c : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 x
  have hc_ne : c ≠ 0 := fun hc0 ↦ hx (congr_arg (WithLp.ofLp (p := 2)) hc0)
  let u := U.toEuclideanLin c
  have hUtU : Uᵀ * U = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hU
  have hu_norm : ‖u‖ ^ 2 = ‖c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simpa [u, conjTranspose_eq_transpose_of_trivial, hUtU] using
      Matrix.inner_toEuclideanLin_toEuclideanLin U (1 : Matrix m m ℝ) c
  have hu_pos : 0 < ‖u‖ ^ 2 := hu_norm ▸ sq_pos_of_pos (norm_pos_iff.mpr hc_ne)
  have hQuad : star x ⬝ᵥ ((Uᵀ * S * U) *ᵥ x) = ⟪u, (Rinv (Fin.last k)).toEuclideanLin u⟫_ℝ +
      ∑ i : Fin (k + 1),
        ⟪u, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ * ⟪colVec U i, u⟫_ℝ := by
    have hPull : ⟪c, (Uᵀ * S * U).toEuclideanLin c⟫_ℝ = ⟪u, S.toEuclideanLin u⟫_ℝ := by
      simpa [u, conjTranspose_eq_transpose_of_trivial] using
        (Matrix.inner_toEuclideanLin_toEuclideanLin U S c).symm
    rw [← inner_eq_dotProduct_mulVec (u := c), hPull, inner_symmPart_self,
      ← inner_aggPrecMatrix_sub_last_of_mem_colRange_aux Rinv hU (mem_colRange_iff.mpr ⟨c, rfl⟩),
      toEuclideanLin_sub_apply, inner_sub_right]; ring
  have hErr : |∑ i : Fin (k + 1),
        ⟪u, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ * ⟪colVec U i, u⟫_ℝ| ≤
      (∑ i : Fin (k + 1), ‖precErrorMatrix Rinv i‖) * ‖u‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul]
    have h2 : |⟪colVec U i, u⟫_ℝ| ≤ ‖u‖ := by
      simpa [norm_colVec_eq_one_of_isUnitaryCols hU i] using abs_real_inner_le_norm (colVec U i) u
    exact (mul_le_mul (abs_inner_precError_colVec_le Rinv hU u i) h2 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  linarith [hQuad, hCoercive u, hErr, neg_abs_le (∑ i : Fin (k + 1),
    ⟪u, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ * ⟪colVec U i, u⟫_ℝ),
    mul_lt_mul_of_pos_right hDrift hu_pos]
end SubspaceDefiniteness

section Counterexample
/-- Initial vector $\hat{u} = (3, 4)^\top$ for the rational $2 \times 2$ counterexample. -/
def fgkCexUHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
/-- Orthonormal basis matrix $U_2$ for the rational $2 \times 2$ counterexample. -/
noncomputable def fgkCexU : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
/-- Solution-space basis matrix $V_2 = I_2$ for the rational $2 \times 2$ counterexample. -/
def fgkCexV : Matrix (Fin 2) (Fin 2) ℝ := 1
/-- Stepwise SPD preconditioners $R_0^{-1} = \mathrm{diag}(1, 100)$ and $R_1^{-1} = I_2$. -/
def fgkCexRinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![Matrix.diagonal ![1, 100], 1]
/-- System matrix $A$ for the rational $2 \times 2$ counterexample. -/
noncomputable def fgkCexA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-11 / 5, -400], ![2 / 5, 3]]
/-- Upper Hessenberg matrix $M_1$ for the rational $2 \times 2$ counterexample. -/
def fgkCexM : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-1], ![2]]
/-- Upper triangular matrix $T_2$ for the rational $2 \times 2$ counterexample. -/
noncomputable def fgkCexT : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![767 / 25, 2], ![0, 1609 / 5]]

/-- Both stepwise preconditioners in the rational $2 \times 2$ counterexample are SPD. -/
theorem fgkCex_posDef_rinv (i : Fin 2) : (fgkCexRinv i).PosDef := by
  fin_cases i; exacts [Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num, .one]

/-- The rational $2 \times 2$ data satisfy both `IsFlexibleGK1` and `IsFlexibleGK2`. -/
theorem fgkCex_isFlexibleGK :
    IsFlexibleGK1 fgkCexA fgkCexUHat fgkCexRinv fgkCexU fgkCexV fgkCexM fgkCexT ∧
      IsFlexibleGK2 fgkCexA fgkCexUHat fgkCexRinv fgkCexU fgkCexV fgkCexM fgkCexT := by
  have hNorm : ‖fgkCexUHat‖ = 5 := by
    nlinarith [norm_nonneg fgkCexUHat, show ‖fgkCexUHat‖ ^ 2 = 25 by
      rw [EuclideanSpace.norm_sq_eq]; simp [fgkCexUHat, Fin.sum_univ_two]; norm_num]
  have hu0 : ‖fgkCexUHat‖ • colVec fgkCexU 0 = fgkCexUHat := by
    rw [hNorm]; apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [fgkCexU, fgkCexUHat] <;> norm_num
  have hU : fgkCexU.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fgkCexU, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV : fgkCexV.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; simp [fgkCexV]
  have hHess : fgkCexM.IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]; intro i j _; fin_cases i <;> fin_cases j <;> omega
  have hTri : fgkCexT.BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [fgkCexT]
  have hAV : fgkCexA * fgkCexV.firstCols = fgkCexU * fgkCexM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fgkCexA, fgkCexV, fgkCexU, fgkCexM,
      Matrix.mul_apply, Matrix.firstCols_apply, Matrix.one_apply, Fin.sum_univ_two] <;> norm_num
  have hAtY : fgkCexAᵀ * precondCols fgkCexRinv fgkCexU = fgkCexV * fgkCexT := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fgkCexA, fgkCexRinv, fgkCexU, fgkCexV, fgkCexT,
      precondCols_apply, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hAtRU : fgkCexAᵀ * aggPrecMatrix fgkCexRinv fgkCexU * fgkCexU = fgkCexV * fgkCexT := by
    rw [Matrix.mul_assoc, aggPrecMatrix_mul_eq_precondCols _ hU, hAtY]
  exact ⟨(isFlexibleGK1_def ..).mpr ⟨hu0, hU, hV, hHess, hTri, hAV, hAtY⟩,
    (isFlexibleGK2_def ..).mpr ⟨hu0, hU, hV, hHess, hTri, hAV, hAtRU⟩⟩

/-- Quadratic form at $A v_0 \in \mathcal{R}(U_2)$ is $-667 / 25$, refuting `PosSemidef`. -/
theorem fgkCex_inner_neg :
    let w := fgkCexA.toEuclideanLin (colVec fgkCexV 0)
    w ∈ colRange fgkCexU ∧
      ⟪w, (symmPart (aggPrecMatrix fgkCexRinv fgkCexU)).toEuclideanLin w⟫_ℝ = -667 / 25 ∧
      ¬ (symmPart (aggPrecMatrix fgkCexRinv fgkCexU)).PosSemidef ∧
      ¬ (fgkCexUᵀ * symmPart (aggPrecMatrix fgkCexRinv fgkCexU) * fgkCexU).PosSemidef := by
  intro w
  have hwU : fgkCexU.toEuclideanLin (WithLp.toLp 2 ![-1, 2]) = w := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [w, fgkCexU, fgkCexA, fgkCexV,
      toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hVal : ⟪w, (symmPart (aggPrecMatrix fgkCexRinv fgkCexU)).toEuclideanLin w⟫_ℝ =
      -667 / 25 := by
    rw [inner_symmPart_self, EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i : Fin 2, ((aggPrecMatrix fgkCexRinv fgkCexU) *ᵥ w.ofLp) i * w.ofLp i) = -667 / 25
    simp [w, aggPrecMatrix_eq_precondCols_mul_transpose, precondCols_apply, fgkCexRinv, fgkCexU,
      fgkCexA, fgkCexV, toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨mem_colRange_iff.mpr ⟨WithLp.toLp 2 ![-1, 2], hwU⟩, hVal, fun hPSD ↦ ?_, fun hPSD ↦ ?_⟩
  · have h := hPSD.dotProduct_mulVec_nonneg w.ofLp
    rw [← inner_eq_dotProduct_mulVec, hVal] at h; norm_num at h
  · have h := hPSD.dotProduct_mulVec_nonneg ![-1, 2]
    have hPull : star ![-1, 2] ⬝ᵥ
          ((fgkCexUᵀ * symmPart (aggPrecMatrix fgkCexRinv fgkCexU) * fgkCexU) *ᵥ ![-1, 2]) =
        ⟪w, (symmPart (aggPrecMatrix fgkCexRinv fgkCexU)).toEuclideanLin w⟫_ℝ := by
      rw [← inner_eq_dotProduct_mulVec (u := WithLp.toLp 2 ![-1, 2]), ← hwU]
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.inner_toEuclideanLin_toEuclideanLin fgkCexU
          (symmPart (aggPrecMatrix fgkCexRinv fgkCexU)) (WithLp.toLp 2 ![-1, 2])).symm
    rw [hPull, hVal] at h; norm_num at h

/-- Neither `restrictedQuadFunctional` nor `weightedQuadFunctional` is convex on `fgkCex*`. -/
theorem fgkCex_not_convexOn :
    ¬ ConvexOn ℝ Set.univ (restrictedQuadFunctional fgkCexA
        (symmPart (aggPrecMatrix fgkCexRinv fgkCexU)) fgkCexUHat fgkCexV.firstCols) ∧
      ¬ ConvexOn ℝ Set.univ (weightedQuadFunctional fgkCexA
        (symmPart (aggPrecMatrix fgkCexRinv fgkCexU)) fgkCexUHat) := by
  let W := symmPart (aggPrecMatrix fgkCexRinv fgkCexU)
  have hNotRestr : ¬ ConvexOn ℝ Set.univ
      (restrictedQuadFunctional fgkCexA W fgkCexUHat fgkCexV.firstCols) := by
    intro hConv; let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hx : fgkCexV.firstCols.toEuclideanLin e = colVec fgkCexV 0 := by
      rw [toEuclideanLin_single_eq_colVec]; apply WithLp.ofLp_injective 2; ext i
      simp [Matrix.firstCols_apply]
    have hMid := hConv.2 (Set.mem_univ ((2 : ℝ) • e)) (Set.mem_univ 0)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hHalf : (1 / 2 : ℝ) • ((2 : ℝ) • e) + (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 1)) =
        e := by rw [smul_zero, add_zero, smul_smul]; norm_num
    rw [hHalf, smul_eq_mul, smul_eq_mul, restrictedQuadFunctional_apply,
      restrictedQuadFunctional_apply, restrictedQuadFunctional_apply, map_smul, map_zero, hx,
      weightedQuadFunctional_apply, weightedQuadFunctional_apply,
      weightedQuadFunctional_apply] at hMid
    simp only [map_smul, map_zero, map_neg, inner_neg_left, inner_neg_right, inner_zero_left,
      inner_zero_right, sub_eq_add_neg, map_add, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial] at hMid; linarith [fgkCex_inner_neg.2.1]
  refine ⟨hNotRestr, fun hConv ↦ hNotRestr ?_⟩
  have hComp := hConv.comp_linearMap fgkCexV.firstCols.toEuclideanLin
  have hEq : (weightedQuadFunctional fgkCexA W fgkCexUHat ∘ fgkCexV.firstCols.toEuclideanLin) =
      restrictedQuadFunctional fgkCexA W fgkCexUHat fgkCexV.firstCols := by ext s; simp
  rwa [Set.preimage_univ, hEq] at hComp
end Counterexample

/-! ### 4. Functional inexactness estimates -/

section InexactnessBounds
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {k : ℕ}
  {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rinv : Fin (k + 1) → Matrix m m ℝ}
  {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
  {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

/-- Under `IsFlexibleGK2`, $r_k = U_{k+1} (\|r_0\| e_1 - M_k s) \in \mathcal{R}(U_{k+1})$. -/
theorem IsFlexibleGK2.residual_eq_toEuclideanLin (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s) =
        U.toEuclideanLin (‖r₀‖ • EuclideanSpace.single 0 1 - M.toEuclideanLin s) ∧
      r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s) ∈ colRange U := by
  obtain ⟨hr0, _, _, _, _, hAV, _⟩ := (isFlexibleGK2_def A r₀ Rinv U V M T).mp hFGK
  have hEq : r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s) =
      U.toEuclideanLin (‖r₀‖ • EuclideanSpace.single 0 1 - M.toEuclideanLin s) := by
    rw [map_sub, map_smul, toEuclideanLin_single_eq_colVec, hr0,
      ← toEuclideanLin_mul_apply U M, ← hAV, toEuclideanLin_mul_apply]
  exact ⟨hEq, mem_colRange_iff.mpr ⟨_, hEq.symm⟩⟩

variable [DecidableEq m]

/-- Compressed residual representation of the exact $k$-th iteration restricted functional. -/
theorem IsFlexibleGK2.restrictedQuadFunctional_last_eq (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    restrictedQuadFunctional A (Rinv (Fin.last k)) r₀ V.firstCols s = (1 / 2 : ℝ) *
      ⟪U.toEuclideanLin (M.toEuclideanLin s - ‖r₀‖ • EuclideanSpace.single 0 1),
        (Rinv (Fin.last k)).toEuclideanLin
          (U.toEuclideanLin (M.toEuclideanLin s - ‖r₀‖ • EuclideanSpace.single 0 1))⟫_ℝ := by
  have hSub : A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀ =
      U.toEuclideanLin (M.toEuclideanLin s - ‖r₀‖ • EuclideanSpace.single 0 1) := by
    rw [show A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀ =
      -(r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s)) by abel,
      (hFGK.residual_eq_toEuclideanLin s).1, ← map_neg]; congr 1; abel
  rw [restrictedQuadFunctional_apply, weightedQuadFunctional_apply, hSub]

/-- Exact functional gap between the restricted inexact and exact $k$-th functionals. -/
theorem IsFlexibleGK2.abs_restrictedQuadFunctional_sub_eq (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    let rk := r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s)
    |restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s -
        restrictedQuadFunctional A (Rinv (Fin.last k)) r₀ V.firstCols s| = (1 / 2 : ℝ) *
      |∑ i : Fin (k + 1),
        ⟪rk, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ * ⟪colVec U i, rk⟫_ℝ| := by
  intro rk; obtain ⟨_, hU, _, _, _, _, _⟩ := (isFlexibleGK2_def A r₀ Rinv U V M T).mp hFGK
  have hDiff : restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s -
        restrictedQuadFunctional A (Rinv (Fin.last k)) r₀ V.firstCols s =
      (1 / 2 : ℝ) * ⟪rk, (aggPrecMatrix Rinv U - Rinv (Fin.last k)).toEuclideanLin rk⟫_ℝ := by
    rw [restrictedQuadFunctional_apply, restrictedQuadFunctional_apply,
      weightedQuadFunctional_symmPart, weightedQuadFunctional_apply, weightedQuadFunctional_apply,
      show A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀ = -rk by dsimp only [rk]; abel,
      map_neg, inner_neg_left, inner_neg_right, neg_neg, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, toEuclideanLin_sub_apply, inner_sub_right]; ring
  rw [hDiff, inner_aggPrecMatrix_sub_last_of_mem_colRange_aux Rinv hU
    (hFGK.residual_eq_toEuclideanLin s).2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Intermediate triangle-inequality bound on the functional gap. -/
theorem IsFlexibleGK2.abs_restrictedQuadFunctional_sub_le_sum_abs
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (s : EuclideanSpace ℝ (Fin k)) :
    let rk := r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s)
    |restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s -
        restrictedQuadFunctional A (Rinv (Fin.last k)) r₀ V.firstCols s| ≤ (1 / 2 : ℝ) *
      ∑ i : Fin (k + 1),
        |⟪rk, (precErrorMatrix Rinv i).toEuclideanLin (colVec U i)⟫_ℝ * ⟪colVec U i, rk⟫_ℝ| := by
  intro rk; rw [hFGK.abs_restrictedQuadFunctional_sub_eq s]
  gcongr; exact Finset.abs_sum_le_sum_abs _ _

/-- Spectral-norm functional inexactness bound. -/
theorem IsFlexibleGK2.abs_restrictedQuadFunctional_sub_le_opNorm
    (hFGK : IsFlexibleGK2 A r₀ Rinv U V M T) (s : EuclideanSpace ℝ (Fin k)) :
    open scoped Matrix.Norms.L2Operator in
    let rk := r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s)
    |restrictedQuadFunctional A (symmPart (aggPrecMatrix Rinv U)) r₀ V.firstCols s -
        restrictedQuadFunctional A (Rinv (Fin.last k)) r₀ V.firstCols s| ≤
      (1 / 2 : ℝ) * ‖rk‖ * ∑ i : Fin (k + 1), ‖precErrorMatrix Rinv i‖ *
        |(M.toEuclideanLin s - ‖r₀‖ • EuclideanSpace.single 0 1).ofLp i| := by
  open scoped Matrix.Norms.L2Operator in
  intro rk; refine (hFGK.abs_restrictedQuadFunctional_sub_le_sum_abs s).trans ?_
  obtain ⟨_, hU, _, _, _, _, _⟩ := (isFlexibleGK2_def A r₀ Rinv U V M T).mp hFGK
  have hrk : rk = U.toEuclideanLin (‖r₀‖ • EuclideanSpace.single 0 1 - M.toEuclideanLin s) :=
    (hFGK.residual_eq_toEuclideanLin s).1
  rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul]
  have hCoord : |⟪colVec U i, rk⟫_ℝ| =
      |(M.toEuclideanLin s - ‖r₀‖ • EuclideanSpace.single 0 1).ofLp i| := by
    have hNeg : (‖r₀‖ • EuclideanSpace.single 0 1 - M.toEuclideanLin s).ofLp i =
        -((M.toEuclideanLin s - ‖r₀‖ • EuclideanSpace.single 0 1).ofLp i) := by
      simp only [PiLp.sub_apply]; ring
    rw [hrk, inner_colVec_toEuclideanLin hU, hNeg, abs_neg]
  rw [hCoord, ← mul_assoc]; gcongr; exact abs_inner_precError_colVec_le Rinv hU rk i
end InexactnessBounds

end Papers.arxiv_2510_18865
