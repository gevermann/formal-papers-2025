module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pia Stammer, Niklas Wahl, Jonas Kusch,
   and Danny Lathouwers, "A high-order deterministic dynamical low-rank method for proton
   transport in heterogeneous media", arXiv:2508.04484 (2025-08-06),
   https://arxiv.org/abs/2508.04484. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   formalism, models, discretizations, and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Tangent
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Dynamical Low-Rank Approximation and Augmented BUG Integrator

Lean 4 formalization of the dynamical low-rank approximation (DLRA) framework and the
rank-adaptive augmented Basis-Update & Galerkin (BUG) integrator from Section 2.2 of Stammer,
Wahl, Kusch, and Lathouwers (arXiv:2508.04484):

1. **Rank-`r` matrix manifold factorizations**: `LowRankFactorization`, its evaluation
   `LowRankFactorization.eval`, column-orthonormality `LowRankFactorization.IsOrthonormal` bridged
   to `Matrix.IsUnitaryCols` and `Matrix.IsQOrthonormal 1`, rank bound `≤ r`, exact rank `r` when
   `S` is invertible, and orthogonal gauge actions.
2. **Tangent-space projector `P(Z)G`**: `dlraTangentProj`, exact splitting bridge to
   `Matrix.weightedOuterProj` and `Matrix.weightedOuterProjCompl`, membership in
   `Matrix.weightedLowRankTangent 1 1 U S V`, idempotence, Frobenius self-adjointness, Galerkin
   orthogonality, Frobenius best-approximation optimality via `Matrix.wdlra_tfae`, and orthogonal
   gauge invariance.
3. **Augmented BUG integrator and SVD truncation**: ODE predicates `IsBugKStepSol`,
   `IsBugLStepSol`, and `IsBugSStepSol`; column concatenation `concatCols` and
   `exists_augmentedQR` with unconditional subspace containment; thresholded singular-value
   truncation `svdTruncRank` and `svdTruncateFactor` with orthonormality, rank bound, tail-sum
   bound, and Frobenius truncation error bound `≤ θ`; and subspace-exactness of the reconstructed
   trajectory `Uhat * S(t) * Vhatᵀ`.
4. **Concrete non-vacuity witnesses (`n = 4, m = 4, r = 1`)**: non-degenerate orthonormal
   factorizations, tangent projections, augmented QR factorizations, nontrivial `2 × 2` SVD
   truncation at `θ = 0.01`, and a dissipative subspace-exact augmented BUG trajectory.

## Main declarations

- `Papers.«arxiv-2508.04484».LowRankFactorization`,
  `Papers.«arxiv-2508.04484».LowRankFactorization.eval`,
  `Papers.«arxiv-2508.04484».LowRankFactorization.IsOrthonormal`,
  `Papers.«arxiv-2508.04484».LowRankFactorization.rank_eval_le`.
- `Papers.«arxiv-2508.04484».dlraTangentProj`,
  `Papers.«arxiv-2508.04484».dlraTangentProj_eq_weightedOuterProj_add`,
  `Papers.«arxiv-2508.04484».dlraTangentProj_mem_weightedLowRankTangent`,
  `Papers.«arxiv-2508.04484».dlraTangentProj_idem`,
  `Papers.«arxiv-2508.04484».frobeniusInner_dlraTangentProj`,
  `Papers.«arxiv-2508.04484».frobeniusInner_sub_dlraTangentProj_eq_zero`,
  `Papers.«arxiv-2508.04484».frobeniusNorm_sub_dlraTangentProj_le`,
  `Papers.«arxiv-2508.04484».dlraTangentProj_mul_orthogonal`.
- `Papers.«arxiv-2508.04484».IsBugKStepSol`,
  `Papers.«arxiv-2508.04484».IsBugLStepSol`,
  `Papers.«arxiv-2508.04484».IsBugSStepSol`,
  `Papers.«arxiv-2508.04484».concatCols`,
  `Papers.«arxiv-2508.04484».subspace_containment_left_of_qr_concatCols`,
  `Papers.«arxiv-2508.04484».subspace_containment_right_of_qr_concatCols`,
  `Papers.«arxiv-2508.04484».exists_augmentedQR`.
- `Papers.«arxiv-2508.04484».svdTruncRank`,
  `Papers.«arxiv-2508.04484».sum_tail_svdTruncRank_le`,
  `Papers.«arxiv-2508.04484».svdTruncateFactor`,
  `Papers.«arxiv-2508.04484».isOrthonormal_svdTruncateFactor`,
  `Papers.«arxiv-2508.04484».rank_svdTruncateFactor_eval_le`,
  `Papers.«arxiv-2508.04484».svdTruncateFactor_truncRank_le`,
  `Papers.«arxiv-2508.04484».frobeniusNorm_sq_sub_svdTruncateFactor`,
  `Papers.«arxiv-2508.04484».frobeniusNorm_sub_svdTruncateFactor_le`.
- `Papers.«arxiv-2508.04484».hasDerivAt_of_isBugKStepSol`,
  `Papers.«arxiv-2508.04484».hasDerivAt_of_isBugLStepSol`,
  `Papers.«arxiv-2508.04484».hasDerivAt_of_isBugSStepSol`,
  `Papers.«arxiv-2508.04484».eval_initial_of_isBugSStepSol`,
  `Papers.«arxiv-2508.04484».augmentedBug_subspace_exact`.
- `Papers.«arxiv-2508.04484».witness_dlra_and_augmentedQR_fin_four`,
  `Papers.«arxiv-2508.04484».witness_svdTruncation_fin_four`,
  `Papers.«arxiv-2508.04484».witness_augmentedBug_subspace_exact_fin_four`.

## Source correspondence

- `main_arXiv.tex`, Section 2.2 (`\label{sec:DLRA_intro}`,
  lines 386–426):
  - Rank-`r` factorization `X S Vᵀ` (line 394): `LowRankFactorization`, `LowRankFactorization.eval`,
    `LowRankFactorization.IsOrthonormal`, `LowRankFactorization.rank_eval_le`.
  - Tangent-space projector `\eqref{eq:projectedDyn}` (lines 396–401): `dlraTangentProj`,
    `dlraTangentProj_eq_weightedOuterProj_add`, `dlraTangentProj_mem_weightedLowRankTangent`,
    `dlraTangentProj_idem`, `frobeniusInner_dlraTangentProj`,
    `frobeniusInner_sub_dlraTangentProj_eq_zero`, `frobeniusNorm_sub_dlraTangentProj_le`,
    `dlraTangentProj_mul_orthogonal`.
  - Augmented BUG `K`-`L`-`S` system `\eqref{eq:KLS}` (lines 415–423): `IsBugKStepSol`,
    `IsBugLStepSol`, `IsBugSStepSol`, `concatCols`, `exists_augmentedQR`,
    `hasDerivAt_of_isBugSStepSol`, `eval_initial_of_isBugSStepSol`,
    `augmentedBug_subspace_exact`.
  - Thresholded SVD truncation (line 425): `svdTruncRank`, `svdTruncateFactor`,
    `isOrthonormal_svdTruncateFactor`, `rank_svdTruncateFactor_eval_le`,
    `svdTruncateFactor_truncRank_le`, `frobeniusNorm_sub_svdTruncateFactor_le`.
-/

@[expose] public section

namespace Papers.arxiv_2508_04484

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### 1. Rank-r Matrix Manifold Factorizations -/

section LowRankFactorizations

/-- A rank-`r` matrix factorization `U * S * Vᵀ` representing a point on the low-rank manifold
with left factor `U ∈ ℝ^{n × r}`, core matrix `S ∈ ℝ^{r × r}`, and right factor `V ∈ ℝ^{m × r}`. -/
@[ext]
structure LowRankFactorization (n m r : ℕ) where
  /-- Left orthonormal basis factor `U ∈ ℝ^{n × r}`. -/
  U : Matrix (Fin n) (Fin r) ℝ
  /-- Core coefficient matrix `S ∈ ℝ^{r × r}`. -/
  S : Matrix (Fin r) (Fin r) ℝ
  /-- Right orthonormal basis factor `V ∈ ℝ^{m × r}`. -/
  V : Matrix (Fin m) (Fin r) ℝ

/-- The reconstructed `n × m` matrix `F.U * F.S * F.Vᵀ` associated to a low-rank factorization. -/
def LowRankFactorization.eval {n m r : ℕ} (F : LowRankFactorization n m r) :
    Matrix (Fin n) (Fin m) ℝ :=
  F.U * F.S * F.Vᵀ

/-- Unfolded definition of `LowRankFactorization.eval`. -/
theorem LowRankFactorization.eval_def {n m r : ℕ} (F : LowRankFactorization n m r) :
    F.eval = F.U * F.S * F.Vᵀ := rfl

/-- Entrywise expansion of `LowRankFactorization.eval`. -/
@[simp, grind =]
theorem LowRankFactorization.eval_apply {n m r : ℕ} (F : LowRankFactorization n m r)
    (i : Fin n) (j : Fin m) :
    F.eval i j = ∑ b : Fin r, (∑ a : Fin r, F.U i a * F.S a b) * F.V j b := by
  rw [LowRankFactorization.eval_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.transpose_apply]

/-- Orthonormality of both basis factors (`Uᴴ * U = 1` and `Vᴴ * V = 1`). -/
def LowRankFactorization.IsOrthonormal {n m r : ℕ} (F : LowRankFactorization n m r) : Prop :=
  F.U.IsUnitaryCols ∧ F.V.IsUnitaryCols

/-- Unfolded definition of `LowRankFactorization.IsOrthonormal`. -/
theorem LowRankFactorization.isOrthonormal_def {n m r : ℕ} (F : LowRankFactorization n m r) :
    F.IsOrthonormal ↔ F.U.IsUnitaryCols ∧ F.V.IsUnitaryCols := Iff.rfl

/-- Characterization of `LowRankFactorization.IsOrthonormal` via real Gram equations. -/
@[simp, grind =]
theorem LowRankFactorization.isOrthonormal_iff {n m r : ℕ} (F : LowRankFactorization n m r) :
    F.IsOrthonormal ↔ F.Uᵀ * F.U = 1 ∧ F.Vᵀ * F.V = 1 := by
  simp only [LowRankFactorization.isOrthonormal_def, Matrix.isUnitaryCols_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Bridge between `LowRankFactorization.IsOrthonormal` and `Matrix.IsQOrthonormal 1`. -/
theorem LowRankFactorization.isOrthonormal_iff_isQOrthonormal {n m r : ℕ}
    (F : LowRankFactorization n m r) :
    F.IsOrthonormal ↔ Matrix.IsQOrthonormal 1 F.U ∧ Matrix.IsQOrthonormal 1 F.V := by
  rw [LowRankFactorization.isOrthonormal_iff, Matrix.isQOrthonormal_def,
    Matrix.isQOrthonormal_def, Matrix.mul_one, Matrix.mul_one]

/-- Bridge between `LowRankFactorization.IsOrthonormal` and `Matrix.IsOrthonormalCols`. -/
theorem LowRankFactorization.isOrthonormal_iff_isOrthonormalCols {n m r : ℕ}
    (F : LowRankFactorization n m r) :
    F.IsOrthonormal ↔ F.U.IsOrthonormalCols ∧ F.V.IsOrthonormalCols := by
  rw [LowRankFactorization.isOrthonormal_iff, Matrix.isOrthonormalCols_iff,
    Matrix.isOrthonormalCols_iff]

/-- Every rank-`r` factorization evaluates to a matrix of rank at most `r`. -/
theorem LowRankFactorization.rank_eval_le {n m r : ℕ} (F : LowRankFactorization n m r) :
    F.eval.rank ≤ r := by
  rw [LowRankFactorization.eval_def]
  calc
    (F.U * F.S * F.Vᵀ).rank ≤ (F.U * F.S).rank := Matrix.rank_mul_le_left _ _
    _ ≤ F.U.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := F.U.rank_le_card_width
    _ = r := Fintype.card_fin r

/-- An orthonormal factorization with an invertible core matrix `S` has exact matrix rank `r`. -/
theorem LowRankFactorization.rank_eval_eq_of_isOrthonormal_of_isUnit {n m r : ℕ}
    {F : LowRankFactorization n m r} (hF : F.IsOrthonormal) (hS : IsUnit F.S) :
    F.eval.rank = r := by
  rcases (LowRankFactorization.isOrthonormal_iff F).mp hF with ⟨hU, hV⟩
  have hrec : F.Uᵀ * F.eval * F.V = F.S := by
    rw [LowRankFactorization.eval_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F.Uᵀ F.U, hU, Matrix.one_mul, hV, Matrix.mul_one]
  have hS_rank : F.S.rank = r := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (Matrix.mulVec_injective_iff_isUnit.mpr hS),
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hle : r ≤ F.eval.rank := by
    calc
      r = F.S.rank := hS_rank.symm
      _ = (F.Uᵀ * F.eval * F.V).rank := by rw [hrec]
      _ ≤ (F.Uᵀ * F.eval).rank := Matrix.rank_mul_le_left _ _
      _ ≤ F.eval.rank := Matrix.rank_mul_le_right _ _
  exact le_antisymm F.rank_eval_le hle

/-- Orthogonal gauge transformation `(U * Q₁, Q₁ᵀ * S * Q₂, V * Q₂)` of a factorization. -/
def LowRankFactorization.gaugeMul {n m r : ℕ} (F : LowRankFactorization n m r)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℝ) : LowRankFactorization n m r where
  U := F.U * Q₁
  S := Q₁ᵀ * F.S * Q₂
  V := F.V * Q₂

/-- Unfolded definition of `LowRankFactorization.gaugeMul`. -/
theorem LowRankFactorization.gaugeMul_def {n m r : ℕ} (F : LowRankFactorization n m r)
    (Q₁ Q₂ : Matrix (Fin r) (Fin r) ℝ) :
    F.gaugeMul Q₁ Q₂ = ⟨F.U * Q₁, Q₁ᵀ * F.S * Q₂, F.V * Q₂⟩ := rfl

/-- Orthogonal gauge transformations preserve the evaluated matrix `U * S * Vᵀ`. -/
theorem LowRankFactorization.eval_gaugeMul {n m r : ℕ} (F : LowRankFactorization n m r)
    {Q₁ Q₂ : Matrix (Fin r) (Fin r) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    (F.gaugeMul Q₁ Q₂).eval = F.eval := by
  have h₁ : Q₁ * Q₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₁
  have h₂ : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₂
  rw [LowRankFactorization.eval_def, LowRankFactorization.gaugeMul_def,
    LowRankFactorization.eval_def, Matrix.transpose_mul]
  calc
    (F.U * Q₁) * (Q₁ᵀ * F.S * Q₂) * (Q₂ᵀ * F.Vᵀ)
        = F.U * (Q₁ * Q₁ᵀ) * F.S * (Q₂ * Q₂ᵀ) * F.Vᵀ := by simp only [Matrix.mul_assoc]
    _ = F.U * F.S * F.Vᵀ := by rw [h₁, h₂, Matrix.mul_one, Matrix.mul_one]

/-- Orthogonal gauge transformations preserve basis orthonormality. -/
theorem LowRankFactorization.isOrthonormal_gaugeMul {n m r : ℕ}
    {F : LowRankFactorization n m r} (hF : F.IsOrthonormal)
    {Q₁ Q₂ : Matrix (Fin r) (Fin r) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    (F.gaugeMul Q₁ Q₂).IsOrthonormal := by
  rcases (LowRankFactorization.isOrthonormal_iff F).mp hF with ⟨hU, hV⟩
  have h₁ : Q₁ᵀ * Q₁ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ₁
  have h₂ : Q₂ᵀ * Q₂ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ₂
  rw [LowRankFactorization.isOrthonormal_iff, LowRankFactorization.gaugeMul_def]
  refine ⟨?_, ?_⟩ <;> simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc F.Uᵀ, hU, Matrix.one_mul, h₁]
  · rw [← Matrix.mul_assoc F.Vᵀ, hV, Matrix.one_mul, h₂]

end LowRankFactorizations

/-! ### 2. Tangent-Space Projector P(Z)G -/

section TangentProjector

/-- The DLRA tangent-space projector
`P(Z)G = (U * Uᵀ) * G * (1 - V * Vᵀ) + G * (V * Vᵀ)` onto the tangent space at
`Z = U * S * Vᵀ`. -/
def dlraTangentProj {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  (U * Uᵀ) * G * (1 - V * Vᵀ) + G * (V * Vᵀ)

/-- Unfolded definition of `dlraTangentProj`. -/
theorem dlraTangentProj_def {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V G = (U * Uᵀ) * G * (1 - V * Vᵀ) + G * (V * Vᵀ) := rfl

@[simp, grind =]
theorem dlraTangentProj_zero {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) : dlraTangentProj U V 0 = 0 := by
  simp [dlraTangentProj_def]

/-- Additivity of `dlraTangentProj` in `G`. -/
theorem dlraTangentProj_add {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (G₁ G₂ : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V (G₁ + G₂) = dlraTangentProj U V G₁ + dlraTangentProj U V G₂ := by
  simp only [dlraTangentProj_def, Matrix.mul_add, Matrix.add_mul]
  abel

@[simp, grind =]
theorem dlraTangentProj_neg {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V (-G) = -dlraTangentProj U V G := by
  simp only [dlraTangentProj_def, Matrix.mul_neg, Matrix.neg_mul, neg_add]

/-- Subtractivity of `dlraTangentProj` in `G`. -/
theorem dlraTangentProj_sub {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (G₁ G₂ : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V (G₁ - G₂) = dlraTangentProj U V G₁ - dlraTangentProj U V G₂ := by
  rw [sub_eq_add_neg, dlraTangentProj_add, dlraTangentProj_neg, ← sub_eq_add_neg]

/-- Scalar homogeneity of `dlraTangentProj` in `G`. -/
theorem dlraTangentProj_smul {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (c : ℝ) (G : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V (c • G) = c • dlraTangentProj U V G := by
  simp only [dlraTangentProj_def, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- Exact three-term tangent splitting bridge between `dlraTangentProj` and
`Matrix.weightedOuterProj` / `Matrix.weightedOuterProjCompl` with identity weights `Mx = 1`,
`My = 1`. -/
theorem dlraTangentProj_eq_weightedOuterProj_add {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (G : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V G =
      Matrix.weightedOuterProjCompl (1 : Matrix (Fin n) (Fin n) ℝ) U *
          (1 : Matrix (Fin n) (Fin n) ℝ) * G * (1 : Matrix (Fin m) (Fin m) ℝ) *
          Matrix.weightedOuterProj V +
        Matrix.weightedOuterProj U * (1 : Matrix (Fin n) (Fin n) ℝ) * G *
            (1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.weightedOuterProj V +
        Matrix.weightedOuterProj U * (1 : Matrix (Fin n) (Fin n) ℝ) * G *
            (1 : Matrix (Fin m) (Fin m) ℝ) *
          Matrix.weightedOuterProjCompl (1 : Matrix (Fin m) (Fin m) ℝ) V := by
  simp only [dlraTangentProj_def, Matrix.weightedOuterProj_def, Matrix.weightedOuterProjCompl_def,
    inv_one, Matrix.mul_one, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private lemma transpose_mul_self_eq_one_of_isUnitaryCols {p r : ℕ}
    {Q : Matrix (Fin p) (Fin r) ℝ} (hQ : Q.IsUnitaryCols) : Qᵀ * Q = 1 := by
  simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ

/-- Membership of `dlraTangentProj U V G` in `Matrix.weightedLowRankTangent 1 1 U S V` when `U`,
`V` have unitary columns and `S` is invertible. -/
theorem dlraTangentProj_mem_weightedLowRankTangent {n m r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hS : IsUnit S) (G : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V G ∈ Matrix.weightedLowRankTangent 1 1 U S V := by
  have hUU := transpose_mul_self_eq_one_of_isUnitaryCols hU
  have hVV := transpose_mul_self_eq_one_of_isUnitaryCols hV
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let dU : Matrix (Fin n) (Fin r) ℝ := (1 - U * Uᵀ) * G * V * S⁻¹
  let dS : Matrix (Fin r) (Fin r) ℝ := Uᵀ * G * V
  let dV : Matrix (Fin m) (Fin r) ℝ := (1 - V * Vᵀ) * Gᵀ * U * (Sᵀ)⁻¹
  refine (Matrix.mem_weightedLowRankTangent_iff).mpr ⟨dU, dS, dV, ?_, ?_, ?_⟩
  · calc
      Uᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) * dU =
          (Uᵀ - (Uᵀ * U) * Uᵀ) * G * V * S⁻¹ := by
        simp only [dU, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]
      _ = 0 := by
        rw [hUU, Matrix.one_mul, sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  · calc
      Vᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * dV =
          (Vᵀ - (Vᵀ * V) * Vᵀ) * Gᵀ * U * (Sᵀ)⁻¹ := by
        simp only [dV, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_assoc]
      _ = 0 := by
        rw [hVV, Matrix.one_mul, sub_self, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  · have h1 : dU * S * Vᵀ = (1 - U * Uᵀ) * G * (V * Vᵀ) := by
      calc
        dU * S * Vᵀ = (1 - U * Uᵀ) * G * V * (S⁻¹ * S) * Vᵀ := by
          simp only [dU, Matrix.mul_assoc]
        _ = (1 - U * Uᵀ) * G * (V * Vᵀ) := by
          rw [Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : U * dS * Vᵀ = (U * Uᵀ) * G * (V * Vᵀ) := by simp only [dS, Matrix.mul_assoc]
    have h3 : U * S * dVᵀ = (U * Uᵀ) * G * (1 - V * Vᵀ) := by
      have hdVT : dVᵀ = S⁻¹ * Uᵀ * G * (1 - V * Vᵀ) := by
        simp only [dV, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_transpose, ← Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
      calc
        U * S * dVᵀ = U * (S * S⁻¹) * Uᵀ * G * (1 - V * Vᵀ) := by
          rw [hdVT]; simp only [Matrix.mul_assoc]
        _ = (U * Uᵀ) * G * (1 - V * Vᵀ) := by
          rw [Matrix.mul_nonsing_inv S hSdet, Matrix.mul_one]
    rw [h1, h2, h3, dlraTangentProj_def]
    simp only [Matrix.sub_mul, Matrix.one_mul]
    abel

/-- Every tangent vector `W ∈ weightedLowRankTangent 1 1 U S V` is fixed by `dlraTangentProj U V`
when `U` and `V` have unitary columns. -/
theorem dlraTangentProj_eq_self_of_mem_weightedLowRankTangent {n m r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    {W : Matrix (Fin n) (Fin m) ℝ} (hW : W ∈ Matrix.weightedLowRankTangent 1 1 U S V) :
    dlraTangentProj U V W = W := by
  have hUU := transpose_mul_self_eq_one_of_isUnitaryCols hU
  have hVV := transpose_mul_self_eq_one_of_isUnitaryCols hV
  rcases (Matrix.mem_weightedLowRankTangent_iff).mp hW with ⟨dU, dS, dV, hdU, hdV, rfl⟩
  have hdU' : Uᵀ * dU = 0 := by simpa only [Matrix.mul_one] using hdU
  have hdV' : Vᵀ * dV = 0 := by simpa only [Matrix.mul_one] using hdV
  have hdVT : dVᵀ * V = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hdV'
  have hU_mul : (U * Uᵀ) * (dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ) =
      U * dS * Vᵀ + U * S * dVᵀ := by
    simp only [Matrix.mul_add, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ dU, hdU', Matrix.zero_mul, Matrix.mul_zero,
      ← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul,
      ← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul, zero_add]
  have hleft : (U * Uᵀ) * (dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ) * (1 - V * Vᵀ) =
      U * S * dVᵀ := by
    rw [hU_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVV, Matrix.one_mul,
      ← Matrix.mul_assoc dVᵀ V, hdVT, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.mul_zero, sub_self, sub_zero, zero_add]
  have hright : (dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ) * (V * Vᵀ) =
      dU * S * Vᵀ + U * dS * Vᵀ := by
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVV, Matrix.one_mul,
      ← Matrix.mul_assoc dVᵀ V, hdVT, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, add_zero]
  rw [dlraTangentProj_def, hleft, hright]
  simp only [Matrix.mul_assoc]
  abel

/-- Idempotence of the DLRA tangent-space projector when `U` and `V` have unitary columns. -/
theorem dlraTangentProj_idem {n m r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (G : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj U V (dlraTangentProj U V G) = dlraTangentProj U V G := by
  have hUU := transpose_mul_self_eq_one_of_isUnitaryCols hU
  have hVV := transpose_mul_self_eq_one_of_isUnitaryCols hV
  have hPU : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUU, Matrix.one_mul]
  have hPV : (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVV, Matrix.one_mul]
  have hPV_compl : (V * Vᵀ) * (1 - V * Vᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hPV, sub_self]
  have hcompl_PV : (1 - V * Vᵀ) * (V * Vᵀ) = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hPV, sub_self]
  have hcompl_idem : (1 - V * Vᵀ) * (1 - V * Vᵀ) = 1 - V * Vᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, hcompl_PV, sub_zero]
  rw [dlraTangentProj_def, dlraTangentProj_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have t1 : (U * Uᵀ) * ((U * Uᵀ) * G * (1 - V * Vᵀ)) * (1 - V * Vᵀ) =
      (U * Uᵀ) * G * (1 - V * Vᵀ) := by
    calc
      (U * Uᵀ) * ((U * Uᵀ) * G * (1 - V * Vᵀ)) * (1 - V * Vᵀ)
          = ((U * Uᵀ) * (U * Uᵀ)) * G * ((1 - V * Vᵀ) * (1 - V * Vᵀ)) := by
            simp only [Matrix.mul_assoc]
      _ = (U * Uᵀ) * G * (1 - V * Vᵀ) := by rw [hPU, hcompl_idem]
  have t2 : (U * Uᵀ) * (G * (V * Vᵀ)) * (1 - V * Vᵀ) = 0 := by
    calc
      (U * Uᵀ) * (G * (V * Vᵀ)) * (1 - V * Vᵀ)
          = (U * Uᵀ) * G * ((V * Vᵀ) * (1 - V * Vᵀ)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPV_compl, Matrix.mul_zero]
  have t3 : (U * Uᵀ) * G * (1 - V * Vᵀ) * (V * Vᵀ) = 0 := by
    calc
      (U * Uᵀ) * G * (1 - V * Vᵀ) * (V * Vᵀ)
          = (U * Uᵀ) * G * ((1 - V * Vᵀ) * (V * Vᵀ)) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hcompl_PV, Matrix.mul_zero]
  have t4 : G * (V * Vᵀ) * (V * Vᵀ) = G * (V * Vᵀ) := by rw [Matrix.mul_assoc, hPV]
  rw [t1, t2, t3, t4, add_zero, zero_add]

section FrobeniusGeometry

open scoped Matrix.Norms.Frobenius

/-- Bridge between `Matrix.weightedFrobeniusNorm 1 1 Z` and the canonical Frobenius norm `‖Z‖`. -/
@[simp, grind =]
theorem weightedFrobeniusNorm_one_one {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    Matrix.weightedFrobeniusNorm (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ) Z = ‖Z‖ := by
  rw [Matrix.weightedFrobeniusNorm_def, Matrix.weightedFrobeniusNormSq_def,
    Matrix.weightedFrobeniusInner_one_one, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg Z)]

/-- Unconditional Frobenius self-adjointness of `dlraTangentProj`:
`⟪dlraTangentProj U V G, H⟫_ℝ = ⟪G, dlraTangentProj U V H⟫_ℝ`. -/
theorem frobeniusInner_dlraTangentProj {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) (G H : Matrix (Fin n) (Fin m) ℝ) :
    ⟪dlraTangentProj U V G, H⟫_ℝ = ⟪G, dlraTangentProj U V H⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, dlraTangentProj_def,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  congr 1
  · calc
      ((1 - V * Vᵀ) * (Gᵀ * (U * Uᵀ)) * H).trace
          = ((1 - V * Vᵀ) * (Gᵀ * ((U * Uᵀ) * H))).trace := by simp only [Matrix.mul_assoc]
      _ = (Gᵀ * ((U * Uᵀ) * H) * (1 - V * Vᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Gᵀ * ((U * Uᵀ) * H * (1 - V * Vᵀ))).trace := by simp only [Matrix.mul_assoc]
  · calc
      (V * Vᵀ * Gᵀ * H).trace = ((V * Vᵀ) * (Gᵀ * H)).trace := by simp only [Matrix.mul_assoc]
      _ = (Gᵀ * H * (V * Vᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Gᵀ * (H * (V * Vᵀ))).trace := by simp only [Matrix.mul_assoc]

/-- Galerkin orthogonality of the tangent-projection residual `dlraTangentProj U V G - G` to every
tangent vector `W ∈ Matrix.weightedLowRankTangent 1 1 U S V`. -/
theorem frobeniusInner_sub_dlraTangentProj_eq_zero {n m r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (G : Matrix (Fin n) (Fin m) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.weightedLowRankTangent 1 1 U S V) :
    ⟪dlraTangentProj U V G - G, W⟫_ℝ = 0 := by
  rw [inner_sub_left, frobeniusInner_dlraTangentProj,
    dlraTangentProj_eq_self_of_mem_weightedLowRankTangent hU hV hW, sub_self]

/-- **Frobenius best-approximation optimality of `dlraTangentProj`**, deduced via
`Matrix.wdlra_tfae`: `dlraTangentProj U V G` minimizes `‖W - G‖` over all tangent vectors
`W ∈ Matrix.weightedLowRankTangent 1 1 U S V`. -/
theorem frobeniusNorm_sub_dlraTangentProj_le {n m r : ℕ}
    {U : Matrix (Fin n) (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    {V : Matrix (Fin m) (Fin r) ℝ} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols)
    (hS : IsUnit S) (G : Matrix (Fin n) (Fin m) ℝ) {W : Matrix (Fin n) (Fin m) ℝ}
    (hW : W ∈ Matrix.weightedLowRankTangent 1 1 U S V) :
    ‖dlraTangentProj U V G - G‖ ≤ ‖W - G‖ := by
  have hmem := dlraTangentProj_mem_weightedLowRankTangent (S := S) hU hV hS G
  rcases (Matrix.mem_weightedLowRankTangent_iff).mp hmem with ⟨dU, dS, dV, hdU, hdV, hP⟩
  have hUq : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) U := by
    simpa only [Matrix.isQOrthonormal_def, Matrix.mul_one, Matrix.isUnitaryCols_iff,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hVq : Matrix.IsQOrthonormal (1 : Matrix (Fin m) (Fin m) ℝ) V := by
    simpa only [Matrix.isQOrthonormal_def, Matrix.mul_one, Matrix.isUnitaryCols_iff,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have htfae := Matrix.wdlra_tfae (Matrix.PosDef.one (R := ℝ) (n := Fin n))
    (Matrix.PosDef.one (R := ℝ) (n := Fin m)) hUq hVq hS G (dS := dS) hdU hdV
  dsimp only at htfae
  have hgal : ∀ W' ∈ Matrix.weightedLowRankTangent (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ) U S V,
      Matrix.weightedFrobeniusInner 1 1 (dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ - G) W' =
        0 := by
    intro W' hW'
    rw [Matrix.weightedFrobeniusInner_one_one, ← hP]
    exact frobeniusInner_sub_dlraTangentProj_eq_zero hU hV G hW'
  have hmin : ∀ W' ∈ Matrix.weightedLowRankTangent (1 : Matrix (Fin n) (Fin n) ℝ)
      (1 : Matrix (Fin m) (Fin m) ℝ) U S V,
      Matrix.weightedFrobeniusNorm 1 1 (dU * S * Vᵀ + U * dS * Vᵀ + U * S * dVᵀ - G) ≤
        Matrix.weightedFrobeniusNorm 1 1 (W' - G) := (htfae.out 2 1).mp hgal
  simpa only [← hP, weightedFrobeniusNorm_one_one] using hmin W hW

end FrobeniusGeometry

/-- Orthogonal gauge invariance of `dlraTangentProj`: right-multiplying `U` and `V` by orthogonal
matrices leaves `dlraTangentProj` unchanged. -/
theorem dlraTangentProj_mul_orthogonal {n m r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin r) ℝ) {Q₁ Q₂ : Matrix (Fin r) (Fin r) ℝ}
    (hQ₁ : Q₁ ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin r) ℝ) (G : Matrix (Fin n) (Fin m) ℝ) :
    dlraTangentProj (U * Q₁) (V * Q₂) G = dlraTangentProj U V G := by
  have h₁ : Q₁ * Q₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₁
  have h₂ : Q₂ * Q₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ₂
  have hU : (U * Q₁) * (U * Q₁)ᵀ = U * Uᵀ := by
    rw [Matrix.transpose_mul]
    calc
      (U * Q₁) * (Q₁ᵀ * Uᵀ) = U * (Q₁ * Q₁ᵀ) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * Uᵀ := by rw [h₁, Matrix.mul_one]
  have hV : (V * Q₂) * (V * Q₂)ᵀ = V * Vᵀ := by
    rw [Matrix.transpose_mul]
    calc
      (V * Q₂) * (Q₂ᵀ * Vᵀ) = V * (Q₂ * Q₂ᵀ) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * Vᵀ := by rw [h₂, Matrix.mul_one]
  rw [dlraTangentProj_def, dlraTangentProj_def, hU, hV]

end TangentProjector

/-! ### 3. Augmented BUG Integrator and SVD Truncation -/

section AugmentedBUG

section StepPredicates

open scoped Matrix.Norms.Frobenius

/-- Predicate asserting that `K : ℝ → Matrix (Fin n) (Fin r) ℝ` solves the `K`-step ODE of the
augmented BUG integrator on `[t₀, t₁]`:
`dK/dt = F(t, K(t) * V₀ᵀ) * V₀` with `K(t₀) = U₀ * S₀`. -/
def IsBugKStepSol {n m r : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (U₀ : Matrix (Fin n) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (K : ℝ → Matrix (Fin n) (Fin r) ℝ) : Prop :=
  K t₀ = U₀ * S₀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (F t (K t * V₀ᵀ) * V₀) t

/-- Unfolded definition of `IsBugKStepSol`. -/
theorem isBugKStepSol_def {n m r : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (U₀ : Matrix (Fin n) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (K : ℝ → Matrix (Fin n) (Fin r) ℝ) :
    IsBugKStepSol F U₀ S₀ V₀ t₀ t₁ K ↔
      K t₀ = U₀ * S₀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (F t (K t * V₀ᵀ) * V₀) t :=
  Iff.rfl

/-- Characterization of `IsBugKStepSol`. -/
@[simp, grind =]
theorem isBugKStepSol_iff {n m r : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin m) (Fin r) ℝ} {t₀ t₁ : ℝ}
    {K : ℝ → Matrix (Fin n) (Fin r) ℝ} :
    IsBugKStepSol F U₀ S₀ V₀ t₀ t₁ K ↔
      K t₀ = U₀ * S₀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt K (F t (K t * V₀ᵀ) * V₀) t :=
  Iff.rfl

/-- Predicate asserting that `L : ℝ → Matrix (Fin m) (Fin r) ℝ` solves the `L`-step ODE of the
augmented BUG integrator on `[t₀, t₁]`:
`dL/dt = F(t, U₀ * L(t)ᵀ)ᵀ * U₀` with `L(t₀) = V₀ * S₀ᵀ`. -/
def IsBugLStepSol {n m r : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (U₀ : Matrix (Fin n) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (L : ℝ → Matrix (Fin m) (Fin r) ℝ) : Prop :=
  L t₀ = V₀ * S₀ᵀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((F t (U₀ * (L t)ᵀ))ᵀ * U₀) t

/-- Unfolded definition of `IsBugLStepSol`. -/
theorem isBugLStepSol_def {n m r : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (U₀ : Matrix (Fin n) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin m) (Fin r) ℝ) (t₀ t₁ : ℝ)
    (L : ℝ → Matrix (Fin m) (Fin r) ℝ) :
    IsBugLStepSol F U₀ S₀ V₀ t₀ t₁ L ↔
      L t₀ = V₀ * S₀ᵀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((F t (U₀ * (L t)ᵀ))ᵀ * U₀) t :=
  Iff.rfl

/-- Characterization of `IsBugLStepSol`. -/
@[simp, grind =]
theorem isBugLStepSol_iff {n m r : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin m) (Fin r) ℝ} {t₀ t₁ : ℝ}
    {L : ℝ → Matrix (Fin m) (Fin r) ℝ} :
    IsBugLStepSol F U₀ S₀ V₀ t₀ t₁ L ↔
      L t₀ = V₀ * S₀ᵀ ∧ ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt L ((F t (U₀ * (L t)ᵀ))ᵀ * U₀) t :=
  Iff.rfl

/-- Predicate asserting that `S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ` solves the Galerkin
`S`-step ODE of the augmented BUG integrator on `[t₀, t₁]`:
`dS/dt = Uhatᵀ * F(t, Uhat * S(t) * Vhatᵀ) * Vhat` with
`S(t₀) = (Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat)`. -/
def IsBugSStepSol {n m r rHat : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (U₀ : Matrix (Fin n) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin m) (Fin r) ℝ)
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    (t₀ t₁ : ℝ) (S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ) : Prop :=
  S t₀ = (Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat) ∧
    ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * Vhat) t

/-- Unfolded definition of `IsBugSStepSol`. -/
theorem isBugSStepSol_def {n m r rHat : ℕ}
    (F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ)
    (U₀ : Matrix (Fin n) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin m) (Fin r) ℝ)
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    (t₀ t₁ : ℝ) (S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ) :
    IsBugSStepSol F U₀ S₀ V₀ Uhat Vhat t₀ t₁ S ↔
      S t₀ = (Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat) ∧
        ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * Vhat) t :=
  Iff.rfl

/-- Characterization of `IsBugSStepSol`. -/
@[simp, grind =]
theorem isBugSStepSol_iff {n m r rHat : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin m) (Fin r) ℝ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {t₀ t₁ : ℝ} {S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ} :
    IsBugSStepSol F U₀ S₀ V₀ Uhat Vhat t₀ t₁ S ↔
      S t₀ = (Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat) ∧
        ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt S (Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * Vhat) t :=
  Iff.rfl

end StepPredicates

section ConcatAndQR

/-- Horizontal concatenation `[A, B] ∈ ℝ^{p × (r + r)}` of two `p × r` matrices `A` and `B`. -/
def concatCols {p r : ℕ} (A B : Matrix (Fin p) (Fin r) ℝ) :
    Matrix (Fin p) (Fin (r + r)) ℝ :=
  Matrix.of fun i ↦ Fin.addCases (A i) (B i)

/-- Unfolded definition of `concatCols`. -/
theorem concatCols_def {p r : ℕ} (A B : Matrix (Fin p) (Fin r) ℝ) :
    concatCols A B = Matrix.of fun i ↦ Fin.addCases (A i) (B i) := rfl

@[simp, grind =]
theorem concatCols_apply_castAdd {p r : ℕ} (A B : Matrix (Fin p) (Fin r) ℝ)
    (i : Fin p) (j : Fin r) :
    concatCols A B i (Fin.castAdd r j) = A i j := by
  simp [concatCols_def]

@[grind =]
theorem concatCols_apply_natAdd {p r : ℕ} (A B : Matrix (Fin p) (Fin r) ℝ)
    (i : Fin p) (j : Fin r) :
    concatCols A B i (Fin.natAdd r j) = B i j := by
  rw [concatCols_def, Matrix.of_apply, Fin.addCases_right]

@[simp, grind =]
theorem concatCols_apply_addNat {p r : ℕ} (A B : Matrix (Fin p) (Fin r) ℝ)
    (i : Fin p) (j : Fin r) :
    concatCols A B i (j.addNat r) = B i j := by
  rw [← Fin.natAdd_eq_addNat, concatCols_apply_natAdd]

/-- Unconditional left subspace containment: if `Q` has unitary columns and `Q * R = [A, B]`,
then `Q * Qᵀ * A = A`. -/
theorem subspace_containment_left_of_qr_concatCols {p r : ℕ}
    {Q : Matrix (Fin p) (Fin (r + r)) ℝ} {R : Matrix (Fin (r + r)) (Fin (r + r)) ℝ}
    {A B : Matrix (Fin p) (Fin r) ℝ} (hQ : Q.IsUnitaryCols)
    (hQR : Q * R = concatCols A B) : Q * Qᵀ * A = A := by
  have hQQ := transpose_mul_self_eq_one_of_isUnitaryCols hQ
  let R₁ : Matrix (Fin (r + r)) (Fin r) ℝ := R.submatrix id (Fin.castAdd r)
  have hA : A = Q * R₁ := by
    ext i j
    have hmul := congrFun (congrFun hQR i) (Fin.castAdd r j)
    rw [concatCols_apply_castAdd] at hmul
    simpa only [R₁, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using hmul.symm
  rw [hA, Matrix.mul_assoc Q Qᵀ, ← Matrix.mul_assoc Qᵀ Q, hQQ, Matrix.one_mul]

/-- Unconditional right subspace containment: if `Q` has unitary columns and `Q * R = [A, B]`,
then `Q * Qᵀ * B = B`. -/
theorem subspace_containment_right_of_qr_concatCols {p r : ℕ}
    {Q : Matrix (Fin p) (Fin (r + r)) ℝ} {R : Matrix (Fin (r + r)) (Fin (r + r)) ℝ}
    {A B : Matrix (Fin p) (Fin r) ℝ} (hQ : Q.IsUnitaryCols)
    (hQR : Q * R = concatCols A B) : Q * Qᵀ * B = B := by
  have hQQ := transpose_mul_self_eq_one_of_isUnitaryCols hQ
  let R₂ : Matrix (Fin (r + r)) (Fin r) ℝ := R.submatrix id (Fin.natAdd r)
  have hB : B = Q * R₂ := by
    ext i j
    have hmul := congrFun (congrFun hQR i) (Fin.natAdd r j)
    rw [concatCols_apply_natAdd] at hmul
    simpa only [R₂, Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using hmul.symm
  rw [hB, Matrix.mul_assoc Q Qᵀ, ← Matrix.mul_assoc Qᵀ Q, hQQ, Matrix.one_mul]

/-- Existence of an augmented thin QR factorization `[A, B] = Q * R` whenever `r + r ≤ p`, with
unconditional subspace containment `Q * Qᵀ * A = A` and `Q * Qᵀ * B = B`. -/
theorem exists_augmentedQR {p r : ℕ} (hrp : r + r ≤ p)
    (A B : Matrix (Fin p) (Fin r) ℝ) :
    ∃ (Q : Matrix (Fin p) (Fin (r + r)) ℝ) (R : Matrix (Fin (r + r)) (Fin (r + r)) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧
        Q * R = concatCols A B ∧ Q * Qᵀ * A = A ∧ Q * Qᵀ * B = B := by
  obtain ⟨Q, R, hQ, hR_tri, hR_nn, hQR, _⟩ :=
    Matrix.exists_thin_qr_factorization hrp (concatCols A B)
  exact ⟨Q, R, hQ, hR_tri, hR_nn, hQR.symm,
    subspace_containment_left_of_qr_concatCols hQ hQR.symm,
    subspace_containment_right_of_qr_concatCols hQ hQR.symm⟩

end ConcatAndQR

section SVDTruncation

/-- Existence of a trivial tail bound at `r₁ = k` for `0 ≤ θ`. -/
theorem exists_svdTruncRank_tail_sum {k : ℕ} (s : Fin k → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ r₁ : ℕ, r₁ ≤ k ∧ ∑ i : Fin k with r₁ ≤ i.1, s i ≤ θ := by
  refine ⟨k, le_rfl, ?_⟩
  have hempty : (Finset.univ.filter fun i : Fin k ↦ k ≤ i.1) = ∅ := by
    ext i; simp [Nat.not_le_of_lt i.2]
  simpa [hempty] using hθ

/-- Truncated rank `r₁ ≤ k` for singular values `s : Fin k → ℝ` and threshold `θ`: for `0 ≤ θ`,
the smallest `r₁ ≤ k` such that the tail sum `∑ i with r₁ ≤ i.1, s i ≤ θ` (and `k` when
`θ < 0`). -/
noncomputable def svdTruncRank {k : ℕ} (s : Fin k → ℝ) (θ : ℝ) : ℕ := by
  classical
  exact if hθ : 0 ≤ θ then Nat.find (exists_svdTruncRank_tail_sum s hθ) else k

/-- Unfolded definition of `svdTruncRank`. -/
theorem svdTruncRank_def {k : ℕ} (s : Fin k → ℝ) (θ : ℝ) :
    svdTruncRank s θ = by
      classical
      exact if hθ : 0 ≤ θ then Nat.find (exists_svdTruncRank_tail_sum s hθ) else k := rfl

/-- The truncated rank `svdTruncRank s θ` is unconditionally bounded by `k`. -/
theorem svdTruncRank_le {k : ℕ} (s : Fin k → ℝ) (θ : ℝ) : svdTruncRank s θ ≤ k := by
  classical
  rw [svdTruncRank_def]
  split_ifs with hθ
  · exact (Nat.find_spec (exists_svdTruncRank_tail_sum s hθ)).1
  · exact le_rfl

/-- For `0 ≤ θ`, the discarded singular values beyond `svdTruncRank s θ` sum to at most `θ`. -/
theorem sum_tail_svdTruncRank_le {k : ℕ} (s : Fin k → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ i : Fin k with svdTruncRank s θ ≤ i.1, s i ≤ θ := by
  classical
  rw [svdTruncRank_def]
  simp only [hθ, ↓reduceDIte]
  exact (Nat.find_spec (exists_svdTruncRank_tail_sum s hθ)).2

/-- Minimality of `svdTruncRank s θ`: any `m ≤ k` with tail sum `≤ θ` satisfies
`svdTruncRank s θ ≤ m`. -/
theorem svdTruncRank_le_of_sum_tail_le {k : ℕ} (s : Fin k → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {m : ℕ} (hm : m ≤ k) (hsum : ∑ i : Fin k with m ≤ i.1, s i ≤ θ) :
    svdTruncRank s θ ≤ m := by
  classical
  rw [svdTruncRank_def]
  simp only [hθ, ↓reduceDIte]
  exact Nat.find_min' (exists_svdTruncRank_tail_sum s hθ) ⟨hm, hsum⟩

/-- Thresholded SVD truncation factor `(Uhat * P_sub, diag σ_sub, Vhat * Q_sub)` of rank
`svdTruncRank D.s θ` built from the augmented orthonormal bases `Uhat`, `Vhat` and a compact SVD
`D` of `Shat`. -/
noncomputable def svdTruncateFactor {n m rHat k : ℕ}
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    (D : Matrix.CompactSVD rHat rHat k) (θ : ℝ) :
    LowRankFactorization n m (svdTruncRank D.s θ) where
  U := Uhat * D.U.submatrix id (Fin.castLE (svdTruncRank_le D.s θ))
  S := Matrix.diagonal (D.s ∘ Fin.castLE (svdTruncRank_le D.s θ))
  V := Vhat * D.V.submatrix id (Fin.castLE (svdTruncRank_le D.s θ))

/-- Unfolded definition of `svdTruncateFactor`. -/
theorem svdTruncateFactor_def {n m rHat k : ℕ}
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    (D : Matrix.CompactSVD rHat rHat k) (θ : ℝ) :
    svdTruncateFactor Uhat Vhat D θ =
      ⟨Uhat * D.U.submatrix id (Fin.castLE (svdTruncRank_le D.s θ)),
        Matrix.diagonal (D.s ∘ Fin.castLE (svdTruncRank_le D.s θ)),
        Vhat * D.V.submatrix id (Fin.castLE (svdTruncRank_le D.s θ))⟩ := rfl

private lemma submatrix_isOrthonormalCols {p k r₁ : ℕ} {P : Matrix (Fin p) (Fin k) ℝ}
    (hP : P.IsOrthonormalCols) (hr₁ : r₁ ≤ k) :
    (P.submatrix id (Fin.castLE hr₁)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext a b
  have hgram : (Pᵀ * P) (Fin.castLE hr₁ a) (Fin.castLE hr₁ b) =
      (1 : Matrix (Fin k) (Fin k) ℝ) (Fin.castLE hr₁ a) (Fin.castLE hr₁ b) :=
    congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hP) _) _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply] at hgram ⊢
  simpa only [(Fin.castLE_injective hr₁).eq_iff] using hgram

/-- Orthonormality of the truncated factorization `svdTruncateFactor Uhat Vhat D θ` whenever
`Uhat`, `Vhat` have unitary columns and `D` is a compact SVD of `Shat`. -/
theorem isOrthonormal_svdTruncateFactor {n m rHat k : ℕ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {Shat : Matrix (Fin rHat) (Fin rHat) ℝ} {D : Matrix.CompactSVD rHat rHat k}
    (hU : Uhat.IsUnitaryCols) (hV : Vhat.IsUnitaryCols) (hD : D.IsCompactSVD Shat)
    (θ : ℝ) :
    (svdTruncateFactor Uhat Vhat D θ).IsOrthonormal := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D Shat).mp hD with ⟨hPU, hQV, _, _⟩
  have hU_cols : Uhat.IsOrthonormalCols :=
    (Matrix.isOrthonormalCols_iff).mpr (transpose_mul_self_eq_one_of_isUnitaryCols hU)
  have hV_cols : Vhat.IsOrthonormalCols :=
    (Matrix.isOrthonormalCols_iff).mpr (transpose_mul_self_eq_one_of_isUnitaryCols hV)
  rw [LowRankFactorization.isOrthonormal_iff_isOrthonormalCols, svdTruncateFactor_def]
  exact ⟨hU_cols.mul (submatrix_isOrthonormalCols ((Matrix.isOrthonormalCols_iff).mpr hPU) _),
    hV_cols.mul (submatrix_isOrthonormalCols ((Matrix.isOrthonormalCols_iff).mpr hQV) _)⟩

/-- The truncated factorization has matrix rank at most `svdTruncRank D.s θ`. -/
theorem rank_svdTruncateFactor_eval_le {n m rHat k : ℕ}
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    (D : Matrix.CompactSVD rHat rHat k) (θ : ℝ) :
    (svdTruncateFactor Uhat Vhat D θ).eval.rank ≤ svdTruncRank D.s θ :=
  (svdTruncateFactor Uhat Vhat D θ).rank_eval_le

/-- The truncated rank of an ordered thin SVD of a `2r × 2r` core matrix is at most `2 * r`. -/
theorem svdTruncateFactor_truncRank_le {r : ℕ}
    (D : Matrix.CompactSVD (2 * r) (2 * r) (min (2 * r) (2 * r))) (θ : ℝ) :
    svdTruncRank D.s θ ≤ 2 * r :=
  (svdTruncRank_le D.s θ).trans (min_le_left _ _)

private lemma sum_sq_le_sq_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hx) (hf x hx)

section TruncationError

open scoped Matrix.Norms.Frobenius

private lemma sub_svdTruncateFactor_eval_eq {n m rHat k : ℕ}
    (Uhat : Matrix (Fin n) (Fin rHat) ℝ) (Vhat : Matrix (Fin m) (Fin rHat) ℝ)
    {Shat : Matrix (Fin rHat) (Fin rHat) ℝ} {D : Matrix.CompactSVD rHat rHat k}
    (hD : D.IsCompactSVD Shat) (θ : ℝ) :
    Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval =
      (Uhat * D.U) *
        Matrix.diagonal (fun i : Fin k ↦ if svdTruncRank D.s θ ≤ i.1 then D.s i else 0) *
        (Vhat * D.V)ᵀ := by
  have hr₁ : svdTruncRank D.s θ ≤ k := svdTruncRank_le D.s θ
  have hShat : Shat = D.U * Matrix.diagonal D.s * D.Vᵀ :=
    ((Matrix.CompactSVD.isCompactSVD_iff D Shat).mp hD).2.2.2
  have hPsub : D.U.submatrix id (Fin.castLE hr₁) *
      Matrix.diagonal (D.s ∘ Fin.castLE hr₁) *
      (D.V.submatrix id (Fin.castLE hr₁))ᵀ =
      D.U * Matrix.diagonal (fun i : Fin k ↦ if i.1 < svdTruncRank D.s θ then D.s i else 0) *
        D.Vᵀ := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Function.comp_apply]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin k ↦ i.1 < svdTruncRank D.s θ)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (svdTruncRank D.s θ) → ℕ) h))
        (fun j _ ↦ ⟨Fin.castLE hr₁ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2])
    · intro i _ hi
      have hnot : ¬ i.1 < svdTruncRank D.s θ := by simpa using hi
      simp [hnot]
  have hdiag_diff :
      Matrix.diagonal D.s -
        Matrix.diagonal (fun i : Fin k ↦ if i.1 < svdTruncRank D.s θ then D.s i else 0) =
      Matrix.diagonal (fun i : Fin k ↦ if svdTruncRank D.s θ ≤ i.1 then D.s i else 0) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
      by_cases hlt : i.1 < svdTruncRank D.s θ
      · simp [hlt, Nat.not_le_of_lt hlt]
      · simp [hlt, Nat.le_of_not_lt hlt]
    · simp [hij]
  have hcore : Shat - D.U.submatrix id (Fin.castLE hr₁) *
      Matrix.diagonal (D.s ∘ Fin.castLE hr₁) *
      (D.V.submatrix id (Fin.castLE hr₁))ᵀ =
      D.U * Matrix.diagonal (fun i : Fin k ↦ if svdTruncRank D.s θ ≤ i.1 then D.s i else 0) *
        D.Vᵀ := by
    rw [hShat, hPsub, ← hdiag_diff, Matrix.mul_sub, Matrix.sub_mul]
  rw [svdTruncateFactor_def, LowRankFactorization.eval_def, Matrix.transpose_mul]
  calc
    Uhat * Shat * Vhatᵀ -
        Uhat * D.U.submatrix id (Fin.castLE hr₁) * Matrix.diagonal (D.s ∘ Fin.castLE hr₁) *
          ((D.V.submatrix id (Fin.castLE hr₁))ᵀ * Vhatᵀ)
        = Uhat * (Shat - D.U.submatrix id (Fin.castLE hr₁) *
            Matrix.diagonal (D.s ∘ Fin.castLE hr₁) *
            (D.V.submatrix id (Fin.castLE hr₁))ᵀ) * Vhatᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (Uhat * D.U) *
          Matrix.diagonal (fun i : Fin k ↦ if svdTruncRank D.s θ ≤ i.1 then D.s i else 0) *
          (Vhat * D.V)ᵀ := by
        rw [hcore, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Exact squared Frobenius truncation error:
`‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval‖ ^ 2 = ∑ i with r₁ ≤ i.1, D.s i ^ 2`.
-/
theorem frobeniusNorm_sq_sub_svdTruncateFactor {n m rHat k : ℕ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {Shat : Matrix (Fin rHat) (Fin rHat) ℝ} {D : Matrix.CompactSVD rHat rHat k}
    (hU : Uhat.IsUnitaryCols) (hV : Vhat.IsUnitaryCols) (hD : D.IsCompactSVD Shat)
    (θ : ℝ) :
    ‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval‖ ^ 2 =
      ∑ i : Fin k with svdTruncRank D.s θ ≤ i.1, D.s i ^ 2 := by
  rcases (Matrix.CompactSVD.isCompactSVD_iff D Shat).mp hD with ⟨hPU, hQV, _, _⟩
  have hU_cols : Uhat.IsOrthonormalCols :=
    (Matrix.isOrthonormalCols_iff).mpr (transpose_mul_self_eq_one_of_isUnitaryCols hU)
  have hV_cols : Vhat.IsOrthonormalCols :=
    (Matrix.isOrthonormalCols_iff).mpr (transpose_mul_self_eq_one_of_isUnitaryCols hV)
  have hUq : Matrix.IsQOrthonormal (1 : Matrix (Fin n) (Fin n) ℝ) (Uhat * D.U) := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    exact (Matrix.isOrthonormalCols_iff).mp (hU_cols.mul ((Matrix.isOrthonormalCols_iff).mpr hPU))
  have hVq : Matrix.IsQOrthonormal (1 : Matrix (Fin m) (Fin m) ℝ) (Vhat * D.V) := by
    rw [Matrix.isQOrthonormal_def, Matrix.mul_one]
    exact (Matrix.isOrthonormalCols_iff).mp (hV_cols.mul ((Matrix.isOrthonormalCols_iff).mpr hQV))
  let t : Fin k → ℝ := fun i ↦ if svdTruncRank D.s θ ≤ i.1 then D.s i else 0
  rw [sub_svdTruncateFactor_eval_eq Uhat Vhat hD θ, ← real_inner_self_eq_norm_sq,
    ← Matrix.weightedFrobeniusInner_one_one,
    Matrix.weightedFrobeniusInner_mul_transpose_of_isQOrthonormal Matrix.isSymm_one
      Matrix.isSymm_one hUq hVq (Matrix.diagonal t) (Matrix.diagonal t),
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : svdTruncRank D.s θ ≤ i.1 <;> simp [t, hi, sq]

/-- Frobenius truncation error bounded by the tail sum of discarded singular values:
`‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval‖ ≤ ∑ i with r₁ ≤ i.1, D.s i`. -/
theorem frobeniusNorm_sub_svdTruncateFactor_le_sum {n m rHat k : ℕ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {Shat : Matrix (Fin rHat) (Fin rHat) ℝ} {D : Matrix.CompactSVD rHat rHat k}
    (hU : Uhat.IsUnitaryCols) (hV : Vhat.IsUnitaryCols) (hD : D.IsCompactSVD Shat)
    (θ : ℝ) :
    ‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval‖ ≤
      ∑ i : Fin k with svdTruncRank D.s θ ≤ i.1, D.s i := by
  have hnn : ∀ i ∈ (Finset.univ.filter fun i : Fin k ↦ svdTruncRank D.s θ ≤ i.1),
      0 ≤ D.s i := fun i _ ↦ ((Matrix.CompactSVD.isCompactSVD_iff D Shat).mp hD).2.2.1 i
  refine (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg hnn)).mp ?_
  rw [frobeniusNorm_sq_sub_svdTruncateFactor hU hV hD θ]
  exact sum_sq_le_sq_sum hnn

/-- **Frobenius truncation error bound**: for any threshold `0 ≤ θ`, the rank-`svdTruncRank D.s θ`
factorization `svdTruncateFactor Uhat Vhat D θ` approximates `Uhat * Shat * Vhatᵀ` within
Frobenius error at most `θ`. -/
theorem frobeniusNorm_sub_svdTruncateFactor_le {n m rHat k : ℕ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {Shat : Matrix (Fin rHat) (Fin rHat) ℝ} {D : Matrix.CompactSVD rHat rHat k}
    (hU : Uhat.IsUnitaryCols) (hV : Vhat.IsUnitaryCols) (hD : D.IsCompactSVD Shat)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval‖ ≤ θ :=
  (frobeniusNorm_sub_svdTruncateFactor_le_sum hU hV hD θ).trans
    (sum_tail_svdTruncRank_le D.s hθ)

end TruncationError

end SVDTruncation

section SubspaceExactness

open scoped Matrix.Norms.Frobenius

/-- Exactness of the `K`-step trajectory `K(t) * V₀ᵀ` when `F` has row-space inside
`range (V₀ * V₀ᵀ)` on the right. -/
theorem hasDerivAt_of_isBugKStepSol {n m r : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin m) (Fin r) ℝ} {t₀ t₁ : ℝ} {K : ℝ → Matrix (Fin n) (Fin r) ℝ}
    (hK : IsBugKStepSol F U₀ S₀ V₀ t₀ t₁ K)
    (hsub : ∀ t ∈ Set.Icc t₀ t₁, F t (K t * V₀ᵀ) * (V₀ * V₀ᵀ) = F t (K t * V₀ᵀ)) :
    ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun s ↦ K s * V₀ᵀ) (F t (K t * V₀ᵀ)) t := by
  intro t ht
  let φ : Matrix (Fin n) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun X ↦ X * V₀ᵀ
      map_add' := fun X Y ↦ Matrix.add_mul X Y V₀ᵀ
      map_smul' := fun c X ↦ by simp only [Matrix.smul_mul, RingHom.id_apply] }
  refine (φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hK.2 t ht)).congr_deriv ?_
  change F t (K t * V₀ᵀ) * V₀ * V₀ᵀ = F t (K t * V₀ᵀ)
  rw [Matrix.mul_assoc, hsub t ht]

/-- Exactness of the `L`-step trajectory `U₀ * L(t)ᵀ` when `F` has range inside `range (U₀ * U₀ᵀ)`
on the left. -/
theorem hasDerivAt_of_isBugLStepSol {n m r : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin m) (Fin r) ℝ} {t₀ t₁ : ℝ} {L : ℝ → Matrix (Fin m) (Fin r) ℝ}
    (hL : IsBugLStepSol F U₀ S₀ V₀ t₀ t₁ L)
    (hsub : ∀ t ∈ Set.Icc t₀ t₁, (U₀ * U₀ᵀ) * F t (U₀ * (L t)ᵀ) = F t (U₀ * (L t)ᵀ)) :
    ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt (fun s ↦ U₀ * (L s)ᵀ) (F t (U₀ * (L t)ᵀ)) t := by
  intro t ht
  let φ : Matrix (Fin m) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun X ↦ U₀ * Xᵀ
      map_add' := fun X Y ↦ by rw [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun c X ↦ by
        simp only [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply] }
  refine (φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hL.2 t ht)).congr_deriv ?_
  change U₀ * ((F t (U₀ * (L t)ᵀ))ᵀ * U₀)ᵀ = F t (U₀ * (L t)ᵀ)
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc, hsub t ht]

/-- **Subspace-exactness theorem for augmented BUG**: along any `S`-step solution `IsBugSStepSol`
such that `Uhat * Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * (Vhat * Vhatᵀ) = F t (Uhat * S t * Vhatᵀ)`,
the reconstructed trajectory `Y(t) = Uhat * S(t) * Vhatᵀ` satisfies the exact full-rank ODE
`dY/dt = F(t, Y(t))` on `[t₀, t₁]`. -/
theorem hasDerivAt_of_isBugSStepSol {n m r rHat : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin m) (Fin r) ℝ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {t₀ t₁ : ℝ} {S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ}
    (hS : IsBugSStepSol F U₀ S₀ V₀ Uhat Vhat t₀ t₁ S)
    (hsub : ∀ t ∈ Set.Icc t₀ t₁,
      Uhat * Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * (Vhat * Vhatᵀ) = F t (Uhat * S t * Vhatᵀ)) :
    ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt (fun s ↦ Uhat * S s * Vhatᵀ) (F t (Uhat * S t * Vhatᵀ)) t := by
  intro t ht
  let φ : Matrix (Fin rHat) (Fin rHat) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
    { toFun := fun X ↦ Uhat * X * Vhatᵀ
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  refine (φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hS.2 t ht)).congr_deriv ?_
  change Uhat * (Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * Vhat) * Vhatᵀ = F t (Uhat * S t * Vhatᵀ)
  calc
    Uhat * (Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * Vhat) * Vhatᵀ
        = Uhat * Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * (Vhat * Vhatᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = F t (Uhat * S t * Vhatᵀ) := hsub t ht

/-- Exact preservation of the initial matrix `U₀ * S₀ * V₀ᵀ` by `Uhat * S(t₀) * Vhatᵀ` under
subspace containment `Uhat * Uhatᵀ * U₀ = U₀` and `Vhat * Vhatᵀ * V₀ = V₀`. -/
theorem eval_initial_of_isBugSStepSol {n m r rHat : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin m) (Fin r) ℝ}
    {Uhat : Matrix (Fin n) (Fin rHat) ℝ} {Vhat : Matrix (Fin m) (Fin rHat) ℝ}
    {t₀ t₁ : ℝ} {S : ℝ → Matrix (Fin rHat) (Fin rHat) ℝ}
    (hS : IsBugSStepSol F U₀ S₀ V₀ Uhat Vhat t₀ t₁ S)
    (hU : Uhat * Uhatᵀ * U₀ = U₀) (hV : Vhat * Vhatᵀ * V₀ = V₀) :
    Uhat * S t₀ * Vhatᵀ = U₀ * S₀ * V₀ᵀ := by
  have hVT : V₀ᵀ * Vhat * Vhatᵀ = V₀ᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hV
  rw [hS.1]
  calc
    Uhat * ((Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat)) * Vhatᵀ
        = (Uhat * Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat * Vhatᵀ) := by simp only [Matrix.mul_assoc]
    _ = U₀ * S₀ * V₀ᵀ := by rw [hU, hVT]

/-- **End-to-end augmented BUG subspace-exactness theorem**: combining augmented QR factorizations
`Uhat * R_K = [K₁, U₀]` and `Vhat * R_L = [L₁, V₀]` with an `S`-step solution `IsBugSStepSol` and
subspace containment of the vector field `F`, the reconstructed trajectory
`Y(t) = Uhat * S(t) * Vhatᵀ` matches `U₀ * S₀ * V₀ᵀ` at `t₀` and satisfies the exact full-rank ODE
`dY/dt = F(t, Y(t))` on `[t₀, t₁]`. -/
theorem augmentedBug_subspace_exact {n m r : ℕ}
    {F : ℝ → Matrix (Fin n) (Fin m) ℝ → Matrix (Fin n) (Fin m) ℝ}
    {U₀ K₁ : Matrix (Fin n) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ L₁ : Matrix (Fin m) (Fin r) ℝ}
    {Uhat : Matrix (Fin n) (Fin (r + r)) ℝ} {R_K : Matrix (Fin (r + r)) (Fin (r + r)) ℝ}
    {Vhat : Matrix (Fin m) (Fin (r + r)) ℝ} {R_L : Matrix (Fin (r + r)) (Fin (r + r)) ℝ}
    (hUhat : Uhat.IsUnitaryCols) (hQR_U : Uhat * R_K = concatCols K₁ U₀)
    (hVhat : Vhat.IsUnitaryCols) (hQR_V : Vhat * R_L = concatCols L₁ V₀)
    {t₀ t₁ : ℝ} {S : ℝ → Matrix (Fin (r + r)) (Fin (r + r)) ℝ}
    (hS : IsBugSStepSol F U₀ S₀ V₀ Uhat Vhat t₀ t₁ S)
    (hsub : ∀ t ∈ Set.Icc t₀ t₁,
      Uhat * Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * (Vhat * Vhatᵀ) = F t (Uhat * S t * Vhatᵀ)) :
    Uhat * S t₀ * Vhatᵀ = U₀ * S₀ * V₀ᵀ ∧
      ∀ t ∈ Set.Icc t₀ t₁,
        HasDerivAt (fun s ↦ Uhat * S s * Vhatᵀ) (F t (Uhat * S t * Vhatᵀ)) t :=
  ⟨eval_initial_of_isBugSStepSol hS
      (subspace_containment_right_of_qr_concatCols hUhat hQR_U)
      (subspace_containment_right_of_qr_concatCols hVhat hQR_V),
    hasDerivAt_of_isBugSStepSol hS hsub⟩

end SubspaceExactness

end AugmentedBUG

/-! ### 4. Concrete Non-Vacuity Witnesses (n = 4, m = 4, r = 1) -/

section NonVacuityWitnesses

open scoped Matrix.Norms.Frobenius

private lemma witnessU0_isUnitaryCols :
    (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ) / 2).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Function.swap]
  norm_num

private lemma witnessV0_isUnitaryCols :
    (Matrix.of fun (j : Fin 4) (_ : Fin 1) ↦
      if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fin.sum_univ_four, Function.swap]
  norm_num

private lemma witnessQ2_isOrthonormalCols :
    (Matrix.of fun (i j : Fin 2) ↦
      if i = 0 then (if j = 0 then (5 : ℝ) / 13 else -((12 : ℝ) / 13))
      else (if j = 0 then (12 : ℝ) / 13 else (5 : ℝ) / 13)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num

private lemma witnessUhat_isUnitaryCols :
    (concatCols (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℝ) / 2)
      (Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦
        if i.1 % 2 = 0 then (1 : ℝ) / 2 else -((1 : ℝ) / 2))).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [concatCols_def, Fin.addCases, Matrix.mul_apply, Fin.sum_univ_four, Function.swap] <;>
    norm_num

private lemma witnessVhat_isUnitaryCols :
    (concatCols
      (Matrix.of fun (j : Fin 4) (_ : Fin 1) ↦
        if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0)
      (Matrix.of fun (j : Fin 4) (_ : Fin 1) ↦
        if j = 1 then (3 : ℝ) / 5 else if j = 3 then (4 : ℝ) / 5 else 0)).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [concatCols_def, Fin.addCases, Matrix.mul_apply, Fin.sum_univ_four, Function.swap] <;>
    norm_num

/-- **Non-vacuity witness for rank-`1` factorization, tangent projector, and augmented QR** on
`n = 4, m = 4, r = 1`: constructs an orthonormal `LowRankFactorization 4 4 1` with `IsUnit S`,
verifies nontrivial tangent projection `dlraTangentProj` (`≠ 0`, `≠ G`) with idempotence and
Frobenius optimality, and runs `exists_augmentedQR` (`2 ≤ 4`) with subspace containment. -/
theorem witness_dlra_and_augmentedQR_fin_four :
    let U₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 : ℝ)
    let V₀ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0
    let K₁ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else if i = 1 then -(1 : ℝ) else 0
    let F₀ : LowRankFactorization 4 4 1 := ⟨U₀, S₀, V₀⟩
    let G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 3, 4]
    let P := dlraTangentProj F₀.U F₀.V G
    F₀.IsOrthonormal ∧ IsUnit F₀.S ∧ F₀.eval.rank = 1 ∧
      P ≠ 0 ∧ P ≠ G ∧ P ∈ Matrix.weightedLowRankTangent 1 1 F₀.U F₀.S F₀.V ∧
      dlraTangentProj F₀.U F₀.V P = P ∧
      (∀ W ∈ Matrix.weightedLowRankTangent 1 1 F₀.U F₀.S F₀.V, ‖P - G‖ ≤ ‖W - G‖) ∧
      ∃ (Q : Matrix (Fin 4) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ),
        Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ Q * R = concatCols F₀.U K₁ ∧
          Q * Qᵀ * F₀.U = F₀.U ∧ Q * Qᵀ * K₁ = K₁ := by
  dsimp only
  let U₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 : ℝ)
  let V₀ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0
  let K₁ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else if i = 1 then -(1 : ℝ) else 0
  let F₀ : LowRankFactorization 4 4 1 := ⟨U₀, S₀, V₀⟩
  let G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 2, 3, 4]
  let P := dlraTangentProj F₀.U F₀.V G
  have hF₀_ortho : F₀.IsOrthonormal := ⟨witnessU0_isUnitaryCols, witnessV0_isUnitaryCols⟩
  have hS_unit : IsUnit F₀.S := (Matrix.isUnit_iff_isUnit_det F₀.S).mpr <| by
    rw [Matrix.det_fin_one]; norm_num [F₀, S₀]
  have hrank : F₀.eval.rank = 1 :=
    F₀.rank_eval_eq_of_isOrthonormal_of_isUnit hF₀_ortho hS_unit
  have hP00 : P 0 0 = 4 / 25 := by
    have hPU : ∀ i j : Fin 4, (U₀ * U₀ᵀ) i j = (1 : ℝ) / 4 := fun i j ↦ by
      rw [Matrix.mul_apply]; simp [U₀]; norm_num
    have hVV0 : (V₀ * V₀ᵀ) 0 0 = 9 / 25 := by
      rw [Matrix.mul_apply]; simp [V₀]; norm_num
    have hVV2 : (V₀ * V₀ᵀ) 2 0 = 12 / 25 := by
      rw [Matrix.mul_apply]; simp [V₀]; norm_num
    have hVV1 : (V₀ * V₀ᵀ) 1 0 = 0 := by rw [Matrix.mul_apply]; simp [V₀]
    have hVV3 : (V₀ * V₀ᵀ) 3 0 = 0 := by rw [Matrix.mul_apply]; simp [V₀]
    dsimp only [P, F₀]
    rw [dlraTangentProj_def, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
    rw [Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, hVV0, hVV1, hVV2, hVV3]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_one, hPU, G, V₀]
    norm_num
  have hP_ne0 : P ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; rw [hP00] at h00; norm_num at h00
  have hP_neG : P ≠ G := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; rw [hP00] at h00; simp [G] at h00; norm_num at h00
  obtain ⟨Q, R, hQ, hR_tri, _, hQR, hsub_L, hsub_R⟩ :=
    exists_augmentedQR (by decide : 1 + 1 ≤ 4) F₀.U K₁
  refine ⟨hF₀_ortho, hS_unit, hrank, hP_ne0, hP_neG,
    dlraTangentProj_mem_weightedLowRankTangent witnessU0_isUnitaryCols witnessV0_isUnitaryCols
      hS_unit G,
    dlraTangentProj_idem witnessU0_isUnitaryCols witnessV0_isUnitaryCols G,
    fun W hW ↦ frobeniusNorm_sub_dlraTangentProj_le witnessU0_isUnitaryCols
      witnessV0_isUnitaryCols hS_unit G hW,
    Q, R, hQ, hR_tri, hQR, hsub_L, hsub_R⟩

/-- **Non-vacuity witness for SVD truncation at `θ = 0.01`**: constructs a nontrivial (non-diagonal)
`2 × 2` core matrix `Shat` with singular values `[2, 0.005]`, embeds it into `n = 4, m = 4` via
orthonormal `4 × 2` bases `Uhat, Vhat`, verifies `svdTruncRank D.s (1 / 100) = 1`, factor
orthonormality, rank bound `≤ 1`, and exact Frobenius truncation error `1 / 200 ≤ 1 / 100`. -/
theorem witness_svdTruncation_fin_four :
    let U₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
    let U₁ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i.1 % 2 = 0 then (1 : ℝ) / 2 else -((1 : ℝ) / 2)
    let V₀ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0
    let V₁ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if j = 1 then (3 : ℝ) / 5 else if j = 3 then (4 : ℝ) / 5 else 0
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (5 : ℝ) / 13 else -((12 : ℝ) / 13))
        else (if j = 0 then (12 : ℝ) / 13 else (5 : ℝ) / 13)
    let Uhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols U₀ U₁
    let Vhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols V₀ V₁
    let σ : Fin 2 → ℝ := ![2, (1 : ℝ) / 200]
    let D : Matrix.CompactSVD 2 2 2 := ⟨Matrix.givensFinTwo, σ, Q₂⟩
    let Shat : Matrix (Fin 2) (Fin 2) ℝ := D.eval
    let θ : ℝ := (1 : ℝ) / 100
    let F₁ := svdTruncateFactor Uhat Vhat D θ
    D.IsOrderedThinSVD Shat ∧ Shat 0 1 ≠ 0 ∧ svdTruncRank D.s θ = 1 ∧
      F₁.IsOrthonormal ∧ F₁.eval.rank ≤ 1 ∧
      ‖Uhat * Shat * Vhatᵀ - F₁.eval‖ = 1 / 200 ∧
      ‖Uhat * Shat * Vhatᵀ - F₁.eval‖ ≤ θ := by
  dsimp only
  let U₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  let U₁ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i.1 % 2 = 0 then (1 : ℝ) / 2 else -((1 : ℝ) / 2)
  let V₀ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0
  let V₁ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ if j = 1 then (3 : ℝ) / 5 else if j = 3 then (4 : ℝ) / 5 else 0
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (5 : ℝ) / 13 else -((12 : ℝ) / 13))
      else (if j = 0 then (12 : ℝ) / 13 else (5 : ℝ) / 13)
  let Uhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols U₀ U₁
  let Vhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols V₀ V₁
  let σ : Fin 2 → ℝ := ![2, (1 : ℝ) / 200]
  let D : Matrix.CompactSVD 2 2 2 := ⟨Matrix.givensFinTwo, σ, Q₂⟩
  let Shat : Matrix (Fin 2) (Fin 2) ℝ := D.eval
  let θ : ℝ := (1 : ℝ) / 100
  have hσ_nn : ∀ i : Fin 2, 0 ≤ σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hσ_anti : Antitone σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [σ] at hij ⊢; norm_num
  have hD_ord : D.IsOrderedThinSVD Shat :=
    ⟨⟨Matrix.isOrthonormalCols_givensFinTwo, witnessQ2_isOrthonormalCols, hσ_nn, rfl⟩, hσ_anti⟩
  have hShat_off : Shat 0 1 ≠ 0 := by
    simp only [Shat, Matrix.CompactSVD.eval_apply, D, Matrix.givensFinTwo_def, Q₂, σ,
      Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
    norm_num
  have hr1 : svdTruncRank D.s θ = 1 := by
    have hθ : (0 : ℝ) ≤ θ := by norm_num [θ]
    have hsum1 : ∑ i : Fin 2 with 1 ≤ i.1, D.s i ≤ θ := by
      rw [Finset.sum_filter, Fin.sum_univ_two]
      norm_num [D, σ, θ]
    have hle1 := svdTruncRank_le_of_sum_tail_le D.s hθ (by decide) hsum1
    have hne0 : svdTruncRank D.s θ ≠ 0 := by
      intro h0
      have htail0 := sum_tail_svdTruncRank_le D.s hθ
      rw [h0, Finset.sum_filter, Fin.sum_univ_two] at htail0
      norm_num [D, σ, θ] at htail0
    omega
  have herr_sq : ‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval‖ ^ 2 =
      (1 / 200 : ℝ) ^ 2 := by
    rw [frobeniusNorm_sq_sub_svdTruncateFactor witnessUhat_isUnitaryCols
      witnessVhat_isUnitaryCols hD_ord.1 θ, hr1, Finset.sum_filter]
    change (∑ a : Fin 2, if 1 ≤ (a : ℕ) then D.s a ^ 2 else 0) = (1 / 200 : ℝ) ^ 2
    rw [Fin.sum_univ_two]
    norm_num [D, σ]
  have herr : ‖Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval‖ = 1 / 200 := by
    nlinarith [norm_nonneg (Uhat * Shat * Vhatᵀ - (svdTruncateFactor Uhat Vhat D θ).eval)]
  have hrank_le : (svdTruncateFactor Uhat Vhat D θ).eval.rank ≤ 1 := by
    simpa only [hr1] using rank_svdTruncateFactor_eval_le Uhat Vhat D θ
  exact ⟨hD_ord, hShat_off, hr1,
    isOrthonormal_svdTruncateFactor witnessUhat_isUnitaryCols witnessVhat_isUnitaryCols hD_ord.1 θ,
    hrank_le, herr, frobeniusNorm_sub_svdTruncateFactor_le witnessUhat_isUnitaryCols
      witnessVhat_isUnitaryCols hD_ord.1 (by norm_num [θ])⟩

/-- **Non-vacuity witness for the augmented BUG ODE predicates and subspace-exactness** on
`n = 4, m = 4, r = 1`: constructs a nontrivial linear dissipative vector field
`F(t, Y) = -(Uhat * Uhatᵀ * Y * (Vhat * Vhatᵀ))`, explicit `K`, `L`, `S` trajectories satisfying
`IsBugKStepSol`, `IsBugLStepSol`, and `IsBugSStepSol` on `[0, 1]`, and verifies exact full-rank
ODE evolution of `Y(t) = Uhat * S(t) * Vhatᵀ`. -/
theorem witness_augmentedBug_subspace_exact_fin_four :
    let U₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
    let U₁ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i.1 % 2 = 0 then (1 : ℝ) / 2 else -((1 : ℝ) / 2)
    let V₀ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0
    let V₁ : Matrix (Fin 4) (Fin 1) ℝ :=
      Matrix.of fun j _ ↦ if j = 1 then (3 : ℝ) / 5 else if j = 3 then (4 : ℝ) / 5 else 0
    let S₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 : ℝ)
    let Uhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols U₀ U₁
    let Vhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols V₀ V₁
    let F : ℝ → Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ Y ↦ -(Uhat * Uhatᵀ * Y * (Vhat * Vhatᵀ))
    let K : ℝ → Matrix (Fin 4) (Fin 1) ℝ := fun t ↦ Real.exp (-t) • (U₀ * S₀)
    let L : ℝ → Matrix (Fin 4) (Fin 1) ℝ := fun t ↦ Real.exp (-t) • (V₀ * S₀ᵀ)
    let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Real.exp (-t) • ((Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat))
    IsBugKStepSol F U₀ S₀ V₀ 0 1 K ∧
      IsBugLStepSol F U₀ S₀ V₀ 0 1 L ∧
      IsBugSStepSol F U₀ S₀ V₀ Uhat Vhat 0 1 S ∧
      Uhat * S 0 * Vhatᵀ = U₀ * S₀ * V₀ᵀ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Uhat * S s * Vhatᵀ) (F t (Uhat * S t * Vhatᵀ)) t) ∧
      Uhat * S 0 * Vhatᵀ ≠ 0 := by
  dsimp only
  let U₀ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
  let U₁ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i.1 % 2 = 0 then (1 : ℝ) / 2 else -((1 : ℝ) / 2)
  let V₀ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ if j = 0 then (3 : ℝ) / 5 else if j = 2 then (4 : ℝ) / 5 else 0
  let V₁ : Matrix (Fin 4) (Fin 1) ℝ :=
    Matrix.of fun j _ ↦ if j = 1 then (3 : ℝ) / 5 else if j = 3 then (4 : ℝ) / 5 else 0
  let S₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (3 : ℝ)
  let Uhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols U₀ U₁
  let Vhat : Matrix (Fin 4) (Fin 2) ℝ := concatCols V₀ V₁
  let F : ℝ → Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun _ Y ↦ -(Uhat * Uhatᵀ * Y * (Vhat * Vhatᵀ))
  let K : ℝ → Matrix (Fin 4) (Fin 1) ℝ := fun t ↦ Real.exp (-t) • (U₀ * S₀)
  let L : ℝ → Matrix (Fin 4) (Fin 1) ℝ := fun t ↦ Real.exp (-t) • (V₀ * S₀ᵀ)
  let S : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Real.exp (-t) • ((Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat))
  have hUhat : Uhatᵀ * Uhat = 1 :=
    transpose_mul_self_eq_one_of_isUnitaryCols witnessUhat_isUnitaryCols
  have hVhat : Vhatᵀ * Vhat = 1 :=
    transpose_mul_self_eq_one_of_isUnitaryCols witnessVhat_isUnitaryCols
  have hU₀_gram : U₀ᵀ * U₀ = 1 :=
    transpose_mul_self_eq_one_of_isUnitaryCols witnessU0_isUnitaryCols
  have hV₀_gram : V₀ᵀ * V₀ = 1 :=
    transpose_mul_self_eq_one_of_isUnitaryCols witnessV0_isUnitaryCols
  have hU_sub : Uhat * Uhatᵀ * U₀ = U₀ :=
    subspace_containment_left_of_qr_concatCols witnessUhat_isUnitaryCols (Matrix.mul_one Uhat)
  have hV_sub : Vhat * Vhatᵀ * V₀ = V₀ :=
    subspace_containment_left_of_qr_concatCols witnessVhat_isUnitaryCols (Matrix.mul_one Vhat)
  have hexp : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have h2 := (Real.hasDerivAt_exp (-t)).comp t h1
    simpa only [Function.comp_def, mul_neg, mul_one] using h2
  have hK : IsBugKStepSol F U₀ S₀ V₀ 0 1 K := by
    refine ⟨by simp [K], fun t _ ↦ ((hexp t).smul_const (U₀ * S₀)).congr_deriv ?_⟩
    have hterm : Uhat * Uhatᵀ * (U₀ * S₀ * V₀ᵀ) * (Vhat * Vhatᵀ) * V₀ = U₀ * S₀ := by
      calc
        Uhat * Uhatᵀ * (U₀ * S₀ * V₀ᵀ) * (Vhat * Vhatᵀ) * V₀
            = (Uhat * Uhatᵀ * U₀) * S₀ * (V₀ᵀ * (Vhat * Vhatᵀ * V₀)) := by
              simp only [Matrix.mul_assoc]
        _ = U₀ * S₀ * (V₀ᵀ * V₀) := by rw [hU_sub, hV_sub]
        _ = U₀ * S₀ := by rw [Matrix.mul_assoc, hV₀_gram, Matrix.mul_one]
    simp only [F, K, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, neg_smul, hterm]
  have hL : IsBugLStepSol F U₀ S₀ V₀ 0 1 L := by
    refine ⟨by simp [L], fun t _ ↦ ((hexp t).smul_const (V₀ * S₀ᵀ)).congr_deriv ?_⟩
    simp only [F, L, Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, neg_smul]
    congr 2
    symm
    simp only [Matrix.mul_assoc]
    calc
      Vhat * (Vhatᵀ * (V₀ * (S₀ᵀ * (U₀ᵀ * (Uhat * (Uhatᵀ * U₀))))))
          = (Vhat * Vhatᵀ * V₀) * S₀ᵀ * (U₀ᵀ * (Uhat * Uhatᵀ * U₀)) := by
            simp only [Matrix.mul_assoc]
      _ = V₀ * S₀ᵀ * (U₀ᵀ * U₀) := by rw [hV_sub, hU_sub]
      _ = V₀ * S₀ᵀ := by rw [Matrix.mul_assoc, hU₀_gram, Matrix.mul_one]
  have hS : IsBugSStepSol F U₀ S₀ V₀ Uhat Vhat 0 1 S := by
    refine ⟨by simp [S], fun t _ ↦
      ((hexp t).smul_const ((Uhatᵀ * U₀) * S₀ * (V₀ᵀ * Vhat))).congr_deriv ?_⟩
    simp only [F, S, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, neg_smul]
    congr 2
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uhatᵀ Uhat, hUhat, Matrix.one_mul,
      ← Matrix.mul_assoc Uhatᵀ Uhat, hUhat, Matrix.one_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Vhatᵀ Vhat, hVhat, Matrix.mul_one,
      Matrix.mul_assoc _ Vhatᵀ Vhat, hVhat, Matrix.mul_one]
  have hsub_F : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Uhat * Uhatᵀ * F t (Uhat * S t * Vhatᵀ) * (Vhat * Vhatᵀ) = F t (Uhat * S t * Vhatᵀ) := by
    intro t _
    simp only [F, Matrix.mul_neg, Matrix.neg_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uhatᵀ Uhat, hUhat, Matrix.one_mul]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Vhatᵀ Vhat, hVhat, Matrix.mul_one]
  have hinit := eval_initial_of_isBugSStepSol hS hU_sub hV_sub
  have hode := hasDerivAt_of_isBugSStepSol hS hsub_F
  have hne0 : Uhat * S 0 * Vhatᵀ ≠ 0 := by
    rw [hinit]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [U₀, S₀, V₀, Matrix.mul_apply, Function.swap] at h00
  exact ⟨hK, hL, hS, hinit, hode, hne0⟩

end NonVacuityWitnesses

end Papers.arxiv_2508_04484
