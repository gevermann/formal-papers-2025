module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhiraj Patel, Anton Savostianov, Michael T.
   Schaub, "Convergence of gradient based training for linear Graph Neural Networks",
   arXiv:2501.14440 (v1), https://arxiv.org/abs/2501.14440. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14440.Defs

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Preliminaries, Loss Smoothness, and Explicit Partial Gradients

Matrix-analytic preliminaries (Section 2.2), least-squares pseudoinverse characterization
(Example 2.2 and Eq. 4.1), smoothness of the linear GNN training objective `lossOnWeightVec`,
and explicit trace/product formulas for `partialGradLoss` (Section 3, Eq. 3.4–3.5).

## Main declarations

- `Papers.arxiv_2501_14440.trainingLoss_nonneg`,
  `Papers.arxiv_2501_14440.optimalTrainingLoss_nonneg`,
  `Papers.arxiv_2501_14440.optimalTrainingLoss_le`,
  `Papers.arxiv_2501_14440.relativeLoss_nonneg`,
  `Papers.arxiv_2501_14440.weightEnergy_apply`
- `Papers.arxiv_2501_14440.matrixFrobNorm_linearGNN_sub_eq_kronecker`,
  `Papers.arxiv_2501_14440.optimalTrainingLoss_eq_colSpaceProj`,
  `Papers.arxiv_2501_14440.trainingLoss_ge_optimalLinear`,
  `Papers.arxiv_2501_14440.trainingLoss_inf_eq_optimalLinear_of_le_hidden`
- `Papers.arxiv_2501_14440.isFullRank_of_matrixFrobNorm_sub_lt`,
  `Papers.arxiv_2501_14440.minSingularValue_add_ge`,
  `Papers.arxiv_2501_14440.isFullRank_mul`,
  `Papers.arxiv_2501_14440.minSingularValue_mul_ge`,
  `Papers.arxiv_2501_14440.smallestPosSingularValue_colSpaceProj_mul_le`
- `Papers.arxiv_2501_14440.contDiff_lossOnWeightVec`,
  `Papers.arxiv_2501_14440.partialGradLoss_eq`,
  `Papers.arxiv_2501_14440.gradient_lossOnWeightVec`,
  `Papers.arxiv_2501_14440.partialGradLoss_first`,
  `Papers.arxiv_2501_14440.partialGradLoss_last`,
  `Papers.arxiv_2501_14440.norm_partialGradLoss_first_sq_ge`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`):
- Section 2.1 (`\label{sec:prelim}`, lines 213–240): `matrixFrobNorm_linearGNN_sub_eq_kronecker`,
  Example 2.2 (`optimalTrainingLoss_eq_colSpaceProj`), `trainingLoss_ge_optimalLinear`,
  `trainingLoss_inf_eq_optimalLinear_of_le_hidden`.
- Section 2.2 (lines 277–353): Lemma 2.3 (`\label{lemma:sgmin_sum}`:
  `isFullRank_of_matrixFrobNorm_sub_lt`, `minSingularValue_add_ge`), Lemma 2.4
  (`\label{lemma:sgmin_product}`: `isFullRank_mul`, `minSingularValue_mul_ge`), Lemma 2.5
  (`\label{lemma:small_singular}`: `smallestPosSingularValue_colSpaceProj_mul_le`).
- Section 3 (`\label{sec:grad_flow}`, lines 417–450): `contDiff_lossOnWeightVec`,
  `partialGradLoss_eq`, `gradient_lossOnWeightVec`, Eq. (3.4) (`partialGradLoss_first`), Eq. (3.5)
  (`norm_partialGradLoss_first_sq_ge`).
-/

public section

namespace Papers.arxiv_2501_14440

open Matrix Filter
open scoped Kronecker InnerProductSpace Topology ContDiff

/-! ### 1. Basic Loss, Vectorization, and Kronecker Identities -/

section BasicLoss

variable {V L : Type*} [Fintype V] [Fintype L] {H : ℕ} {d : Fin (H + 2) → ℕ}
  (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
  (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)

/-- Non-negativity of `trainingLoss`. -/
theorem trainingLoss_nonneg (W : Weights H d) : 0 ≤ trainingLoss X S ι Y W := by
  rw [trainingLoss_def]
  positivity

/-- Non-negativity of `optimalTrainingLoss`. -/
theorem optimalTrainingLoss_nonneg : 0 ≤ optimalTrainingLoss X S ι Y := by
  rw [optimalTrainingLoss_def]
  exact Real.iInf_nonneg (trainingLoss_nonneg X S ι Y)

/-- Global infimum property `optimalTrainingLoss ≤ trainingLoss W`. -/
theorem optimalTrainingLoss_le (W : Weights H d) :
    optimalTrainingLoss X S ι Y ≤ trainingLoss X S ι Y W := by
  rw [optimalTrainingLoss_def]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 (trainingLoss_nonneg X S ι Y)⟩ W

/-- Non-negativity of the relative loss `relativeLoss`. -/
theorem relativeLoss_nonneg (W : Weights H d) : 0 ≤ relativeLoss X S ι Y W := by
  rw [relativeLoss_def, sub_nonneg]
  exact optimalTrainingLoss_le X S ι Y W

/-- Weight energy expands as the sum of squared Frobenius norms of individual layer matrices. -/
theorem weightEnergy_apply (W : Weights H d) :
    weightEnergy W = ∑ ℓ : Fin (H + 1), Matrix.matrixFrobNorm (W ℓ) ^ 2 := by
  rw [weightEnergy_def]

end BasicLoss

section ExampleTwoTwo

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
  {H : ℕ} {d : Fin (H + 2) → ℕ}

private theorem kronecker_mulVec_matrixVecEquiv {m n p q : Type*} [Fintype m] [Fintype n]
    (P : Matrix p m ℝ) (M : Matrix m n ℝ) (Q : Matrix q n ℝ) :
    ((Q ⊗ₖ P) *ᵥ (matrixVecEquiv m n M).ofLp) = (matrixVecEquiv p q (P * M * Qᵀ)).ofLp := by
  ext ⟨j, i⟩
  have h1 : (matrixVecEquiv m n M).ofLp = M.vec := by
    ext ⟨a, b⟩
    exact matrixVecEquiv_apply M (a, b)
  have h2 : (matrixVecEquiv p q (P * M * Qᵀ)).ofLp (j, i) = (P * M * Qᵀ).vec (j, i) := by
    rw [matrixVecEquiv_apply]; rfl
  rw [h1, h2]
  exact congrFun (Matrix.kronecker_mulVec_vec P M Q) (j, i)

/-- Example 2.2 (Kronecker-product reformulation of the linear GNN squared residual):
`‖f(X, W)_{*ℐ} - Y‖_F² = ‖([(X * S^H)_{*ℐ}ᵀ ⊗ I_{d_y}] vec(W_{[1:H+1]}) - vec(Y))‖₂²`. -/
theorem matrixFrobNorm_linearGNN_sub_eq_kronecker
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) :
    let A : Matrix (L × Fin (d (Fin.last (H + 1))))
        (Fin (d 0) × Fin (d (Fin.last (H + 1)))) ℝ :=
      ((X * S ^ H).submatrix id ι)ᵀ ⊗ₖ (1 : Matrix (Fin (d (Fin.last (H + 1))))
        (Fin (d (Fin.last (H + 1)))) ℝ)
    Matrix.matrixFrobNorm ((linearGNN S W X).submatrix id ι - Y) ^ 2 =
      ‖A.toEuclideanLin (matrixVecEquiv _ _ (weightProduct W)) - matrixVecEquiv _ _ Y‖ ^ 2 := by
  intro A
  rw [← norm_matrixVecEquiv, submatrix_linearGNN]
  congr 1
  have hmul : A.toEuclideanLin (matrixVecEquiv _ _ (weightProduct W)) =
      matrixVecEquiv _ _ (weightProduct W * (X * S ^ H).submatrix id ι) := by
    ext ⟨j, i⟩
    change (A *ᵥ (matrixVecEquiv _ _ (weightProduct W)).ofLp) (j, i) =
      (matrixVecEquiv _ _ (weightProduct W * (X * S ^ H).submatrix id ι)).ofLp (j, i)
    have hkr := kronecker_mulVec_matrixVecEquiv (1 : Matrix (Fin (d (Fin.last (H + 1))))
        (Fin (d (Fin.last (H + 1)))) ℝ) (weightProduct W) ((X * S ^ H).submatrix id ι)ᵀ
    simpa [A, Matrix.one_mul, Matrix.transpose_transpose] using congrFun hkr (j, i)
  rw [hmul, ← map_sub]

private theorem norm_frob_sub_eq_kronecker {m n l : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype l]
    (R : Matrix n l ℝ) (Y : Matrix m l ℝ) (M : Matrix m n ℝ) :
    Matrix.matrixFrobNorm (M * R - Y) ^ 2 =
      ‖(Rᵀ ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin (matrixVecEquiv m n M) -
        matrixVecEquiv m l Y‖ ^ 2 := by
  rw [← norm_matrixVecEquiv]
  congr 1
  have hmul : (Rᵀ ⊗ₖ (1 : Matrix m m ℝ)).toEuclideanLin (matrixVecEquiv m n M) =
      matrixVecEquiv m l (M * R) := by
    ext ⟨j, i⟩
    change ((Rᵀ ⊗ₖ (1 : Matrix m m ℝ)) *ᵥ (matrixVecEquiv m n M).ofLp) (j, i) =
      (matrixVecEquiv m l (M * R)).ofLp (j, i)
    have hkr := kronecker_mulVec_matrixVecEquiv (1 : Matrix m m ℝ) M Rᵀ
    simpa [Matrix.one_mul, Matrix.transpose_transpose] using congrFun hkr (j, i)
  rw [hmul, ← map_sub]

/-- Lower bound comparing `trainingLoss` against the unconstrained end-to-end linear least-squares
problem `inf_{W : ℝ^{d_y × d_x}} (1 / m) ‖W (X S^H)_{*ℐ} - Y‖_F²` (Section 2.1, Eq. 2.2ff). -/
theorem trainingLoss_ge_optimalLinear
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) :
    (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
        Matrix.matrixFrobNorm (Wlin * (X * S ^ H).submatrix id ι - Y) ^ 2 /
          ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) ≤
      trainingLoss X S ι Y W := by
  have hmem :
      Matrix.matrixFrobNorm (weightProduct W * (X * S ^ H).submatrix id ι - Y) ^ 2 /
          ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) =
        trainingLoss X S ι Y W := by
    rw [trainingLoss_def, submatrix_linearGNN]
  rw [← hmem]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ by positivity⟩ (weightProduct W)

/-- Example 2.2: the unconstrained linear least-squares infimum equals
`(1 / m) ‖P_{[(X S^H)_{*ℐ}ᵀ ⊗ I_{d_y}]} vec(Y) - vec(Y)‖₂²`. -/
theorem optimalTrainingLoss_eq_colSpaceProj [DecidableEq L]
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) :
    let R : Matrix (L × Fin (d (Fin.last (H + 1))))
        (Fin (d 0) × Fin (d (Fin.last (H + 1)))) ℝ :=
      ((X * S ^ H).submatrix id ι)ᵀ ⊗ₖ (1 : Matrix (Fin (d (Fin.last (H + 1))))
        (Fin (d (Fin.last (H + 1)))) ℝ)
    (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
        Matrix.matrixFrobNorm (Wlin * (X * S ^ H).submatrix id ι - Y) ^ 2) =
      ‖(colSpaceProj R).toEuclideanLin (matrixVecEquiv _ _ Y) - matrixVecEquiv _ _ Y‖ ^ 2 := by
  intro R
  let A : EuclideanSpace ℝ (Fin (d 0) × Fin (d (Fin.last (H + 1)))) →L[ℝ]
      EuclideanSpace ℝ (L × Fin (d (Fin.last (H + 1)))) :=
    LinearMap.toContinuousLinearMap R.toEuclideanLin
  let y : EuclideanSpace ℝ (L × Fin (d (Fin.last (H + 1)))) := matrixVecEquiv _ _ Y
  let wMP : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ :=
    (matrixVecEquiv _ _).symm (A.toLinearMap.moorePenroseInverse y)
  have hls : A.IsLeastSquaresSol y (matrixVecEquiv _ _ wMP) := by
    simpa [wMP] using ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse A y
  have hproj : A (matrixVecEquiv _ _ wMP) = (colSpaceProj R).toEuclideanLin y := by
    rw [colSpaceProj_eq_colProj, Matrix.toEuclideanLin_colProj]
    exact ContinuousLinearMap.isLeastSquaresSol_iff_apply_eq_starProjection.mp hls
  apply le_antisymm
  · refine (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩ wMP).trans_eq ?_
    rw [norm_frob_sub_eq_kronecker]
    change ‖A (matrixVecEquiv _ _ wMP) - y‖ ^ 2 = ‖(colSpaceProj R).toEuclideanLin y - y‖ ^ 2
    rw [hproj]
  · refine le_ciInf fun Wlin ↦ ?_
    rw [norm_frob_sub_eq_kronecker, ← hproj]
    exact (ContinuousLinearMap.isLeastSquaresSol_iff_sq.mp hls) (matrixVecEquiv _ _ Wlin)

private theorem exists_weights_product_eq_of_le_hidden {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ)
    (M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ) :
    ∃ W : Weights H d, weightProduct W = M := by
  let k : ℕ := min (d 0) (d (Fin.last (H + 1)))
  have hkd_0 : k ≤ d 0 := min_le_left _ _
  have hkd_last : k ≤ d (Fin.last (H + 1)) := min_le_right _ _
  have hpref_succ_entry : ∀ (W : Weights H d) (ℓ : Fin (H + 1))
      (i : Fin (d ℓ.succ)) (j : Fin (d 0)),
      prefixWeightProduct W ℓ.succ i j =
        ∑ b : Fin (d ℓ.castSucc), W ℓ i b * prefixWeightProduct W ℓ.castSucc b j := by
    intro W ℓ i j
    rw [prefixWeightProduct_succ, Matrix.mul_apply]
  have hpref_zero_entry : ∀ (W : Weights H d) (i : Fin (d 0)) (j : Fin (d 0)),
      prefixWeightProduct W 0 i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
    intro W i j
    simp [prefixWeightProduct_zero, Matrix.one_apply, Fin.ext_iff]
  have hpref_cast_zero_entry : ∀ (W : Weights H d)
      (i : Fin (d (0 : Fin (H + 1)).castSucc)) (j : Fin (d 0)),
      prefixWeightProduct W (0 : Fin (H + 1)).castSucc i j =
        if (i : ℕ) = (j : ℕ) then 1 else 0 := by
    intro W i j
    exact hpref_zero_entry W i j
  by_cases hH0 : H = 0
  · subst hH0
    let W0 : Weights 0 d := fun ℓ ↦
      Matrix.of fun i j ↦
        if hi : (i : ℕ) < d (Fin.last 1) then
          if hj : (j : ℕ) < d 0 then M ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0
    refine ⟨W0, ?_⟩
    rw [weightProduct_def]
    ext i j
    change prefixWeightProduct W0 (0 : Fin 1).succ i j = M i j
    rw [hpref_succ_entry]
    simp_rw [hpref_cast_zero_entry W0, mul_ite, mul_one, mul_zero]
    let j0 : Fin (d (0 : Fin 1).castSucc) := ⟨j.1, j.2⟩
    rw [Finset.sum_eq_single j0]
    · simp [W0, j0]
    · intro b _ hb
      have hbne : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hb (Fin.ext h)
      simp [hbne]
    · simp
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH0
    let W : Weights H d := fun ℓ ↦
      if hℓ0 : (ℓ : ℕ) = 0 then
        if h0 : k = d 0 then
          Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
            if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
        else
          have hdl : d ℓ.castSucc = d 0 := congrArg d (Fin.ext hℓ0)
          Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
            if hlt : (i : ℕ) < k then
              M ⟨i.1, hlt.trans_le hkd_last⟩ ⟨j.1, hdl ▸ j.2⟩
            else 0
      else if hℓH : (ℓ : ℕ) = H then
        if h0 : k = d 0 then
          have hds : d ℓ.succ = d (Fin.last (H + 1)) :=
            congrArg d (Fin.ext (by simp [hℓH]))
          Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
            if hlt : (j : ℕ) < k then
              M ⟨i.1, hds ▸ i.2⟩ ⟨j.1, hlt.trans_le hkd_0⟩
            else 0
        else
          Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
            if (i : ℕ) = (j : ℕ) then (1 : ℝ) else 0
      else
        Matrix.of fun (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) ↦
          if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < k then (1 : ℝ) else 0
    have hpref_mid : ∀ m : ℕ, (hm1 : 1 ≤ m) → (hmH : m ≤ H) →
        ∀ (i : Fin (d ⟨m, by omega⟩)) (j : Fin (d 0)),
          prefixWeightProduct W ⟨m, by omega⟩ i j =
            if k = d 0 then
              if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < k then (1 : ℝ) else 0
            else
              if hlt : (i : ℕ) < k then M ⟨i.1, hlt.trans_le hkd_last⟩ j else 0 := by
      intro m
      induction m with
      | zero => intro hm1; omega
      | succ m ih =>
        intro _ hmH i j
        let ℓ : Fin (H + 1) := ⟨m, by omega⟩
        change prefixWeightProduct W ℓ.succ i j = _
        rw [hpref_succ_entry]
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · have hpf0 : ∀ b : Fin (d ℓ.castSucc),
              prefixWeightProduct W ℓ.castSucc b j =
                if (b : ℕ) = (j : ℕ) then 1 else 0 := fun b ↦
            hpref_cast_zero_entry W b j
          simp_rw [hpf0, mul_ite, mul_one, mul_zero]
          let j0 : Fin (d ℓ.castSucc) := ⟨j.1, j.2⟩
          rw [Finset.sum_eq_single j0]
          · have hW0 : W ℓ i j0 =
                if h0 : k = d 0 then
                  if (i : ℕ) = (j0 : ℕ) then (1 : ℝ) else 0
                else
                  if hlt : (i : ℕ) < k then M ⟨i.1, hlt.trans_le hkd_last⟩ j else 0 := by
              dsimp only [W]
              have hℓ0 : (ℓ : ℕ) = 0 := rfl
              rw [dite_eq_left_of_eq_true (eq_true hℓ0)]
              by_cases h0 : k = d 0
              · simp [h0]
              · simp [h0, j0]
            rw [hW0]
            by_cases h0 : k = d 0
            · simp only [h0, ↓reduceDIte, ↓reduceIte, j0]
              have hjj : (j : ℕ) < d 0 := j.2
              by_cases hij : (i : ℕ) = (j : ℕ)
              · simp [hij, hjj]
              · simp [hij]
            · simp only [h0, ↓reduceDIte, ↓reduceIte, j0, ↓reduceIte]
          · intro b _ hb
            have hbne : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hb (Fin.ext h)
            simp [hbne]
          · simp
        · have hℓ0 : (ℓ : ℕ) ≠ 0 := by simp [ℓ]; omega
          have hℓH : (ℓ : ℕ) ≠ H := by simp [ℓ]; omega
          have hm_le_H : m ≤ H := by omega
          have hd_mid : k ≤ d ℓ.castSucc := by
            have hidx : (⟨m - 1, by omega⟩ : Fin H).castSucc.succ = ℓ.castSucc :=
              Fin.ext (by simp [ℓ]; omega)
            simpa [hidx, k] using hd ⟨m - 1, by omega⟩
          have hih : ∀ b : Fin (d ℓ.castSucc),
              prefixWeightProduct W ℓ.castSucc b j =
                if k = d 0 then
                  if (b : ℕ) = (j : ℕ) ∧ (b : ℕ) < k then (1 : ℝ) else 0
                else
                  if hlt : (b : ℕ) < k then M ⟨b.1, hlt.trans_le hkd_last⟩ j else 0 :=
            fun b ↦ ih hm_pos hm_le_H b j
          have hWℓ : ∀ b : Fin (d ℓ.castSucc),
              W ℓ i b = if (i : ℕ) = (b : ℕ) ∧ (i : ℕ) < k then (1 : ℝ) else 0 := fun b ↦ by
            dsimp only [W]
            rw [dite_eq_right_of_eq_false (eq_false hℓ0),
              dite_eq_right_of_eq_false (eq_false hℓH)]
            rfl
          simp_rw [hWℓ, hih]
          by_cases h0 : k = d 0
          · simp only [h0, ↓reduceIte]
            by_cases hlt : (i : ℕ) < d 0 ∧ (j : ℕ) < d 0 ∧ (i : ℕ) = (j : ℕ)
            · rcases hlt with ⟨hi, hj, hij⟩
              let t : Fin (d ℓ.castSucc) := ⟨i.1, lt_of_lt_of_le (h0.symm ▸ hi) hd_mid⟩
              rw [Finset.sum_eq_single t]
              · simp [t, hij]
              · intro b _ hb
                have hbne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
                simp [hbne]
              · simp
            · have hzero : (if (i : ℕ) = (j : ℕ) ∧ (i : ℕ) < d 0 then (1 : ℝ) else 0) = 0 := by
                split_ifs with h
                · exfalso; exact hlt ⟨h.2, h.1 ▸ h.2, h.1⟩
                · rfl
              rw [hzero]
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              have hzero' : ¬((i : ℕ) = (b : ℕ) ∧ (i : ℕ) < d 0 ∧
                  (b : ℕ) = (j : ℕ) ∧ (b : ℕ) < d 0) := by
                intro h
                exact hlt ⟨h.2.1, h.2.2.1 ▸ h.2.2.2, h.1.trans h.2.2.1⟩
              split_ifs with h1 h2
              · exfalso; exact hzero' ⟨h1.1, h1.2, h2.1, h2.2⟩
              · ring
              · ring
              · ring
          · simp only [h0, ↓reduceIte]
            by_cases hi : (i : ℕ) < k
            · let t : Fin (d ℓ.castSucc) := ⟨i.1, lt_of_lt_of_le hi hd_mid⟩
              rw [Finset.sum_eq_single t]
              · simp [t, hi]
              · intro b _ hb
                have hbne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
                simp [hbne]
              · simp
            · simp only [hi, ↓reduceDIte]
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              simp
    refine ⟨W, ?_⟩
    rw [weightProduct_def]
    let ℓlast : Fin (H + 1) := Fin.last H
    have hl0 : (ℓlast : ℕ) ≠ 0 := by simp [ℓlast]; omega
    have hlH : (ℓlast : ℕ) = H := by simp [ℓlast]
    have hd_last : k ≤ d ℓlast.castSucc := by
      have hidx : (⟨H - 1, by omega⟩ : Fin H).castSucc.succ = ℓlast.castSucc :=
        Fin.ext (by simp [ℓlast]; omega)
      simpa [hidx, k] using hd ⟨H - 1, by omega⟩
    ext i j
    change prefixWeightProduct W ℓlast.succ i j = M i j
    rw [hpref_succ_entry]
    have hih : ∀ b : Fin (d ℓlast.castSucc),
        prefixWeightProduct W ℓlast.castSucc b j =
          if k = d 0 then
            if (b : ℕ) = (j : ℕ) ∧ (b : ℕ) < k then (1 : ℝ) else 0
          else
            if hlt : (b : ℕ) < k then M ⟨b.1, hlt.trans_le hkd_last⟩ j else 0 :=
      fun b ↦ hpref_mid H hHpos le_rfl b j
    simp_rw [hih]
    by_cases h0 : k = d 0
    · simp only [h0, ↓reduceIte]
      have hW_last : ∀ b : Fin (d ℓlast.castSucc),
          W ℓlast i b =
            if hlt : (b : ℕ) < k then M i ⟨b.1, hlt.trans_le hkd_0⟩ else 0 := fun b ↦ by
        dsimp only [W]
        rw [dite_eq_right_of_eq_false (eq_false hl0), dite_eq_left_of_eq_true (eq_true hlH),
          dite_eq_left_of_eq_true (eq_true h0)]
        rfl
      simp_rw [hW_last]
      have hj : (j : ℕ) < k := h0.symm ▸ j.2
      let t : Fin (d ℓlast.castSucc) := ⟨j.1, lt_of_lt_of_le hj hd_last⟩
      rw [Finset.sum_eq_single t]
      · simp [t, hj]
      · intro b _ hb
        have hbne : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hb (Fin.ext h)
        simp [hbne]
      · simp
    · have hk_eq_y : k = d (Fin.last (H + 1)) :=
        (min_choice (d 0) (d (Fin.last (H + 1)))).resolve_left h0
      simp only [h0, ↓reduceIte]
      have hW_last : ∀ b : Fin (d ℓlast.castSucc),
          W ℓlast i b = if (i : ℕ) = (b : ℕ) then (1 : ℝ) else 0 := fun b ↦ by
        dsimp only [W]
        rw [dite_eq_right_of_eq_false (eq_false hl0), dite_eq_left_of_eq_true (eq_true hlH),
          dite_eq_right_of_eq_false (eq_false h0)]
        rfl
      simp_rw [hW_last]
      have hi : (i : ℕ) < k := hk_eq_y.symm ▸ i.2
      let t : Fin (d ℓlast.castSucc) := ⟨i.1, lt_of_lt_of_le hi hd_last⟩
      rw [Finset.sum_eq_single t]
      · simp [t, hi]
      · intro b _ hb
        have hbne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
        simp [hbne]
      · simp

/-- When every hidden dimension satisfies `d_ℓ ≥ min(d_x, d_y)`, the infimum of `trainingLoss`
coincides with the linear least-squares infimum over `Matrix (Fin d_y) (Fin d_x) ℝ`
(Section 4, line 538). -/
theorem trainingLoss_inf_eq_optimalLinear_of_le_hidden
    (hd : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) :
    optimalTrainingLoss X S ι Y =
      ⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
        Matrix.matrixFrobNorm (Wlin * (X * S ^ H).submatrix id ι - Y) ^ 2 /
          ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) := by
  apply le_antisymm
  · refine le_ciInf fun M ↦ ?_
    obtain ⟨W, rfl⟩ := exists_weights_product_eq_of_le_hidden hd M
    simpa [trainingLoss_def, submatrix_linearGNN] using optimalTrainingLoss_le X S ι Y W
  · rw [optimalTrainingLoss_def]
    exact le_ciInf (trainingLoss_ge_optimalLinear X S ι Y)

end ExampleTwoTwo

/-! ### 2. Full-Rank Perturbation, Product Singular-Value Bound, and Smallest Nonzero SV -/

section MatrixLemmas

/-- Weyl lower bound for `minSingularValue` under matrix perturbation
(Section 2.2, Lemma 2.3, Eq. 2.4). -/
theorem minSingularValue_add_ge {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (P Q : Matrix m n ℝ) :
    minSingularValue P - Matrix.matrixFrobNorm Q ≤ minSingularValue (P + Q) := by
  rw [minSingularValue_def, minSingularValue_def]
  have hweyl :=
    Matrix.abs_singularValue_sub_le (P + Q) P (min (Fintype.card m) (Fintype.card n) - 1)
  rw [add_sub_cancel_left] at hweyl
  have hnorm : Matrix.spectralNorm Q ≤ Matrix.matrixFrobNorm Q := by
    rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
    exact Matrix.spectralNorm_le_frobenius_norm Q
  linarith [(abs_le.mp hweyl).1]

/-- Lemma 2.3: if `‖Q‖_F < σ_min(P)` (which implies `P` is full rank),
then `P + Q` is full rank with `σ_min(P + Q) ≥ σ_min(P) - ‖Q‖_F`.
(Also holds vacuously when `min |m| |n| = 0` since `rank = 0`.) -/
theorem isFullRank_of_matrixFrobNorm_sub_lt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P Q : Matrix m n ℝ} (hQ : Matrix.matrixFrobNorm Q < minSingularValue P) :
    IsFullRank (P + Q) ∧
      minSingularValue P - Matrix.matrixFrobNorm Q ≤ minSingularValue (P + Q) := by
  have hge := minSingularValue_add_ge P Q
  refine ⟨?_, hge⟩
  rw [isFullRank_iff]
  set k := min (Fintype.card m) (Fintype.card n)
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hr_le : (P + Q).rank ≤ k := by
      rw [le_min_iff]
      exact ⟨(P + Q).rank_le_card_height, (P + Q).rank_le_card_width⟩
    omega
  · have hpos : 0 < (P + Q).singularValue (k - 1) := by
      have : 0 < minSingularValue (P + Q) := by linarith
      simpa [minSingularValue_def, k] using this
    have hlt_rank : k - 1 < (P + Q).rank :=
      (Matrix.singularValue_pos_iff (P + Q) (k - 1)).mp hpos
    have hle_rank : (P + Q).rank ≤ k := by
      rw [le_min_iff]
      exact ⟨(P + Q).rank_le_card_height, (P + Q).rank_le_card_width⟩
    omega

/-- Full rank is preserved under matrix multiplication when `d ≥ d' ≥ d''`
(Lemma 2.4, rank part via Sylvester / injective linear maps). -/
theorem isFullRank_mul {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    {P : Matrix m p ℝ} {Q : Matrix p n ℝ}
    (hmp : Fintype.card p ≤ Fintype.card m) (hpn : Fintype.card n ≤ Fintype.card p)
    (hP : IsFullRank P) (hQ : IsFullRank Q) :
    IsFullRank (P * Q) := by
  rw [isFullRank_iff, min_eq_right (hpn.trans hmp)]
  rw [isFullRank_iff, min_eq_right hmp] at hP
  rw [isFullRank_iff, min_eq_right hpn] at hQ
  rw [Matrix.rank_eq_card_iff_mulVec_injective] at hP hQ ⊢
  intro x y hxy
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
  exact hQ (hP hxy)

/-- Lemma 2.4: if `P : Matrix m p ℝ` and `Q : Matrix p n ℝ` are
full rank with `|m| ≥ |p| ≥ |n|`, then `P * Q` is full rank and
`σ_min(P) * σ_min(Q) ≤ σ_min(P * Q)`. -/
theorem minSingularValue_mul_ge {m p n : Type*} [Fintype m]
    [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    {P : Matrix m p ℝ} {Q : Matrix p n ℝ}
    (hmp : Fintype.card p ≤ Fintype.card m) (hpn : Fintype.card n ≤ Fintype.card p)
    (hP : IsFullRank P) (hQ : IsFullRank Q) :
    IsFullRank (P * Q) ∧ minSingularValue P * minSingularValue Q ≤ minSingularValue (P * Q) := by
  refine ⟨isFullRank_mul hmp hpn hP hQ, ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn0 | hn_pos
  · have hsub : IsEmpty n := Fintype.card_eq_zero_iff.mp hn0
    have hQ0 : Q = 0 := Matrix.ext fun _ j ↦ False.elim (hsub.false j)
    simp [minSingularValue_def, hQ0]
  · have hp_pos : 0 < Fintype.card p := lt_of_lt_of_le hn_pos hpn
    let Aclm : EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ m :=
      LinearMap.toContinuousLinearMap P.toEuclideanLin
    let Bclm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ p :=
      LinearMap.toContinuousLinearMap Q.toEuclideanLin
    have hA_inj : Function.Injective P.toEuclideanLin := by
      have hPr : P.rank = Fintype.card p := by
        simpa [isFullRank_iff, min_eq_right hmp] using hP
      have hmul : Function.Injective P.mulVec :=
        (Matrix.rank_eq_card_iff_mulVec_injective P).mp hPr
      intro u v huv
      exact WithLp.ofLp_injective 2 (hmul (congrArg WithLp.ofLp huv))
    have hkerA : LinearMap.ker Aclm.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr hA_inj
    have hB_inj : Function.Injective Q.toEuclideanLin := by
      have hQr : Q.rank = Fintype.card n := by
        simpa [isFullRank_iff, min_eq_right hpn] using hQ
      have hmul : Function.Injective Q.mulVec :=
        (Matrix.rank_eq_card_iff_mulVec_injective Q).mp hQr
      intro u v huv
      exact WithLp.ofLp_injective 2 (hmul (congrArg WithLp.ofLp huv))
    have hkerB : LinearMap.ker Bclm.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr hB_inj
    have hP_sm : minSingularValue P = Aclm.smallestNonzeroSingularValue := by
      have hr : P.rank = Fintype.card p := by
        simpa [isFullRank_iff, min_eq_right hmp] using hP
      rw [minSingularValue_def, min_eq_right hmp,
        ContinuousLinearMap.smallestNonzeroSingularValue_def]
      have hfin : Module.finrank ℝ (LinearMap.range Aclm.toLinearMap) = Fintype.card p := by
        change Module.finrank ℝ (LinearMap.range P.toEuclideanLin) = Fintype.card p
        rw [← P.rank_eq_finrank_range_toEuclideanLin, hr]
      rw [hfin, ite_eq_right]
      · rfl
      · intro h0; exact absurd h0 hp_pos.ne'
    have hQ_sm : minSingularValue Q = Bclm.smallestNonzeroSingularValue := by
      have hr : Q.rank = Fintype.card n := by
        simpa [isFullRank_iff, min_eq_right hpn] using hQ
      rw [minSingularValue_def, min_eq_right hpn,
        ContinuousLinearMap.smallestNonzeroSingularValue_def]
      have hfin : Module.finrank ℝ (LinearMap.range Bclm.toLinearMap) = Fintype.card n := by
        change Module.finrank ℝ (LinearMap.range Q.toEuclideanLin) = Fintype.card n
        rw [← Q.rank_eq_finrank_range_toEuclideanLin, hr]
      rw [hfin, ite_eq_right]
      · rfl
      · intro h0; exact absurd h0 hn_pos.ne'
    have hcomp_lin : (Aclm.comp Bclm).toLinearMap = (P * Q).toEuclideanLin := by
      ext x i
      change (P *ᵥ (Q *ᵥ x.ofLp)) i = ((P * Q) *ᵥ x.ofLp) i
      rw [Matrix.mulVec_mulVec]
    have hPQ_sm :
        minSingularValue (P * Q) = (Aclm.comp Bclm).smallestNonzeroSingularValue := by
      have hr : (P * Q).rank = Fintype.card n := by
        simpa [isFullRank_iff, min_eq_right (hpn.trans hmp)] using isFullRank_mul hmp hpn hP hQ
      rw [minSingularValue_def, min_eq_right (hpn.trans hmp),
        ContinuousLinearMap.smallestNonzeroSingularValue_def]
      have hfin :
          Module.finrank ℝ (LinearMap.range (Aclm.comp Bclm).toLinearMap) = Fintype.card n := by
        rw [hcomp_lin, ← (P * Q).rank_eq_finrank_range_toEuclideanLin, hr]
      rw [hfin, ite_eq_right]
      · rw [hcomp_lin]; rfl
      · intro h0; exact absurd h0 hn_pos.ne'
    rw [hP_sm, hQ_sm, hPQ_sm]
    have hPQ_ne : Aclm.comp Bclm ≠ 0 := by
      intro h0
      have hfin0 : Module.finrank ℝ (LinearMap.range (Aclm.comp Bclm).toLinearMap) = 0 := by
        rw [h0]; simp
      have hr : (P * Q).rank = Fintype.card n := by
        simpa [isFullRank_iff, min_eq_right (hpn.trans hmp)] using isFullRank_mul hmp hpn hP hQ
      rw [hcomp_lin, ← (P * Q).rank_eq_finrank_range_toEuclideanLin, hr] at hfin0
      exact hn_pos.ne' hfin0
    obtain ⟨v, _, hv_norm, hv_eq⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hPQ_ne
    have hv_A : Aclm.smallestNonzeroSingularValue * ‖Bclm v‖ ≤ ‖(Aclm.comp Bclm) v‖ :=
      Aclm.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal (by simp [hkerA])
    have hv_B : Bclm.smallestNonzeroSingularValue * ‖v‖ ≤ ‖Bclm v‖ :=
      Bclm.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal (by simp [hkerB])
    rw [hv_norm, mul_one] at hv_B
    have hcalc :=
      (mul_le_mul_of_nonneg_left hv_B Aclm.smallestNonzeroSingularValue_nonneg).trans hv_A
    rwa [hv_eq] at hcalc

/-- Lemma 2.5: for any `R : Matrix m n ℝ` and
`x : EuclideanSpace ℝ n`,
`smallestPosSingularValue R * ‖(colSpaceProj Rᵀ).toEuclideanLin x‖ ≤ ‖R.toEuclideanLin x‖`. -/
theorem smallestPosSingularValue_colSpaceProj_mul_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    smallestPosSingularValue R * ‖(colSpaceProj Rᵀ).toEuclideanLin x‖ ≤
      ‖R.toEuclideanLin x‖ := by
  let A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap R.toEuclideanLin
  have hsm : smallestPosSingularValue R = A.smallestNonzeroSingularValue := by
    rw [smallestPosSingularValue_def, ContinuousLinearMap.smallestNonzeroSingularValue_def,
      R.rank_eq_finrank_range_toEuclideanLin]
    rfl
  have hrange_ker : LinearMap.range Rᵀ.toEuclideanLin = (LinearMap.ker A.toLinearMap)ᗮ := by
    have hadj : Rᵀ.toEuclideanLin = LinearMap.adjoint A.toLinearMap := by
      have hconj : Rᵀ = Rᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    rw [hadj, LinearMap.orthogonal_ker]
  have hproj : (colSpaceProj Rᵀ).toEuclideanLin x =
      (LinearMap.ker A.toLinearMap)ᗮ.starProjection x := by
    rw [colSpaceProj_eq_colProj, Matrix.toEuclideanLin_colProj]
    exact congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ n) ↦ S.starProjection x) hrange_ker
  rw [hsm, hproj]
  have hmem : (LinearMap.ker A.toLinearMap)ᗮ.starProjection x ∈
      (LinearMap.ker A.toLinearMap)ᗮ := Submodule.starProjection_apply_mem _ x
  have hcoer := A.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hmem
  have hdiff : x - (LinearMap.ker A.toLinearMap)ᗮ.starProjection x ∈
      LinearMap.ker A.toLinearMap :=
    (congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ n) ↦
      x - (LinearMap.ker A.toLinearMap)ᗮ.starProjection x ∈ S)
      (LinearMap.ker A.toLinearMap).orthogonal_orthogonal).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := (LinearMap.ker A.toLinearMap)ᗮ) x)
  have hAx : A ((LinearMap.ker A.toLinearMap)ᗮ.starProjection x) = A x := by
    rw [← sub_eq_zero, ← map_sub]
    have := LinearMap.mem_ker.mp hdiff
    rwa [← neg_sub, map_neg, neg_eq_zero] at this
  simpa [A, hAx] using hcoer

/-- Matrix Frobenius norm version of Lemma 2.5: for `R : Matrix m n ℝ` and `Z : Matrix p n ℝ`,
`smallestPosSingularValue R * ‖Z * colSpaceProj Rᵀ‖_F ≤ ‖Z * Rᵀ‖_F`. -/
theorem smallestPosSingularValue_mul_matrixFrobNorm_colSpaceProj_le {m n p : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
    (R : Matrix m n ℝ) (Z : Matrix p n ℝ) :
    smallestPosSingularValue R * Matrix.matrixFrobNorm (Z * colSpaceProj Rᵀ) ≤
      Matrix.matrixFrobNorm (Z * Rᵀ) := by
  have hrow : ∀ i : p,
      smallestPosSingularValue R ^ 2 *
          ‖(colSpaceProj Rᵀ).toEuclideanLin (WithLp.toLp 2 (Z i))‖ ^ 2 ≤
        ‖R.toEuclideanLin (WithLp.toLp 2 (Z i))‖ ^ 2 := fun i ↦ by
    have h1 := smallestPosSingularValue_colSpaceProj_mul_le R (WithLp.toLp 2 (Z i))
    have hnn : 0 ≤ smallestPosSingularValue R := by
      rw [smallestPosSingularValue_def]
      split_ifs
      · exact le_rfl
      · exact R.toEuclideanLin.singularValues_nonneg _
    have hprod_nn :
        0 ≤ smallestPosSingularValue R *
          ‖(colSpaceProj Rᵀ).toEuclideanLin (WithLp.toLp 2 (Z i))‖ :=
      mul_nonneg hnn (norm_nonneg _)
    calc smallestPosSingularValue R ^ 2 *
          ‖(colSpaceProj Rᵀ).toEuclideanLin (WithLp.toLp 2 (Z i))‖ ^ 2
        = (smallestPosSingularValue R *
            ‖(colSpaceProj Rᵀ).toEuclideanLin (WithLp.toLp 2 (Z i))‖) ^ 2 := by ring
      _ ≤ ‖R.toEuclideanLin (WithLp.toLp 2 (Z i))‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (R.toEuclideanLin (WithLp.toLp 2 (Z i))), hprod_nn])
            h1
  have hsum :
      smallestPosSingularValue R ^ 2 * Matrix.matrixFrobNorm (Z * colSpaceProj Rᵀ) ^ 2 ≤
        Matrix.matrixFrobNorm (Z * Rᵀ) ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcol : ∑ j : n, ‖(Z * colSpaceProj Rᵀ) i j‖ ^ 2 =
        ‖(colSpaceProj Rᵀ).toEuclideanLin (WithLp.toLp 2 (Z i))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsymm : (colSpaceProj Rᵀ)ᵀ = colSpaceProj Rᵀ := by
        rw [colSpaceProj_eq_colProj]
        simpa using (Matrix.isHermitian_colProj Rᵀ).eq
      have hentry :
          (Z * colSpaceProj Rᵀ) i j =
            ((colSpaceProj Rᵀ).toEuclideanLin (WithLp.toLp 2 (Z i))).ofLp j := by
        change ∑ k : n, Z i k * colSpaceProj Rᵀ k j = ∑ k : n, colSpaceProj Rᵀ j k * Z i k
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hkj : colSpaceProj Rᵀ k j = colSpaceProj Rᵀ j k := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm j) k
        rw [hkj, mul_comm]
      rw [hentry, Real.norm_eq_abs, sq_abs]
    have hR : ∑ j : m, ‖(Z * Rᵀ) i j‖ ^ 2 =
        ‖R.toEuclideanLin (WithLp.toLp 2 (Z i))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : (Z * Rᵀ) i j = (R.toEuclideanLin (WithLp.toLp 2 (Z i))).ofLp j := by
        change ∑ k : n, Z i k * R j k = ∑ k : n, R j k * Z i k
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hentry, Real.norm_eq_abs, sq_abs]
    rw [hcol, hR]
    exact hrow i
  refine le_of_sq_le_sq ?_ (Matrix.matrixFrobNorm_nonneg _)
  rw [mul_pow]
  exact hsum

end MatrixLemmas

/-! ### 3. Loss Smoothness and Explicit Partial Gradient Formulas -/

section LossCalculus

open scoped Matrix.Norms.Elementwise

variable {V L : Type*} [Fintype V] [Fintype L]
  {H : ℕ} {d : Fin (H + 2) → ℕ}
  (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
  (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)

private noncomputable def evalWeightVec (H : ℕ) (d : Fin (H + 2) → ℕ)
    (w : WeightVec H d) (ℓ : Fin (H + 1)) :
    Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ :=
  (matrixVecEquiv _ _).symm (w.ofLp ℓ)

private lemma contDiff_evalWeightVec (H : ℕ) (d : Fin (H + 2) → ℕ) (ℓ : Fin (H + 1)) :
    ContDiff ℝ ⊤ (fun w : WeightVec H d ↦ evalWeightVec H d w ℓ) := by
  let toPi : WeightVec H d →L[ℝ]
      (ℓ' : Fin (H + 1)) → EuclideanSpace ℝ (Fin (d ℓ'.castSucc) × Fin (d ℓ'.succ)) :=
    (WithLp.linearEquiv 2 ℝ _).toContinuousLinearMap
  let Lmap : WeightVec H d →L[ℝ] Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ :=
    LinearMap.toContinuousLinearMap
      (((matrixVecEquiv _ _).symm.toLinearMap).comp
        ((LinearMap.proj (R := ℝ) ℓ).comp toPi.toLinearMap))
  change ContDiff ℝ ⊤ (fun w ↦ Lmap w)
  exact Lmap.contDiff

private lemma contDiff_prefixWeightProduct (H : ℕ) (d : Fin (H + 2) → ℕ)
    (k : Fin (H + 2)) :
    ContDiff ℝ ⊤
      (fun w : WeightVec H d ↦ prefixWeightProduct ((weightsVecEquiv H d).symm w) k) := by
  induction k using Fin.induction with
  | zero =>
    simpa [prefixWeightProduct_zero] using contDiff_const
  | succ ℓ ih =>
    have hrew : (fun w : WeightVec H d ↦
          prefixWeightProduct ((weightsVecEquiv H d).symm w) ℓ.succ) =
        fun w ↦ evalWeightVec H d w ℓ *
          prefixWeightProduct ((weightsVecEquiv H d).symm w) ℓ.castSucc := by
      ext w i j
      rw [prefixWeightProduct_succ, weightsVecEquiv_symm_apply]
      rfl
    rw [hrew]
    exact ContDiff.matrix_mul (contDiff_evalWeightVec H d ℓ) ih

/-- The vectorized linear GNN training loss `lossOnWeightVec X S ι Y` is smooth (`C^∞`) on
`WeightVec H d` (used in Section 3 for Chatterjee's local PŁ theorem and Section 5 for `C²`
Hessian boundedness). -/
theorem contDiff_lossOnWeightVec :
    ContDiff ℝ ⊤ (lossOnWeightVec X S ι Y) := by
  classical
  let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
  have hprod : ContDiff ℝ ⊤ (fun w : WeightVec H d ↦
      weightProduct ((weightsVecEquiv H d).symm w) * R - Y) := by
    simp only [weightProduct_def]
    exact (ContDiff.matrix_mul
      (contDiff_prefixWeightProduct H d (Fin.last (H + 1))) contDiff_const).sub contDiff_const
  let Lvec :
      Matrix (Fin (d (Fin.last (H + 1)))) L ℝ →L[ℝ]
        EuclideanSpace ℝ (L × Fin (d (Fin.last (H + 1)))) :=
    (matrixVecEquiv (Fin (d (Fin.last (H + 1)))) L).toContinuousLinearMap
  have hvec : ContDiff ℝ ⊤ (fun w : WeightVec H d ↦
      matrixVecEquiv _ _ (weightProduct ((weightsVecEquiv H d).symm w) * R - Y)) :=
    Lvec.contDiff.comp hprod
  have hnormsq : ContDiff ℝ ⊤ (fun w : WeightVec H d ↦
      ‖matrixVecEquiv _ _ (weightProduct ((weightsVecEquiv H d).symm w) * R - Y)‖ ^ 2) :=
    hvec.norm_sq ℝ
  have hdiv : ContDiff ℝ ⊤ (fun w : WeightVec H d ↦
      ‖matrixVecEquiv _ _ (weightProduct ((weightsVecEquiv H d).symm w) * R - Y)‖ ^ 2 /
        ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) :=
    hnormsq.div_const _
  have hfun_eq : (lossOnWeightVec X S ι Y) =
      fun w : WeightVec H d ↦
        ‖matrixVecEquiv _ _ (weightProduct ((weightsVecEquiv H d).symm w) * R - Y)‖ ^ 2 /
          ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) := by
    ext w
    rw [lossOnWeightVec_def, trainingLoss_def, submatrix_linearGNN, norm_matrixVecEquiv]
  exact hfun_eq ▸ hdiv

private lemma trainingLoss_update_expand [DecidableEq V] (W : Weights H d) (ℓ : Fin (H + 1))
    (U : Matrix (Fin (d ℓ.succ)) (Fin (d ℓ.castSucc)) ℝ) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let Lmat := suffixWeightProduct W ℓ.succ
    let Rmat := prefixWeightProduct W ℓ.castSucc * (X * S ^ H).submatrix id ι
    let res := Lmat * U * Rmat - Y
    trainingLoss X S ι Y (Function.update W ℓ U) =
      Matrix.matrixFrobNorm res ^ 2 / m := by
  intro m Lmat Rmat res
  rw [trainingLoss_def, submatrix_linearGNN]
  have hprod : weightProduct (Function.update W ℓ U) =
      suffixWeightProduct W ℓ.succ * U * prefixWeightProduct W ℓ.castSucc := by
    rw [weightProduct_eq_suffix_mul_mul_prefix (Function.update W ℓ U) ℓ]
    have hsuff : ∀ k : Fin (H + 2), ℓ.succ ≤ k →
        suffixWeightProduct (Function.update W ℓ U) k = suffixWeightProduct W k := by
      intro k hk
      induction k using Fin.reverseInduction with
      | last => simp [suffixWeightProduct_last]
      | cast j ih =>
        rw [suffixWeightProduct_castSucc, suffixWeightProduct_castSucc]
        have hlt : ℓ < j := Fin.lt_def.mpr (by
          change (ℓ : ℕ) + 1 ≤ (j : ℕ) at hk
          omega)
        rw [Function.update_of_ne hlt.ne', ih (Nat.le_trans hk (Nat.le_succ _))]
    have hpref : ∀ k : Fin (H + 2), k ≤ ℓ.castSucc →
        prefixWeightProduct (Function.update W ℓ U) k = prefixWeightProduct W k := by
      intro k hk
      induction k using Fin.induction with
      | zero => simp [prefixWeightProduct_zero]
      | succ j ih =>
        rw [prefixWeightProduct_succ, prefixWeightProduct_succ]
        have hlt : j < ℓ := Fin.lt_def.mpr (by
          change (j : ℕ) + 1 ≤ (ℓ : ℕ) at hk
          omega)
        rw [Function.update_of_ne hlt.ne, ih (Nat.le_trans (Nat.le_succ _) hk)]
    rw [hsuff ℓ.succ le_rfl, hpref ℓ.castSucc le_rfl, Function.update_self]
  rw [hprod, Matrix.mul_assoc]

private lemma frob_trace_bilinear {p q r s : Type*} [Fintype p] [Fintype q] [Fintype r]
    [Fintype s] (Lmat : Matrix p q ℝ) (Rmat : Matrix r s ℝ) (Z : Matrix p s ℝ)
    (Hmat : Matrix q r ℝ) :
    (Zᵀ * (Lmat * Hmat * Rmat)).trace = ((Lmatᵀ * Z * Rmatᵀ)ᵀ * Hmat).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hL :
      (∑ j : s, ∑ i : p, Z i j * ∑ k : r, (∑ a : q, Lmat i a * Hmat a k) * Rmat k j) =
        ∑ jp : s × p, ∑ ka : r × q,
          Lmat jp.2 ka.2 * Z jp.2 jp.1 * Rmat ka.1 jp.1 * Hmat ka.2 ka.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hR :
      (∑ k : r, ∑ a : q, (∑ j : s, (∑ i : p, Lmat i a * Z i j) * Rmat k j) * Hmat a k) =
        ∑ ka : r × q, ∑ jp : s × p,
          Lmat jp.2 ka.2 * Z jp.2 jp.1 * Rmat ka.1 jp.1 * Hmat ka.2 ka.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    calc (∑ j : s, (∑ i : p, Lmat i a * Z i j) * Rmat k j) * Hmat a k
        = ∑ j : s, ((∑ i : p, Lmat i a * Z i j) * Rmat k j) * Hmat a k := Finset.sum_mul _ _ _
      _ = ∑ j : s, ∑ i : p, (Lmat i a * Z i j) * Rmat k j * Hmat a k := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ jp : s × p,
            Lmat jp.2 a * Z jp.2 jp.1 * Rmat k jp.1 * Hmat a k := by
            rw [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

/-- Closed-form matrix formula for the partial gradient of the training loss with respect to
layer `ℓ`:
`∂ℒ(W) / ∂W_{ℓ+1} = (2 / m) * (W_{H+1}⋯W_{ℓ+2})ᵀ (f(X, W)_{*ℐ} - Y) ((W_ℓ⋯W_1)(X S^H)_{*ℐ})ᵀ`
(Section 3 Eq. 3.4, Section 4 line 630). -/
theorem partialGradLoss_eq [DecidableEq V] (W : Weights H d) (ℓ : Fin (H + 1)) :
    partialGradLoss X S ι Y W ℓ =
      ((2 : ℝ) / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) •
        ((suffixWeightProduct W ℓ.succ)ᵀ * ((linearGNN S W X).submatrix id ι - Y) *
          (prefixWeightProduct W ℓ.castSucc * (X * S ^ H).submatrix id ι)ᵀ) := by
  let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
  let Lmat := suffixWeightProduct W ℓ.succ
  let Rmat := prefixWeightProduct W ℓ.castSucc * (X * S ^ H).submatrix id ι
  let E_res := (linearGNN S W X).submatrix id ι - Y
  let Gmat := (2 / m) • (Lmatᵀ * E_res * Rmatᵀ)
  have hE_eq : E_res = Lmat * W ℓ * Rmat - Y := by
    change (linearGNN S W X).submatrix id ι - Y = Lmat * W ℓ * Rmat - Y
    rw [submatrix_linearGNN, weightProduct_eq_suffix_mul_mul_prefix W ℓ, Matrix.mul_assoc]
  let g_vec : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) → ℝ :=
    fun v ↦ trainingLoss X S ι Y (Function.update W ℓ ((matrixVecEquiv _ _).symm v))
  let A_lin : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) →ₗ[ℝ]
      EuclideanSpace ℝ (L × Fin (d (Fin.last (H + 1)))) :=
    { toFun := fun v ↦
        matrixVecEquiv _ _ (Lmat * ((matrixVecEquiv _ _).symm v) * Rmat)
      map_add' := fun u v ↦ by
        simp only [map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c v ↦ by
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  let A_aff : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) →L[ℝ]
      EuclideanSpace ℝ (L × Fin (d (Fin.last (H + 1)))) :=
    LinearMap.toContinuousLinearMap A_lin
  let y_vec : EuclideanSpace ℝ (L × Fin (d (Fin.last (H + 1)))) := matrixVecEquiv _ _ Y
  have hg_eq : ∀ v, g_vec v = ‖A_aff v - y_vec‖ ^ 2 / m := fun v ↦ by
    dsimp [g_vec, A_aff, A_lin, y_vec]
    rw [trainingLoss_update_expand X S ι Y W ℓ ((matrixVecEquiv _ _).symm v),
      ← norm_matrixVecEquiv, ← map_sub]
  have hfderiv : HasFDerivAt g_vec
      ((1 / m) • (2 • (innerSL ℝ (A_aff (matrixVecEquiv _ _ (W ℓ)) - y_vec)).comp A_aff))
      (matrixVecEquiv _ _ (W ℓ)) := by
    have hdiff : HasFDerivAt (fun v ↦ (1 / m) * ‖A_aff v - y_vec‖ ^ 2)
        ((1 / m) • (2 • (innerSL ℝ (A_aff (matrixVecEquiv _ _ (W ℓ)) - y_vec)).comp A_aff))
        (matrixVecEquiv _ _ (W ℓ)) := by
      have h1 : HasFDerivAt (fun v ↦ A_aff v - y_vec) A_aff (matrixVecEquiv _ _ (W ℓ)) :=
        A_aff.hasFDerivAt.sub_const y_vec
      exact (h1.norm_sq).const_mul (1 / m)
    exact hdiff.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
      rw [hg_eq v, div_eq_inv_mul, one_div])
  have hgrad : HasGradientAt g_vec (matrixVecEquiv _ _ Gmat) (matrixVecEquiv _ _ (W ℓ)) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfderiv using 1
    ext h
    simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_smul,
      ContinuousLinearMap.coe_comp, Pi.smul_apply, Function.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    set Hmat := (matrixVecEquiv _ _).symm h
    have hH_eq : matrixVecEquiv _ _ Hmat = h := LinearEquiv.apply_symm_apply _ h
    have hres : A_aff (matrixVecEquiv _ _ (W ℓ)) - y_vec = matrixVecEquiv _ _ E_res := by
      dsimp [A_aff, A_lin, y_vec]
      rw [LinearEquiv.symm_apply_apply, ← map_sub, hE_eq]
    have hAh : A_aff h = matrixVecEquiv _ _ (Lmat * Hmat * Rmat) := rfl
    rw [hres, hAh]
    have hlhs : ⟪matrixVecEquiv _ _ Gmat, h⟫_ℝ = (Gmatᵀ * Hmat).trace := by
      simpa [hH_eq] using inner_matrixVecEquiv Gmat Hmat
    have hrhs := inner_matrixVecEquiv E_res (Lmat * Hmat * Rmat)
    rw [hlhs, hrhs, frob_trace_bilinear Lmat Rmat E_res Hmat]
    have hG : (Gmatᵀ * Hmat).trace = (2 / m) * ((Lmatᵀ * E_res * Rmatᵀ)ᵀ * Hmat).trace := by
      rw [show Gmat = (2 / m) • (Lmatᵀ * E_res * Rmatᵀ) from rfl, Matrix.transpose_smul,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hG, div_eq_mul_inv]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [partialGradLoss_def]
  change (matrixVecEquiv _ _).symm (gradient g_vec (matrixVecEquiv _ _ (W ℓ))) = Gmat
  rw [hgrad.gradient, LinearEquiv.symm_apply_apply]

/-- The Riesz gradient of `lossOnWeightVec X S ι Y` at `w : WeightVec H d` has `ℓ`-th block
equal to `matrixVecEquiv _ _ (partialGradLoss X S ι Y ((weightsVecEquiv H d).symm w) ℓ)`. -/
theorem gradient_lossOnWeightVec (w : WeightVec H d) :
    (gradient (lossOnWeightVec X S ι Y) w).ofLp =
      fun ℓ ↦ matrixVecEquiv _ _ (partialGradLoss X S ι Y ((weightsVecEquiv H d).symm w) ℓ) := by
  let W : Weights H d := (weightsVecEquiv H d).symm w
  let ggrad : WeightVec H d := WithLp.toLp 2
    (fun ℓ ↦ matrixVecEquiv _ _ (partialGradLoss X S ι Y W ℓ))
  have hsmooth : DifferentiableAt ℝ (lossOnWeightVec X S ι Y) w :=
    (contDiff_lossOnWeightVec X S ι Y).differentiable (by decide) w
  have hgrad_at : HasGradientAt (lossOnWeightVec X S ι Y) ggrad w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hexp := hsmooth.hasFDerivAt
    convert hexp using 1
    ext h
    rw [InnerProductSpace.toDual_apply_apply]
    have hpi : h = ∑ ℓ : Fin (H + 1), WithLp.toLp 2 (Pi.single ℓ (h.ofLp ℓ)) := by
      ext ℓ j
      simp [Finset.sum_apply]
    have hlhs : ⟪ggrad, h⟫_ℝ = ∑ ℓ : Fin (H + 1),
        ⟪matrixVecEquiv _ _ (partialGradLoss X S ι Y W ℓ), h.ofLp ℓ⟫_ℝ := by
      rw [PiLp.inner_apply]
    have hrhs : fderiv ℝ (lossOnWeightVec X S ι Y) w h =
        ∑ ℓ : Fin (H + 1),
          fderiv ℝ (lossOnWeightVec X S ι Y) w (WithLp.toLp 2 (Pi.single ℓ (h.ofLp ℓ))) := by
      conv_lhs => rw [hpi]
      rw [map_sum]
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    let ins_ℓ : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) →L[ℝ] WeightVec H d :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 (Pi.single ℓ v)
          map_add' := fun u v ↦ by
            ext j k
            by_cases hj : j = ℓ
            · subst hj; simp
            · simp [hj]
          map_smul' := fun c v ↦ by
            ext j k
            by_cases hj : j = ℓ
            · subst hj; simp
            · simp [hj] }
    let shift_ℓ : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) → WeightVec H d :=
      fun v ↦ WithLp.toLp 2 (Function.update w.ofLp ℓ v)
    have hshift_eq : ∀ v, shift_ℓ v = w + ins_ℓ (v - w.ofLp ℓ) := fun v ↦ by
      ext j k
      by_cases hj : j = ℓ
      · subst hj; simp [shift_ℓ, ins_ℓ]
      · simp [shift_ℓ, ins_ℓ, hj]
    have hshift_deriv : HasFDerivAt shift_ℓ ins_ℓ (w.ofLp ℓ) := by
      have hid : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (d ℓ.castSucc) × Fin (d ℓ.succ)) ↦
          v - w.ofLp ℓ) (ContinuousLinearMap.id ℝ _) (w.ofLp ℓ) :=
        (hasFDerivAt_id (w.ofLp ℓ)).sub_const (w.ofLp ℓ)
      have h1 : HasFDerivAt (fun v ↦ w + ins_ℓ (v - w.ofLp ℓ)) ins_ℓ (w.ofLp ℓ) := by
        simpa using (ins_ℓ.hasFDerivAt.comp (w.ofLp ℓ) hid).const_add w
      exact h1.congr_of_eventuallyEq (Eventually.of_forall hshift_eq)
    have hsw : shift_ℓ (w.ofLp ℓ) = w := by
      ext j k
      simp [shift_ℓ]
    have hcomp_deriv : HasFDerivAt (fun v ↦ lossOnWeightVec X S ι Y (shift_ℓ v))
        ((fderiv ℝ (lossOnWeightVec X S ι Y) w).comp ins_ℓ) (w.ofLp ℓ) := by
      have hs : HasFDerivAt (lossOnWeightVec X S ι Y)
          (fderiv ℝ (lossOnWeightVec X S ι Y) w) (shift_ℓ (w.ofLp ℓ)) := by
        simpa only [hsw] using hsmooth.hasFDerivAt
      exact hs.comp (w.ofLp ℓ) hshift_deriv
    have hcomp_eq : ∀ v,
        lossOnWeightVec X S ι Y (shift_ℓ v) =
          trainingLoss X S ι Y (Function.update W ℓ ((matrixVecEquiv _ _).symm v)) :=
      fun v ↦ by
        rw [lossOnWeightVec_def]
        congr 1
        ext m i j
        by_cases hm : m = ℓ
        · subst hm; simp [shift_ℓ]
        · simp [shift_ℓ, W, hm]
    have hdiff_v : DifferentiableAt ℝ (fun v ↦
        trainingLoss X S ι Y (Function.update W ℓ ((matrixVecEquiv _ _).symm v))) (w.ofLp ℓ) := by
      rw [← funext hcomp_eq]
      exact hcomp_deriv.differentiableAt
    have hgrad_v : HasGradientAt (fun v ↦
        trainingLoss X S ι Y (Function.update W ℓ ((matrixVecEquiv _ _).symm v)))
        (matrixVecEquiv _ _ (partialGradLoss X S ι Y W ℓ)) (w.ofLp ℓ) := by
      rw [partialGradLoss_def]
      have hww : matrixVecEquiv _ _ (W ℓ) = w.ofLp ℓ := by simp [W]
      rw [hww, LinearEquiv.apply_symm_apply]
      exact hdiff_v.hasGradientAt
    have h_ins_apply : ins_ℓ (h.ofLp ℓ) = WithLp.toLp 2 (Pi.single ℓ (h.ofLp ℓ)) := rfl
    calc ⟪matrixVecEquiv _ _ (partialGradLoss X S ι Y W ℓ), h.ofLp ℓ⟫_ℝ
        = ((InnerProductSpace.toDual ℝ _)
            (matrixVecEquiv _ _ (partialGradLoss X S ι Y W ℓ))) (h.ofLp ℓ) := rfl
      _ = (fderiv ℝ (fun v ↦ lossOnWeightVec X S ι Y (shift_ℓ v)) (w.ofLp ℓ)) (h.ofLp ℓ) := by
            have hf_eq : fderiv ℝ (fun v ↦ lossOnWeightVec X S ι Y (shift_ℓ v)) (w.ofLp ℓ) =
                fderiv ℝ (fun v ↦ trainingLoss X S ι Y
                  (Function.update W ℓ ((matrixVecEquiv _ _).symm v))) (w.ofLp ℓ) :=
              congrArg (fun f ↦ fderiv ℝ f (w.ofLp ℓ)) (funext hcomp_eq)
            rw [hf_eq, ← hgrad_v.hasFDerivAt.fderiv]
      _ = fderiv ℝ (lossOnWeightVec X S ι Y) w (ins_ℓ (h.ofLp ℓ)) := by
            rw [hcomp_deriv.fderiv]; rfl
      _ = fderiv ℝ (lossOnWeightVec X S ι Y) w (WithLp.toLp 2 (Pi.single ℓ (h.ofLp ℓ))) := by
            rw [h_ins_apply]
  exact congrArg WithLp.ofLp hgrad_at.gradient

/-- Explicit formula for `∂ℒ(W) / ∂W_1` (`ℓ = 0`):
`∂ℒ(W) / ∂W_1 = (2 / m) * (W_{H+1}⋯W_2)ᵀ * ((linearGNN S W X)_{*ℐ} - Y) * (X * S^H)_{*ℐ}ᵀ`
(Section 3, Eq. 3.4). -/
theorem partialGradLoss_first [DecidableEq V] (W : Weights H d) :
    partialGradLoss X S ι Y W 0 =
      ((2 : ℝ) / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) •
        ((suffixWeightProduct W 1)ᵀ * ((linearGNN S W X).submatrix id ι - Y) *
          ((X * S ^ H).submatrix id ι)ᵀ) := by
  rw [partialGradLoss_eq]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rfl
  · change (∑ x : Fin (d (0 : Fin (H + 1)).castSucc),
        prefixWeightProduct W (0 : Fin (H + 1)).castSucc j x * (X * S ^ H).submatrix id ι x l) =
      (X * S ^ H).submatrix id ι j l
    have hpf0 : ∀ b : Fin (d (0 : Fin (H + 1)).castSucc),
        prefixWeightProduct W (0 : Fin (H + 1)).castSucc j b =
          if (j : ℕ) = (b : ℕ) then 1 else 0 := fun b ↦ by
      have hcast : (0 : Fin (H + 1)).castSucc = (0 : Fin (H + 2)) := rfl
      have h00 : prefixWeightProduct W 0 ⟨j.1, j.2⟩ ⟨b.1, b.2⟩ =
          if (j : ℕ) = (b : ℕ) then 1 else 0 := by
        rw [prefixWeightProduct_zero]
        by_cases hjb : (j : ℕ) = (b : ℕ)
        · have heq : (⟨j.1, j.2⟩ : Fin (d 0)) = ⟨b.1, b.2⟩ := Fin.ext hjb
          rw [heq, Matrix.one_apply_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hjb))]
        · have hne : (⟨j.1, j.2⟩ : Fin (d 0)) ≠ ⟨b.1, b.2⟩ := fun h ↦ hjb (congrArg Fin.val h)
          rw [Matrix.one_apply_ne hne, ite_eq_right_iff.mpr (fun h ↦ False.elim (hjb h))]
      exact h00
    simp_rw [hpf0, ite_mul, one_mul, zero_mul]
    let j0 : Fin (d (0 : Fin (H + 1)).castSucc) := ⟨j.1, j.2⟩
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro b _ hb
      have hbne : (j : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
      simp [hbne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j0))

/-- Explicit formula for `∂ℒ(W) / ∂W_{H+1}` (`ℓ = Fin.last H`) used in Section 4 Case 2. -/
theorem partialGradLoss_last [DecidableEq V] (W : Weights H d) :
    partialGradLoss X S ι Y W (Fin.last H) =
      ((2 : ℝ) / ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) •
        (((linearGNN S W X).submatrix id ι - Y) *
          (prefixWeightProduct W (Fin.last H).castSucc * (X * S ^ H).submatrix id ι)ᵀ) := by
  have h1 := partialGradLoss_eq X S ι Y W (Fin.last H)
  simpa [suffixWeightProduct_last, Matrix.one_mul] using h1

private theorem mul_transpose_frobNorm_sq_ge_minSingularValue_sq_mul {m p n : Type*} [Fintype m]
    [DecidableEq m] [Fintype p] [Fintype n]
    (hmp : Fintype.card m ≤ Fintype.card p) (A : Matrix p m ℝ) (B : Matrix m n ℝ) :
    minSingularValue A ^ 2 * Matrix.matrixFrobNorm B ^ 2 ≤
      Matrix.matrixFrobNorm (A * B) ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card m) with hm0 | hm_pos
  · have hsub : IsEmpty m := Fintype.card_eq_zero_iff.mp hm0
    have hB0 : B = 0 := Matrix.ext fun i _ ↦ False.elim (hsub.false i)
    simp [hB0]
  · rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Finset.mul_sum]
    have hcol : ∀ j : n,
        minSingularValue A ^ 2 * ∑ i : m, B i j ^ 2 ≤
          ∑ i : p, (A * B) i j ^ 2 := fun j ↦ by
      let b : EuclideanSpace ℝ m := WithLp.toLp 2 (fun i ↦ B i j)
      have hb_norm : ‖b‖ ^ 2 = ∑ i : m, B i j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [b]
      have hAb_norm : ‖A.toEuclideanLin b‖ ^ 2 = ∑ i : p, (A * B) i j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hentry : (A.toEuclideanLin b).ofLp i = (A * B) i j := by
          change ∑ k : m, A i k * B k j = ∑ k : m, A i k * B k j
          rfl
        rw [hentry, Real.norm_eq_abs, sq_abs]
      have hm_eq : minSingularValue A = A.singularValue (Fintype.card m - 1) := by
        rw [minSingularValue_def, min_eq_right hmp]
      let eqv := Fintype.equivFin m
      let U : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card m)) :=
        LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv
      let A' : Matrix p (Fin (Fintype.card m)) ℝ := A.submatrix id eqv.symm
      have hA'_sv :
          A'.singularValue (Fintype.card m - 1) = A.singularValue (Fintype.card m - 1) := by
        have hlin : A'.toEuclideanLin = A.toEuclideanLin ∘ₗ (U.symm : _ →ₗ[ℝ] _) := by
          ext x i
          change ∑ k : Fin (Fintype.card m), A i (eqv.symm k) * x.ofLp k =
            ∑ y : m, A i y * (U.symm x).ofLp y
          rw [← Equiv.sum_comp eqv.symm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          change x.ofLp k =
            ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ eqv).symm x).ofLp (eqv.symm k)
          simp [LinearIsometryEquiv.piLpCongrLeft_symm]
        rw [Matrix.singularValue_def, Matrix.singularValue_def, hlin,
          LinearMap.singularValues_comp_linearIsometryEquiv]
      let x' : EuclideanSpace ℝ (Fin (Fintype.card m)) := U b
      have hstretch := Matrix.singularValue_min_mul_norm_le_norm_apply hm_pos A' x'
      have hx'_norm : ‖x'‖ = ‖b‖ := U.norm_map b
      have hAx' : A'.toEuclideanLin x' = A.toEuclideanLin b := by
        ext i
        change ∑ k : Fin (Fintype.card m), A i (eqv.symm k) * (U b).ofLp k = ∑ y : m, A i y * b y
        have hub : ∀ k : Fin (Fintype.card m), (U b).ofLp k = b (eqv.symm k) := fun k ↦ by
          change Equiv.piCongrLeft' (fun _ : m ↦ ℝ) eqv b.ofLp k = b.ofLp (eqv.symm k)
          simp [Equiv.piCongrLeft']
        simp_rw [hub]
        exact Equiv.sum_comp eqv.symm (fun y ↦ A i y * b y)
      rw [hA'_sv, ← hm_eq, hx'_norm, hAx'] at hstretch
      have hmn : 0 ≤ minSingularValue A * ‖b‖ := by
        rw [hm_eq]
        exact mul_nonneg (A.singularValue_nonneg _) (norm_nonneg _)
      have hsq := sq_le_sq' (by linarith [norm_nonneg (A.toEuclideanLin b), hmn]) hstretch
      rw [mul_pow, hb_norm, hAb_norm] at hsq
      exact hsq
    calc ∑ i : m, minSingularValue A ^ 2 * ∑ j : n, ‖B i j‖ ^ 2
        = ∑ j : n, minSingularValue A ^ 2 * ∑ i : m, B i j ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Real.norm_eq_abs]
      _ ≤ ∑ j : n, ∑ i : p, (A * B) i j ^ 2 := Finset.sum_le_sum fun j _ ↦ hcol j
      _ = ∑ i : p, ∑ j : n, ‖(A * B) i j‖ ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [Real.norm_eq_abs]

private lemma colProj_kronecker_one {m n r : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    (A : Matrix m n ℝ) :
    Matrix.colProj (A ⊗ₖ (1 : Matrix r r ℝ)) = Matrix.colProj A ⊗ₖ (1 : Matrix r r ℝ) := by
  let P : Matrix (m × r) (m × r) ℝ := Matrix.colProj A ⊗ₖ (1 : Matrix r r ℝ)
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    change (Matrix.colProj A ⊗ₖ (1 : Matrix r r ℝ))ᵀ = _
    rw [Matrix.transpose_kronecker,
      show (Matrix.colProj A)ᵀ = Matrix.colProj A from by
        simpa using (Matrix.isHermitian_colProj A).eq,
      Matrix.transpose_one]
  have hP_mul : P * (A ⊗ₖ (1 : Matrix r r ℝ)) = A ⊗ₖ (1 : Matrix r r ℝ) := by
    change (Matrix.colProj A ⊗ₖ (1 : Matrix r r ℝ)) * (A ⊗ₖ (1 : Matrix r r ℝ)) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.colProj_mul_self_matrix, Matrix.one_mul]
  let K : Matrix (m × r) (n × r) ℝ := A ⊗ₖ (1 : Matrix r r ℝ)
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun y ↦ ?_
  have hy_mem : P.toEuclideanLin y ∈ LinearMap.range K.toEuclideanLin := by
    have hP_eq : P = K * (matrixMoorePenrose A ⊗ₖ (1 : Matrix r r ℝ)) := by
      change Matrix.colProj A ⊗ₖ (1 : Matrix r r ℝ) =
        (A ⊗ₖ (1 : Matrix r r ℝ)) * (matrixMoorePenrose A ⊗ₖ (1 : Matrix r r ℝ))
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← colSpaceProj_def, colSpaceProj_eq_colProj]
    rw [hP_eq]
    refine ⟨(matrixMoorePenrose A ⊗ₖ (1 : Matrix r r ℝ)).toEuclideanLin y, ?_⟩
    ext ij
    change (K *ᵥ ((matrixMoorePenrose A ⊗ₖ (1 : Matrix r r ℝ)) *ᵥ y.ofLp)) ij =
      ((K * (matrixMoorePenrose A ⊗ₖ (1 : Matrix r r ℝ))) *ᵥ y.ofLp) ij
    rw [Matrix.mulVec_mulVec]
  have hy_orth : y - P.toEuclideanLin y ∈ (LinearMap.range K.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro z ⟨x, rfl⟩
    have hKx : P.toEuclideanLin (K.toEuclideanLin x) = K.toEuclideanLin x := by
      ext ij
      change (P *ᵥ (K *ᵥ x.ofLp)) ij = (K *ᵥ x.ofLp) ij
      rw [Matrix.mulVec_mulVec, hP_mul]
    have hP_adj : LinearMap.adjoint P.toEuclideanLin = P.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hP_herm.eq]
    have hinner0 : ⟪K.toEuclideanLin x, P.toEuclideanLin y⟫_ℝ = ⟪K.toEuclideanLin x, y⟫_ℝ := by
      calc ⟪K.toEuclideanLin x, P.toEuclideanLin y⟫_ℝ
          = ⟪y, (LinearMap.adjoint P.toEuclideanLin) (K.toEuclideanLin x)⟫_ℝ := by
              rw [real_inner_comm]
              exact (LinearMap.adjoint_inner_right P.toEuclideanLin y (K.toEuclideanLin x)).symm
        _ = ⟪y, P.toEuclideanLin (K.toEuclideanLin x)⟫_ℝ := by rw [hP_adj]
        _ = ⟪y, K.toEuclideanLin x⟫_ℝ := by rw [hKx]
        _ = ⟪K.toEuclideanLin x, y⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, hinner0, sub_self]
  have hstar := Submodule.starProjection_eq_self_iff.mpr hy_mem
  have hstar0 : (LinearMap.range K.toEuclideanLin).starProjection (y - P.toEuclideanLin y) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff (K := LinearMap.range K.toEuclideanLin)).mpr hy_orth
  rw [Matrix.toEuclideanLin_colProj]
  have hdiff_star : (LinearMap.range K.toEuclideanLin).starProjection y -
      (LinearMap.range K.toEuclideanLin).starProjection (P.toEuclideanLin y) = 0 := by
    rwa [← map_sub]
  rw [sub_eq_zero, hstar] at hdiff_star
  exact hdiff_star

/-- Eq. (3.5) of Section 3: for any `W` with `d₁ ≥ d_y` (`d 1 ≥ d (Fin.last (H + 1))`),
`‖∂ℒ(W)/∂W_1‖_F² ≥ (4 / m²) * σ_min²(W_2ᵀ ⋯ W_{H+1}ᵀ) * σ_small²((X S^H)_{*ℐ}) * (m * L(W))`
provided `m = |L| * d_y > 0` and all hidden dimensions satisfy `d_ℓ ≥ min(d_x, d_y)`. -/
theorem norm_partialGradLoss_first_sq_ge [DecidableEq V] [DecidableEq L]
    (hd1y : d (Fin.last (H + 1)) ≤ d 1) (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hd_hidden : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ)
    (W : Weights H d) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    (4 / m) * minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 *
        smallestPosSingularValue R ^ 2 * relativeLoss X S ι Y W ≤
      Matrix.matrixFrobNorm (partialGradLoss X S ι Y W 0) ^ 2 := by
  intro m R
  let Lmat := (suffixWeightProduct W 1)ᵀ
  let E_res := (linearGNN S W X).submatrix id ι - Y
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hpg :
      Matrix.matrixFrobNorm (partialGradLoss X S ι Y W 0) =
        (2 / m) * Matrix.matrixFrobNorm (Lmat * E_res * Rᵀ) := by
    have heq := congrArg (fun M : Matrix (Fin (d 1)) (Fin (d 0)) ℝ ↦ Matrix.matrixFrobNorm M)
      (partialGradLoss_first X S ι Y W)
    rw [Matrix.matrixFrobNorm_smul, Real.norm_of_nonneg (by positivity)] at heq
    exact heq
  rw [hpg, mul_pow]
  have h1 : minSingularValue Lmat ^ 2 * Matrix.matrixFrobNorm (E_res * Rᵀ) ^ 2 ≤
      Matrix.matrixFrobNorm (Lmat * (E_res * Rᵀ)) ^ 2 := by
    refine mul_transpose_frobNorm_sq_ge_minSingularValue_sq_mul ?_ Lmat (E_res * Rᵀ)
    simpa [Fintype.card_fin] using hd1y
  have hL_assoc : Lmat * (E_res * Rᵀ) = Lmat * E_res * Rᵀ := (Matrix.mul_assoc _ _ _).symm
  rw [← hL_assoc]
  have h2 : smallestPosSingularValue R ^ 2 * Matrix.matrixFrobNorm (E_res * colSpaceProj Rᵀ) ^ 2 ≤
      Matrix.matrixFrobNorm (E_res * Rᵀ) ^ 2 := by
    have hns := smallestPosSingularValue_mul_matrixFrobNorm_colSpaceProj_le R E_res
    have hnn : 0 ≤ smallestPosSingularValue R * Matrix.matrixFrobNorm (E_res * colSpaceProj Rᵀ) :=
      mul_nonneg (by
        rw [smallestPosSingularValue_def]
        split_ifs
        · exact le_rfl
        · exact R.toEuclideanLin.singularValues_nonneg _) (Matrix.matrixFrobNorm_nonneg _)
    calc smallestPosSingularValue R ^ 2 * Matrix.matrixFrobNorm (E_res * colSpaceProj Rᵀ) ^ 2
        = (smallestPosSingularValue R * Matrix.matrixFrobNorm (E_res * colSpaceProj Rᵀ)) ^ 2 :=
            by ring
      _ ≤ Matrix.matrixFrobNorm (E_res * Rᵀ) ^ 2 :=
          sq_le_sq' (by linarith [Matrix.matrixFrobNorm_nonneg (E_res * Rᵀ)]) hns
  let K : Matrix (L × Fin (d (Fin.last (H + 1))))
      (Fin (d 0) × Fin (d (Fin.last (H + 1)))) ℝ :=
    Rᵀ ⊗ₖ (1 : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d (Fin.last (H + 1)))) ℝ)
  have hproj_kron :
      Matrix.matrixFrobNorm (E_res * colSpaceProj Rᵀ) ^ 2 =
        ‖(colSpaceProj K).toEuclideanLin (matrixVecEquiv _ _ E_res)‖ ^ 2 := by
    have hmat :
        (colSpaceProj K).toEuclideanLin (matrixVecEquiv _ _ E_res) =
        matrixVecEquiv _ _ (E_res * colSpaceProj Rᵀ) := by
      have hsub_eq :
          colSpaceProj K =
            (colSpaceProj Rᵀ) ⊗ₖ (1 : Matrix (Fin (d (Fin.last (H + 1))))
              (Fin (d (Fin.last (H + 1)))) ℝ) := by
        rw [colSpaceProj_eq_colProj, colSpaceProj_eq_colProj]
        exact colProj_kronecker_one Rᵀ
      rw [hsub_eq]
      ext ⟨j, i⟩
      have hsymm : (colSpaceProj Rᵀ)ᵀ = colSpaceProj Rᵀ := by
        rw [colSpaceProj_eq_colProj]
        simpa using (Matrix.isHermitian_colProj Rᵀ).eq
      have hkr := kronecker_mulVec_matrixVecEquiv (1 : Matrix (Fin (d (Fin.last (H + 1))))
          (Fin (d (Fin.last (H + 1)))) ℝ) E_res (colSpaceProj Rᵀ)
      rw [hsymm, Matrix.one_mul] at hkr
      exact congrFun hkr (j, i)
    rw [hmat, norm_matrixVecEquiv]
  have h_y_hat_mem :
      matrixVecEquiv _ _ ((linearGNN S W X).submatrix id ι) ∈ LinearMap.range K.toEuclideanLin := by
    refine ⟨matrixVecEquiv _ _ (weightProduct W), ?_⟩
    ext ⟨j, i⟩
    change (K *ᵥ (matrixVecEquiv _ _ (weightProduct W)).ofLp) (j, i) =
      (matrixVecEquiv _ _ ((linearGNN S W X).submatrix id ι)).ofLp (j, i)
    have hkr := kronecker_mulVec_matrixVecEquiv (1 : Matrix (Fin (d (Fin.last (H + 1))))
        (Fin (d (Fin.last (H + 1)))) ℝ) (weightProduct W) Rᵀ
    rw [Matrix.one_mul, Matrix.transpose_transpose, ← submatrix_linearGNN] at hkr
    exact congrFun hkr (j, i)
  have hloss_le : m * relativeLoss X S ι Y W ≤
      ‖(colSpaceProj K).toEuclideanLin (matrixVecEquiv _ _ E_res)‖ ^ 2 := by
    let yhat_v := matrixVecEquiv _ _ ((linearGNN S W X).submatrix id ι)
    let y_v := matrixVecEquiv _ _ Y
    let P_op := (colSpaceProj K).toEuclideanLin
    have hP_eq : P_op = (LinearMap.range K.toEuclideanLin).starProjection.toLinearMap := by
      dsimp [P_op]
      rw [colSpaceProj_eq_colProj, Matrix.toEuclideanLin_colProj]
    have hP_yhat : P_op yhat_v = yhat_v := by
      rw [hP_eq]
      exact Submodule.starProjection_eq_self_iff.mpr h_y_hat_mem
    have hE_eq : matrixVecEquiv _ _ E_res = yhat_v - y_v := by
      simp [E_res, yhat_v, y_v, map_sub]
    have hP_proj : P_op (yhat_v - y_v) = yhat_v - P_op y_v := by
      rw [map_sub, hP_yhat]
    have hpyth : ‖y_v - P_op y_v‖ ^ 2 + ‖yhat_v - P_op y_v‖ ^ 2 = ‖yhat_v - y_v‖ ^ 2 := by
      have horth : ⟪yhat_v - P_op y_v, y_v - P_op y_v⟫_ℝ = 0 := by
        have h1 : yhat_v - P_op y_v ∈ LinearMap.range K.toEuclideanLin :=
          Submodule.sub_mem _ h_y_hat_mem (by
            rw [hP_eq]
            exact Submodule.starProjection_apply_mem _ y_v)
        have h2 : y_v - P_op y_v ∈ (LinearMap.range K.toEuclideanLin)ᗮ := by
          rw [hP_eq]
          exact Submodule.sub_starProjection_mem_orthogonal y_v
        exact Submodule.inner_right_of_mem_orthogonal h1 h2
      have hsum : yhat_v - P_op y_v - (y_v - P_op y_v) = yhat_v - y_v := by abel
      have hsq : ‖yhat_v - P_op y_v - (y_v - P_op y_v)‖ ^ 2 =
          ‖yhat_v - P_op y_v‖ ^ 2 - 2 * ⟪yhat_v - P_op y_v, y_v - P_op y_v⟫_ℝ +
            ‖y_v - P_op y_v‖ ^ 2 :=
        norm_sub_sq_real (yhat_v - P_op y_v) (y_v - P_op y_v)
      rw [hsum, horth] at hsq
      linarith
    have hopt_eq : m * optimalTrainingLoss X S ι Y = ‖P_op y_v - y_v‖ ^ 2 := by
      rw [trainingLoss_inf_eq_optimalLinear_of_le_hidden hd_hidden]
      have hdiv : (⨅ Wlin, Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2 / m) =
          (⨅ Wlin, Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2) / m := by
        have hm_nn : 0 ≤ m⁻¹ := inv_nonneg.mpr hm_pos'.le
        simpa only [div_eq_mul_inv] using (Real.iInf_mul_of_nonneg hm_nn
          (f := fun Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ ↦
            Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2)).symm
      rw [hdiv, optimalTrainingLoss_eq_colSpaceProj, mul_div_cancel₀ _ hm_pos'.ne']
    have hrel_eq : m * relativeLoss X S ι Y W = ‖yhat_v - y_v‖ ^ 2 - ‖y_v - P_op y_v‖ ^ 2 := by
      rw [relativeLoss_def, mul_sub, trainingLoss_def, mul_div_cancel₀ _ hm_pos'.ne',
        hopt_eq, ← norm_matrixVecEquiv, norm_sub_rev (P_op y_v) y_v, map_sub]
    rw [hrel_eq, hE_eq, hP_proj]
    linarith
  have hchain : minSingularValue Lmat ^ 2 *
        (smallestPosSingularValue R ^ 2 * (m * relativeLoss X S ι Y W)) ≤
      Matrix.matrixFrobNorm (Lmat * E_res * Rᵀ) ^ 2 := by
    calc minSingularValue Lmat ^ 2 *
          (smallestPosSingularValue R ^ 2 * (m * relativeLoss X S ι Y W))
        ≤ minSingularValue Lmat ^ 2 *
            (smallestPosSingularValue R ^ 2 *
              Matrix.matrixFrobNorm (E_res * colSpaceProj Rᵀ) ^ 2) := by
            gcongr
            exact hproj_kron ▸ hloss_le
      _ ≤ minSingularValue Lmat ^ 2 * Matrix.matrixFrobNorm (E_res * Rᵀ) ^ 2 := by
            gcongr
      _ ≤ Matrix.matrixFrobNorm (Lmat * (E_res * Rᵀ)) ^ 2 := h1
      _ = Matrix.matrixFrobNorm (Lmat * E_res * Rᵀ) ^ 2 := by rw [← Matrix.mul_assoc]
  calc (4 / m) * minSingularValue Lmat ^ 2 * smallestPosSingularValue R ^ 2 *
        relativeLoss X S ι Y W
      = (2 / m) ^ 2 * (minSingularValue Lmat ^ 2 *
          (smallestPosSingularValue R ^ 2 * (m * relativeLoss X S ι Y W))) := by
          field_simp [hm_pos'.ne']
          ring
    _ ≤ (2 / m) ^ 2 * Matrix.matrixFrobNorm (Lmat * E_res * Rᵀ) ^ 2 := by
          gcongr
    _ = (2 / m) ^ 2 * Matrix.matrixFrobNorm (Lmat * (E_res * Rᵀ)) ^ 2 := by
          rw [← Matrix.mul_assoc]

end LossCalculus

end Papers.arxiv_2501_14440
