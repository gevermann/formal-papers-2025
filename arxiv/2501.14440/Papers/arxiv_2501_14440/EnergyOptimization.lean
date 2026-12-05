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

public import Papers.arxiv_2501_14440.MatrixPreliminaries

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import PaperLib.Analysis.OperatorIdeal.SchattenHolder
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Balanced Weights and Minimum-Energy Factorization

Formalization of Section 4 (`\label{sec:min_energy}`, lines 531–598) of
`A07_paper1.tex` (`arXiv:2501.14440v1`) — Parts A and B (gradient
flow convergence to the minimum-energy factorization is formalized in
`Papers/arxiv_2501_14440/BalancedFlow.lean`):

1. **Pseudoinverse minimum-norm uniqueness** (Eq. 4.1):
   `linearLeastSquares_minFrobNorm_unique` and `isMinEnergyFactorization_implies_weightProduct_eq`.
2. **Balancedness algebraic invariants and Theorem 4.2** (Remark 4.3, Eq. 4.2):
   `isBalanced_frobNorm_eq`, `isBalanced_singularValue_eq`,
   `isBalanced_weightProduct_transpose_mul_self`, and `isMinEnergyFactorization_of_isBalanced`
   (rigorous global optimality via Horn/Weyl log-majorization and weighted AM–GM).

## Main declarations

- `Papers.arxiv_2501_14440.linearLeastSquares_minFrobNorm_unique`
- `Papers.arxiv_2501_14440.isMinEnergyFactorization_implies_weightProduct_eq`
- `Papers.arxiv_2501_14440.isBalanced_frobNorm_eq`
- `Papers.arxiv_2501_14440.isBalanced_singularValue_eq`
- `Papers.arxiv_2501_14440.isBalanced_weightProduct_transpose_mul_self`
- `Papers.arxiv_2501_14440.isMinEnergyFactorization_of_isBalanced`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`),
Section 4 (`\label{sec:min_energy}`, lines 531–598).
-/

public section

namespace Papers.arxiv_2501_14440

open Matrix Filter Real Set Topology
open scoped InnerProductSpace Topology

/-! ### Part A: Least-Squares Minimum-Norm Pseudoinverse (Eq. 4.1) -/

section LeastSquaresPseudoinverse

private def rowVec {m n : Type*} (i : m) (M : Matrix m n ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (M i)

private lemma rowVec_apply {m n : Type*} (i : m) (M : Matrix m n ℝ) (j : n) :
    (rowVec i M).ofLp j = M i j := rfl

private lemma rowVec_sub {m n : Type*} (i : m) (A B : Matrix m n ℝ) :
    rowVec i (A - B) = rowVec i A - rowVec i B := rfl

private lemma rowVec_mul {m n p : Type*} [Fintype n] [DecidableEq n]
    (i : m) (M : Matrix m n ℝ) (R : Matrix n p ℝ) :
    rowVec i (M * R) = Rᵀ.toEuclideanLin (rowVec i M) := by
  ext l
  change (M * R) i l = (Rᵀ *ᵥ M i) l
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

private lemma matrixFrobNorm_sq_eq_sum_rowVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    Matrix.matrixFrobNorm M ^ 2 = ∑ i : m, ‖rowVec i M‖ ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [rowVec]

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    Rᵀ.toEuclideanLin = LinearMap.adjoint R.toEuclideanLin := by
  have hconj : Rᵀ = Rᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma rowVec_mul_matrixMoorePenrose {m n l : Type*} [DecidableEq n]
    [Fintype n] [Fintype l] [DecidableEq l]
    (Y : Matrix m l ℝ) (R : Matrix n l ℝ) (i : m) :
    rowVec i (Y * matrixMoorePenrose R) =
      (LinearMap.toContinuousLinearMap Rᵀ.toEuclideanLin).toLinearMap.moorePenroseInverse
        (rowVec i Y) := by
  classical
  rw [rowVec_mul]
  congr 1
  change (matrixMoorePenrose R)ᵀ.toEuclideanLin = Rᵀ.toEuclideanLin.moorePenroseInverse
  rw [toEuclideanLin_transpose_eq_adjoint (matrixMoorePenrose R),
    toEuclideanLin_transpose_eq_adjoint R, LinearMap.moorePenroseInverse_adjoint,
    toEuclideanLin_matrixMoorePenrose]

private lemma isLeastSq_iff_forall_rowVec {m n l : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] [Fintype l]
    (R : Matrix n l ℝ) (Y : Matrix m l ℝ) (M : Matrix m n ℝ) :
    (∀ Wlin : Matrix m n ℝ,
        Matrix.matrixFrobNorm (M * R - Y) ^ 2 ≤ Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2) ↔
      ∀ i : m,
        ContinuousLinearMap.IsLeastSquaresSol
          (LinearMap.toContinuousLinearMap Rᵀ.toEuclideanLin) (rowVec i Y) (rowVec i M) := by
  classical
  let Aop : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ l :=
    LinearMap.toContinuousLinearMap Rᵀ.toEuclideanLin
  constructor
  · intro h i₀
    rw [ContinuousLinearMap.isLeastSquaresSol_iff_sq]
    intro x
    let Wlin : Matrix m n ℝ := Matrix.of fun i j ↦ if i = i₀ then x.ofLp j else M i j
    have hW := h Wlin
    rw [matrixFrobNorm_sq_eq_sum_rowVec, matrixFrobNorm_sq_eq_sum_rowVec] at hW
    simp_rw [rowVec_sub, rowVec_mul] at hW
    have hW_eq : ∀ i : m, i ≠ i₀ → rowVec i Wlin = rowVec i M := fun i hi ↦ by
      ext j
      simp [rowVec, Wlin, hi]
    have hW_i0 : rowVec i₀ Wlin = x := by
      ext j
      simp [rowVec, Wlin]
    change ∑ i : m, ‖Aop (rowVec i M) - rowVec i Y‖ ^ 2 ≤
      ∑ i : m, ‖Aop (rowVec i Wlin) - rowVec i Y‖ ^ 2 at hW
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖Aop (rowVec i M) - rowVec i Y‖ ^ 2)
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖Aop (rowVec i Wlin) - rowVec i Y‖ ^ 2)
        (Finset.mem_univ i₀)] at hW
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, ‖Aop (rowVec i Wlin) - rowVec i Y‖ ^ 2 =
          ∑ i ∈ Finset.univ.erase i₀, ‖Aop (rowVec i M) - rowVec i Y‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hW_eq i (Finset.ne_of_mem_erase hi)]
    rw [hrest, hW_i0] at hW
    linarith
  · intro h Wlin
    rw [matrixFrobNorm_sq_eq_sum_rowVec, matrixFrobNorm_sq_eq_sum_rowVec]
    simp_rw [rowVec_sub, rowVec_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (ContinuousLinearMap.isLeastSquaresSol_iff_sq.mp (h i)) (rowVec i Wlin)

/-- Line 541–546 of Section 4: `Wstar = Y * R†` minimizes `‖Wlin * R - Y‖_F ^ 2` over all
`Wlin : Matrix (Fin d_y) (Fin d_x) ℝ`, and is the unique minimizer of `‖Wlin‖_F` among all
least-squares minimizers. -/
theorem linearLeastSquares_minFrobNorm_unique {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) :
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let Wstar : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ :=
      Y * matrixMoorePenrose R
    let IsLeastSq : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ → Prop :=
      fun M ↦ ∀ Wlin, Matrix.matrixFrobNorm (M * R - Y) ^ 2 ≤
        Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2
    IsLeastSq Wstar ∧
      (∀ M, IsLeastSq M → Matrix.matrixFrobNorm Wstar ≤ Matrix.matrixFrobNorm M ∧
        (Matrix.matrixFrobNorm M ≤ Matrix.matrixFrobNorm Wstar → M = Wstar)) ∧
      ∃! Wopt, IsLeastSq Wopt ∧ ∀ M, IsLeastSq M →
        Matrix.matrixFrobNorm Wopt ≤ Matrix.matrixFrobNorm M := by
  intro R Wstar IsLeastSq
  let Aop : EuclideanSpace ℝ (Fin (d 0)) →L[ℝ] EuclideanSpace ℝ L :=
    LinearMap.toContinuousLinearMap Rᵀ.toEuclideanLin
  have hWstar_row : ∀ i, Aop.IsLeastSquaresSol (rowVec i Y) (rowVec i Wstar) := fun i ↦ by
    rw [rowVec_mul_matrixMoorePenrose]
    exact ContinuousLinearMap.isLeastSquaresSol_moorePenroseInverse Aop (rowVec i Y)
  have hWstar_ls : IsLeastSq Wstar :=
    (isLeastSq_iff_forall_rowVec R Y Wstar).mpr hWstar_row
  have hpyth : ∀ M, IsLeastSq M →
      Matrix.matrixFrobNorm M ^ 2 =
        Matrix.matrixFrobNorm Wstar ^ 2 + Matrix.matrixFrobNorm (M - Wstar) ^ 2 := by
    intro M hM
    have hM_row := (isLeastSq_iff_forall_rowVec R Y M).mp hM
    rw [matrixFrobNorm_sq_eq_sum_rowVec, matrixFrobNorm_sq_eq_sum_rowVec,
      matrixFrobNorm_sq_eq_sum_rowVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow := ContinuousLinearMap.norm_sq_eq_norm_moorePenroseInverse_sq_add_of_isLeastSquaresSol
      (hM_row i)
    rwa [← rowVec_mul_matrixMoorePenrose Y R i] at hrow
  have hmin : ∀ M, IsLeastSq M → Matrix.matrixFrobNorm Wstar ≤ Matrix.matrixFrobNorm M ∧
      (Matrix.matrixFrobNorm M ≤ Matrix.matrixFrobNorm Wstar → M = Wstar) := by
    intro M hM
    have hp := hpyth M hM
    have hle : Matrix.matrixFrobNorm Wstar ≤ Matrix.matrixFrobNorm M := by
      refine le_of_sq_le_sq ?_ (Matrix.matrixFrobNorm_nonneg M)
      linarith [sq_nonneg (Matrix.matrixFrobNorm (M - Wstar))]
    refine ⟨hle, fun hge ↦ ?_⟩
    have hsq_eq : Matrix.matrixFrobNorm M ^ 2 ≤ Matrix.matrixFrobNorm Wstar ^ 2 :=
      sq_le_sq' (by linarith [Matrix.matrixFrobNorm_nonneg Wstar, Matrix.matrixFrobNorm_nonneg M])
        hge
    have hdiff0 : Matrix.matrixFrobNorm (M - Wstar) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hzero : Matrix.matrixFrobNorm (M - Wstar) = 0 := sq_eq_zero_iff.mp hdiff0
    exact sub_eq_zero.mp (Matrix.matrixFrobNorm_eq_zero_iff.mp hzero)
  refine ⟨hWstar_ls, hmin, Wstar, ⟨hWstar_ls, fun M hM ↦ (hmin M hM).1⟩, ?_⟩
  rintro M ⟨hM_ls, hM_min⟩
  exact (hmin M hM_ls).2 (hM_min Wstar hWstar_ls)

private def rectId (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private lemma rectId_self_eq_one (n : ℕ) : rectId n n = 1 := by
  ext i j
  simp [rectId, Matrix.one_apply, Fin.ext_iff]

private lemma rectId_mul_rectId_of_le_right {a b c : ℕ} (hcb : c ≤ b) :
    rectId a b * rectId b c = rectId a c := by
  ext i j
  simp only [rectId, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨j.1, lt_of_lt_of_le j.2 hcb⟩]
  · simp
  · intro x _ hx
    have hne : (x : ℕ) ≠ (j : ℕ) := fun h ↦ hx (Fin.ext h)
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma exists_weights_product_eq_of_le_hidden {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ)
    (M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ) :
    ∃ W : Weights H d, weightProduct W = M := by
  have hd_cast_ge : ∀ (m : ℕ) (hm : m ≤ H) (c : ℕ),
      c ≤ d 0 → (∀ ℓ : Fin H, c ≤ d ℓ.castSucc.succ) → c ≤ d ⟨m, by omega⟩ := by
    intro m hm c hc0 hcH
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact hc0
    · let ℓ : Fin H := ⟨m - 1, by omega⟩
      have heq : ℓ.castSucc.succ = ⟨m, by omega⟩ := Fin.ext (by simp [ℓ]; omega)
      exact heq ▸ hcH ℓ
  rcases le_total (d 0) (d (Fin.last (H + 1))) with hle | hle
  · have hd0 : ∀ ℓ : Fin H, d 0 ≤ d ℓ.castSucc.succ := fun ℓ ↦
      (min_eq_left hle).symm ▸ hd ℓ
    let W : Weights H d := fun ℓ ↦
      if hℓH : (ℓ : ℕ) = H then
        rectId (d ℓ.succ) (d (Fin.last (H + 1))) * M * rectId (d 0) (d ℓ.castSucc)
      else rectId (d ℓ.succ) (d ℓ.castSucc)
    have hpref : ∀ (m : ℕ) (hm : m ≤ H),
        prefixWeightProduct W ⟨m, by omega⟩ = rectId (d ⟨m, by omega⟩) (d 0) := by
      intro m
      induction m with
      | zero =>
        intro _
        change prefixWeightProduct W 0 = rectId (d 0) (d 0)
        rw [prefixWeightProduct_zero, rectId_self_eq_one]
      | succ m ih =>
        intro hm
        let ℓ : Fin (H + 1) := ⟨m, by omega⟩
        have hℓH : (ℓ : ℕ) ≠ H := by simp [ℓ]; omega
        have hWℓ : W ℓ = rectId (d ℓ.succ) (d ℓ.castSucc) := by
          dsimp only [W]; split_ifs with h
          · exact absurd h hℓH
          · rfl
        have hℓc : ℓ.castSucc = ⟨m, by omega⟩ := rfl
        have hdℓ : d 0 ≤ d ℓ.castSucc :=
          hℓc ▸ hd_cast_ge m (Nat.le_of_succ_le hm) (d 0) le_rfl hd0
        have hih : prefixWeightProduct W ℓ.castSucc = rectId (d ℓ.castSucc) (d 0) :=
          ih (Nat.le_of_succ_le hm)
        change prefixWeightProduct W ℓ.succ = rectId (d ℓ.succ) (d 0)
        rw [prefixWeightProduct_succ, hWℓ, hih]
        exact rectId_mul_rectId_of_le_right hdℓ
    refine ⟨W, ?_⟩
    rw [weightProduct_def]
    let ℓlast : Fin (H + 1) := Fin.last H
    change prefixWeightProduct W ℓlast.succ = M
    have hW_last : W ℓlast =
        rectId (d ℓlast.succ) (d (Fin.last (H + 1))) * M * rectId (d 0) (d ℓlast.castSucc) := by
      dsimp only [W]; split_ifs with h
      · rfl
      · exact absurd (Fin.val_last H) h
    have hℓc : ℓlast.castSucc = ⟨H, by omega⟩ := Fin.ext (Fin.val_last H)
    have hprefH : prefixWeightProduct W ℓlast.castSucc = rectId (d ℓlast.castSucc) (d 0) :=
      hpref H le_rfl
    have hdℓ : d 0 ≤ d ℓlast.castSucc :=
      hℓc ▸ hd_cast_ge H le_rfl (d 0) le_rfl hd0
    have hid1 : rectId (d ℓlast.succ) (d (Fin.last (H + 1))) =
        rectId (d (Fin.last (H + 1))) (d (Fin.last (H + 1))) := rfl
    rw [prefixWeightProduct_succ, hW_last, hprefH, Matrix.mul_assoc _ (rectId (d 0) _),
      rectId_mul_rectId_of_le_right hdℓ, rectId_self_eq_one, Matrix.mul_one, hid1,
      rectId_self_eq_one, Matrix.one_mul]
  · have hdy : ∀ ℓ : Fin H, d (Fin.last (H + 1)) ≤ d ℓ.castSucc.succ := fun ℓ ↦
      (min_eq_right hle).symm ▸ hd ℓ
    let W : Weights H d := fun ℓ ↦
      if hℓ0 : (ℓ : ℕ) = 0 then
        rectId (d ℓ.succ) (d (Fin.last (H + 1))) * M * rectId (d 0) (d ℓ.castSucc)
      else rectId (d ℓ.succ) (d ℓ.castSucc)
    have hpref : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmH : m ≤ H + 1),
        prefixWeightProduct W ⟨m, by omega⟩ =
          rectId (d ⟨m, by omega⟩) (d (Fin.last (H + 1))) * M := by
      intro m
      induction m with
      | zero => intro hm1; omega
      | succ m ih =>
        intro _ hmH
        let ℓ : Fin (H + 1) := ⟨m, by omega⟩
        change prefixWeightProduct W ℓ.succ = rectId (d ℓ.succ) (d (Fin.last (H + 1))) * M
        rw [prefixWeightProduct_succ]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · have hW0 : W ℓ =
              rectId (d ℓ.succ) (d (Fin.last (H + 1))) * M * rectId (d 0) (d ℓ.castSucc) := by
            dsimp only [W]; split_ifs with h
            · rfl
            · exact absurd rfl h
          have h0 : (ℓ.castSucc : Fin (H + 2)) = 0 := Fin.ext rfl
          have hpref0 : prefixWeightProduct W ℓ.castSucc = rectId (d ℓ.castSucc) (d 0) := by
            have hgen : ∀ {k : Fin (H + 2)}, k = 0 →
                prefixWeightProduct W k = rectId (d k) (d 0) := by
              intro k hk
              subst hk
              rw [prefixWeightProduct_zero, rectId_self_eq_one]
            exact hgen h0
          have hd0' : d ℓ.castSucc = d 0 := congrArg d h0
          have hd0_le : d 0 ≤ d ℓ.castSucc := by rw [hd0']
          rw [hW0, hpref0, Matrix.mul_assoc _ (rectId (d 0) _),
            rectId_mul_rectId_of_le_right hd0_le, rectId_self_eq_one, Matrix.mul_one]
        · have hℓ0 : (ℓ : ℕ) ≠ 0 := by simp [ℓ]; omega
          have hWℓ : W ℓ = rectId (d ℓ.succ) (d ℓ.castSucc) := by
            dsimp only [W]; split_ifs with h
            · exact absurd h hℓ0
            · rfl
          have hℓc : ℓ.castSucc = ⟨m, by omega⟩ := rfl
          have hdℓ : d (Fin.last (H + 1)) ≤ d ℓ.castSucc :=
            hℓc ▸ hd_cast_ge m (by omega) _ hle hdy
          have hih : prefixWeightProduct W ℓ.castSucc =
              rectId (d ℓ.castSucc) (d (Fin.last (H + 1))) * M :=
            ih hmpos (by omega)
          rw [hWℓ, hih, ← Matrix.mul_assoc, rectId_mul_rectId_of_le_right hdℓ]
    refine ⟨W, ?_⟩
    rw [weightProduct_def]
    have hres : prefixWeightProduct W (Fin.last (H + 1)) =
        rectId (d (Fin.last (H + 1))) (d (Fin.last (H + 1))) * M :=
      hpref (H + 1) (by omega) le_rfl
    rw [hres, rectId_self_eq_one, Matrix.one_mul]

/-- Eq. (4.1) of Section 4 (`A07_paper1.tex:548–553`): assuming `d_ℓ ≥ min(d_x, d_y)` for all
hidden layers `1 ≤ ℓ ≤ H`:
1. Any solution `W` of `IsMinEnergyFactorization (Y * R†) W` minimizes `trainingLoss` and minimizes
   `‖weightProduct W‖_F` among all global minimizers of `trainingLoss`;
2. Any global minimizer `W` of `trainingLoss` minimizes `‖weightProduct W‖_F` among global
   minimizers of `trainingLoss` if and only if `weightProduct W = Y * R†`. -/
theorem isMinEnergyFactorization_implies_weightProduct_eq {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) :
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let Wstar : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ :=
      Y * matrixMoorePenrose R
    (∀ W : Weights H d, IsMinEnergyFactorization Wstar W →
      trainingLoss X S ι Y W = optimalTrainingLoss X S ι Y ∧
        ∀ W' : Weights H d, trainingLoss X S ι Y W' = optimalTrainingLoss X S ι Y →
          Matrix.matrixFrobNorm (weightProduct W) ≤ Matrix.matrixFrobNorm (weightProduct W')) ∧
    (∀ W : Weights H d, trainingLoss X S ι Y W = optimalTrainingLoss X S ι Y →
      ((∀ W' : Weights H d, trainingLoss X S ι Y W' = optimalTrainingLoss X S ι Y →
          Matrix.matrixFrobNorm (weightProduct W) ≤ Matrix.matrixFrobNorm (weightProduct W')) ↔
        weightProduct W = Wstar)) := by
  intro R Wstar
  obtain ⟨hWstar_ls, hmin_uniq, -⟩ := linearLeastSquares_minFrobNorm_unique X S ι Y
  by_cases hm0 : Fintype.card L * d (Fin.last (H + 1)) = 0
  · have htr_zero : ∀ W : Weights H d, trainingLoss X S ι Y W = 0 := fun W ↦ by
      rw [trainingLoss_def, hm0, Nat.cast_zero, div_zero]
    have hopt_zero : optimalTrainingLoss X S ι Y = 0 := by
      rw [optimalTrainingLoss_def]
      simp_rw [htr_zero]
      exact ciInf_const
    have hWstar_zero : Wstar = 0 := by
      rcases Nat.mul_eq_zero.mp hm0 with hL0 | hdy0
      · have : IsEmpty L := Fintype.card_eq_zero_iff.mp hL0
        ext i j
        simp [Wstar, Matrix.mul_apply]
      · have : IsEmpty (Fin (d (Fin.last (H + 1)))) :=
          Fintype.card_eq_zero_iff.mp (by simpa using hdy0)
        exact Matrix.ext fun i _ ↦ False.elim (isEmptyElim i)
    have hW0_opt : trainingLoss X S ι Y (0 : Weights H d) = optimalTrainingLoss X S ι Y := by
      rw [htr_zero, hopt_zero]
    have hprod0 : weightProduct (0 : Weights H d) = 0 := by
      rw [weightProduct_def]
      change prefixWeightProduct (0 : Weights H d) (Fin.last H).succ = 0
      rw [prefixWeightProduct_succ]
      ext i j
      simp [Matrix.mul_apply]
    refine ⟨fun W hW ↦ ⟨by rw [htr_zero, hopt_zero], fun W' _ ↦ ?_⟩, fun W _ ↦ ?_⟩
    · rw [(isMinEnergyFactorization_iff.mp hW).1, hWstar_zero, Matrix.matrixFrobNorm_zero]
      exact Matrix.matrixFrobNorm_nonneg _
    · constructor
      · intro hminW
        have hle0 := hminW (0 : Weights H d) hW0_opt
        rw [hprod0, Matrix.matrixFrobNorm_zero] at hle0
        have heq0 := le_antisymm hle0 (Matrix.matrixFrobNorm_nonneg _)
        rw [Matrix.matrixFrobNorm_eq_zero_iff.mp heq0, hWstar_zero]
      · intro hW W' _
        rw [hW, hWstar_zero, Matrix.matrixFrobNorm_zero]
        exact Matrix.matrixFrobNorm_nonneg _
  · have hm_pos : (0 : ℝ) < ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hopt_iff : ∀ W : Weights H d,
        trainingLoss X S ι Y W = optimalTrainingLoss X S ι Y ↔
          ∀ M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
            Matrix.matrixFrobNorm (weightProduct W * R - Y) ^ 2 ≤
              Matrix.matrixFrobNorm (M * R - Y) ^ 2 := fun W ↦ by
      rw [trainingLoss_def, submatrix_linearGNN,
        trainingLoss_inf_eq_optimalLinear_of_le_hidden hd]
      have hdiv :
          (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
              Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2 /
                ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) =
            (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
                Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2) /
              ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) := by
        simpa only [div_eq_mul_inv] using (Real.iInf_mul_of_nonneg (inv_nonneg.mpr hm_pos.le)
          (f := fun Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ ↦
            Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2)).symm
      change Matrix.matrixFrobNorm (weightProduct W * R - Y) ^ 2 /
            ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ) =
          (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
              Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2 /
                ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)) ↔ _
      rw [hdiv, div_left_inj₀ hm_pos.ne']
      constructor
      · intro heq M
        rw [heq]
        exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩ M
      · intro hminM
        refine le_antisymm (le_ciInf hminM) ?_
        exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩ (weightProduct W)
    obtain ⟨W₀star, hW₀star⟩ := exists_weights_product_eq_of_le_hidden hd Wstar
    have hW₀star_opt : trainingLoss X S ι Y W₀star = optimalTrainingLoss X S ι Y :=
      (hopt_iff W₀star).mpr (by simpa [hW₀star] using hWstar_ls)
    refine ⟨fun W hW ↦ ?_, fun W hW_opt ↦ ?_⟩
    · have hprod : weightProduct W = Wstar := (isMinEnergyFactorization_iff.mp hW).1
      have hW_opt : trainingLoss X S ι Y W = optimalTrainingLoss X S ι Y :=
        (hopt_iff W).mpr (by simpa [hprod] using hWstar_ls)
      refine ⟨hW_opt, fun W' hW'_opt ↦ ?_⟩
      rw [hprod]
      exact (hmin_uniq (weightProduct W') ((hopt_iff W').mp hW'_opt)).1
    · constructor
      · intro hminW
        have hle := hminW W₀star hW₀star_opt
        rw [hW₀star] at hle
        exact (hmin_uniq (weightProduct W) ((hopt_iff W).mp hW_opt)).2 hle
      · intro hprod W' hW'_opt
        rw [hprod]
        exact (hmin_uniq (weightProduct W') ((hopt_iff W').mp hW'_opt)).1

end LeastSquaresPseudoinverse

/-! ### Part B: Balancedness Algebraic Invariants and Theorem 4.2 -/

section BalancedInvariants

private lemma matrixFrobNorm_sq_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    Matrix.matrixFrobNorm A ^ 2 = (Aᵀ * A).trace := by
  have h := Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul A
  have hconj : Aᴴ = Aᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  simpa [hconj] using h

/-- Frobenius norm equality across all balanced weight layers (`‖W_ℓ‖_F = ‖W_1‖_F`). -/
theorem isBalanced_frobNorm_eq {H : ℕ} {d : Fin (H + 2) → ℕ} {W : Weights H d}
    (hW : IsBalanced W) (ℓ : Fin (H + 1)) :
    Matrix.matrixFrobNorm (W ℓ) = Matrix.matrixFrobNorm (W 0) := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hsq : Matrix.matrixFrobNorm (W j.succ) ^ 2 = Matrix.matrixFrobNorm (W j.castSucc) ^ 2 := by
      rw [matrixFrobNorm_sq_eq_trace_transpose_mul, matrixFrobNorm_sq_eq_trace_transpose_mul,
        ← isBalanced_iff.mp hW j, Matrix.trace_mul_comm]
    have heq := (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp hsq
    exact heq.trans ih

/-- Remark 4.3 (`A07_paper1.tex:595–597`): all layers of a balanced weight collection share
identical singular values `(W ℓ).singularValue k = (W 0).singularValue k`. -/
theorem isBalanced_singularValue_eq {H : ℕ} {d : Fin (H + 2) → ℕ} {W : Weights H d}
    (hW : IsBalanced W) (ℓ : Fin (H + 1)) (k : ℕ) :
    (W ℓ).singularValue k = (W 0).singularValue k := by
  induction ℓ using Fin.induction with
  | zero => rfl
  | succ j ih =>
    have hmul : ∀ (A : Matrix (Fin (d j.succ.castSucc)) (Fin (d j.succ.succ)) ℝ)
        (B : Matrix (Fin (d j.succ.succ)) (Fin (d j.succ.castSucc)) ℝ)
        (y : EuclideanSpace ℝ (Fin (d j.succ.castSucc))),
        A.toEuclideanLin (B.toEuclideanLin y) = (A * B).toEuclideanLin y := by
      intro A B y
      ext i
      change (A *ᵥ (B *ᵥ y.ofLp)) i = ((A * B) *ᵥ y.ofLp) i
      rw [Matrix.mulVec_mulVec]
    have hmul2 : ∀ (A : Matrix (Fin (d j.castSucc.succ)) (Fin (d j.castSucc.castSucc)) ℝ)
        (B : Matrix (Fin (d j.castSucc.castSucc)) (Fin (d j.castSucc.succ)) ℝ)
        (y : EuclideanSpace ℝ (Fin (d j.castSucc.succ))),
        A.toEuclideanLin (B.toEuclideanLin y) = (A * B).toEuclideanLin y := by
      intro A B y
      ext i
      change (A *ᵥ (B *ᵥ y.ofLp)) i = ((A * B) *ᵥ y.ofLp) i
      rw [Matrix.mulVec_mulVec]
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin (d j.castSucc.succ)),
        ‖(W j.succ).toEuclideanLin x‖ = ‖(W j.castSucc)ᵀ.toEuclideanLin x‖ := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_left,
        ← toEuclideanLin_transpose_eq_adjoint, ← toEuclideanLin_transpose_eq_adjoint,
        Matrix.transpose_transpose]
      rw [hmul (W j.succ)ᵀ (W j.succ) x, hmul2 (W j.castSucc) (W j.castSucc)ᵀ x,
        isBalanced_iff.mp hW j]
    have hsv := LinearMap.singularValues_eq_of_norm_apply_eq hnorm
    have hstep : (W j.succ).singularValue k = (W j.castSucc)ᵀ.singularValue k := by
      rw [Matrix.singularValue_def, Matrix.singularValue_def, hsv]
    rw [hstep, Matrix.singularValue_transpose, ih]

private lemma mul_transpose_mul_self_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    A * (Aᵀ * A) ^ k * Aᵀ = (A * Aᵀ) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc A * (Aᵀ * A) ^ (k + 1) * Aᵀ
        = (A * ((Aᵀ * A) ^ k * (Aᵀ * A))) * Aᵀ := by rw [pow_succ]
      _ = (A * (Aᵀ * A) ^ k * Aᵀ) * (A * Aᵀ) := by simp only [Matrix.mul_assoc]
      _ = (A * Aᵀ) ^ (k + 1) * (A * Aᵀ) := by rw [ih]
      _ = (A * Aᵀ) ^ (k + 2) := by rw [← pow_succ]

private lemma transpose_mul_mul_transpose_self_pow {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    Aᵀ * (A * Aᵀ) ^ k * A = (Aᵀ * A) ^ (k + 1) := by
  simpa using mul_transpose_mul_self_pow Aᵀ k

private lemma prefixWeightProduct_one {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    prefixWeightProduct W (0 : Fin (H + 1)).succ = W 0 := by
  ext i j
  rw [prefixWeightProduct_succ, Matrix.mul_apply]
  have h0 : ∀ b : Fin (d (0 : Fin (H + 1)).castSucc),
      prefixWeightProduct W (0 : Fin (H + 1)).castSucc b j =
        if (b : ℕ) = (j : ℕ) then 1 else 0 := fun b ↦ by
    let b0 : Fin (d 0) := ⟨b.1, b.2⟩
    change prefixWeightProduct W 0 b0 j = if (b0 : ℕ) = (j : ℕ) then 1 else 0
    rw [prefixWeightProduct_zero, Matrix.one_apply]
    simp [Fin.ext_iff]
  simp_rw [h0, mul_ite, mul_one, mul_zero]
  let j0 : Fin (d (0 : Fin (H + 1)).castSucc) := ⟨j.1, j.2⟩
  rw [Finset.sum_eq_single j0]
  · simp [j0]
  · intro b _ hb
    have hbne : (b : ℕ) ≠ (j : ℕ) := fun h ↦ hb (Fin.ext h)
    simp [hbne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma suffixWeightProduct_penultimate {H : ℕ} {d : Fin (H + 2) → ℕ} (W : Weights H d) :
    suffixWeightProduct W (Fin.last H : Fin (H + 1)).castSucc = W (Fin.last H) := by
  ext i j
  rw [suffixWeightProduct_castSucc, Matrix.mul_apply]
  have hlast : ∀ b : Fin (d (Fin.last H : Fin (H + 1)).succ),
      suffixWeightProduct W (Fin.last H : Fin (H + 1)).succ i b =
        if (i : ℕ) = (b : ℕ) then 1 else 0 := fun b ↦ by
    let i0 : Fin (d (Fin.last (H + 1))) := ⟨i.1, i.2⟩
    let b0 : Fin (d (Fin.last (H + 1))) := ⟨b.1, b.2⟩
    change suffixWeightProduct W (Fin.last (H + 1)) i0 b0 = if (i0 : ℕ) = (b0 : ℕ) then 1 else 0
    rw [suffixWeightProduct_last, Matrix.one_apply]
    simp [Fin.ext_iff]
  simp_rw [hlast, ite_mul, one_mul, zero_mul]
  let i0 : Fin (d (Fin.last H : Fin (H + 1)).succ) := ⟨i.1, i.2⟩
  rw [Finset.sum_eq_single i0]
  · simp [i0]
  · intro b _ hb
    have hbne : (i : ℕ) ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
    simp [hbne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma isBalanced_prefixWeightProduct_mul_transpose {H : ℕ} {d : Fin (H + 2) → ℕ}
    {W : Weights H d} (hW : IsBalanced W) (ℓ : Fin (H + 1)) :
    prefixWeightProduct W ℓ.succ * (prefixWeightProduct W ℓ.succ)ᵀ =
      (W ℓ * (W ℓ)ᵀ) ^ (ℓ.val + 1) := by
  induction ℓ using Fin.induction with
  | zero =>
    rw [prefixWeightProduct_one, Fin.val_zero, zero_add, pow_one]
    rfl
  | succ j ih =>
    have hcs : prefixWeightProduct W j.succ.castSucc = prefixWeightProduct W j.castSucc.succ := rfl
    rw [prefixWeightProduct_succ, hcs, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (prefixWeightProduct W j.castSucc.succ)
        (prefixWeightProduct W j.castSucc.succ)ᵀ,
      ih, isBalanced_iff.mp hW j, ← Matrix.mul_assoc, mul_transpose_mul_self_pow]
    simp [Nat.add_assoc]

private lemma isBalanced_suffixWeightProduct_transpose_mul {H : ℕ} {d : Fin (H + 2) → ℕ}
    {W : Weights H d} (hW : IsBalanced W) (ℓ : Fin (H + 1)) :
    (suffixWeightProduct W ℓ.castSucc)ᵀ * suffixWeightProduct W ℓ.castSucc =
      ((W ℓ)ᵀ * W ℓ) ^ (H + 1 - ℓ.val) := by
  induction ℓ using Fin.reverseInduction with
  | last =>
    rw [Fin.val_last, Nat.add_sub_cancel_left, suffixWeightProduct_penultimate, pow_one]
  | cast j ih =>
    have hj_lt : j.val < H := j.isLt
    have hpow : H + 1 - j.succ.val + 1 = H + 1 - j.castSucc.val := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    have hsc : suffixWeightProduct W j.castSucc.succ = suffixWeightProduct W j.succ.castSucc := rfl
    rw [suffixWeightProduct_castSucc, hsc, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (suffixWeightProduct W j.succ.castSucc)ᵀ
        (suffixWeightProduct W j.succ.castSucc),
      ih, ← isBalanced_iff.mp hW j, ← Matrix.mul_assoc,
      transpose_mul_mul_transpose_self_pow, hpow]

/-- Line 585–587 of Section 4: for any balanced weight collection `W`,
`(weightProduct W)ᵀ * weightProduct W = ((W 0)ᵀ * W 0) ^ (H + 1)` and
`weightProduct W * (weightProduct W)ᵀ = (W (Fin.last H) * (W (Fin.last H))ᵀ) ^ (H + 1)`. -/
theorem isBalanced_weightProduct_transpose_mul_self {H : ℕ} {d : Fin (H + 2) → ℕ}
    {W : Weights H d} (hW : IsBalanced W) :
    (weightProduct W)ᵀ * weightProduct W = ((W 0)ᵀ * W 0) ^ (H + 1) ∧
      weightProduct W * (weightProduct W)ᵀ = (W (Fin.last H) * (W (Fin.last H))ᵀ) ^ (H + 1) := by
  constructor
  · have h := isBalanced_suffixWeightProduct_transpose_mul hW 0
    change (suffixWeightProduct W 0)ᵀ * suffixWeightProduct W 0 = ((W 0)ᵀ * W 0) ^ (H + 1) at h
    simpa [suffixWeightProduct_zero] using h
  · have h := isBalanced_prefixWeightProduct_mul_transpose hW (Fin.last H)
    simpa [weightProduct_def] using h

private lemma toEuclideanLin_pow_eigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (e : Fin (Fintype.card n) → EuclideanSpace ℝ n)
    (μ : Fin (Fintype.card n) → ℝ)
    (he : ∀ i, P.toEuclideanLin (e i) = μ i • e i) (q : ℕ) (i : Fin (Fintype.card n)) :
    (P ^ q).toEuclideanLin (e i) = (μ i ^ q) • e i := by
  induction q with
  | zero =>
    rw [pow_zero, pow_zero, one_smul]
    ext a
    change ((1 : Matrix n n ℝ) *ᵥ (e i).ofLp) a = (e i).ofLp a
    rw [Matrix.one_mulVec]
  | succ q ih =>
    rw [pow_succ', pow_succ']
    have hmul : (P * P ^ q).toEuclideanLin (e i) =
        P.toEuclideanLin ((P ^ q).toEuclideanLin (e i)) := by
      ext a
      change ((P * P ^ q) *ᵥ (e i).ofLp) a = (P *ᵥ ((P ^ q) *ᵥ (e i).ofLp)) a
      rw [Matrix.mulVec_mulVec]
    rw [hmul, ih, map_smul, he i, smul_smul, mul_comm (μ i)]

private lemma singularValue_eq_pow_of_transpose_mul_eq_pow {m p n : Type*} [Fintype m]
    [Fintype p] [Fintype n] [DecidableEq n] {B : Matrix m n ℝ} {A : Matrix p n ℝ} {q : ℕ}
    (hq : 0 < q) (hBA : Bᵀ * B = (Aᵀ * A) ^ q) (k : ℕ) :
    B.singularValue k = A.singularValue k ^ q := by
  classical
  rcases lt_or_ge k (Fintype.card n) with hk | hk
  · let k' : Fin (Fintype.card n) := ⟨k, hk⟩
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n :=
      finrank_euclideanSpace
    let e : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) :=
      A.toEuclideanLin.rightSingularBasis.reindex (finCongr hdim)
    let μ : Fin (Fintype.card n) → ℝ := fun i ↦ A.singularValue i ^ 2
    have hμ_anti : Antitone fun i ↦ μ i ^ q := fun i j hij ↦ by
      dsimp only [μ]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ q
      exact pow_le_pow_left₀ (A.singularValue_nonneg _) (A.singularValue_antitone hij) 2
    have heA : ∀ i : Fin (Fintype.card n),
        (Aᵀ * A).toEuclideanLin (e i) = μ i • e i := fun i ↦ by
      have hr := A.toEuclideanLin.adjoint_comp_self_rightSingularBasis ((finCongr hdim).symm i)
      have hcomp :
          LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin = (Aᵀ * A).toEuclideanLin := by
        rw [← toEuclideanLin_transpose_eq_adjoint]
        ext x a
        change (Aᵀ *ᵥ (A *ᵥ x.ofLp)) a = ((Aᵀ * A) *ᵥ x.ofLp) a
        rw [Matrix.mulVec_mulVec]
      rw [hcomp] at hr
      simpa [e, μ, Matrix.singularValue_def] using hr
    have heB : ∀ i : Fin (Fintype.card n),
        (LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin) (e i) = (μ i ^ q) • e i := by
      intro i
      have hcomp :
          LinearMap.adjoint B.toEuclideanLin ∘ₗ B.toEuclideanLin = (Bᵀ * B).toEuclideanLin := by
        rw [← toEuclideanLin_transpose_eq_adjoint]
        ext x a
        change (Bᵀ *ᵥ (B *ᵥ x.ofLp)) a = ((Bᵀ * B) *ᵥ x.ofLp) a
        rw [Matrix.mulVec_mulVec]
      rw [hcomp, hBA]
      exact toEuclideanLin_pow_eigenbasis (Aᵀ * A) e μ heA q i
    have hsq :=
      B.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heB k'
    have hsq' : B.singularValue k ^ 2 = (A.singularValue k ^ q) ^ 2 := by
      simpa [Matrix.singularValue_def, μ, k', ← pow_mul, mul_comm 2 q] using hsq
    exact (sq_eq_sq₀ (B.singularValue_nonneg k) (pow_nonneg (A.singularValue_nonneg k) q)).mp hsq'
  · have hB0 : B.singularValue k = 0 :=
      B.singularValue_eq_zero_of_rank_le (B.rank_le_card_width.trans hk)
    have hA0 : A.singularValue k = 0 :=
      A.singularValue_eq_zero_of_rank_le (A.rank_le_card_width.trans hk)
    rw [hB0, hA0, zero_pow hq.ne']

private lemma isLogMajorizedBy_mul_left {m : ℕ} {a b c : Fin m → ℝ}
    (hc : Antitone c) (hc0 : 0 ≤ c) (hab : TauCeti.IsLogMajorizedBy a b) :
    TauCeti.IsLogMajorizedBy (fun j ↦ c j * a j) (fun j ↦ c j * b j) := by
  rw [TauCeti.isLogMajorizedBy_iff]
  refine ⟨fun i j hij ↦ mul_le_mul (hc hij) (hab.antitone_left hij) (hab.nonneg_left j) (hc0 i),
    fun i j hij ↦ mul_le_mul (hc hij) (hab.antitone_right hij) (hab.nonneg_right j) (hc0 i),
    fun j ↦ mul_nonneg (hc0 j) (hab.nonneg_left j),
    fun j ↦ mul_nonneg (hc0 j) (hab.nonneg_right j), fun k ↦ ?_⟩
  simp_rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (hab.prod_le k) (Finset.prod_nonneg fun j _ ↦ hc0 j)

private lemma singularValue_clm_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (j : ℕ) :
    ((LinearMap.toContinuousLinearMap A.toEuclideanLin).singularValue j : ℝ) =
      A.singularValue j := by
  rw [ContinuousLinearMap.singularValue_eq_linearMap_singularValues, Matrix.singularValue_def]
  rfl

private lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

private lemma sum_singularValue_sq_fin_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {K : ℕ} (hK : Fintype.card n ≤ K) (A : Matrix m n ℝ) :
    ∑ j : Fin K, A.singularValue j ^ 2 = Matrix.matrixFrobNorm A ^ 2 := by
  rw [Matrix.matrixFrobNorm_eq_schattenNorm_two, Matrix.schattenNorm_two_sq]
  simp_rw [← Matrix.singularValue_def]
  have hL : ∑ j : Fin K, A.singularValue j ^ 2 =
      ∑ j ∈ Finset.range (Fintype.card n), A.singularValue j ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ A.singularValue j ^ 2),
      ← Finset.sum_range_add_sum_Ico _ hK, add_eq_left]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ge : A.rank ≤ j := A.rank_le_card_width.trans (Finset.mem_Ico.mp hj).1
    rw [A.singularValue_eq_zero_of_rank_le hj_ge, zero_pow two_ne_zero]
  rw [hL, ← Fin.sum_univ_eq_sum_range (fun j ↦ A.singularValue j ^ 2)]

/-- Theorem 4.2 (`A07_paper1.tex:570–593`, Eq. 4.2): if `W` is balanced and `weightProduct W = M`,
then `W` solves the minimum-energy factorization problem `IsMinEnergyFactorization M W` and its
total weight energy equals `(H + 1) ∑_{i=1}^{min(d_x, d_y)} σ_i(M)^{2/(H+1)}`. -/
theorem isMinEnergyFactorization_of_isBalanced {H : ℕ} {d : Fin (H + 2) → ℕ}
    {W : Weights H d} {M : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ}
    (hW : IsBalanced W) (hM : weightProduct W = M) :
    IsMinEnergyFactorization M W ∧
      weightEnergy W =
        ((H + 1 : ℕ) : ℝ) *
          ∑ i : Fin (min (d 0) (d (Fin.last (H + 1)))),
            (M.singularValue i) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ)) := by
  have hH1_pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
  have hMM : Mᵀ * M = ((W 0)ᵀ * W 0) ^ (H + 1) := by
    rw [← hM]
    exact (isBalanced_weightProduct_transpose_mul_self hW).1
  have hsv_M : ∀ i : ℕ, M.singularValue i = (W 0).singularValue i ^ (H + 1) :=
    singularValue_eq_pow_of_transpose_mul_eq_pow (Nat.succ_pos H) hMM
  have hsv_W0 : ∀ i : ℕ, (W 0).singularValue i =
      (M.singularValue i) ^ ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) := fun i ↦ by
    rw [hsv_M i, ← Real.rpow_natCast ((W 0).singularValue i) (H + 1), ← Real.rpow_mul
      ((W 0).singularValue_nonneg i), mul_one_div_cancel hH1_pos.ne', Real.rpow_one]
  have h_energy :
      weightEnergy W =
        ((H + 1 : ℕ) : ℝ) *
          ∑ i : Fin (min (d 0) (d (Fin.last (H + 1)))),
            (M.singularValue i) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ)) := by
    rw [weightEnergy_def]
    simp_rw [isBalanced_frobNorm_eq hW]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Matrix.matrixFrobNorm_eq_schattenNorm_two,
      Matrix.schattenNorm_two_sq]
    congr 1
    simp_rw [← Matrix.singularValue_def, hsv_W0]
    have hpow2 : ∀ i : ℕ,
        ((M.singularValue i) ^ ((1 : ℝ) / ((H + 1 : ℕ) : ℝ))) ^ 2 =
          (M.singularValue i) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ)) := fun i ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (M.singularValue_nonneg i)]
      congr 1
      ring
    simp_rw [hpow2]
    have h0_eq : Fintype.card (Fin (d (0 : Fin (H + 1)).castSucc)) = d 0 := by
      rw [Fintype.card_fin, Fin.castSucc_zero]
    have hsum_cast :
        (∑ i : Fin (Fintype.card (Fin (d (0 : Fin (H + 1)).castSucc))),
            (M.singularValue i) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))) =
          ∑ i : Fin (d 0), (M.singularValue i) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ)) :=
      Fintype.sum_equiv (Fin.castOrderIso h0_eq).toEquiv _ _ fun _ ↦ rfl
    refine Eq.trans hsum_cast ?_
    have hmin_le : min (d 0) (d (Fin.last (H + 1))) ≤ d 0 := min_le_left _ _
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (M.singularValue j) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))),
      Fin.sum_univ_eq_sum_range (fun j ↦ (M.singularValue j) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))),
      ← Finset.sum_range_add_sum_Ico _ hmin_le, add_eq_left]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ge : M.rank ≤ j := by
      have hrank : M.rank ≤ min (d 0) (d (Fin.last (H + 1))) :=
        le_min (by simpa using M.rank_le_card_width) (by simpa using M.rank_le_card_height)
      exact hrank.trans (Finset.mem_Ico.mp hj).1
    rw [M.singularValue_eq_zero_of_rank_le hj_ge, Real.zero_rpow (by positivity)]
  refine ⟨isMinEnergyFactorization_iff.mpr ⟨hM, fun W' hW' ↦ ?_⟩, h_energy⟩
  let K : ℕ := (Finset.univ : Finset (Fin (H + 2))).sup d
  have hdK : ∀ q : Fin (H + 2), d q ≤ K := fun q ↦ Finset.le_sup (Finset.mem_univ q)
  let T : ∀ ℓ : Fin (H + 1),
      EuclideanSpace ℝ (Fin (d ℓ.castSucc)) →L[ℝ] EuclideanSpace ℝ (Fin (d ℓ.succ)) :=
    fun ℓ ↦ LinearMap.toContinuousLinearMap (W' ℓ).toEuclideanLin
  let P : ∀ q : Fin (H + 2), EuclideanSpace ℝ (Fin (d 0)) →L[ℝ] EuclideanSpace ℝ (Fin (d q)) :=
    fun q ↦ LinearMap.toContinuousLinearMap (prefixWeightProduct W' q).toEuclideanLin
  have hP_succ : ∀ ℓ : Fin (H + 1), P ℓ.succ = (T ℓ).comp (P ℓ.castSucc) := fun ℓ ↦ by
    ext x i
    change (prefixWeightProduct W' ℓ.succ *ᵥ x.ofLp) i =
      (W' ℓ *ᵥ (prefixWeightProduct W' ℓ.castSucc *ᵥ x.ofLp)) i
    rw [prefixWeightProduct_succ, Matrix.mulVec_mulVec]
  let svPrefixProd : Fin (H + 1) → Fin K → ℝ := fun ℓ j ↦
    ∏ i : Fin (H + 1), if i ≤ ℓ then ((T i).singularValue j : ℝ) else 1
  have hlog : ∀ ℓ : Fin (H + 1),
      TauCeti.IsLogMajorizedBy
        (fun j : Fin K ↦ ((P ℓ.succ).singularValue j : ℝ)) (svPrefixProd ℓ) := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      have hsv1 : ∀ j : Fin K,
          ((P (0 : Fin (H + 1)).succ).singularValue j : ℝ) = svPrefixProd 0 j := fun j ↦ by
        have hP_sv : ((P (0 : Fin (H + 1)).succ).singularValue j : ℝ) =
            ((T 0).singularValue j : ℝ) := by
          rw [singularValue_clm_eq, singularValue_clm_eq, prefixWeightProduct_one]
          rfl
        rw [hP_sv]
        dsimp only [svPrefixProd]
        rw [Finset.prod_eq_single (0 : Fin (H + 1))]
        · simp
        · intro i _ hi
          have hnot : ¬ (i ≤ 0) := fun h ↦ hi (le_antisymm h (Fin.zero_le i))
          simp [hnot]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      simp_rw [hsv1]
      exact TauCeti.IsLogMajorizedBy.refl
        (fun _ _ hij ↦ Finset.prod_le_prod₀
          (fun i _ ↦ by split_ifs <;> [exact NNReal.coe_nonneg _; exact zero_le_one])
          fun i _ ↦ by
            split_ifs
            · exact_mod_cast (T i).antitone_singularValue hij
            · exact le_rfl)
        (fun _ ↦ Finset.prod_nonneg fun i _ ↦ by
          split_ifs <;> [exact NNReal.coe_nonneg _; exact zero_le_one])
    | succ m ih =>
      have hcomp := ContinuousLinearMap.isLogMajorizedBy_singularValue_comp
        (T m.succ) (P m.castSucc.succ) K
      have hP_eq : P m.succ.succ = (T m.succ).comp (P m.castSucc.succ) := hP_succ m.succ
      rw [← hP_eq] at hcomp
      have hih := isLogMajorizedBy_mul_left
        (fun _ _ hij ↦ by exact_mod_cast (T m.succ).antitone_singularValue hij)
        (fun _ ↦ NNReal.coe_nonneg _) ih
      have hprod_eq :
          (fun j : Fin K ↦ ((T m.succ).singularValue j : ℝ) * svPrefixProd m.castSucc j) =
            svPrefixProd m.succ := by
        ext j
        dsimp only [svPrefixProd]
        conv_lhs =>
          rhs
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i : Fin (H + 1) ↦ if i ≤ m.castSucc then ((T i).singularValue j : ℝ) else 1)
            (Finset.mem_univ m.succ)]
        conv_rhs =>
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i : Fin (H + 1) ↦ if i ≤ m.succ then ((T i).singularValue j : ℝ) else 1)
            (Finset.mem_univ m.succ)]
        have hle_m : m.succ ≤ m.succ := le_rfl
        have hnot_m : ¬ (m.succ ≤ m.castSucc) := by
          simp [Fin.le_iff_val_le_val]
        simp only [hle_m, ↓reduceIte, hnot_m, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hine : i ≠ m.succ := Finset.ne_of_mem_erase hi
        have hiff : i ≤ m.castSucc ↔ i ≤ m.succ := by
          simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
          have hv : i.val ≠ m.val + 1 := fun h ↦ hine (Fin.ext h)
          omega
        simp only [hiff]
      rw [← hprod_eq]
      exact hcomp.trans hih
  have hlog_top := hlog (Fin.last H)
  have hP_top : P (Fin.last H).succ = LinearMap.toContinuousLinearMap M.toEuclideanLin := by
    ext x i
    change (prefixWeightProduct W' (Fin.last H).succ *ᵥ x.ofLp) i = (M *ᵥ x.ofLp) i
    have heq : prefixWeightProduct W' (Fin.last H).succ = M := by
      rw [← hW', weightProduct_def]
      rfl
    rw [heq]
  have hr_pos : (0 : ℝ) < (2 : ℝ) / ((H + 1 : ℕ) : ℝ) := by positivity
  have hsum_rpow := hlog_top.prefixSum_rpow_le hr_pos K
  rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl] at hsum_rpow
  have hlhs_eq :
      (∑ j : Fin K, (((P (Fin.last H).succ).singularValue j : ℝ)) ^
          ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))) =
        ∑ i : Fin (min (d 0) (d (Fin.last (H + 1)))),
          (M.singularValue i) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ)) := by
    have heq_sv : ∀ j : Fin K,
        ((P (Fin.last H).succ).singularValue j : ℝ) = M.singularValue j := fun j ↦ by
      rw [hP_top, singularValue_clm_eq]
    simp_rw [heq_sv]
    have hminK : min (d 0) (d (Fin.last (H + 1))) ≤ K := (min_le_left _ _).trans (hdK 0)
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (M.singularValue j) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))),
      Fin.sum_univ_eq_sum_range (fun j ↦ (M.singularValue j) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))),
      ← Finset.sum_range_add_sum_Ico _ hminK, add_eq_left]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ge : M.rank ≤ j := by
      have hrank : M.rank ≤ min (d 0) (d (Fin.last (H + 1))) :=
        le_min (by simpa using M.rank_le_card_width) (by simpa using M.rank_le_card_height)
      exact hrank.trans (Finset.mem_Ico.mp hj).1
    rw [M.singularValue_eq_zero_of_rank_le hj_ge, Real.zero_rpow (by positivity)]
  have hprod_fin : ∀ j : Fin K,
      svPrefixProd (Fin.last H) j = ∏ ℓ : Fin (H + 1), ((T ℓ).singularValue j : ℝ) := fun j ↦ by
    dsimp only [svPrefixProd]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    simp [Fin.le_last]
  simp_rw [hprod_fin] at hsum_rpow
  have hrhs_amgm :
      (∑ j : Fin K,
          (∏ ℓ : Fin (H + 1), ((T ℓ).singularValue j : ℝ)) ^
            ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))) ≤
        ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) * weightEnergy W' := by
    have hterm : ∀ j : Fin K,
        (∏ ℓ : Fin (H + 1), ((T ℓ).singularValue j : ℝ)) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ)) ≤
          ∑ ℓ : Fin (H + 1), ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) * (W' ℓ).singularValue j ^ 2 := by
      intro j
      have hprod_eq :
          (∏ ℓ : Fin (H + 1), ((T ℓ).singularValue j : ℝ)) ^ ((2 : ℝ) / ((H + 1 : ℕ) : ℝ)) =
            ∏ ℓ : Fin (H + 1), ((W' ℓ).singularValue j ^ 2) ^ ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) := by
        rw [finset_prod_rpow_nonneg _ _ (fun _ _ ↦ NNReal.coe_nonneg _)]
        refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
        rw [singularValue_clm_eq, ← Real.rpow_natCast ((W' ℓ).singularValue j) 2,
          ← Real.rpow_mul ((W' ℓ).singularValue_nonneg j)]
        congr 1
        ring
      rw [hprod_eq]
      refine Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ ↦ (1 : ℝ) / ((H + 1 : ℕ) : ℝ)) (fun ℓ ↦ (W' ℓ).singularValue j ^ 2)
        (fun _ _ ↦ by positivity) ?_ (fun _ _ ↦ sq_nonneg _)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div, mul_inv_cancel₀ hH1_pos.ne']
    calc ∑ j : Fin K,
            (∏ ℓ : Fin (H + 1), ((T ℓ).singularValue j : ℝ)) ^
              ((2 : ℝ) / ((H + 1 : ℕ) : ℝ))
        ≤ ∑ j : Fin K, ∑ ℓ : Fin (H + 1),
            ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) * (W' ℓ).singularValue j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) *
            ∑ ℓ : Fin (H + 1), ∑ j : Fin K, (W' ℓ).singularValue j ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) * weightEnergy W' := by
          rw [weightEnergy_def]
          congr 1
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          exact sum_singularValue_sq_fin_eq (by simpa using hdK ℓ.castSucc) (W' ℓ)
  have hle_div := (hlhs_eq ▸ hsum_rpow).trans hrhs_amgm
  have hmul_le := mul_le_mul_of_nonneg_left hle_div hH1_pos.le
  rw [← h_energy, ← mul_assoc, mul_one_div_cancel hH1_pos.ne', one_mul] at hmul_le
  exact hmul_le

end BalancedInvariants

end Papers.arxiv_2501_14440
