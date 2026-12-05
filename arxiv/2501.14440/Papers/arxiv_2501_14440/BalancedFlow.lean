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

public import Papers.arxiv_2501_14440.BalancedFlowInvariants

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import PaperLib.Analysis.Matrix.LowRankTangent
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Optimization.FirstOrder.LocalPLBall
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Balanced Gradient Flow Convergence to the Minimum-Energy Factorization

Formalization of the second half of Section 4, Part C (`A07_paper1.tex`, lines 610–680):

1. **Local Polyak–Łojasiewicz inequality on the balanced invariant manifold**:
   - Case 1 (`d_y ≤ rank(R)`): uses `isBalanced_suffixWeightProduct_one_mul_transpose` and
     `norm_partialGradLoss_first_sq_ge`.
   - Case 2 (`rank(R) < d_y`): uses `isBalanced_prefixWeightProduct_penultimate_transpose_mul`,
     Condition 2 nullspace invariance `W₁ (I - 𝒫_R) = 0`, and `partialGradLoss_last`.
   - Combined local PŁ lower bound `localPL_balanced_relativeLoss_on_closedBall`.
2. **Repaired Theorem 4.4 (`balanced_gradientFlow_convergence` and
   `balanced_gradientFlow_convergence_of_leftSingularMatrix`)**:
   under balancedness, Condition 2 (`W₁ (I - 𝒫_R) = 0`, or equivalently `(W₁ U)_{i, j} = 0` for
   `j ≥ rank(R)`), `rank(W₁(0)) = kBar`, and the repaired Eq. (4.4) condition
   `L(W(0)) ≤ (1 / (4 ^ (H + 1) * m)) * σ_{kBar}(W₁(0)) ^ (2 * H + 2) * σ_small²(R)` with
   `m = |L| * d_y`, the unique gradient flow exists globally, preserves balancedness and
   Condition 2, stays in the closed ball of radius `r = σ_{kBar}(W₁(0)) / 2`, decays
   exponentially at rate `α = (4 / (4 ^ H * m)) * σ_{kBar}(W₁(0)) ^ (2 * H) * σ_small²(R)`,
   and converges exponentially to a global minimizer `WStar` satisfying
   `IsMinEnergyFactorization (Y * matrixMoorePenrose R) WStar`.
3. **Repaired line 680 singular-value upper bound
   (`balanced_init_singularValue_le_pseudoinverse`)**:
   proves that every balanced initialization satisfying the repaired Eq. (4.4) condition obeys
   `(W₀ ℓ).singularValue (kBar - 1) ≤ 2 * ((Y * R†).singularValue (kBar - 1)) ^ (1 / (H + 1))`.

## Main declarations

- `Papers.arxiv_2501_14440.localPL_balanced_relativeLoss_on_closedBall`
- `Papers.arxiv_2501_14440.balanced_gradientFlow_convergence`
- `Papers.arxiv_2501_14440.balanced_gradientFlow_convergence_of_leftSingularMatrix`
- `Papers.arxiv_2501_14440.balanced_init_singularValue_le_pseudoinverse`

## Source correspondence

Corresponds to `A07_paper1.tex` (`arXiv:2501.14440v1`),
Section 4 (`\label{sec:min_energy}`, lines 610–680). Counterexamples to the literal printed
Eq. (4.4) and line 680 plus a joint non-vacuity witness are formalized in
`Papers/arxiv_2501_14440/BalancedFlowCounterexamples.lean`.

## Formalization notes

- **Theorem 4.4, Condition 3, Eq. (4.4) (`A07_paper1.tex:619–621`)**:
  The exponent on `σ_{kBar}(W₁(0))` is printed as `2H` rather than `2H + 2`, omitting the
  ball-radius factor `r² = σ_{kBar}(W₁(0))² / 4`, and `m` on line 621 is printed as
  `n̄ d_x` rather than `n̄ d_y`.
- **Line 680 (`A07_paper1.tex:680`)**: omits the Moore–Penrose pseudoinverse `†` on
  `(X S^H)_{*ℐ}` in `Y (X S^H)_{*ℐ}`.
See `Papers/arxiv_2501_14440/BalancedFlowCounterexamples.lean` and
`Papers/arxiv_2501_14440/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2501_14440

open Matrix Metric Filter Real Set Topology
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### 1. Local Linear-Algebraic Bounds for Balanced Layers and Column-Space Loss -/

section LocalBalancedAlgebra

private lemma toEuclideanLin_transpose_eq_adjoint {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (R : Matrix m n ℝ) :
    Rᵀ.toEuclideanLin = LinearMap.adjoint R.toEuclideanLin := by
  have hconj : Rᵀ = Rᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_pow_eigenbasis {n ι : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (e : ι → EuclideanSpace ℝ n) (μ : ι → ℝ)
    (he : ∀ i, P.toEuclideanLin (e i) = μ i • e i) (q : ℕ) (i : ι) :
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
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
    let e : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) :=
      A.toEuclideanLin.rightSingularBasis.reindex (finCongr hdim)
    let μ : Fin (Fintype.card n) → ℝ := fun i ↦ A.singularValue i ^ 2
    have hμ_anti : Antitone fun i ↦ μ i ^ q := fun i j hij ↦ by
      dsimp only [μ]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ q
      exact pow_le_pow_left₀ (A.singularValue_nonneg _) (A.singularValue_antitone hij) 2
    have heA : ∀ i : Fin (Fintype.card n), (Aᵀ * A).toEuclideanLin (e i) = μ i • e i :=
      fun i ↦ by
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

private lemma norm_matrixFrobNorm_sub_le_weightsVec {H : ℕ} {d : Fin (H + 2) → ℕ}
    (W W₀ : Weights H d) (ℓ : Fin (H + 1)) :
    Matrix.matrixFrobNorm (W ℓ - W₀ ℓ) ≤
      ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ := by
  rw [← norm_matrixVecEquiv (W ℓ - W₀ ℓ), map_sub]
  have hsub : matrixVecEquiv _ _ (W ℓ) - matrixVecEquiv _ _ (W₀ ℓ) =
      (weightsVecEquiv H d W - weightsVecEquiv H d W₀).ofLp ℓ := by
    rw [PiLp.sub_apply, weightsVecEquiv_apply, weightsVecEquiv_apply]
  rw [hsub]
  have hsq : ‖(weightsVecEquiv H d W - weightsVecEquiv H d W₀).ofLp ℓ‖ ^ 2 ≤
      ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ ^ 2 := by
    conv_rhs => rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum
      (f := fun i : Fin (H + 1) ↦ ‖(weightsVecEquiv H d W - weightsVecEquiv H d W₀).ofLp i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma matrixFrobNorm_sq_eq_sum_colVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    Matrix.matrixFrobNorm M ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i ↦ M i j)‖ ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

private lemma matrixFrobNorm_sq_eq_colSpaceProj_add {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p]
    (R : Matrix m n ℝ) (M : Matrix p n ℝ) :
    Matrix.matrixFrobNorm M ^ 2 =
      Matrix.matrixFrobNorm (M * colSpaceProj Rᵀ) ^ 2 +
        Matrix.matrixFrobNorm (M * (1 - colSpaceProj Rᵀ)) ^ 2 := by
  let P_R : Matrix n n ℝ := colSpaceProj Rᵀ
  have hP_herm : P_Rᵀ = P_R := by
    dsimp [P_R]
    rw [colSpaceProj_eq_colProj]
    simpa using (Matrix.isHermitian_colProj Rᵀ).eq
  rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (M i)
  let pvec : EuclideanSpace ℝ n := P_R.toEuclideanLin v
  have hp_eq : P_R.toEuclideanLin =
      (LinearMap.range Rᵀ.toEuclideanLin).starProjection.toLinearMap := by
    dsimp [P_R]
    rw [colSpaceProj_eq_colProj, Matrix.toEuclideanLin_colProj]
  have horth : ⟪pvec, v - pvec⟫_ℝ = 0 := by
    have h1 : pvec ∈ LinearMap.range Rᵀ.toEuclideanLin := by
      change P_R.toEuclideanLin v ∈ _
      rw [hp_eq]
      exact Submodule.starProjection_apply_mem _ v
    have h2 : v - pvec ∈ (LinearMap.range Rᵀ.toEuclideanLin)ᗮ := by
      change v - P_R.toEuclideanLin v ∈ _
      rw [hp_eq]
      exact Submodule.sub_starProjection_mem_orthogonal v
    exact Submodule.inner_right_of_mem_orthogonal h1 h2
  have hv_norm : ∑ j : n, ‖M i j‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hp_norm : ∑ j : n, ‖(M * P_R) i j‖ ^ 2 = ‖pvec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he : (M * P_R) i j = pvec.ofLp j := by
      change ∑ k : n, M i k * P_R k j = ∑ k : n, P_R j k * M i k
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : P_R k j = P_R j k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hP_herm j) k
      rw [hkj, mul_comm]
    rw [he]
  have hvp_norm : ∑ j : n, ‖(M * (1 - P_R : Matrix n n ℝ)) i j‖ ^ 2 = ‖v - pvec‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he : (M * (1 - P_R : Matrix n n ℝ)) i j = (v - pvec).ofLp j := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, PiLp.sub_apply]
      congr 1
      change ∑ k : n, M i k * P_R k j = ∑ k : n, P_R j k * M i k
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkj : P_R k j = P_R j k := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hP_herm j) k
      rw [hkj, mul_comm]
    rw [he]
  change ∑ j : n, ‖M i j‖ ^ 2 = ‖v‖ ^ 2 at hv_norm
  change ∑ j : n, ‖(M * P_R) i j‖ ^ 2 = ‖pvec‖ ^ 2 at hp_norm
  change ∑ j : n, ‖(M * (1 - P_R : Matrix n n ℝ)) i j‖ ^ 2 = ‖v - pvec‖ ^ 2 at hvp_norm
  rw [hv_norm, hp_norm, hvp_norm]
  have hsq : ‖pvec + (v - pvec)‖ ^ 2 = ‖pvec‖ ^ 2 + 2 * ⟪pvec, v - pvec⟫_ℝ + ‖v - pvec‖ ^ 2 :=
    norm_add_sq_real pvec (v - pvec)
  have hsum_v : pvec + (v - pvec) = v := by abel
  rw [hsum_v, horth] at hsq
  linarith

private lemma smallestPosSingularValue_sq_mul_loss_le_frobNorm_mul_transpose
    {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L]
    {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (hd_hidden : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ)
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (W : Weights H d) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let E_res : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ := (linearGNN S W X).submatrix id ι - Y
    smallestPosSingularValue R ^ 2 * (m * relativeLoss X S ι Y W) ≤
      Matrix.matrixFrobNorm (E_res * Rᵀ) ^ 2 := by
  intro m R E_res
  let P_R : Matrix L L ℝ := colSpaceProj Rᵀ
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hP_herm : P_Rᵀ = P_R := by
    dsimp [P_R]
    rw [colSpaceProj_eq_colProj]
    simpa using (Matrix.isHermitian_colProj Rᵀ).eq
  have hR_one_sub : R * (1 - P_R) = 0 := by
    have h1 : (1 - P_R) * Rᵀ = 0 := by
      dsimp [P_R]
      rw [colSpaceProj_eq_colProj]
      exact Matrix.one_sub_colProj_mul_self Rᵀ
    have hT := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_transpose, hP_herm, Matrix.transpose_zero] at hT
    exact hT
  have hmp_mul : matrixMoorePenrose R * R = P_R := by
    have hT : (matrixMoorePenrose R * R)ᵀ = P_R := by
      rw [Matrix.transpose_mul]
      apply Matrix.toEuclideanLin.injective
      ext x i
      rw [mul_toEuclideanLin_apply, toEuclideanLin_transpose_eq_adjoint R,
        toEuclideanLin_transpose_eq_adjoint (matrixMoorePenrose R),
        toEuclideanLin_matrixMoorePenrose, ← LinearMap.moorePenroseInverse_adjoint,
        ← toEuclideanLin_transpose_eq_adjoint R]
      have hcomp : P_R = Rᵀ * matrixMoorePenrose Rᵀ := colSpaceProj_def Rᵀ
      rw [hcomp, mul_toEuclideanLin_apply, toEuclideanLin_matrixMoorePenrose]
    simpa [hP_herm] using congrArg Matrix.transpose hT
  have hE_orth : E_res * (1 - P_R) = -(Y * (1 - P_R)) := by
    dsimp [E_res]
    rw [submatrix_linearGNN, Matrix.sub_mul, Matrix.mul_assoc, hR_one_sub, Matrix.mul_zero,
      zero_sub]
  have hE_split : Matrix.matrixFrobNorm E_res ^ 2 =
      Matrix.matrixFrobNorm (E_res * P_R) ^ 2 + Matrix.matrixFrobNorm (Y * (1 - P_R)) ^ 2 := by
    rw [matrixFrobNorm_sq_eq_colSpaceProj_add R E_res]
    dsimp [P_R] at hE_orth ⊢
    rw [hE_orth, Matrix.matrixFrobNorm_neg]
  let Wopt : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ := Y * matrixMoorePenrose R
  have hWopt_res : Wopt * R - Y = -(Y * (1 - P_R)) := by
    dsimp [Wopt]
    rw [Matrix.mul_assoc, hmp_mul]
    rw [Matrix.mul_sub, Matrix.mul_one]
    abel
  obtain ⟨hWopt_ls, -, -⟩ := linearLeastSquares_minFrobNorm_unique X S ι Y
  have hinf_eq :
      (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
          Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2) =
        Matrix.matrixFrobNorm (Y * (1 - P_R)) ^ 2 := by
    have h1 := le_antisymm
      (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ sq_nonneg _⟩ Wopt)
      (le_ciInf (f := fun Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ ↦
        Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2) fun Wlin ↦ hWopt_ls Wlin)
    rw [hWopt_res, Matrix.matrixFrobNorm_neg] at h1
    exact h1
  have hopt_eq : m * optimalTrainingLoss X S ι Y = Matrix.matrixFrobNorm (Y * (1 - P_R)) ^ 2 := by
    rw [trainingLoss_inf_eq_optimalLinear_of_le_hidden hd_hidden]
    have hdiv :
        (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
            Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2 / m) =
          (⨅ Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ,
              Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2) / m := by
      simpa only [div_eq_mul_inv] using (Real.iInf_mul_of_nonneg (inv_nonneg.mpr hm_pos'.le)
        (f := fun Wlin : Matrix (Fin (d (Fin.last (H + 1)))) (Fin (d 0)) ℝ ↦
          Matrix.matrixFrobNorm (Wlin * R - Y) ^ 2)).symm
    rw [hdiv, hinf_eq, mul_div_cancel₀ _ hm_pos'.ne']
  have htr_eq : m * trainingLoss X S ι Y W = Matrix.matrixFrobNorm E_res ^ 2 := by
    rw [trainingLoss_def]
    change m * (Matrix.matrixFrobNorm E_res ^ 2 / m) = _
    rw [mul_div_cancel₀ _ hm_pos'.ne']
  have hrel_eq : m * relativeLoss X S ι Y W = Matrix.matrixFrobNorm (E_res * P_R) ^ 2 := by
    rw [relativeLoss_def, mul_sub, htr_eq, hE_split, hopt_eq]
    ring
  rw [hrel_eq]
  have hns := smallestPosSingularValue_mul_matrixFrobNorm_colSpaceProj_le R E_res
  have hnn_sgs : 0 ≤ smallestPosSingularValue R := smallestPosSingularValue_nonneg R
  have hnn : 0 ≤ smallestPosSingularValue R * Matrix.matrixFrobNorm (E_res * P_R) :=
    mul_nonneg hnn_sgs (Matrix.matrixFrobNorm_nonneg _)
  calc smallestPosSingularValue R ^ 2 * Matrix.matrixFrobNorm (E_res * P_R) ^ 2
      = (smallestPosSingularValue R * Matrix.matrixFrobNorm (E_res * P_R)) ^ 2 := by ring
    _ ≤ Matrix.matrixFrobNorm (E_res * Rᵀ) ^ 2 :=
        sq_le_sq' (by linarith [Matrix.matrixFrobNorm_nonneg (E_res * Rᵀ), hnn]) hns

private lemma colSpace_coercivity_of_isBalanced_of_firstWeight {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hH : 0 < H) {L : Type*} [Fintype L] [DecidableEq L]
    {R : Matrix (Fin (d 0)) L ℝ} {W : Weights H d} (hW : IsBalanced W)
    (hcond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W 0
      W₁ * (1 - colSpaceProj R) = 0)
    (hk : 0 < R.rank) (hsv_pos : 0 < (W 0).singularValue (R.rank - 1))
    (z : EuclideanSpace ℝ (Fin (d 0))) (hz : z ∈ LinearMap.range R.toEuclideanLin) :
    (W 0).singularValue (R.rank - 1) ^ (2 * H) * ‖z‖ ^ 2 ≤
      ‖(prefixWeightProduct W (Fin.last H).castSucc).toEuclideanLin z‖ ^ 2 := by
  classical
  let k : ℕ := R.rank
  let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W 0
  let P : Matrix (Fin (d (Fin.last H).castSucc)) (Fin (d 0)) ℝ :=
    prefixWeightProduct W (Fin.last H).castSucc
  have hW₁_proj : W₁ = W₁ * colSpaceProj R := by
    have h0 : W₁ * (1 - colSpaceProj R) = 0 := hcond
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h0
  have horth_le : (LinearMap.range R.toEuclideanLin)ᗮ ≤ LinearMap.ker W₁.toEuclideanLin := by
    intro v hv
    rw [LinearMap.mem_ker]
    have hp0 : (colSpaceProj R).toEuclideanLin v = 0 := by
      rw [colSpaceProj_eq_colProj, Matrix.toEuclideanLin_colProj]
      exact (Submodule.starProjection_apply_eq_zero_iff
        (K := LinearMap.range R.toEuclideanLin)).mpr hv
    calc W₁.toEuclideanLin v
        = (W₁ * colSpaceProj R).toEuclideanLin v := by rw [← hW₁_proj]
      _ = W₁.toEuclideanLin ((colSpaceProj R).toEuclideanLin v) := mul_toEuclideanLin_apply _ _ _
      _ = 0 := by rw [hp0, map_zero]
  have hrank_W₁ : W₁.rank = k := by
    apply le_antisymm
    · rw [hW₁_proj]
      have h1 : (W₁ * colSpaceProj R).rank ≤ (colSpaceProj R).rank := Matrix.rank_mul_le_right _ _
      have h2 : (colSpaceProj R).rank ≤ R.rank := by
        rw [colSpaceProj_def]
        exact Matrix.rank_mul_le_left _ _
      exact h1.trans h2
    · have hlt : k - 1 < W₁.rank := (Matrix.singularValue_pos_iff W₁ (k - 1)).mp hsv_pos
      omega
  have hker_eq : (LinearMap.range R.toEuclideanLin)ᗮ = LinearMap.ker W₁.toEuclideanLin := by
    refine Submodule.eq_of_le_of_finrank_eq horth_le ?_
    have hR_sum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range R.toEuclideanLin)
    have hW₁_sum := LinearMap.finrank_range_add_finrank_ker W₁.toEuclideanLin
    have hR_fin : Module.finrank ℝ (LinearMap.range R.toEuclideanLin) = k :=
      R.rank_eq_finrank_range_toEuclideanLin.symm
    have hW₁_fin : Module.finrank ℝ (LinearMap.range W₁.toEuclideanLin) = k := by
      rw [← W₁.rank_eq_finrank_range_toEuclideanLin, hrank_W₁]
    omega
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d 0))) = d 0 := finrank_euclideanSpace_fin
  let e : OrthonormalBasis (Fin (d 0)) ℝ (EuclideanSpace ℝ (Fin (d 0))) :=
    W₁.toEuclideanLin.rightSingularBasis.reindex (finCongr hdim)
  have heW₁ : ∀ i : Fin (d 0), (W₁ᵀ * W₁).toEuclideanLin (e i) = (W₁.singularValue i ^ 2) • e i :=
    fun i ↦ by
      have hr := W₁.toEuclideanLin.adjoint_comp_self_rightSingularBasis ((finCongr hdim).symm i)
      have hcomp :
          LinearMap.adjoint W₁.toEuclideanLin ∘ₗ W₁.toEuclideanLin = (W₁ᵀ * W₁).toEuclideanLin := by
        rw [← toEuclideanLin_transpose_eq_adjoint]
        ext x a
        change (W₁ᵀ *ᵥ (W₁ *ᵥ x.ofLp)) a = ((W₁ᵀ * W₁) *ᵥ x.ofLp) a
        rw [Matrix.mulVec_mulVec]
      rw [hcomp] at hr
      simpa [e, Matrix.singularValue_def] using hr
  have he_orth : ∀ i : Fin (d 0), k ≤ (i : ℕ) → ⟪e i, z⟫_ℝ = 0 := fun i hi ↦ by
    have hsv0 : W₁.singularValue i = 0 := Matrix.singularValue_eq_zero_of_rank_le (hrank_W₁ ▸ hi)
    have hnorm0 : ‖W₁.toEuclideanLin (e i)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
        ← toEuclideanLin_transpose_eq_adjoint, ← mul_toEuclideanLin_apply, heW₁ i, hsv0]
      simp
    have hker_ei : e i ∈ LinearMap.ker W₁.toEuclideanLin := by
      rw [LinearMap.mem_ker]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    rw [← hker_eq] at hker_ei
    exact Submodule.inner_left_of_mem_orthogonal hz hker_ei
  have hPGram : Pᵀ * P = (W₁ᵀ * W₁) ^ H :=
    isBalanced_prefixWeightProduct_penultimate_transpose_mul hH hW
  have hP_norm : ‖P.toEuclideanLin z‖ ^ 2 =
      ∑ i : Fin (d 0), W₁.singularValue i ^ (2 * H) * ⟪e i, z⟫_ℝ ^ 2 := by
    have h1 : ‖P.toEuclideanLin z‖ ^ 2 = ⟪(Pᵀ * P).toEuclideanLin z, z⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
        ← toEuclideanLin_transpose_eq_adjoint, ← mul_toEuclideanLin_apply]
    have hz_repr : z = ∑ i : Fin (d 0), ⟪e i, z⟫_ℝ • e i := (e.sum_repr' z).symm
    rw [h1, hPGram]
    conv_lhs => lhs; rhs; rw [hz_repr]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, toEuclideanLin_pow_eigenbasis (W₁ᵀ * W₁) e
      (fun j ↦ W₁.singularValue j ^ 2) heW₁ H i, smul_smul, inner_smul_left]
    simp only [conj_trivial, ← pow_mul, mul_comm 2 H]
    ring
  rw [hP_norm]
  have hterm : ∀ i : Fin (d 0),
      W₁.singularValue (k - 1) ^ (2 * H) * ⟪e i, z⟫_ℝ ^ 2 ≤
        W₁.singularValue i ^ (2 * H) * ⟪e i, z⟫_ℝ ^ 2 := fun i ↦ by
    by_cases hi : (i : ℕ) < k
    · have hle_sv : W₁.singularValue (k - 1) ≤ W₁.singularValue i :=
        W₁.singularValue_antitone (by omega)
      have hpow : W₁.singularValue (k - 1) ^ (2 * H) ≤ W₁.singularValue i ^ (2 * H) :=
        pow_le_pow_left₀ (W₁.singularValue_nonneg _) hle_sv (2 * H)
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    · rw [he_orth i (not_lt.mp hi)]
      simp
  have hsum_le :
      (∑ i : Fin (d 0), W₁.singularValue (k - 1) ^ (2 * H) * ⟪e i, z⟫_ℝ ^ 2) ≤
        ∑ i : Fin (d 0), W₁.singularValue i ^ (2 * H) * ⟪e i, z⟫_ℝ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ hterm i
  rw [← Finset.mul_sum] at hsum_le
  have hparseval : ∑ i : Fin (d 0), ⟪e i, z⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
    have hsq := e.sum_sq_norm_inner_right z
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using hsq
  rw [hparseval] at hsum_le
  exact hsum_le

private lemma matrixFrobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    Matrix.matrixFrobNorm Aᵀ = Matrix.matrixFrobNorm A := by
  apply (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _) (Matrix.matrixFrobNorm_nonneg _)).mp
  rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Finset.sum_comm]
  rfl

private lemma singularValue_one_sub_one {n : ℕ} (hn : 0 < n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).singularValue (n - 1) = 1 := by
  let idMap : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.id
  have heq1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = idMap := by
    ext x i; simp [idMap]
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have hanti : Antitone (fun _ : Fin n ↦ (1 : ℝ)) := fun _ _ _ ↦ le_rfl
  have hsq : (1 : Matrix (Fin n) (Fin n) ℝ).singularValue (n - 1) ^ 2 = 1 := by
    have hsq' := idMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
      hanti (fun i ↦ by simp [idMap]) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    simpa [Matrix.singularValue_def, heq1] using hsq'
  have hnn := (1 : Matrix (Fin n) (Fin n) ℝ).singularValue_nonneg (n - 1)
  nlinarith

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (f : ι → X → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k : ι, f k x) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun x ↦ ∑ k ∈ s, f k x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a).add ih
  exact hgen Finset.univ

end LocalBalancedAlgebra

/-! ### 2. Local Polyak–Łojasiewicz Inequality on Balanced Invariant Manifold -/

section BalancedLocalPL

/-- Combined Case 1 / Case 2 local Polyak–Łojasiewicz inequality on the closed Euclidean ball of
radius `r = σ_{kBar}(W₀ 0) / 2` intersected with the balancedness and Condition-2 invariant
manifold `IsBalanced W ∧ W₁ * (1 - colSpaceProj R) = 0`. -/
theorem localPL_balanced_relativeLoss_on_closedBall {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, d (Fin.last (H + 1)) ≤ d ℓ.castSucc.succ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d}
    (hrank :
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      (W₀ 0).rank = kBar)
    {w : WeightVec H d}
    (hw : w ∈ closedBall (weightsVecEquiv H d W₀)
      ((W₀ 0).singularValue (min (d (Fin.last (H + 1))) ((X * S ^ H).submatrix id ι).rank - 1) /
        2))
    (hbal : IsBalanced ((weightsVecEquiv H d).symm w))
    (hcond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := (weightsVecEquiv H d).symm w 0
      W₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
    let α : ℝ :=
      (4 / ((4 : ℝ) ^ H * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) *
        smallestPosSingularValue R ^ 2
    α * relativeLoss X S ι Y ((weightsVecEquiv H d).symm w) ≤
      ‖∇ (lossOnWeightVec X S ι Y) w‖ ^ 2 := by
  intro m R kBar α
  let W : Weights H d := (weightsVecEquiv H d).symm w
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hdy_pos : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hR_rank_pos : 0 < R.rank := by
    rw [smallestPosSingularValue_def] at hR_nz
    split_ifs at hR_nz with hr0
    · linarith
    · exact Nat.pos_of_ne_zero hr0
  have hkBar_pos : 0 < kBar := lt_min hdy_pos hR_rank_pos
  have hW₀_sv_pos : 0 < (W₀ 0).singularValue (kBar - 1) := by
    rw [Matrix.singularValue_pos_iff]
    have hr_eq : (W₀ 0).rank = kBar := hrank
    omega
  have hW_ball : Matrix.matrixFrobNorm (W 0 - W₀ 0) ≤ (W₀ 0).singularValue (kBar - 1) / 2 := by
    calc Matrix.matrixFrobNorm (W 0 - W₀ 0)
        ≤ ‖weightsVecEquiv H d W - weightsVecEquiv H d W₀‖ :=
          norm_matrixFrobNorm_sub_le_weightsVec W W₀ 0
      _ = dist w (weightsVecEquiv H d W₀) := by simp [W, dist_eq_norm]
      _ ≤ (W₀ 0).singularValue (kBar - 1) / 2 := mem_closedBall.mp hw
  have hW_sv_ge : (W₀ 0).singularValue (kBar - 1) / 2 ≤ (W 0).singularValue (kBar - 1) := by
    have hweyl := Matrix.abs_singularValue_sub_le (W 0) (W₀ 0) (kBar - 1)
    have hnorm : Matrix.spectralNorm (W 0 - W₀ 0) ≤ Matrix.matrixFrobNorm (W 0 - W₀ 0) := by
      rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
      exact Matrix.spectralNorm_le_frobenius_norm _
    have hsub := (abs_le.mp hweyl).1
    linarith
  have hW_sv_pos : 0 < (W 0).singularValue (kBar - 1) := by linarith
  have hpow_ge :
      (1 / (4 : ℝ) ^ H) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) ≤
        (W 0).singularValue (kBar - 1) ^ (2 * H) := by
    have h1 : ((W₀ 0).singularValue (kBar - 1) / 2) ^ (2 * H) =
        (1 / (4 : ℝ) ^ H) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) := by
      rw [div_pow, pow_mul, pow_mul]
      norm_num
      ring
    rw [← h1]
    exact pow_le_pow_left₀ (by linarith) hW_sv_ge (2 * H)
  have hd_hidden : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ :=
    fun ℓ ↦ (min_le_right _ _).trans (hd ℓ)
  have hrel_nn : 0 ≤ relativeLoss X S ι Y W := relativeLoss_nonneg X S ι Y W
  have hgrad_le : ∀ ℓ : Fin (H + 1),
      Matrix.matrixFrobNorm (partialGradLoss X S ι Y W ℓ) ^ 2 ≤
        ‖∇ (lossOnWeightVec X S ι Y) w‖ ^ 2 := fun ℓ ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    have hg := congrFun (gradient_lossOnWeightVec X S ι Y w) ℓ
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ))
    rw [hg, norm_matrixVecEquiv]
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · have hd1y : d (Fin.last 1) ≤ d 1 := le_rfl
    have h35 := norm_partialGradLoss_first_sq_ge X S ι Y hd1y hm_pos hd_hidden W
    have hsuf1 : suffixWeightProduct W 1 =
        (1 : Matrix (Fin (d (Fin.last 1))) (Fin (d (Fin.last 1))) ℝ) :=
      suffixWeightProduct_last W
    have hmin1 : minSingularValue (suffixWeightProduct W 1)ᵀ = 1 := by
      rw [hsuf1, Matrix.transpose_one, minSingularValue_def, Fintype.card_fin, Fintype.card_fin]
      change (1 : Matrix (Fin (d 1)) (Fin (d 1)) ℝ).singularValue (min (d 1) (d 1) - 1) = 1
      rw [min_self]
      have hdy_pos' : 0 < d 1 := by
        simpa [show (Fin.last (0 + 1) : Fin 2) = 1 from rfl] using hdy_pos
      exact singularValue_one_sub_one hdy_pos'
    simp only [hmin1, one_pow, mul_one] at h35
    have hα_eq : α = (4 / m) * smallestPosSingularValue R ^ 2 := by
      simp [α]
    rw [hα_eq]
    exact h35.trans (hgrad_le 0)
  · have hbound_exact :
        (4 / m) * (W 0).singularValue (kBar - 1) ^ (2 * H) *
            smallestPosSingularValue R ^ 2 * relativeLoss X S ι Y W ≤
          ‖∇ (lossOnWeightVec X S ι Y) w‖ ^ 2 := by
      rcases le_or_gt (d (Fin.last (H + 1))) R.rank with hcase1 | hcase2
      · have hkBar_eq : kBar = d (Fin.last (H + 1)) := min_eq_left hcase1
        have hd1y : d (Fin.last (H + 1)) ≤ d 1 := by
          have h0 := hd ⟨0, hH⟩
          have heq : (⟨0, hH⟩ : Fin H).castSucc.succ = (1 : Fin (H + 2)) := by
            ext; change 1 = 1 % (H + 2); rw [Nat.mod_eq_of_lt (by omega)]
          exact heq ▸ h0
        have h35 := norm_partialGradLoss_first_sq_ge X S ι Y hd1y hm_pos hd_hidden W
        have hbal' : IsBalanced W := hbal
        have hsuf_gram :
            ((suffixWeightProduct W 1)ᵀ)ᵀ * (suffixWeightProduct W 1)ᵀ =
              ((W (Fin.last H))ᵀᵀ * (W (Fin.last H))ᵀ) ^ H := by
          simpa [Matrix.transpose_transpose] using
            isBalanced_suffixWeightProduct_one_mul_transpose hH hbal'
        have hsv_suf :
            (suffixWeightProduct W 1)ᵀ.singularValue (d (Fin.last (H + 1)) - 1) =
              (W (Fin.last H))ᵀ.singularValue (d (Fin.last (H + 1)) - 1) ^ H :=
          singularValue_eq_pow_of_transpose_mul_eq_pow hH hsuf_gram (d (Fin.last (H + 1)) - 1)
        have hmin_suf :
            minSingularValue (suffixWeightProduct W 1)ᵀ ^ 2 =
              (W 0).singularValue (kBar - 1) ^ (2 * H) := by
          rw [minSingularValue_def, Fintype.card_fin, Fintype.card_fin, min_eq_right hd1y,
            hsv_suf, Matrix.singularValue_transpose, isBalanced_singularValue_eq hbal (Fin.last H),
            ← hkBar_eq, ← pow_mul, mul_comm H 2]
        rw [hmin_suf] at h35
        exact h35.trans (hgrad_le 0)
      · have hkBar_eq : kBar = R.rank := min_eq_right hcase2.le
        have hsv_pos' : 0 < (W 0).singularValue (R.rank - 1) := hkBar_eq ▸ hW_sv_pos
        let E_res : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ := (linearGNN S W X).submatrix id ι - Y
        let P : Matrix (Fin (d (Fin.last H).castSucc)) (Fin (d 0)) ℝ :=
          prefixWeightProduct W (Fin.last H).castSucc
        have hpg : Matrix.matrixFrobNorm (partialGradLoss X S ι Y W (Fin.last H)) ^ 2 =
            (2 / m) ^ 2 * Matrix.matrixFrobNorm (P * (R * E_resᵀ)) ^ 2 := by
          have heq := congrArg (fun M : Matrix (Fin (d (Fin.last H).succ))
              (Fin (d (Fin.last H).castSucc)) ℝ ↦ Matrix.matrixFrobNorm M)
            (partialGradLoss_last X S ι Y W)
          rw [Matrix.matrixFrobNorm_smul, Real.norm_of_nonneg (by positivity)] at heq
          have hT : Matrix.matrixFrobNorm (E_res * (P * R)ᵀ) =
              Matrix.matrixFrobNorm (P * (R * E_resᵀ)) := by
            rw [← matrixFrobNorm_transpose (P * (R * E_resᵀ)),
              ← Matrix.mul_assoc P R E_resᵀ, Matrix.transpose_mul (P * R) E_resᵀ,
              Matrix.transpose_transpose]
          rw [heq, mul_pow]
          congr 1
          change Matrix.matrixFrobNorm (E_res * (P * R)ᵀ) ^ 2 = _
          rw [hT]
        have hcol_coer : (W 0).singularValue (R.rank - 1) ^ (2 * H) *
              Matrix.matrixFrobNorm (R * E_resᵀ) ^ 2 ≤
            Matrix.matrixFrobNorm (P * (R * E_resᵀ)) ^ 2 := by
          rw [matrixFrobNorm_sq_eq_sum_colVec (R * E_resᵀ),
            matrixFrobNorm_sq_eq_sum_colVec (P * (R * E_resᵀ)), Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let b_j : EuclideanSpace ℝ L := WithLp.toLp 2 (fun l ↦ E_resᵀ l j)
          let z_j : EuclideanSpace ℝ (Fin (d 0)) := R.toEuclideanLin b_j
          have hz_eq : z_j = WithLp.toLp 2 (fun i ↦ (R * E_resᵀ) i j) := by
            ext i
            rfl
          have hPz_eq : P.toEuclideanLin z_j = WithLp.toLp 2 (fun i ↦ (P * (R * E_resᵀ)) i j) := by
            ext i
            rfl
          have hcoer := colSpace_coercivity_of_isBalanced_of_firstWeight hH hbal hcond
            hR_rank_pos hsv_pos' z_j ⟨b_j, rfl⟩
          rwa [← hz_eq, ← hPz_eq]
        have hfrob_trans : Matrix.matrixFrobNorm (E_res * Rᵀ) =
            Matrix.matrixFrobNorm (R * E_resᵀ) := by
          rw [← matrixFrobNorm_transpose (E_res * Rᵀ), Matrix.transpose_mul,
            Matrix.transpose_transpose]
        have hloss_bound := smallestPosSingularValue_sq_mul_loss_le_frobNorm_mul_transpose
          hm_pos hd_hidden X S ι Y W
        dsimp only at hloss_bound
        change smallestPosSingularValue R ^ 2 * (m * relativeLoss X S ι Y W) ≤
            Matrix.matrixFrobNorm (E_res * Rᵀ) ^ 2 at hloss_bound
        rw [hfrob_trans] at hloss_bound
        have hstep1 : (4 / m) * (W 0).singularValue (kBar - 1) ^ (2 * H) *
              smallestPosSingularValue R ^ 2 * relativeLoss X S ι Y W =
            (2 / m) ^ 2 * ((W 0).singularValue (R.rank - 1) ^ (2 * H) *
              (smallestPosSingularValue R ^ 2 * (m * relativeLoss X S ι Y W))) := by
          rw [hkBar_eq]
          field_simp [hm_pos'.ne']
          ring
        have hstep2 : (2 / m) ^ 2 * ((W 0).singularValue (R.rank - 1) ^ (2 * H) *
              (smallestPosSingularValue R ^ 2 * (m * relativeLoss X S ι Y W))) ≤
            (2 / m) ^ 2 * ((W 0).singularValue (R.rank - 1) ^ (2 * H) *
              Matrix.matrixFrobNorm (R * E_resᵀ) ^ 2) := by
          gcongr
        have hstep3 : (2 / m) ^ 2 * ((W 0).singularValue (R.rank - 1) ^ (2 * H) *
              Matrix.matrixFrobNorm (R * E_resᵀ) ^ 2) ≤
            (2 / m) ^ 2 * Matrix.matrixFrobNorm (P * (R * E_resᵀ)) ^ 2 := by
          gcongr
        rw [← hpg] at hstep3
        exact (hstep1.le.trans (hstep2.trans hstep3)).trans (hgrad_le (Fin.last H))
    have hcoef_le : α ≤ (4 / m) * (W 0).singularValue (kBar - 1) ^ (2 * H) *
        smallestPosSingularValue R ^ 2 := by
      have hR_nn : 0 ≤ smallestPosSingularValue R ^ 2 := sq_nonneg _
      have h1 : (4 / ((4 : ℝ) ^ H * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) ≤
          (4 / m) * (W 0).singularValue (kBar - 1) ^ (2 * H) := by
        have heq : (4 / ((4 : ℝ) ^ H * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) =
            (4 / m) * ((1 / (4 : ℝ) ^ H) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H)) := by
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hR_nn
    exact (mul_le_mul_of_nonneg_right hcoef_le hrel_nn).trans hbound_exact

end BalancedLocalPL

/-! ### 3. Repaired Theorem 4.4 and Line 680 Singular-Value Bound -/

section BalancedConvergence

private lemma gradient_relativeLoss_eq {V L : Type*} [Fintype V] [Fintype L]
    {H : ℕ} {d : Fin (H + 2) → ℕ} (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ)
    (ι : L → V) (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ) (w : WeightVec H d) :
    gradient (fun v ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm v)) w =
      gradient (lossOnWeightVec X S ι Y) w := by
  have hfun : (fun v ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm v)) =
      fun v ↦ lossOnWeightVec X S ι Y v - optimalTrainingLoss X S ι Y := by
    ext v
    rw [relativeLoss_def, lossOnWeightVec_def]
  have hdiff : DifferentiableAt ℝ (lossOnWeightVec X S ι Y) w :=
    (contDiff_lossOnWeightVec X S ι Y).differentiable (by decide) w
  have hsub : HasGradientAt (fun v ↦ lossOnWeightVec X S ι Y v - optimalTrainingLoss X S ι Y)
      (gradient (lossOnWeightVec X S ι Y) w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hdiff.hasGradientAt.hasFDerivAt.sub_const (optimalTrainingLoss X S ι Y)
  rw [hfun, hsub.gradient]

private lemma continuous_weightsVecEquiv_symm_entry {H : ℕ} (d : Fin (H + 2) → ℕ)
    (ℓ : Fin (H + 1)) (i : Fin (d ℓ.succ)) (j : Fin (d ℓ.castSucc)) :
    Continuous (fun w : WeightVec H d ↦ ((weightsVecEquiv H d).symm w ℓ) i j) := by
  let Lmap : WeightVec H d →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ ((weightsVecEquiv H d).symm w ℓ) i j
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  exact Lmap.continuous_of_finiteDimensional

private lemma isBalanced_of_tendsto {H : ℕ} {d : Fin (H + 2) → ℕ}
    {φ : ℝ → WeightVec H d} {wStar : WeightVec H d}
    (htend : Tendsto φ atTop (𝓝 wStar))
    (hbal : ∀ t ≥ (0 : ℝ), IsBalanced ((weightsVecEquiv H d).symm (φ t))) :
    IsBalanced ((weightsVecEquiv H d).symm wStar) := by
  rw [isBalanced_iff]
  intro ℓ
  ext i j
  let W : WeightVec H d → Weights H d := fun w ↦ (weightsVecEquiv H d).symm w
  let f : WeightVec H d → ℝ := fun w ↦
    (W w ℓ.castSucc * (W w ℓ.castSucc)ᵀ) i j - ((W w ℓ.succ)ᵀ * W w ℓ.succ) i j
  have hf_cont : Continuous f := by
    have hL : Continuous fun w ↦
        ∑ k : Fin (d ℓ.castSucc.castSucc), W w ℓ.castSucc i k * W w ℓ.castSucc j k :=
      continuous_sum_univ _ fun k ↦
        (continuous_weightsVecEquiv_symm_entry d ℓ.castSucc i k).mul
          (continuous_weightsVecEquiv_symm_entry d ℓ.castSucc j k)
    have hR : Continuous fun w ↦
        ∑ k : Fin (d ℓ.succ.succ), W w ℓ.succ k i * W w ℓ.succ k j :=
      continuous_sum_univ _ fun k ↦
        (continuous_weightsVecEquiv_symm_entry d ℓ.succ k i).mul
          (continuous_weightsVecEquiv_symm_entry d ℓ.succ k j)
    have hsub : Continuous fun w ↦
        (∑ k : Fin (d ℓ.castSucc.castSucc), W w ℓ.castSucc i k * W w ℓ.castSucc j k) -
        (∑ k : Fin (d ℓ.succ.succ), W w ℓ.succ k i * W w ℓ.succ k j) := by
      simpa only [Pi.sub_def] using hL.sub hR
    have hfun : f = fun w ↦
        (∑ k : Fin (d ℓ.castSucc.castSucc), W w ℓ.castSucc i k * W w ℓ.castSucc j k) -
        (∑ k : Fin (d ℓ.succ.succ), W w ℓ.succ k i * W w ℓ.succ k j) := by
      ext w
      simp [f, Matrix.mul_apply, Matrix.transpose_apply]
    rwa [hfun]
  have hf_tend : Tendsto (fun t ↦ f (φ t)) atTop (𝓝 (f wStar)) :=
    hf_cont.continuousAt.tendsto.comp htend
  have hf_ev : (fun t ↦ f (φ t)) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have heq := congrFun (congrFun (isBalanced_iff.mp (hbal t ht) ℓ) i) j
    exact sub_eq_zero.mpr heq
  have hf0 : f wStar = 0 := tendsto_nhds_unique hf_tend (tendsto_const_nhds.congr' hf_ev.symm)
  exact sub_eq_zero.mp hf0

private lemma firstWeight_mul_one_sub_colSpaceProj_of_tendsto {H : ℕ} {d : Fin (H + 2) → ℕ}
    (P : Matrix (Fin (d 0)) (Fin (d 0)) ℝ)
    {φ : ℝ → WeightVec H d} {wStar : WeightVec H d}
    (htend : Tendsto φ atTop (𝓝 wStar))
    (hcond : ∀ t ≥ (0 : ℝ),
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := (weightsVecEquiv H d).symm (φ t) 0
      W₁ * P = 0) :
    let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := (weightsVecEquiv H d).symm wStar 0
    W₁ * P = 0 := by
  dsimp only
  ext i j
  let W : WeightVec H d → Weights H d := fun w ↦ (weightsVecEquiv H d).symm w
  let f : WeightVec H d → ℝ := fun w ↦
    let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W w 0
    (W₁ * P) i j
  have hf_cont : Continuous f := by
    have hfun : f = fun w ↦
        ∑ k : Fin (d 0), (W w 0 : Matrix (Fin (d 1)) (Fin (d 0)) ℝ) i k * P k j := by
      ext w
      change ∑ k : Fin (d 0), (W w 0 : Matrix (Fin (d 1)) (Fin (d 0)) ℝ) i k * P k j = _
      rfl
    rw [hfun]
    exact continuous_sum_univ _ fun k ↦
      (continuous_weightsVecEquiv_symm_entry d 0 i k).mul continuous_const
  have hf_tend : Tendsto (fun t ↦ f (φ t)) atTop (𝓝 (f wStar)) :=
    hf_cont.continuousAt.tendsto.comp htend
  have hf_ev : (fun t ↦ f (φ t)) =ᶠ[atTop] fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact congrFun (congrFun (hcond t ht) i) j
  exact tendsto_nhds_unique hf_tend (tendsto_const_nhds.congr' hf_ev.symm)

/-- Repaired Theorem 4.4 (`A07_paper1.tex:610–623`, Eq. 4.4): let `d_y ≤ d_ℓ` for all hidden
layers `1 ≤ ℓ ≤ H`, `m = |L| * d_y > 0`, and `0 < smallestPosSingularValue R` where
`R = (X * S ^ H).submatrix id ι`. Assume:
1. `IsBalanced W₀`;
2. `W₀ 0 * (1 - colSpaceProj R) = 0`;
3. `(W₀ 0).rank = kBar` (`kBar := min d_y R.rank`) and the repaired Eq. (4.4) bound holds:
   `relativeLoss X S ι Y W₀ ≤`
   `(1 / (4 ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *`
   `smallestPosSingularValue R ^ 2`.
Then the unique global gradient flow `W` starting at `W₀` preserves balancedness and Condition 2,
stays in the closed ball of radius `r = (W₀ 0).singularValue (kBar - 1) / 2`, decays
exponentially in relative loss at rate
`α = (4 / (4 ^ H * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) *`
`smallestPosSingularValue R ^ 2`,
and converges exponentially to `WStar` solving `IsMinEnergyFactorization (Y * R†) WStar`. -/
theorem balanced_gradientFlow_convergence {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, d (Fin.last (H + 1)) ≤ d ℓ.castSucc.succ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_bal : IsBalanced W₀)
    (hW₀_cond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0)
    (hrank :
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      (W₀ 0).rank = kBar)
    (hsuff :
      let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
    let r : ℝ := (W₀ 0).singularValue (kBar - 1) / 2
    let α : ℝ :=
      (4 / ((4 : ℝ) ^ H * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) *
        smallestPosSingularValue R ^ 2
    ∃ W : ℝ → Weights H d,
      IsGradientFlow X S ι Y W₀ W ∧
      (∀ t ≥ (0 : ℝ),
        ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d W₀‖ ≤ r ∧
        IsBalanced (W t) ∧
        (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W t 0
         W₁ * (1 - colSpaceProj R) = 0) ∧
        relativeLoss X S ι Y (W t) ≤ Real.exp (-α * t) * relativeLoss X S ι Y W₀) ∧
      (∃ WStar : Weights H d,
        ‖weightsVecEquiv H d WStar - weightsVecEquiv H d W₀‖ ≤ r ∧
        relativeLoss X S ι Y WStar = 0 ∧
        IsBalanced WStar ∧
        weightProduct WStar = Y * matrixMoorePenrose R ∧
        IsMinEnergyFactorization (Y * matrixMoorePenrose R) WStar ∧
        Tendsto (fun t ↦ weightsVecEquiv H d (W t)) atTop (𝓝 (weightsVecEquiv H d WStar)) ∧
        ∀ t ≥ (0 : ℝ),
          ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d WStar‖ ≤
            r * Real.exp (-α * t / 2)) ∧
      (∀ W' : ℝ → Weights H d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t) := by
  intro m R kBar r α
  let w₀ : WeightVec H d := weightsVecEquiv H d W₀
  let F : WeightVec H d → ℝ := fun w ↦ relativeLoss X S ι Y ((weightsVecEquiv H d).symm w)
  have hdy_pos : 0 < d (Fin.last (H + 1)) := Nat.pos_of_mul_pos_left hm_pos
  have hR_rank_pos : 0 < R.rank := (smallestPosSingularValue_pos_iff R).mp hR_nz |> fun hne ↦ by
    rw [smallestPosSingularValue_def] at hR_nz
    split_ifs at hR_nz with h0
    · linarith
    · exact Nat.pos_of_ne_zero h0
  have hkBar_pos : 0 < kBar := lt_min hdy_pos hR_rank_pos
  have hW₀_sv_pos : 0 < (W₀ 0).singularValue (kBar - 1) := by
    rw [Matrix.singularValue_pos_iff]
    have hr_eq : (W₀ 0).rank = kBar := hrank
    omega
  have hr : 0 < r := half_pos hW₀_sv_pos
  have hm_pos' : 0 < m := Nat.cast_pos.mpr hm_pos
  have hα : 0 < α := by
    have h1 : 0 < (4 : ℝ) / ((4 : ℝ) ^ H * m) := by positivity
    have h2 : 0 < (W₀ 0).singularValue (kBar - 1) ^ (2 * H) := pow_pos hW₀_sv_pos _
    have h3 : 0 < smallestPosSingularValue R ^ 2 := sq_pos_of_pos hR_nz
    dsimp [α]
    exact mul_pos (mul_pos h1 h2) h3
  have hF_fun : F = fun w ↦ lossOnWeightVec X S ι Y w - optimalTrainingLoss X S ι Y := by
    ext w
    dsimp [F]
    rw [relativeLoss_def, lossOnWeightVec_def]
  have hF_smooth : ContDiff ℝ 2 F := by
    rw [hF_fun]
    exact ((contDiff_lossOnWeightVec X S ι Y).of_le (le_top : (2 : ℕ∞ω) ≤ ⊤)).sub
      contDiff_const
  have hF_nn : ∀ w : WeightVec H d, 0 ≤ F w := fun w ↦ relativeLoss_nonneg X S ι Y _
  let P : WeightVec H d → Prop := fun w ↦
    IsBalanced ((weightsVecEquiv H d).symm w) ∧
      (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := (weightsVecEquiv H d).symm w 0
       W₁ * (1 - colSpaceProj R) = 0)
  have hP_inv : ∀ (T : ℝ) (γ : ℝ → WeightVec H d), 0 < T → γ 0 = w₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ ball w₀ (2 * r) ∧ HasDerivWithinAt γ (-∇ F (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, P (γ t) := by
    intro T γ _ hγ0 hγ t ht
    have hγ' : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt γ (-∇ (lossOnWeightVec X S ι Y) (γ s)) (Ici 0) s := by
      intro s hs
      have hs' := (hγ s hs).2
      rwa [gradient_relativeLoss_eq X S ι Y (γ s)] at hs'
    refine ⟨isBalanced_on_Ico_of_derivWithin X S ι Y hW₀_bal hγ0 hγ' t ht, ?_⟩
    exact firstWeight_mul_one_sub_colSpaceProj_eq_zero_on_Ico X S ι Y hW₀_cond hγ0 hγ' t ht
  have hpl : ∀ w ∈ closedBall w₀ r, P w → α * F w ≤ ‖∇ F w‖ ^ 2 := by
    intro w hw hPw
    rw [gradient_relativeLoss_eq X S ι Y w]
    exact localPL_balanced_relativeLoss_on_closedBall hd hm_pos X S ι Y hR_nz hrank hw hPw.1 hPw.2
  have hrad : 4 * F w₀ ≤ r ^ 2 * α := by
    have hmul : 4 * F w₀ ≤
        4 * ((1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2) := by
      have hhs : F w₀ ≤
          (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
            smallestPosSingularValue R ^ 2 := by
        simpa [F, w₀, m, R, kBar] using hsuff
      linarith
    have hrhs_eq :
        4 * ((1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2) = r ^ 2 * α := by
      dsimp only [r, α]
      rw [pow_succ (4 : ℝ) H, show 2 * H + 2 = 2 * H + 2 by rfl, pow_add]
      field_simp [hm_pos'.ne']
      ring
    exact hrhs_eq ▸ hmul
  obtain ⟨φ, hφ0, hφ_sol, ⟨wStar, hwStar_mem, hwStar_zero, hwStar_tend, hwStar_dist⟩, _⟩ :=
    Optimization.localPolyakLojasiewicz_gradientFlow_of_conserved hr hα hF_smooth.contDiffOn
      (fun x _ ↦ hF_nn x) P hP_inv hpl hrad
  let W : ℝ → Weights H d := fun t ↦ (weightsVecEquiv H d).symm (φ t)
  let WStar : Weights H d := (weightsVecEquiv H d).symm wStar
  have hW_vec : ∀ t, weightsVecEquiv H d (W t) = φ t := fun t ↦
    LinearEquiv.apply_symm_apply _ (φ t)
  have hφ_eq : (fun t ↦ weightsVecEquiv H d (W t)) = φ := funext hW_vec
  have hgf : IsGradientFlow X S ι Y W₀ W := by
    rw [isGradientFlow_iff_hasDerivAt_weightsVecEquiv]
    refine ⟨by simp [W, hφ0, w₀], fun t ht ↦ ?_⟩
    have h1 := (hφ_sol t ht).2.2.1
    rw [gradient_relativeLoss_eq X S ι Y (φ t)] at h1
    simpa [hφ_eq, hW_vec t] using h1
  have hWStar_bal : IsBalanced WStar :=
    isBalanced_of_tendsto hwStar_tend fun t ht ↦ (hφ_sol t ht).2.1.1
  have hWStar_cond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := WStar 0
      W₁ * (1 - colSpaceProj R) = 0 :=
    firstWeight_mul_one_sub_colSpaceProj_of_tendsto (1 - colSpaceProj R) hwStar_tend
      fun t ht ↦ (hφ_sol t ht).2.1.2
  have hd_hidden : ∀ ℓ : Fin H, min (d 0) (d (Fin.last (H + 1))) ≤ d ℓ.castSucc.succ :=
    fun ℓ ↦ (min_le_right _ _).trans (hd ℓ)
  have hWStar_rel : relativeLoss X S ι Y WStar = 0 := by simpa [F, WStar] using hwStar_zero
  have hWStar_prod : weightProduct WStar = Y * matrixMoorePenrose R :=
    weightProduct_eq_mul_matrixMoorePenrose_of_relLoss_zero hd_hidden hm_pos X S ι Y
      hWStar_rel hWStar_cond
  have hWStar_min : IsMinEnergyFactorization (Y * matrixMoorePenrose R) WStar :=
    (isMinEnergyFactorization_of_isBalanced hWStar_bal hWStar_prod).1
  refine ⟨W, hgf, ?_, ⟨WStar, ?_, hWStar_rel, hWStar_bal, hWStar_prod, hWStar_min, ?_, ?_⟩, ?_⟩
  · intro t ht
    rcases hφ_sol t ht with ⟨hmem, hPt, _, hdec⟩
    refine ⟨?_, hPt.1, hPt.2, ?_⟩
    · simpa [W, dist_eq_norm, w₀, r] using mem_closedBall.mp hmem
    · simpa [F, W, w₀, mul_comm] using hdec
  · simpa [WStar, dist_eq_norm, w₀, r] using mem_closedBall.mp hwStar_mem
  · simpa [hφ_eq, WStar] using hwStar_tend
  · intro t ht
    have hdist := hwStar_dist t ht
    have hstar : weightsVecEquiv H d WStar = wStar := LinearEquiv.apply_symm_apply _ wStar
    rw [hW_vec t, hstar]
    exact hdist
  · intro W' hW' t ht
    have hv : ContDiffOn ℝ 1 (fun w ↦ -∇ (lossOnWeightVec X S ι Y) w) Set.univ :=
      (Optimization.contDiffOn_gradient isOpen_univ
        ((contDiff_lossOnWeightVec X S ι Y).of_le (le_top : (1 + 1 : ℕ∞ω) ≤ ⊤)).contDiffOn
        (by decide)).neg
    have hW'_ode := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W').mp hW'
    have hW_ode := (isGradientFlow_iff_hasDerivAt_weightsVecEquiv X S ι Y W₀ W).mp hgf
    have heq_vec : Set.EqOn (fun s ↦ weightsVecEquiv H d (W' s))
        (fun s ↦ weightsVecEquiv H d (W s)) (Set.Ici 0) :=
      ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ hv
        (fun s hs ↦ ⟨Set.mem_univ _, (hW'_ode.2 s hs).hasDerivWithinAt⟩)
        (fun s hs ↦ ⟨Set.mem_univ _, (hW_ode.2 s hs).hasDerivWithinAt⟩)
        (by rw [hW'_ode.1, hW_ode.1])
    exact (weightsVecEquiv H d).injective (heq_vec ht)

/-- SVD Condition-2 form of repaired Theorem 4.4 (`A07_paper1.tex:615`): replaces the matrix
projection hypothesis `W₀ 0 * (1 - colSpaceProj R) = 0` with `[W₀ 0 * U]_{i, j} = 0` for all
`R.rank ≤ j` and any orthogonal left singular matrix `U` of `R = (X * S ^ H).submatrix id ι`. -/
theorem balanced_gradientFlow_convergence_of_leftSingularMatrix {V L : Type*} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, d (Fin.last (H + 1)) ≤ d ℓ.castSucc.succ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_bal : IsBalanced W₀)
    {U : Matrix (Fin (d 0)) (Fin (d 0)) ℝ}
    (hU : IsLeftSingularMatrix ((X * S ^ H).submatrix id ι) U)
    (hU_zero : ∀ (i : Fin (d 1)) (j : Fin (d 0)),
      ((X * S ^ H).submatrix id ι).rank ≤ (j : ℕ) →
      (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
       W₁ * U) i j = 0)
    (hrank :
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      (W₀ 0).rank = kBar)
    (hsuff :
      let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2) :
    let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
    let r : ℝ := (W₀ 0).singularValue (kBar - 1) / 2
    let α : ℝ :=
      (4 / ((4 : ℝ) ^ H * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H) *
        smallestPosSingularValue R ^ 2
    ∃ W : ℝ → Weights H d,
      IsGradientFlow X S ι Y W₀ W ∧
      (∀ t ≥ (0 : ℝ),
        ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d W₀‖ ≤ r ∧
        IsBalanced (W t) ∧
        (∀ (i : Fin (d 1)) (j : Fin (d 0)), R.rank ≤ (j : ℕ) →
          (let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W t 0
           W₁ * U) i j = 0) ∧
        relativeLoss X S ι Y (W t) ≤ Real.exp (-α * t) * relativeLoss X S ι Y W₀) ∧
      (∃ WStar : Weights H d,
        ‖weightsVecEquiv H d WStar - weightsVecEquiv H d W₀‖ ≤ r ∧
        relativeLoss X S ι Y WStar = 0 ∧
        IsBalanced WStar ∧
        weightProduct WStar = Y * matrixMoorePenrose R ∧
        IsMinEnergyFactorization (Y * matrixMoorePenrose R) WStar ∧
        Tendsto (fun t ↦ weightsVecEquiv H d (W t)) atTop (𝓝 (weightsVecEquiv H d WStar)) ∧
        ∀ t ≥ (0 : ℝ),
          ‖weightsVecEquiv H d (W t) - weightsVecEquiv H d WStar‖ ≤
            r * Real.exp (-α * t / 2)) ∧
      (∀ W' : ℝ → Weights H d, IsGradientFlow X S ι Y W₀ W' → ∀ t ≥ (0 : ℝ), W' t = W t) := by
  let W₁₀ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
  have hcond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0 :=
    (firstWeight_mul_one_sub_colSpaceProj_eq_zero_iff_leftSingular hU W₁₀).mpr hU_zero
  obtain ⟨W, hgf, hbound, ⟨WStar, hmem, hrel, hbal, hprod, hmin, htend, hdist⟩, huniq⟩ :=
    balanced_gradientFlow_convergence hd hm_pos X S ι Y hR_nz hW₀_bal hcond hrank hsuff
  refine ⟨W, hgf, fun t ht ↦ ?_, ⟨WStar, hmem, hrel, hbal, hprod, hmin, htend, hdist⟩, huniq⟩
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbound t ht
  let W₁ₜ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W t 0
  exact ⟨hb1, hb2, (firstWeight_mul_one_sub_colSpaceProj_eq_zero_iff_leftSingular hU W₁ₜ).mp hb3,
    hb4⟩

/-- Repaired line 680 (`A07_paper1.tex:680`): under the hypotheses of Theorem 4.4 (repaired Eq.
4.4), along the unique gradient flow `W`, the `kBar`-th singular value satisfies
`σ_{kBar}(W_ℓ(t)) ≥ σ_{kBar}(W_ℓ(0)) / 2` for all `t ≥ 0` and all layers `ℓ`, and the initial
weights satisfy the pseudoinverse upper bound
`σ_{kBar}(W_ℓ(0)) ≤ 2 * (σ_{kBar}(Y * (X * S ^ H)_{*ℐ}†)) ^ (1 / (H + 1))`. -/
theorem balanced_init_singularValue_le_pseudoinverse {V L : Type*} [Fintype V] [DecidableEq V]
    [Fintype L] [DecidableEq L] {H : ℕ} {d : Fin (H + 2) → ℕ}
    (hd : ∀ ℓ : Fin H, d (Fin.last (H + 1)) ≤ d ℓ.castSucc.succ)
    (hm_pos : 0 < Fintype.card L * d (Fin.last (H + 1)))
    (X : Matrix (Fin (d 0)) V ℝ) (S : Matrix V V ℝ) (ι : L → V)
    (Y : Matrix (Fin (d (Fin.last (H + 1)))) L ℝ)
    (hR_nz : 0 < smallestPosSingularValue ((X * S ^ H).submatrix id ι))
    {W₀ : Weights H d} (hW₀_bal : IsBalanced W₀)
    (hW₀_cond :
      let W₁ : Matrix (Fin (d 1)) (Fin (d 0)) ℝ := W₀ 0
      W₁ * (1 - colSpaceProj ((X * S ^ H).submatrix id ι)) = 0)
    (hrank :
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      (W₀ 0).rank = kBar)
    (hsuff :
      let m : ℝ := ((Fintype.card L * d (Fin.last (H + 1)) : ℕ) : ℝ)
      let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
      let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
      relativeLoss X S ι Y W₀ ≤
        (1 / ((4 : ℝ) ^ (H + 1) * m)) * (W₀ 0).singularValue (kBar - 1) ^ (2 * H + 2) *
          smallestPosSingularValue R ^ 2)
    {W : ℝ → Weights H d} (hW : IsGradientFlow X S ι Y W₀ W) :
    let R : Matrix (Fin (d 0)) L ℝ := (X * S ^ H).submatrix id ι
    let kBar : ℕ := min (d (Fin.last (H + 1))) R.rank
    (∀ t ≥ (0 : ℝ), ∀ ℓ : Fin (H + 1),
      (W₀ ℓ).singularValue (kBar - 1) / 2 ≤ (W t ℓ).singularValue (kBar - 1)) ∧
    (∀ ℓ : Fin (H + 1),
      (W₀ ℓ).singularValue (kBar - 1) ≤
        2 * ((Y * matrixMoorePenrose R).singularValue (kBar - 1)) ^
          ((1 : ℝ) / ((H + 1 : ℕ) : ℝ))) := by
  intro R kBar
  obtain ⟨W_u, -, hbound, ⟨WStar, hmem_star, _, hbal_star, hprod_star, -, -, -⟩, huniq⟩ :=
    balanced_gradientFlow_convergence hd hm_pos X S ι Y hR_nz hW₀_bal hW₀_cond hrank hsuff
  have hsv_half_of_ball : ∀ Vmat : Weights H d,
      ‖weightsVecEquiv H d Vmat - weightsVecEquiv H d W₀‖ ≤ (W₀ 0).singularValue (kBar - 1) / 2 →
      (W₀ 0).singularValue (kBar - 1) / 2 ≤ (Vmat 0).singularValue (kBar - 1) := by
    intro Vmat hball
    have hfrob : Matrix.matrixFrobNorm (Vmat 0 - W₀ 0) ≤
        (W₀ 0).singularValue (kBar - 1) / 2 :=
      (norm_matrixFrobNorm_sub_le_weightsVec Vmat W₀ 0).trans hball
    have hweyl := Matrix.abs_singularValue_sub_le (Vmat 0) (W₀ 0) (kBar - 1)
    have hnorm : Matrix.spectralNorm (Vmat 0 - W₀ 0) ≤ Matrix.matrixFrobNorm (Vmat 0 - W₀ 0) := by
      rw [Matrix.matrixFrobNorm_eq_frobenius_norm]
      exact Matrix.spectralNorm_le_frobenius_norm _
    have hsub := (abs_le.mp hweyl).1
    linarith
  refine ⟨fun t ht ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · have hWt : W t = W_u t := huniq W hW t ht
    rw [hWt]
    obtain ⟨hball_t, hbal_t, -, -⟩ := hbound t ht
    have h0 := hsv_half_of_ball (W_u t) hball_t
    rw [isBalanced_singularValue_eq hW₀_bal ℓ (kBar - 1),
      isBalanced_singularValue_eq hbal_t ℓ (kBar - 1)]
    exact h0
  · have hstar_half := hsv_half_of_ball WStar hmem_star
    have hMM : (Y * matrixMoorePenrose R)ᵀ * (Y * matrixMoorePenrose R) =
        ((WStar 0)ᵀ * WStar 0) ^ (H + 1) := by
      rw [← hprod_star]
      exact (isBalanced_weightProduct_transpose_mul_self hbal_star).1
    have hsv_eq := singularValue_eq_pow_of_transpose_mul_eq_pow (Nat.succ_pos H) hMM (kBar - 1)
    have hH1_pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
    have hstar_rpow : (WStar 0).singularValue (kBar - 1) =
        ((Y * matrixMoorePenrose R).singularValue (kBar - 1)) ^
          ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) := by
      have hpow_rpow : ((WStar 0).singularValue (kBar - 1) ^ (H + 1)) ^
          ((1 : ℝ) / ((H + 1 : ℕ) : ℝ)) = (WStar 0).singularValue (kBar - 1) := by
        rw [← Real.rpow_natCast ((WStar 0).singularValue (kBar - 1)) (H + 1),
          ← Real.rpow_mul ((WStar 0).singularValue_nonneg _),
          mul_one_div_cancel hH1_pos.ne', Real.rpow_one]
      exact ((congrArg (fun x : ℝ ↦ x ^ ((1 : ℝ) / ((H + 1 : ℕ) : ℝ))) hsv_eq).trans
        hpow_rpow).symm
    rw [isBalanced_singularValue_eq hW₀_bal ℓ (kBar - 1)]
    linarith

end BalancedConvergence

end Papers.arxiv_2501_14440
