module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masako Kishida, "Distributionally Robust
   Safety Verification of Neural Networks via Worst-Case CVaR", arXiv:2509.17413 (v1),
   https://arxiv.org/abs/2509.17413. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17413.ApplicationsWitness
public import Papers.arxiv_2509_17413.ExtensionsSafety

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses for ResNets and Unrolled RNNs

Constructs concrete intended-domain joint non-vacuity witnesses certifying the Section III.I LMI
safety verification theorems of Masako Kishida, *"Distributionally Robust Safety Verification of
Neural Networks via Worst-Case CVaR"*, `arXiv:2509.17413v1`, using only standard Lean axioms:

* `witnessResNet`, `witness_resnet_joint_certification`: canonical `NeuralNetwork.ResNet`
  safety certification witness for `ResNet.satisfiesOutputRiskAwareQC_of_lmi`.
* `witnessRNN`, `witness_rnn_joint_certification`: finite-horizon time-unrolled RNN safety
  certification witness for `UnrolledRNN.satisfiesOutputRiskAwareQC_of_lmi`.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2509_17413

/-! ### Canonical `NeuralNetwork.ResNet` Witness -/

section ResNetWitness

/-- Canonical 1-block `NeuralNetwork.ResNet 2 2 1 1` with `h₁ = x + relu x`, `y = h₁ 0 + h₁ 1`. -/
def witnessResNet : NeuralNetwork.ResNet 2 2 1 1 :=
  ⟨1, fun _ ↦ ⟨1, 0⟩, Matrix.of fun _ _ ↦ 1⟩

theorem witnessResNet_def :
    witnessResNet = (⟨1, fun _ ↦ ⟨1, 0⟩, Matrix.of fun _ _ ↦ 1⟩ :
      NeuralNetwork.ResNet 2 2 1 1) := by unfold witnessResNet; rfl

/-- Equivalence identifying `Fin 2` with the single hidden block index `ResNetHiddenIdx 2 1`. -/
def resnetActWitnessEquiv : Fin 2 ≃ ResNetHiddenIdx 2 1 where
  toFun i := (0, i)
  invFun p := p.2
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨k, i⟩; obtain rfl : k = 0 := Fin.eq_zero k; rfl

/-- Scaled ReLU activation QC matrix `Q = (1/2) Q_{ReLU}` for `witnessResNet`. -/
def witnessResNetQ :
    Matrix ((ResNetHiddenIdx 2 1 ⊕ ResNetHiddenIdx 2 1) ⊕ Unit)
      ((ResNetHiddenIdx 2 1 ⊕ ResNetHiddenIdx 2 1) ⊕ Unit) ℝ :=
  reindexActQC resnetActWitnessEquiv (reluQCMatrix (d := 2) (fun _ ↦ 1 / 2) 0 0 0)

theorem witnessResNetQ_def :
    witnessResNetQ =
      reindexActQC resnetActWitnessEquiv (reluQCMatrix (d := 2) (fun _ ↦ 1 / 2) 0 0 0) := by
  unfold witnessResNetQ; rfl

/-- Positive-definite ellipsoidal safe-set shape matrix `E = [[16]]` for `witnessResNet`. -/
def witnessResNetE : Matrix (Fin 1) (Fin 1) ℝ := (16 : ℝ) • 1

theorem witnessResNetE_def :
    witnessResNetE = (16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by unfold witnessResNetE; rfl

/-- **Canonical ResNet Joint Safety Witness (Section III.I)**: certifies
`ResNet.satisfiesOutputRiskAwareQC_of_lmi` on `witnessResNet` with `Cov = (1/4)I₂`, `ε = 1/2`,
`P = diag(-I₂, 1)`, `Q = (1/2) Q_{ReLU}`, and `E = [[16]] ≻ 0`. -/
theorem witness_resnet_joint_certification :
    reachabilityCov.PosDef ∧ witnessResNetE.PosDef ∧
      resnetLiftInMatrix 2 2 1 witnessInputP + ResNet.liftMidMatrix witnessResNet witnessResNetQ +
        ResNet.liftOutMatrix witnessResNet (ellipsoidSpecMatrix witnessOutputC witnessResNetE) ≤
        0 ∧
      SatisfiesOutputRiskAwareQC (momentAmbiguitySet 0 reachabilityCov) (1 / 2)
        (witnessResNet.eval relu) (ellipsoidSpecMatrix witnessOutputC witnessResNetE) ∧
      witnessResNet.eval relu ![1, 2] 0 = 6 := by
  have hCov : reachabilityCov.PosDef := posDef_reachabilityCov
  have hE : witnessResNetE.PosDef := by
    rw [witnessResNetE_def]; exact Matrix.PosDef.one.smul (by norm_num)
  obtain ⟨hIn, hP, hPsymm⟩ := witness_ann_in_ok
  have hAct : SatisfiesActivationQC relu (reindexActQC resnetActWitnessEquiv '' reluQCSet 2) :=
    satisfiesActivationQC_reindex resnetActWitnessEquiv (satisfiesActivationQC_reluQCSet 2)
  have hQ : witnessResNetQ ∈ reindexActQC resnetActWitnessEquiv '' reluQCSet 2 := by
    rw [witnessResNetQ_def]
    exact ⟨reluQCMatrix (d := 2) (fun _ ↦ 1 / 2) 0 0 0, mem_reluQCSet_iff.mpr
      ⟨fun _ ↦ 1 / 2, 0, 0, 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, rfl⟩, rfl⟩
  have hS := isSymm_ellipsoidSpecMatrix witnessOutputC hE
  have hQsymm : witnessResNetQ.IsSymm := by
    rw [witnessResNetQ_def]
    exact isSymm_reindexActQC resnetActWitnessEquiv (isSymm_reluQCMatrix (fun _ ↦ 1 / 2) 0 0 0)
  have hLMI : resnetLiftInMatrix 2 2 1 witnessInputP +
      ResNet.liftMidMatrix witnessResNet witnessResNetQ +
      ResNet.liftOutMatrix witnessResNet (ellipsoidSpecMatrix witnessOutputC witnessResNetE) ≤
      0 := by
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [resnetLiftInMatrix_def, ResNet.liftMidMatrix_def, ResNet.liftOutMatrix_def]
      exact ((isSymm_transpose_mul_mul hPsymm).add (isSymm_transpose_mul_mul hQsymm)).add
        (isSymm_transpose_mul_mul hS)
    · let x : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl i))
      let h1 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inr (0, i)))
      let t : ℝ := v (Sum.inr ())
      let Lin : Matrix (Fin 2 ⊕ Unit) (ResNetStackedIdx 2 2 1 ⊕ Unit) ℝ :=
        Matrix.fromBlocks (resnetInSelector 2 2 1) 0 0 1
      have hLin : Lin *ᵥ v = Sum.elim x (fun _ ↦ t) := by
        dsimp only [Lin]; rw [fromBlocks_unit_mulVec, Matrix.zero_mulVec, add_zero]
        ext (i | ⟨⟩)
        · simp [x]
        · rfl
      have hInQ : v ⬝ᵥ resnetLiftInMatrix 2 2 1 witnessInputP *ᵥ v =
          -(x 0 ^ 2 + x 1 ^ 2) + t ^ 2 := by
        rw [resnetLiftInMatrix_def, dotProduct_transpose_mul_mul_mulVec]
        change (Lin *ᵥ v) ⬝ᵥ witnessInputP *ᵥ (Lin *ᵥ v) = _
        rw [hLin, witnessInputP_def, reachabilityInputP_def, quadForm_fromBlocks_diag, neg_mulVec,
          one_mulVec, dotProduct_neg]
        simp [dotProduct, Fin.sum_univ_two, x]; ring
      let Lmid : Matrix ((ResNetHiddenIdx 2 1 ⊕ ResNetHiddenIdx 2 1) ⊕ Unit)
          (ResNetStackedIdx 2 2 1 ⊕ Unit) ℝ :=
        Matrix.fromBlocks (stackRows (ResNet.compactA witnessResNet)
          (ResNet.compactB witnessResNet))
          (stackRows (Matrix.replicateCol Unit (ResNet.compactBVec witnessResNet)) 0) 0 1
      have hLmid : (Lmid *ᵥ v) ∘
          Equiv.sumCongr (Equiv.sumCongr resnetActWitnessEquiv resnetActWitnessEquiv)
            (Equiv.refl Unit) =
          Sum.elim (Sum.elim x (fun i ↦ h1 i - x i)) (fun _ ↦ t) := by
        dsimp only [Lmid]; rw [fromBlocks_unit_mulVec]
        ext ((i | i) | ⟨⟩)
        · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl,
            Pi.add_apply, stackRows_mulVec_inl]
          dsimp only [resnetActWitnessEquiv, Equiv.coe_fn_mk]
          rw [ResNet.compactA_mulVec_zero_apply, witnessResNet_def]
          fin_cases i <;> dsimp <;>
            simp [Matrix.mulVec, dotProduct, Matrix.replicateCol_apply, ResNet.compactBVec_apply, x]
        · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            Sum.elim_inl, Sum.elim_inr, Pi.add_apply, stackRows_mulVec_inr]
          dsimp only [resnetActWitnessEquiv, Equiv.coe_fn_mk]
          rw [ResNet.compactB_mulVec_zero_apply, witnessResNet_def]
          simp [Matrix.one_mulVec, x, h1]
        · rfl
      have hMidQ : v ⬝ᵥ ResNet.liftMidMatrix witnessResNet witnessResNetQ *ᵥ v =
          (x 0 * (h1 0 - x 0) - (h1 0 - x 0) ^ 2) +
            (x 1 * (h1 1 - x 1) - (h1 1 - x 1) ^ 2) := by
        rw [ResNet.liftMidMatrix_def, dotProduct_transpose_mul_mul_mulVec, witnessResNetQ_def,
          dotProduct_reindexActQC_mulVec, hLmid, quadForm_reluQCMatrix_diag]
        simp [Fin.sum_univ_two]; ring
      let Lout : Matrix ((Fin 2 ⊕ Fin 1) ⊕ Unit) (ResNetStackedIdx 2 2 1 ⊕ Unit) ℝ :=
        Matrix.fromBlocks (stackRows (resnetInSelector 2 2 1)
          (witnessResNet.outputMatrix.transpose * ResNet.lastSelector witnessResNet)) 0 0 1
      have hLout : Lout *ᵥ v = Sum.elim (Sum.elim x (fun _ ↦ h1 0 + h1 1)) (fun _ ↦ t) := by
        dsimp only [Lout]; rw [fromBlocks_unit_mulVec, Matrix.zero_mulVec, add_zero]
        ext ((i | j) | ⟨⟩)
        · simp [x]
        · fin_cases j
          have hlast : ResNet.lastSelector witnessResNet *ᵥ (fun p ↦ v (Sum.inl p)) = h1 := by
            ext k; rw [ResNet.lastSelector_succ_mulVec_apply]; rfl
          simp only [Sum.elim_inl, Sum.elim_inr, stackRows_mulVec_inr]
          rw [← Matrix.mulVec_mulVec]
          change (witnessResNet.outputMatrixᵀ *ᵥ
            (ResNet.lastSelector witnessResNet *ᵥ (fun p ↦ v (Sum.inl p)))) 0 = h1 0 + h1 1
          rw [hlast]
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessResNet_def, h1]
        · rfl
      have hOutQ : v ⬝ᵥ ResNet.liftOutMatrix witnessResNet
            (ellipsoidSpecMatrix witnessOutputC witnessResNetE) *ᵥ v =
          (1 / 16 : ℝ) * (h1 0 + h1 1) ^ 2 - t ^ 2 := by
        rw [ResNet.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec]
        change (Lout *ᵥ v) ⬝ᵥ ellipsoidSpecMatrix witnessOutputC witnessResNetE *ᵥ (Lout *ᵥ v) =
          _
        rw [hLout, ellipsoidSpecMatrix_def, quadForm_ellipsoidBlock]
        have hEinv : witnessResNetE⁻¹ = (1 / 16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
          rw [witnessResNetE_def, inv_smul_one (c := (16 : ℝ)) (by norm_num)]; norm_num
        have hC : (witnessOutputC *ᵥ Sum.elim x (fun _ : Fin 1 ↦ h1 0 + h1 1)) 0 =
            h1 0 + h1 1 := by
          simp [witnessOutputC_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        rw [hEinv, quadForm_smul_one, dotProduct, Fin.sum_univ_one, hC]; ring
      simp only [add_mulVec, dotProduct_add, hInQ, hMidQ, hOutQ]
      linarith [sq_nonneg (x 0 - h1 0 / 2), sq_nonneg (x 1 - h1 1 / 2),
        sq_nonneg (h1 0), sq_nonneg (h1 1), sq_nonneg (h1 0 - h1 1)]
  have hSafe := ResNet.satisfiesOutputRiskAwareQC_of_lmi witnessResNet relu hCov.posSemidef
    (by norm_num) (by norm_num) measurable_relu hIn hAct hP hQ hS hLMI
  have hEval : witnessResNet.eval relu ![1, 2] 0 = 6 := by
    rw [witnessResNet_def, NeuralNetwork.ResNet.eval_def, NeuralNetwork.ResNet.evalHidden_succ,
      NeuralNetwork.ResNet.evalHidden_zero]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, NeuralNetwork.ResNetLayer.eval_apply, Matrix.one_mulVec, Pi.zero_apply,
      add_zero, Matrix.of_apply, Matrix.transpose_apply, Fin.isValue, Matrix.one_apply, ↓reduceIte,
      Fin.reduceEq, mul_one]
    rw [show relu (1 + 0 * 2) = NeuralNetwork.relu 1 from congrArg NeuralNetwork.relu (by norm_num),
      show relu (0 + 1 * 2) = NeuralNetwork.relu 2 from congrArg NeuralNetwork.relu (by norm_num),
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num),
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hCov, hE, hLMI, hSafe, hEval⟩

end ResNetWitness

/-! ### Finite-Horizon Time-Unrolled `UnrolledRNN` Witness -/

section RNNWitness

/-- Canonical 2-step multi-dimensional `UnrolledRNN 2 2 2 2` with `W_x = I₂`, `W_h = (1/2) I₂`,
`W_y = [[1, 1], [1, -1]]`, zero biases, and ReLU activation. -/
def witnessRNN : UnrolledRNN 2 2 2 2 :=
  ⟨1, (1 / 2 : ℝ) • 1, 0, Matrix.of ![![1, 1], ![1, -1]], 0, relu⟩

theorem witnessRNN_def :
    witnessRNN =
      (⟨1, (1 / 2 : ℝ) • 1, 0, Matrix.of ![![1, 1], ![1, -1]], 0, relu⟩ :
        UnrolledRNN 2 2 2 2) := by
  unfold witnessRNN; rfl

/-- Input covariance `Cov = (1/12) I₆` on `RNNInputIdx 2 2 2` (`trace(Cov) = 1/2`). -/
def witnessRNNCov : Matrix (RNNInputIdx 2 2 2) (RNNInputIdx 2 2 2) ℝ := (1 / 12 : ℝ) • 1

theorem witnessRNNCov_def :
    witnessRNNCov = (1 / 12 : ℝ) • (1 : Matrix (RNNInputIdx 2 2 2) (RNNInputIdx 2 2 2) ℝ) := by
  unfold witnessRNNCov; rfl

/-- Input QC matrix `P = diag(-I₆, 1)` on `RNNInputIdx 2 2 2 ⊕ Unit` (`WC-CVaR = 1`). -/
def witnessRNNP : Matrix (RNNInputIdx 2 2 2 ⊕ Unit) (RNNInputIdx 2 2 2 ⊕ Unit) ℝ :=
  Matrix.fromBlocks (-1) 0 0 (Matrix.of fun _ _ ↦ 1)

theorem witnessRNNP_def :
    witnessRNNP = (Matrix.fromBlocks (-1) 0 0 (Matrix.of fun _ _ ↦ 1) :
      Matrix (RNNInputIdx 2 2 2 ⊕ Unit) (RNNInputIdx 2 2 2 ⊕ Unit) ℝ) := by
  unfold witnessRNNP; rfl

/-- Equivalence identifying `Fin 4` with the 2-step hidden index `RNNHiddenIdx 2 2`. -/
def rnnActWitnessEquiv : Fin 4 ≃ RNNHiddenIdx 2 2 := (finProdFinEquiv (m := 2) (n := 2)).symm

theorem rnnActWitnessEquiv_def :
    rnnActWitnessEquiv =
      ((finProdFinEquiv (m := 2) (n := 2)).symm : Fin 4 ≃ RNNHiddenIdx 2 2) := by
  unfold rnnActWitnessEquiv; rfl

/-- Reindexed ReLU activation QC matrix `Q ∈ reindexActQC rnnActWitnessEquiv '' reluQCSet 4`. -/
def witnessRNNQ :
    Matrix ((RNNHiddenIdx 2 2 ⊕ RNNHiddenIdx 2 2) ⊕ Unit)
      ((RNNHiddenIdx 2 2 ⊕ RNNHiddenIdx 2 2) ⊕ Unit) ℝ :=
  reindexActQC rnnActWitnessEquiv (reluQCMatrix (d := 4) 1 0 0 0)

theorem witnessRNNQ_def :
    witnessRNNQ = reindexActQC rnnActWitnessEquiv (reluQCMatrix (d := 4) 1 0 0 0) := by
  unfold witnessRNNQ; rfl

/-- Output projection `C = [0  I₂]` extracting `y = rnn.eval h0 xs`. -/
def witnessRNNC : Matrix (Fin 2) (RNNInputIdx 2 2 2 ⊕ Fin 2) ℝ :=
  Matrix.fromCols 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem witnessRNNC_def :
    witnessRNNC = Matrix.fromCols (0 : Matrix (Fin 2) (RNNInputIdx 2 2 2) ℝ)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold witnessRNNC; rfl

/-- Positive-definite ellipsoidal safe-set shape matrix `E = 8 I₂` for `witnessRNN`. -/
def witnessRNNE : Matrix (Fin 2) (Fin 2) ℝ := (8 : ℝ) • 1

theorem witnessRNNE_def :
    witnessRNNE = (8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  unfold witnessRNNE; rfl

/-- Ellipsoidal output specification matrix `S = diag(Cᵀ E⁻¹ C, -1)` with `E = 8 I₂`. -/
def witnessRNNS :
    Matrix ((RNNInputIdx 2 2 2 ⊕ Fin 2) ⊕ Unit) ((RNNInputIdx 2 2 2 ⊕ Fin 2) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (witnessRNNCᵀ * witnessRNNE⁻¹ * witnessRNNC) 0 0 (-1)

theorem witnessRNNS_def :
    witnessRNNS =
      Matrix.fromBlocks (witnessRNNCᵀ * witnessRNNE⁻¹ * witnessRNNC) 0 0 (-1) := by
  unfold witnessRNNS; rfl

/-- **Unrolled RNN Joint Safety Witness (Section III.I)**: certifies
`UnrolledRNN.satisfiesOutputRiskAwareQC_of_lmi` on `witnessRNN : UnrolledRNN 2 2 2 2` with
`Cov = (1/12)I₆`, `ε = 1/2`, `P = diag(-I₆, 1)`, `Q = Q_{ReLU}`, and `E = 8 I₂ ≻ 0`. -/
theorem witness_rnn_joint_certification :
    witnessRNNCov.PosDef ∧ witnessRNNE.PosDef ∧
      rnnLiftInMatrix witnessRNNP + witnessRNN.liftMidMatrix witnessRNNQ +
        witnessRNN.liftOutMatrix witnessRNNS ≤ 0 ∧
      SatisfiesOutputRiskAwareQC (momentAmbiguitySet 0 witnessRNNCov) (1 / 2)
        (fun u : RNNInputIdx 2 2 2 → ℝ ↦
          witnessRNN.eval (fun i ↦ u (Sum.inl i)) (fun k j ↦ u (Sum.inr (k, j))))
        witnessRNNS ∧
      witnessRNN.eval ![2, 0] (fun k ↦ if k = 0 then ![1, 2] else ![0, 1]) = ![3, -1] := by
  have hCov : witnessRNNCov.PosDef := by
    rw [witnessRNNCov_def]; exact Matrix.PosDef.one.smul (by norm_num)
  have hE : witnessRNNE.PosDef := by
    rw [witnessRNNE_def]; exact Matrix.PosDef.one.smul (by norm_num)
  have hP : -witnessRNNP ∈
      {H | SatisfiesRiskAwareQC (momentAmbiguitySet 0 witnessRNNCov) (1 / 2) H} := by
    let N : Matrix (RNNInputIdx 2 2 2 ⊕ Unit) (RNNInputIdx 2 2 2 ⊕ Unit) ℝ :=
      Matrix.fromBlocks 1 0 0 0
    have hN_psd : N.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
      · rw [Matrix.isHermitian_iff_isSymm]
        ext (u | ⟨⟩) (v | ⟨⟩) <;> simp [N, Matrix.one_apply, eq_comm]
      · rw [star_trivial]
        have hNmul : N *ᵥ z = Sum.elim (z ∘ Sum.inl) 0 := by
          dsimp only [N]
          rw [Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
          simp
        have hz : z ⬝ᵥ N *ᵥ z = ∑ r : RNNInputIdx 2 2 2, z (Sum.inl r) ^ 2 := by
          rw [hNmul]
          simp [dotProduct, Fintype.sum_sum_type, sq]
        rw [hz]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hNH_eq : N - (-witnessRNNP - Matrix.fromBlocks 0 0 0 ((-1 : ℝ) • 1)) = 0 := by
      ext (u | ⟨⟩) (v | ⟨⟩) <;> simp [N, witnessRNNP_def, Matrix.one_apply]
    have hNH_psd : (N - (-witnessRNNP - Matrix.fromBlocks 0 0 0 ((-1 : ℝ) • 1))).PosSemidef := by
      rw [hNH_eq]; exact Matrix.PosSemidef.zero
    have htr : (augmentedMomentMatrix (0 : EuclideanSpace ℝ (RNNInputIdx 2 2 2))
        witnessRNNCov * N).trace = 1 / 2 := by
      simp only [augmentedMomentMatrix_eq, witnessRNNCov_def, N, Matrix.fromBlocks_multiply,
        Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₂, Matrix.mul_zero, add_zero, Matrix.mul_one,
        Matrix.zero_apply, Finset.sum_const_zero, WithLp.ofLp_zero, Matrix.vecMulVec_zero,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      norm_num
    refine satisfiesRiskAwareQC_of_sdp hCov.posSemidef (by norm_num) (by norm_num) (-witnessRNNP)
      (-1) hN_psd hNH_psd ?_
    rw [htr]; norm_num
  have hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet 0 witnessRNNCov) (1 / 2)
      {H | SatisfiesRiskAwareQC (momentAmbiguitySet 0 witnessRNNCov) (1 / 2) H} :=
    satisfiesRiskAwareQCSet_iff.mpr fun _ h ↦ h
  have hAct : SatisfiesActivationQC witnessRNN.act
      (reindexActQC rnnActWitnessEquiv '' reluQCSet 4) := by
    rw [witnessRNN_def]
    exact satisfiesActivationQC_reindex rnnActWitnessEquiv (satisfiesActivationQC_reluQCSet 4)
  have hQ : witnessRNNQ ∈ reindexActQC rnnActWitnessEquiv '' reluQCSet 4 := by
    rw [witnessRNNQ_def]
    exact ⟨reluQCMatrix (d := 4) 1 0 0 0, mem_reluQCSet_iff.mpr
      ⟨1, 0, 0, 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, rfl⟩, rfl⟩
  have hS : witnessRNNS.IsSymm := by
    have hEinv : (witnessRNNE⁻¹).IsSymm := hE.isHermitian.isSymm.inv
    rw [witnessRNNS_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
      Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_one, Matrix.mul_assoc,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hEinv.eq,
      Matrix.mul_assoc]
  have hPsymm : witnessRNNP.IsSymm := by
    rw [witnessRNNP_def]; ext (u | ⟨⟩) (v | ⟨⟩) <;> simp [Matrix.one_apply, eq_comm]
  have hQsymm : witnessRNNQ.IsSymm := by
    rw [witnessRNNQ_def]
    exact isSymm_reindexActQC rnnActWitnessEquiv (isSymm_reluQCMatrix 1 0 0 0)
  have hLMI : rnnLiftInMatrix witnessRNNP + witnessRNN.liftMidMatrix witnessRNNQ +
      witnessRNN.liftOutMatrix witnessRNNS ≤ 0 := by
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [rnnLiftInMatrix_def, UnrolledRNN.liftMidMatrix_def, UnrolledRNN.liftOutMatrix_def]
      exact ((isSymm_transpose_mul_mul hPsymm).add (isSymm_transpose_mul_mul hQsymm)).add
        (isSymm_transpose_mul_mul hS)
    · let h0 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inl i)))
      let x1 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inr (0, i))))
      let x2 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inr (1, i))))
      let h1 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inr (0, i)))
      let h2 : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inr (1, i)))
      let t : ℝ := v (Sum.inr ())
      let uIn : RNNInputIdx 2 2 2 → ℝ := fun r ↦ v (Sum.inl (Sum.inl r))
      let Lin : Matrix (RNNInputIdx 2 2 2 ⊕ Unit) (RNNStackedIdx 2 2 2 ⊕ Unit) ℝ :=
        Matrix.fromBlocks (rnnInputSelector (dX := 2) (dH := 2) (T := 2)) 0 0 1
      have hLin : Lin *ᵥ v = Sum.elim uIn (fun _ ↦ t) := by
        dsimp only [Lin]; rw [fromBlocks_unit_mulVec, Matrix.zero_mulVec, add_zero]
        ext (r | ⟨⟩)
        · simp [uIn]
        · rfl
      have hInQ : v ⬝ᵥ rnnLiftInMatrix witnessRNNP *ᵥ v =
          -(h0 0 ^ 2 + h0 1 ^ 2 + x1 0 ^ 2 + x1 1 ^ 2 + x2 0 ^ 2 + x2 1 ^ 2) + t ^ 2 := by
        rw [rnnLiftInMatrix_def, dotProduct_transpose_mul_mul_mulVec]
        change (Lin *ᵥ v) ⬝ᵥ witnessRNNP *ᵥ (Lin *ᵥ v) = _
        rw [hLin, witnessRNNP_def, quadForm_fromBlocks_diag, neg_mulVec, one_mulVec, dotProduct_neg]
        simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
          uIn, h0, x1, x2]
        ring
      let Lmid : Matrix ((RNNHiddenIdx 2 2 ⊕ RNNHiddenIdx 2 2) ⊕ Unit)
          (RNNStackedIdx 2 2 2 ⊕ Unit) ℝ :=
        Matrix.fromBlocks (stackRows witnessRNN.compactA rnnB)
          (stackRows (Matrix.replicateCol Unit witnessRNN.compactBVec) 0) 0 1
      let zPre : RNNHiddenIdx 2 2 → ℝ := fun p ↦
        if p.1 = 0 then x1 p.2 + (1 / 2 : ℝ) * h0 p.2 else x2 p.2 + (1 / 2 : ℝ) * h1 p.2
      let zPost : RNNHiddenIdx 2 2 → ℝ := fun p ↦ v (Sum.inl (Sum.inr p))
      have hLmid0 : Lmid *ᵥ v = Sum.elim (Sum.elim zPre zPost) (fun _ ↦ t) := by
        dsimp only [Lmid]; rw [fromBlocks_unit_mulVec]
        ext ((p | p) | ⟨⟩)
        · rcases p with ⟨k, i⟩
          simp only [Sum.elim_inl, Pi.add_apply, stackRows_mulVec_inl]
          have hb : (Matrix.replicateCol Unit witnessRNN.compactBVec *ᵥ (v ∘ Sum.inr)) (k, i) =
              0 := by
            simp [Matrix.mulVec, dotProduct, witnessRNN_def]
          rw [hb, add_zero]
          fin_cases k <;> fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
              Fin.sum_univ_two, UnrolledRNN.compactA_apply, witnessRNN_def, zPre, x1, x2, h0,
              h1] <;> ring
        · simp [rnnB_mulVec_apply, zPost]
        · rfl
      have hLmid : (Lmid *ᵥ v) ∘
          Equiv.sumCongr (Equiv.sumCongr rnnActWitnessEquiv rnnActWitnessEquiv)
            (Equiv.refl Unit) =
          Sum.elim (Sum.elim (zPre ∘ rnnActWitnessEquiv) (zPost ∘ rnnActWitnessEquiv))
            (fun _ ↦ t) := by
        ext ((a | a) | ⟨⟩) <;> simp [hLmid0]
      have hMidQ : v ⬝ᵥ witnessRNN.liftMidMatrix witnessRNNQ *ᵥ v =
          2 * (h1 0 * (x1 0 + (1 / 2 : ℝ) * h0 0 - h1 0) +
            h1 1 * (x1 1 + (1 / 2 : ℝ) * h0 1 - h1 1) +
            h2 0 * (x2 0 + (1 / 2 : ℝ) * h1 0 - h2 0) +
            h2 1 * (x2 1 + (1 / 2 : ℝ) * h1 1 - h2 1)) := by
        rw [UnrolledRNN.liftMidMatrix_def, dotProduct_transpose_mul_mul_mulVec, witnessRNNQ_def,
          dotProduct_reindexActQC_mulVec, hLmid, quadForm_reluQCMatrix_diag]
        have hsum : (∑ a : Fin 4, (1 : Fin 4 → ℝ) a *
            ((zPre ∘ rnnActWitnessEquiv) a * (zPost ∘ rnnActWitnessEquiv) a -
              (zPost ∘ rnnActWitnessEquiv) a ^ 2)) =
            ∑ p : RNNHiddenIdx 2 2, (zPre p * zPost p - zPost p ^ 2) := by
          simp only [Function.comp_apply, Pi.one_apply, one_mul]
          exact Equiv.sum_comp rnnActWitnessEquiv (fun p ↦ zPre p * zPost p - zPost p ^ 2)
        rw [hsum]
        simp [Fintype.sum_prod_type, Fin.sum_univ_two, zPre, zPost, h1, h2]
        ring
      let Lout : Matrix ((RNNInputIdx 2 2 2 ⊕ Fin 2) ⊕ Unit) (RNNStackedIdx 2 2 2 ⊕ Unit) ℝ :=
        Matrix.fromBlocks
          (stackRows (rnnInputSelector (dX := 2) (dH := 2) (T := 2))
            (witnessRNN.outWeight * rnnHiddenSelector (Fin.last 2)))
          (stackRows 0 (Matrix.replicateCol Unit witnessRNN.outBias)) 0 1
      have hLout : Lout *ᵥ v =
          Sum.elim (Sum.elim uIn ![h2 0 + h2 1, h2 0 - h2 1]) (fun _ ↦ t) := by
        dsimp only [Lout]; rw [fromBlocks_unit_mulVec]
        ext ((r | j) | ⟨⟩)
        · simp [uIn]
        · have hhid : rnnHiddenSelector (Fin.last 2) *ᵥ (v ∘ Sum.inl) = h2 := by
            ext k
            rw [show Fin.last 2 = (1 : Fin 2).succ from rfl, rnnHiddenSelector_succ_mulVec_apply]
            rfl
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, stackRows_mulVec_inr]
          rw [← Matrix.mulVec_mulVec, hhid]
          have hbias : (Matrix.replicateCol Unit witnessRNN.outBias *ᵥ (v ∘ Sum.inr)) j = 0 := by
            simp [Matrix.mulVec, dotProduct, witnessRNN_def]
          rw [hbias, add_zero]
          fin_cases j <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessRNN_def, h2]; ring
        · rfl
      have hOutQ : v ⬝ᵥ witnessRNN.liftOutMatrix witnessRNNS *ᵥ v =
          (1 / 4 : ℝ) * (h2 0 ^ 2 + h2 1 ^ 2) - t ^ 2 := by
        rw [UnrolledRNN.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec]
        change (Lout *ᵥ v) ⬝ᵥ witnessRNNS *ᵥ (Lout *ᵥ v) = _
        rw [hLout, witnessRNNS_def, quadForm_ellipsoidBlock]
        have hEinv : witnessRNNE⁻¹ = (1 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          rw [witnessRNNE_def, inv_smul_one (c := (8 : ℝ)) (by norm_num)]; norm_num
        have hC : witnessRNNC *ᵥ Sum.elim uIn ![h2 0 + h2 1, h2 0 - h2 1] =
            ![h2 0 + h2 1, h2 0 - h2 1] := by
          ext j; fin_cases j <;>
            simp [witnessRNNC_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
              Fin.sum_univ_two]
        rw [hEinv, quadForm_smul_one, hC, dotProduct, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      simp only [add_mulVec, dotProduct_add, hInQ, hMidQ, hOutQ]
      linarith [sq_nonneg (h0 0 - h1 0 / 2), sq_nonneg (h0 1 - h1 1 / 2),
        sq_nonneg (x1 0 - h1 0), sq_nonneg (x1 1 - h1 1),
        sq_nonneg (x2 0 - h2 0), sq_nonneg (x2 1 - h2 1),
        sq_nonneg (h1 0 - h2 0), sq_nonneg (h1 1 - h2 1),
        sq_nonneg (h1 0), sq_nonneg (h1 1),
        sq_nonneg (h2 0), sq_nonneg (h2 1)]
  have hSafe := UnrolledRNN.satisfiesOutputRiskAwareQC_of_lmi witnessRNN hCov.posSemidef
    (by norm_num) (by norm_num) measurable_relu hIn hAct hP hQ hS hLMI
  have hEval : witnessRNN.eval ![2, 0] (fun k ↦ if k = 0 then ![1, 2] else ![0, 1]) =
      ![3, -1] := by
    let xs : Fin 2 → Fin 2 → ℝ := fun k ↦ if k = 0 then ![1, 2] else ![0, 1]
    have hh1 : witnessRNN.hiddenState ![2, 0] xs 1 = ![2, 2] := by
      rw [witnessRNN_def, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
        UnrolledRNN.hiddenState_succ, Fin.castSucc_zero, UnrolledRNN.hiddenState_zero]
      simp only [xs, ↓reduceIte, Matrix.one_mulVec, Matrix.smul_mulVec, add_zero]
      ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        rw [show relu (1 + 1 / 2 * 2) = NeuralNetwork.relu 2 from
            congrArg NeuralNetwork.relu (by norm_num),
          NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        rw [show relu (2 + 1 / 2 * 0) = NeuralNetwork.relu 2 from
            congrArg NeuralNetwork.relu (by norm_num),
          NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
    have hh2 : witnessRNN.hiddenState ![2, 0] xs (Fin.last 2) = ![1, 2] := by
      rw [show Fin.last 2 = (1 : Fin 2).succ from rfl, UnrolledRNN.hiddenState_succ,
        show (1 : Fin 2).castSucc = 1 from rfl, hh1, witnessRNN_def]
      simp only [xs, Fin.reduceEq, ↓reduceIte, Matrix.one_mulVec, Matrix.smul_mulVec, add_zero]
      ext i; revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        rw [show relu (0 + 1 / 2 * 2) = NeuralNetwork.relu 1 from
            congrArg NeuralNetwork.relu (by norm_num),
          NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        rw [show relu (1 + 1 / 2 * 2) = NeuralNetwork.relu 2 from
            congrArg NeuralNetwork.relu (by norm_num),
          NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
    ext j
    change witnessRNN.eval ![2, 0] xs j = ![3, -1] j
    rw [UnrolledRNN.eval_def, hh2, witnessRNN_def]
    fin_cases j <;> simp <;> norm_num
  exact ⟨hCov, hE, hLMI, hSafe, hEval⟩

end RNNWitness

end Papers.arxiv_2509_17413

end
