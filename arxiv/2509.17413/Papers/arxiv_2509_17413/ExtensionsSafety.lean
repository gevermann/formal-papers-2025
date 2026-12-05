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

public import Papers.arxiv_2509_17413.Preliminaries
public import Papers.arxiv_2509_17413.ExtensionsCompact

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section III.I Safety Verification Extensions for ResNets and Unrolled RNNs

Formalizes the Section III.I distributionally robust WC-CVaR safety
certification theorems from Masako Kishida, *"Distributionally Robust Safety Verification of
Neural Networks via Worst-Case CVaR"*, `arXiv:2509.17413v1`, for canonical
`NeuralNetwork.ResNet` (via block-difference lifting) and finite-horizon time-unrolled
`UnrolledRNN` (via block-banded lifting), assuming only measurability of the activation function
and `0 < ε < 1`.

## Main declarations

* `resnetLiftInMatrix`, `ResNet.liftMidMatrix`, `ResNet.liftOutMatrix`: congruence lifting
  matrices for `NeuralNetwork.ResNet`.
* `measurable_resnet_eval`, `ResNet.satisfiesOutputRiskAwareQC_of_lmi`: measurability and
  LMI-based risk-aware safety certification for `NeuralNetwork.ResNet`.
* `rnnLiftInMatrix`, `UnrolledRNN.liftMidMatrix`, `UnrolledRNN.liftOutMatrix`: congruence lifting
  matrices for `UnrolledRNN`.
* `measurable_rnn_eval`, `UnrolledRNN.satisfiesOutputRiskAwareQC_of_lmi`: measurability and
  LMI-based risk-aware safety certification for `UnrolledRNN`.

## Source correspondence

* Residual and recurrent neural network safety extensions (`2025TAC4.tex`).
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2509_17413

/-! ### Residual Neural Network (ResNet) Safety Verification (Section III.I) -/

section ResNetSafety

variable {inDim width outDim depth : ℕ}

/-- Input QC congruence lifting matrix `M_in(P)` for a canonical `NeuralNetwork.ResNet`. -/
def resnetLiftInMatrix (inDim width depth : ℕ)
    (P : Matrix (Fin inDim ⊕ Unit) (Fin inDim ⊕ Unit) ℝ) :
    Matrix (ResNetStackedIdx inDim width depth ⊕ Unit)
      (ResNetStackedIdx inDim width depth ⊕ Unit) ℝ :=
  let L : Matrix (Fin inDim ⊕ Unit) (ResNetStackedIdx inDim width depth ⊕ Unit) ℝ :=
    Matrix.fromBlocks (resnetInSelector inDim width depth) 0 0 1
  Lᵀ * P * L

theorem resnetLiftInMatrix_def (inDim width depth : ℕ)
    (P : Matrix (Fin inDim ⊕ Unit) (Fin inDim ⊕ Unit) ℝ) :
    resnetLiftInMatrix inDim width depth P =
      (Matrix.fromBlocks (resnetInSelector inDim width depth) 0 0 1)ᵀ * P *
        Matrix.fromBlocks (resnetInSelector inDim width depth) 0 0 1 := by
  unfold resnetLiftInMatrix; rfl

/-- Activation QC congruence lifting matrix `M_mid(Q)` for `Φ : NeuralNetwork.ResNet`, using the
block-difference operator `ResNet.compactB Φ`. -/
def ResNet.liftMidMatrix (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    (Q : Matrix ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit)
      ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit) ℝ) :
    Matrix (ResNetStackedIdx inDim width depth ⊕ Unit)
      (ResNetStackedIdx inDim width depth ⊕ Unit) ℝ :=
  let L : Matrix ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit)
      (ResNetStackedIdx inDim width depth ⊕ Unit) ℝ :=
    Matrix.fromBlocks (stackRows (ResNet.compactA Φ) (ResNet.compactB Φ))
      (stackRows (Matrix.replicateCol Unit (ResNet.compactBVec Φ)) 0) 0 1
  Lᵀ * Q * L

theorem ResNet.liftMidMatrix_def (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    (Q : Matrix ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit)
      ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit) ℝ) :
    ResNet.liftMidMatrix Φ Q =
      (Matrix.fromBlocks (stackRows (ResNet.compactA Φ) (ResNet.compactB Φ))
          (stackRows (Matrix.replicateCol Unit (ResNet.compactBVec Φ)) 0) 0 1)ᵀ * Q *
        Matrix.fromBlocks (stackRows (ResNet.compactA Φ) (ResNet.compactB Φ))
          (stackRows (Matrix.replicateCol Unit (ResNet.compactBVec Φ)) 0) 0 1 := by
  unfold ResNet.liftMidMatrix; rfl

/-- Output QC congruence lifting matrix `M_out(S)` for `Φ : NeuralNetwork.ResNet`. -/
def ResNet.liftOutMatrix (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    (S : Matrix ((Fin inDim ⊕ Fin outDim) ⊕ Unit) ((Fin inDim ⊕ Fin outDim) ⊕ Unit) ℝ) :
    Matrix (ResNetStackedIdx inDim width depth ⊕ Unit)
      (ResNetStackedIdx inDim width depth ⊕ Unit) ℝ :=
  let L : Matrix ((Fin inDim ⊕ Fin outDim) ⊕ Unit)
      (ResNetStackedIdx inDim width depth ⊕ Unit) ℝ :=
    Matrix.fromBlocks (stackRows (resnetInSelector inDim width depth)
      (Φ.outputMatrix.transpose * ResNet.lastSelector Φ)) 0 0 1
  Lᵀ * S * L

theorem ResNet.liftOutMatrix_def (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    (S : Matrix ((Fin inDim ⊕ Fin outDim) ⊕ Unit) ((Fin inDim ⊕ Fin outDim) ⊕ Unit) ℝ) :
    ResNet.liftOutMatrix Φ S =
      (Matrix.fromBlocks (stackRows (resnetInSelector inDim width depth)
          (Φ.outputMatrix.transpose * ResNet.lastSelector Φ)) 0 0 1)ᵀ * S *
        Matrix.fromBlocks (stackRows (resnetInSelector inDim width depth)
          (Φ.outputMatrix.transpose * ResNet.lastSelector Φ)) 0 0 1 := by
  unfold ResNet.liftOutMatrix; rfl

private lemma resnet_liftIn_mulVec_augVec (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    (φ : ℝ → ℝ) (x : Fin inDim → ℝ) :
    Matrix.fromBlocks (resnetInSelector inDim width depth) 0 0 1 *ᵥ
      augVec (ResNet.stackedState Φ φ x) = augVec x := by
  rw [fromBlocks_mulVec_augVec]; congr 1; ext i
  simp only [Pi.add_apply, resnetInSelector_mulVec_apply, ResNet.stackedState_inl,
    Matrix.zero_apply, add_zero]

private lemma resnet_liftMid_mulVec_augVec (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    (φ : ℝ → ℝ) (x : Fin inDim → ℝ) :
    Matrix.fromBlocks (stackRows (ResNet.compactA Φ) (ResNet.compactB Φ))
        (stackRows (Matrix.replicateCol Unit (ResNet.compactBVec Φ)) 0) 0 1 *ᵥ
      augVec (ResNet.stackedState Φ φ x) =
      actAugVec φ (ResNet.compactA Φ *ᵥ ResNet.stackedState Φ φ x + ResNet.compactBVec Φ) := by
  rw [fromBlocks_mulVec_augVec]; ext ((p | p) | ⟨⟩)
  · simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inl, stackRows_inl,
      Matrix.replicateCol_apply, actAugVec_inl_inl]
  · simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inr, stackRows_inr,
      Matrix.zero_apply, add_zero, actAugVec_inl_inr]
    exact congrFun (ResNet.compactB_mulVec_stackedState Φ φ x) p
  · simp only [augVec_inr, actAugVec_inr]

private lemma resnet_liftOut_mulVec_augVec (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    (φ : ℝ → ℝ) (x : Fin inDim → ℝ) :
    Matrix.fromBlocks (stackRows (resnetInSelector inDim width depth)
        (Φ.outputMatrix.transpose * ResNet.lastSelector Φ)) 0 0 1 *ᵥ
      augVec (ResNet.stackedState Φ φ x) = outputAugVec x (Φ.eval φ x) := by
  rw [fromBlocks_mulVec_augVec]; ext ((i | j) | ⟨⟩)
  · simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inl, resnetInSelector_mulVec_apply,
      ResNet.stackedState_inl, Matrix.zero_apply, add_zero, outputAugVec_inl_inl]
  · have heval := congrFun (ResNet.eval_eq_compact Φ φ x) j
    rw [mulVec_mulVec] at heval
    simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inr, Matrix.zero_apply, add_zero,
      outputAugVec_inl_inr]
    exact heval.symm
  · simp only [augVec_inr, outputAugVec_inr]

private lemma measurable_resnet_blockState (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    {φ : ℝ → ℝ} (hMeas : Measurable φ) (k : Fin (depth + 1)) :
    Measurable (fun x : Fin inDim → ℝ ↦ ResNet.blockState Φ φ k x) := by
  induction k using Fin.induction with
  | zero =>
    have h0 : (fun x : Fin inDim → ℝ ↦ ResNet.blockState Φ φ 0 x) =
        fun x ↦ Φ.inputMatrix *ᵥ x := funext fun x ↦ ResNet.blockState_zero Φ φ x
    rw [h0, measurable_pi_iff]; intro i; simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)
  | succ j ih =>
    have hstep : (fun x : Fin inDim → ℝ ↦ ResNet.blockState Φ φ j.succ x) =
        fun x i ↦ ResNet.blockState Φ φ j.castSucc x i +
          φ (((Φ.layers j).weight *ᵥ ResNet.blockState Φ φ j.castSucc x +
            (Φ.layers j).bias) i) := by
      ext x i
      rw [congrFun (ResNet.blockState_succ Φ φ j x) i, NeuralNetwork.ResNetLayer.eval_apply]; rfl
    rw [hstep, measurable_pi_iff]; intro i
    have haff : Measurable (fun x : Fin inDim → ℝ ↦
        ((Φ.layers j).weight *ᵥ ResNet.blockState Φ φ j.castSucc x + (Φ.layers j).bias) i) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      refine (Finset.measurable_sum _ fun m _ ↦ ?_).add measurable_const
      exact measurable_const.mul ((measurable_pi_apply m).comp ih)
    exact ((measurable_pi_apply i).comp ih).add (hMeas.comp haff)

/-- Measurability of the realization `Φ.eval φ : (Fin inDim → ℝ) → (Fin outDim → ℝ)` assuming
only measurability of the scalar activation `φ`. -/
theorem measurable_resnet_eval (Φ : NeuralNetwork.ResNet inDim width outDim depth)
    {φ : ℝ → ℝ} (hMeas : Measurable φ) : Measurable (Φ.eval φ) := by
  rw [measurable_pi_iff]; intro j
  have heval : (fun x : Fin inDim → ℝ ↦ Φ.eval φ x j) =
      fun x ↦ (Φ.outputMatrix.transpose *ᵥ ResNet.blockState Φ φ (Fin.last depth) x) j := by
    ext x; rw [NeuralNetwork.ResNet.eval_def, ResNet.blockState_last_eq_evalHidden]
  rw [heval]; simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun m _ ↦
    measurable_const.mul ((measurable_pi_apply m).comp
      (measurable_resnet_blockState Φ hMeas (Fin.last depth)))

/-- **Sufficient Risk-Aware Safety Condition for Canonical ResNets (Section III.I)**:
under `resnetLiftInMatrix inDim width depth P + ResNet.liftMidMatrix Φ Q +`
`ResNet.liftOutMatrix Φ S ≤ 0` for `-P ∈ ℋ_x`, `Q ∈ 𝒬_φ`, and symmetric `S`, the output
`Φ.eval φ` satisfies the output risk-aware QC defined by `S` whenever `0 < ε < 1` and `φ` is
measurable. -/
theorem ResNet.satisfiesOutputRiskAwareQC_of_lmi
    (Φ : NeuralNetwork.ResNet inDim width outDim depth) (φ : ℝ → ℝ)
    {μ : EuclideanSpace ℝ (Fin inDim)} {Cov : Matrix (Fin inDim) (Fin inDim) ℝ}
    (hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hMeas : Measurable φ)
    {ℋ_x : Set (Matrix (Fin inDim ⊕ Unit) (Fin inDim ⊕ Unit) ℝ)}
    {𝒬_φ : Set (Matrix ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit)
      ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit) ℝ)}
    {P : Matrix (Fin inDim ⊕ Unit) (Fin inDim ⊕ Unit) ℝ}
    {Q : Matrix ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit)
      ((ResNetHiddenIdx width depth ⊕ ResNetHiddenIdx width depth) ⊕ Unit) ℝ}
    {S : Matrix ((Fin inDim ⊕ Fin outDim) ⊕ Unit) ((Fin inDim ⊕ Fin outDim) ⊕ Unit) ℝ}
    (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ_x)
    (hAct : SatisfiesActivationQC φ 𝒬_φ) (hP : -P ∈ ℋ_x) (hQ : Q ∈ 𝒬_φ) (hS : S.IsSymm)
    (hLMI : resnetLiftInMatrix inDim width depth P + ResNet.liftMidMatrix Φ Q +
      ResNet.liftOutMatrix Φ S ≤ 0) :
    SatisfiesOutputRiskAwareQC (momentAmbiguitySet μ Cov) ε (Φ.eval φ) S := by
  refine satisfiesOutputRiskAwareQC_of_pointwise_le_augQuadForm_of_lt_one hCov hε₀ hε₁ hP hIn
    (measurable_resnet_eval Φ hMeas) hS fun x ↦ ?_
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hLMI
    (augVec (ResNet.stackedState Φ φ x))
  simp only [add_mulVec, dotProduct_add, resnetLiftInMatrix_def, ResNet.liftMidMatrix_def,
    ResNet.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec, resnet_liftIn_mulVec_augVec,
    resnet_liftMid_mulVec_augVec, resnet_liftOut_mulVec_augVec, ← augQuadForm_def] at hquad
  have hmid : 0 ≤ actAugVec φ
      (ResNet.compactA Φ *ᵥ ResNet.stackedState Φ φ x + ResNet.compactBVec Φ) ⬝ᵥ
        Q *ᵥ actAugVec φ
          (ResNet.compactA Φ *ᵥ ResNet.stackedState Φ φ x + ResNet.compactBVec Φ) :=
    (satisfiesActivationQC_iff.mp hAct Q hQ).2 _
  rw [augQuadForm_neg]; linarith

end ResNetSafety

/-! ### Unrolled Recurrent Neural Network (RNN) Safety Verification (Section III.I) -/

section RNNSafety

variable {T dX dH dY : ℕ}

/-- Input QC congruence lifting matrix `M_in(P)` for a time-unrolled RNN over horizon `T`. -/
def rnnLiftInMatrix (P : Matrix (RNNInputIdx dX dH T ⊕ Unit) (RNNInputIdx dX dH T ⊕ Unit) ℝ) :
    Matrix (RNNStackedIdx dX dH T ⊕ Unit) (RNNStackedIdx dX dH T ⊕ Unit) ℝ :=
  let L : Matrix (RNNInputIdx dX dH T ⊕ Unit) (RNNStackedIdx dX dH T ⊕ Unit) ℝ :=
    Matrix.fromBlocks (rnnInputSelector (dX := dX) (dH := dH) (T := T)) 0 0 1
  Lᵀ * P * L

theorem rnnLiftInMatrix_def
    (P : Matrix (RNNInputIdx dX dH T ⊕ Unit) (RNNInputIdx dX dH T ⊕ Unit) ℝ) :
    rnnLiftInMatrix P =
      (Matrix.fromBlocks (rnnInputSelector (dX := dX) (dH := dH) (T := T)) 0 0 1)ᵀ * P *
        Matrix.fromBlocks (rnnInputSelector (dX := dX) (dH := dH) (T := T)) 0 0 1 := by
  unfold rnnLiftInMatrix; rfl

/-- Activation QC congruence lifting matrix `M_mid(Q)` for `rnn : UnrolledRNN T dX dH dY`. -/
def UnrolledRNN.liftMidMatrix (rnn : UnrolledRNN T dX dH dY)
    (Q : Matrix ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit)
      ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit) ℝ) :
    Matrix (RNNStackedIdx dX dH T ⊕ Unit) (RNNStackedIdx dX dH T ⊕ Unit) ℝ :=
  let L : Matrix ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit)
      (RNNStackedIdx dX dH T ⊕ Unit) ℝ :=
    Matrix.fromBlocks (stackRows rnn.compactA rnnB)
      (stackRows (Matrix.replicateCol Unit rnn.compactBVec) 0) 0 1
  Lᵀ * Q * L

theorem UnrolledRNN.liftMidMatrix_def (rnn : UnrolledRNN T dX dH dY)
    (Q : Matrix ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit)
      ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit) ℝ) :
    rnn.liftMidMatrix Q =
      (Matrix.fromBlocks (stackRows rnn.compactA rnnB)
          (stackRows (Matrix.replicateCol Unit rnn.compactBVec) 0) 0 1)ᵀ * Q *
        Matrix.fromBlocks (stackRows rnn.compactA rnnB)
          (stackRows (Matrix.replicateCol Unit rnn.compactBVec) 0) 0 1 := by
  unfold UnrolledRNN.liftMidMatrix; rfl

/-- Output QC congruence lifting matrix `M_out(S)` for `rnn : UnrolledRNN T dX dH dY`. -/
def UnrolledRNN.liftOutMatrix (rnn : UnrolledRNN T dX dH dY)
    (S : Matrix ((RNNInputIdx dX dH T ⊕ Fin dY) ⊕ Unit)
      ((RNNInputIdx dX dH T ⊕ Fin dY) ⊕ Unit) ℝ) :
    Matrix (RNNStackedIdx dX dH T ⊕ Unit) (RNNStackedIdx dX dH T ⊕ Unit) ℝ :=
  let L : Matrix ((RNNInputIdx dX dH T ⊕ Fin dY) ⊕ Unit) (RNNStackedIdx dX dH T ⊕ Unit) ℝ :=
    Matrix.fromBlocks (stackRows (rnnInputSelector (dX := dX) (dH := dH) (T := T))
        (rnn.outWeight * rnnHiddenSelector (Fin.last T)))
      (stackRows 0 (Matrix.replicateCol Unit rnn.outBias)) 0 1
  Lᵀ * S * L

theorem UnrolledRNN.liftOutMatrix_def (rnn : UnrolledRNN T dX dH dY)
    (S : Matrix ((RNNInputIdx dX dH T ⊕ Fin dY) ⊕ Unit)
      ((RNNInputIdx dX dH T ⊕ Fin dY) ⊕ Unit) ℝ) :
    rnn.liftOutMatrix S =
      (Matrix.fromBlocks (stackRows (rnnInputSelector (dX := dX) (dH := dH) (T := T))
          (rnn.outWeight * rnnHiddenSelector (Fin.last T)))
        (stackRows 0 (Matrix.replicateCol Unit rnn.outBias)) 0 1)ᵀ * S *
      Matrix.fromBlocks (stackRows (rnnInputSelector (dX := dX) (dH := dH) (T := T))
          (rnn.outWeight * rnnHiddenSelector (Fin.last T)))
        (stackRows 0 (Matrix.replicateCol Unit rnn.outBias)) 0 1 := by
  unfold UnrolledRNN.liftOutMatrix; rfl

private def rnnUnpackH0 (u : RNNInputIdx dX dH T → ℝ) : Fin dH → ℝ := fun i ↦ u (Sum.inl i)

private def rnnUnpackXs (u : RNNInputIdx dX dH T → ℝ) : Fin T → Fin dX → ℝ :=
  fun k j ↦ u (Sum.inr (k, j))

private lemma rnn_liftIn_mulVec_augVec (rnn : UnrolledRNN T dX dH dY)
    (u : RNNInputIdx dX dH T → ℝ) :
    Matrix.fromBlocks (rnnInputSelector (dX := dX) (dH := dH) (T := T)) 0 0 1 *ᵥ
      augVec (rnn.stackedState (rnnUnpackH0 u) (rnnUnpackXs u)) = augVec u := by
  rw [fromBlocks_mulVec_augVec]; congr 1; ext r
  rcases r with i | ⟨k, j⟩
  · simp only [Pi.add_apply, rnnInputSelector_mulVec_apply, UnrolledRNN.stackedState_inl_inl,
      Matrix.zero_apply, add_zero, rnnUnpackH0]
  · simp only [Pi.add_apply, rnnInputSelector_mulVec_apply, UnrolledRNN.stackedState_inl_inr,
      Matrix.zero_apply, add_zero, rnnUnpackXs]

private lemma rnn_liftMid_mulVec_augVec (rnn : UnrolledRNN T dX dH dY)
    (u : RNNInputIdx dX dH T → ℝ) :
    Matrix.fromBlocks (stackRows rnn.compactA rnnB)
        (stackRows (Matrix.replicateCol Unit rnn.compactBVec) 0) 0 1 *ᵥ
      augVec (rnn.stackedState (rnnUnpackH0 u) (rnnUnpackXs u)) =
      actAugVec rnn.act
        (rnn.compactA *ᵥ rnn.stackedState (rnnUnpackH0 u) (rnnUnpackXs u) + rnn.compactBVec) := by
  rw [fromBlocks_mulVec_augVec]; ext ((p | p) | ⟨⟩)
  · simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inl, stackRows_inl,
      Matrix.replicateCol_apply, actAugVec_inl_inl]
  · simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inr, stackRows_inr,
      Matrix.zero_apply, add_zero, actAugVec_inl_inr]
    exact congrFun (rnn.compactB_mulVec_stackedState (rnnUnpackH0 u) (rnnUnpackXs u)) p
  · simp only [augVec_inr, actAugVec_inr]

private lemma rnn_liftOut_mulVec_augVec (rnn : UnrolledRNN T dX dH dY)
    (u : RNNInputIdx dX dH T → ℝ) :
    Matrix.fromBlocks (stackRows (rnnInputSelector (dX := dX) (dH := dH) (T := T))
          (rnn.outWeight * rnnHiddenSelector (Fin.last T)))
        (stackRows 0 (Matrix.replicateCol Unit rnn.outBias)) 0 1 *ᵥ
      augVec (rnn.stackedState (rnnUnpackH0 u) (rnnUnpackXs u)) =
      outputAugVec u (rnn.eval (rnnUnpackH0 u) (rnnUnpackXs u)) := by
  rw [fromBlocks_mulVec_augVec]; ext ((r | j) | ⟨⟩)
  · rcases r with i | ⟨k, l⟩
    · simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inl, rnnInputSelector_mulVec_apply,
        UnrolledRNN.stackedState_inl_inl, stackRows_inl, Matrix.zero_apply, add_zero,
        outputAugVec_inl_inl, rnnUnpackH0]
    · simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inl, rnnInputSelector_mulVec_apply,
        UnrolledRNN.stackedState_inl_inr, stackRows_inl, Matrix.zero_apply, add_zero,
        outputAugVec_inl_inl, rnnUnpackXs]
  · have heval := congrFun (rnn.eval_eq_compact (rnnUnpackH0 u) (rnnUnpackXs u)) j
    rw [mulVec_mulVec] at heval
    simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inr, stackRows_inr,
      Matrix.replicateCol_apply, outputAugVec_inl_inr]
    exact heval.symm
  · simp only [augVec_inr, outputAugVec_inr]

private lemma measurable_rnn_hiddenState (rnn : UnrolledRNN T dX dH dY)
    (hMeas : Measurable rnn.act) (k : Fin (T + 1)) :
    Measurable (fun u : RNNInputIdx dX dH T → ℝ ↦
      rnn.hiddenState (rnnUnpackH0 u) (rnnUnpackXs u) k) := by
  induction k using Fin.induction with
  | zero =>
    have h0 : (fun u : RNNInputIdx dX dH T → ℝ ↦
        rnn.hiddenState (rnnUnpackH0 u) (rnnUnpackXs u) 0) = rnnUnpackH0 :=
      funext fun u ↦ rnn.hiddenState_zero _ _
    rw [h0, measurable_pi_iff]; intro i; exact measurable_pi_apply (Sum.inl i)
  | succ j ih =>
    have hstep : (fun u : RNNInputIdx dX dH T → ℝ ↦
        rnn.hiddenState (rnnUnpackH0 u) (rnnUnpackXs u) j.succ) =
        fun u i ↦ rnn.act ((rnn.inputWeight *ᵥ rnnUnpackXs u j +
          rnn.hiddenWeight *ᵥ rnn.hiddenState (rnnUnpackH0 u) (rnnUnpackXs u) j.castSucc +
          rnn.bias) i) := funext fun u ↦ rnn.hiddenState_succ _ _ j
    rw [hstep, measurable_pi_iff]; intro i
    have haff : Measurable (fun u : RNNInputIdx dX dH T → ℝ ↦
        (rnn.inputWeight *ᵥ rnnUnpackXs u j +
          rnn.hiddenWeight *ᵥ rnn.hiddenState (rnnUnpackH0 u) (rnnUnpackXs u) j.castSucc +
          rnn.bias) i) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      refine ((Finset.measurable_sum _ fun l _ ↦ ?_).add
        (Finset.measurable_sum _ fun m _ ↦ ?_)).add measurable_const
      · exact measurable_const.mul (measurable_pi_apply (Sum.inr (j, l)))
      · exact measurable_const.mul ((measurable_pi_apply m).comp ih)
    exact hMeas.comp haff

/-- Measurability of the unrolled RNN input-to-output realization assuming only measurability of
`rnn.act`. -/
theorem measurable_rnn_eval (rnn : UnrolledRNN T dX dH dY) (hMeas : Measurable rnn.act) :
    Measurable (fun u : RNNInputIdx dX dH T → ℝ ↦
      rnn.eval (fun i ↦ u (Sum.inl i)) (fun k j ↦ u (Sum.inr (k, j)))) := by
  change Measurable (fun u : RNNInputIdx dX dH T → ℝ ↦
    rnn.eval (rnnUnpackH0 u) (rnnUnpackXs u))
  rw [measurable_pi_iff]; intro j
  have hdef : ∀ u : RNNInputIdx dX dH T → ℝ,
      rnn.eval (rnnUnpackH0 u) (rnnUnpackXs u) j =
        (rnn.outWeight *ᵥ rnn.hiddenState (rnnUnpackH0 u) (rnnUnpackXs u) (Fin.last T) +
          rnn.outBias) j := fun u ↦ congrFun (rnn.eval_def _ _) j
  simp_rw [hdef, Pi.add_apply, Matrix.mulVec, dotProduct]
  refine (Finset.measurable_sum _ fun m _ ↦ ?_).add measurable_const
  exact measurable_const.mul ((measurable_pi_apply m).comp
    (measurable_rnn_hiddenState rnn hMeas (Fin.last T)))

/-- **Sufficient Risk-Aware Safety Condition for Finite-Horizon Unrolled RNNs (Section III.I)**:
under `rnnLiftInMatrix P + rnn.liftMidMatrix Q + rnn.liftOutMatrix S ≤ 0` for `-P ∈ ℋ_u`,
`Q ∈ 𝒬_φ`, and symmetric `S`, the unrolled RNN input-to-output map satisfies the output
risk-aware QC defined by `S` whenever `0 < ε < 1` and `rnn.act` is measurable. -/
theorem UnrolledRNN.satisfiesOutputRiskAwareQC_of_lmi (rnn : UnrolledRNN T dX dH dY)
    {μ : EuclideanSpace ℝ (RNNInputIdx dX dH T)}
    {Cov : Matrix (RNNInputIdx dX dH T) (RNNInputIdx dX dH T) ℝ}
    (hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hMeas : Measurable rnn.act)
    {ℋ_u : Set (Matrix (RNNInputIdx dX dH T ⊕ Unit) (RNNInputIdx dX dH T ⊕ Unit) ℝ)}
    {𝒬_φ : Set (Matrix ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit)
      ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit) ℝ)}
    {P : Matrix (RNNInputIdx dX dH T ⊕ Unit) (RNNInputIdx dX dH T ⊕ Unit) ℝ}
    {Q : Matrix ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit)
      ((RNNHiddenIdx dH T ⊕ RNNHiddenIdx dH T) ⊕ Unit) ℝ}
    {S : Matrix ((RNNInputIdx dX dH T ⊕ Fin dY) ⊕ Unit)
      ((RNNInputIdx dX dH T ⊕ Fin dY) ⊕ Unit) ℝ}
    (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ_u)
    (hAct : SatisfiesActivationQC rnn.act 𝒬_φ) (hP : -P ∈ ℋ_u) (hQ : Q ∈ 𝒬_φ) (hS : S.IsSymm)
    (hLMI : rnnLiftInMatrix P + rnn.liftMidMatrix Q + rnn.liftOutMatrix S ≤ 0) :
    SatisfiesOutputRiskAwareQC (momentAmbiguitySet μ Cov) ε
      (fun u : RNNInputIdx dX dH T → ℝ ↦
        rnn.eval (fun i ↦ u (Sum.inl i)) (fun k j ↦ u (Sum.inr (k, j)))) S := by
  have hFunEq : (fun u : RNNInputIdx dX dH T → ℝ ↦
      rnn.eval (fun i ↦ u (Sum.inl i)) (fun k j ↦ u (Sum.inr (k, j)))) =
      fun u : RNNInputIdx dX dH T → ℝ ↦ rnn.eval (rnnUnpackH0 u) (rnnUnpackXs u) := rfl
  have hMeas' : Measurable (fun u : RNNInputIdx dX dH T → ℝ ↦
      rnn.eval (rnnUnpackH0 u) (rnnUnpackXs u)) := hFunEq ▸ measurable_rnn_eval rnn hMeas
  rw [hFunEq]
  refine satisfiesOutputRiskAwareQC_of_pointwise_le_augQuadForm_of_lt_one hCov hε₀ hε₁ hP hIn
    hMeas' hS fun u ↦ ?_
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hLMI
    (augVec (rnn.stackedState (rnnUnpackH0 u) (rnnUnpackXs u)))
  simp only [add_mulVec, dotProduct_add, rnnLiftInMatrix_def, UnrolledRNN.liftMidMatrix_def,
    UnrolledRNN.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec, rnn_liftIn_mulVec_augVec,
    rnn_liftMid_mulVec_augVec, rnn_liftOut_mulVec_augVec, ← augQuadForm_def] at hquad
  have hmid : 0 ≤ actAugVec rnn.act
      (rnn.compactA *ᵥ rnn.stackedState (rnnUnpackH0 u) (rnnUnpackXs u) + rnn.compactBVec) ⬝ᵥ
        Q *ᵥ actAugVec rnn.act
          (rnn.compactA *ᵥ rnn.stackedState (rnnUnpackH0 u) (rnnUnpackXs u) + rnn.compactBVec) :=
    (satisfiesActivationQC_iff.mp hAct Q hQ).2 _
  rw [augQuadForm_neg]; linarith

end RNNSafety

end Papers.arxiv_2509_17413

end
