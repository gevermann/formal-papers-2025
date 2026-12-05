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
public import Papers.arxiv_2509_17413.FeedForwardCompact

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feed-Forward Neural Network Risk-Aware Safety and Ellipsoidal Safe Sets

Formalizes Section III.F (`Theorem III.1`, `\eqref{eq:sum}`),
Appendix B, and Section III.G (`\eqref{eq:y}`, `\eqref{eq:ell}`) on canonical
`NeuralNetwork.ANN` for Masako Kishida, *"Distributionally Robust Safety Verification of Neural
Networks via Worst-Case CVaR"*, `arXiv:2509.17413v1`.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2509_17413

/-! ### Helper Selectors -/

section Helpers

/-- Input selector matrix `E^0` reindexed to `Fin Φ.inDim` rows via `Φ.dimAt_zero`. -/
def annInSelector (Φ : NeuralNetwork.ANN) : Matrix (Fin Φ.inDim) (ANNStackedIdx Φ) ℝ :=
  Matrix.of fun i p ↦ annSelectorE Φ ⟨0, Φ.length_pos⟩ (i.cast Φ.dimAt_zero.symm) p

theorem annInSelector_def (Φ : NeuralNetwork.ANN) :
    annInSelector Φ =
      Matrix.of fun i p ↦ annSelectorE Φ ⟨0, Φ.length_pos⟩ (i.cast Φ.dimAt_zero.symm) p := by
  unfold annInSelector; rfl

@[simp]
theorem annInSelector_apply (Φ : NeuralNetwork.ANN) (i : Fin Φ.inDim) (p : ANNStackedIdx Φ) :
    annInSelector Φ i p = annSelectorE Φ ⟨0, Φ.length_pos⟩ (i.cast Φ.dimAt_zero.symm) p := by
  unfold annInSelector; rfl

/-- Applying `annInSelector Φ` to `ANN.stackedState Φ φ x` recovers `x : Fin Φ.inDim → ℝ`. -/
@[simp]
theorem ANN.inSelector_mulVec_stackedState (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    annInSelector Φ *ᵥ ANN.stackedState Φ φ x = x := by
  ext i
  have h := congrFun (ANN.selectorE_zero_mulVec_stackedState Φ φ x) (i.cast Φ.dimAt_zero.symm)
  simp only [Matrix.mulVec, dotProduct, NeuralNetwork.castVec_apply, Fin.cast_cast,
    Fin.cast_eq_self] at h
  exact h

/-- Output weight matrix `W^ℓ` reindexed to `Fin Φ.outDim` rows. -/
def annOutWeight (Φ : NeuralNetwork.ANN) :
    Matrix (Fin Φ.outDim) (Fin (Φ.dimAt Φ.hiddenLength)) ℝ :=
  Matrix.of fun i j ↦ (Φ.layerAt Φ.hiddenLength).weight
    (i.cast ((congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length)).trans Φ.dimAt_length).symm) j

theorem annOutWeight_def (Φ : NeuralNetwork.ANN) :
    annOutWeight Φ = Matrix.of fun i j ↦ (Φ.layerAt Φ.hiddenLength).weight
      (i.cast ((congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length)).trans Φ.dimAt_length).symm)
      j := by
  unfold annOutWeight; rfl

@[simp]
theorem annOutWeight_apply (Φ : NeuralNetwork.ANN)
    (i : Fin Φ.outDim) (j : Fin (Φ.dimAt Φ.hiddenLength)) :
    annOutWeight Φ i j = (Φ.layerAt Φ.hiddenLength).weight
      (i.cast ((congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length)).trans Φ.dimAt_length).symm)
      j := by
  unfold annOutWeight; rfl

/-- Output bias vector `b^ℓ` reindexed to `Fin Φ.outDim` entries. -/
def annOutBias (Φ : NeuralNetwork.ANN) : Fin Φ.outDim → ℝ :=
  fun i ↦ (Φ.layerAt Φ.hiddenLength).bias
    (i.cast ((congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length)).trans Φ.dimAt_length).symm)

theorem annOutBias_def (Φ : NeuralNetwork.ANN) :
    annOutBias Φ = fun i ↦ (Φ.layerAt Φ.hiddenLength).bias
      (i.cast ((congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length)).trans
        Φ.dimAt_length).symm) := by
  unfold annOutBias; rfl

@[simp]
theorem annOutBias_apply (Φ : NeuralNetwork.ANN) (i : Fin Φ.outDim) :
    annOutBias Φ i = (Φ.layerAt Φ.hiddenLength).bias
      (i.cast ((congrArg Φ.dimAt (Nat.sub_add_cancel Φ.one_le_length)).trans
        Φ.dimAt_length).symm) := by
  unfold annOutBias; rfl

/-- Terminal affine output identity `W^ℓ (E^ℓ x) + b^ℓ = Φ.realize φ x` in `Fin Φ.outDim → ℝ`. -/
theorem ANN.outWeight_mulVec_selectorE_add_bias (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    annOutWeight Φ *ᵥ
        (annSelectorE Φ ⟨Φ.hiddenLength, Nat.sub_lt Φ.length_pos Nat.zero_lt_one⟩ *ᵥ
          ANN.stackedState Φ φ x) + annOutBias Φ = Φ.realize φ x := by
  ext i
  have h := congrFun (ANN.realize_eq_compact Φ φ x) (i.cast Φ.dimAt_length.symm)
  simp only [NeuralNetwork.castVec_apply, Fin.cast_cast, Fin.cast_eq_self] at h
  refine Eq.trans ?_ h.symm
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, annOutWeight_apply, annOutBias_apply]
  rfl

end Helpers

/-! ### Section III.F and Appendix B: Congruence Lifting and Theorem III.1 -/

section FeedForwardSafety

/-- Input QC congruence lifting matrix `M_in(P)` (`Theorem III.1`, `\eqref{eq:sum}`). -/
def ANN.liftInMatrix (Φ : NeuralNetwork.ANN)
    (P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ) :
    Matrix (ANNStackedIdx Φ ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
  let L : Matrix (Fin Φ.inDim ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
    Matrix.fromBlocks (annInSelector Φ) 0 0 1
  Lᵀ * P * L

theorem ANN.liftInMatrix_def (Φ : NeuralNetwork.ANN)
    (P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ) :
    ANN.liftInMatrix Φ P =
      (Matrix.fromBlocks (annInSelector Φ) 0 0 1 :
          Matrix (Fin Φ.inDim ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ)ᵀ * P *
        (Matrix.fromBlocks (annInSelector Φ) 0 0 1 :
          Matrix (Fin Φ.inDim ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ) := by
  unfold ANN.liftInMatrix; rfl

private lemma ann_liftIn_mulVec_augVec (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    (Matrix.fromBlocks (annInSelector Φ) 0 0 1 :
        Matrix (Fin Φ.inDim ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ) *ᵥ
      augVec (ANN.stackedState Φ φ x) = augVec x := by
  rw [fromBlocks_mulVec_augVec]
  congr 1; ext i; simp

/-- Lifted input quadratic-form identity `[x̄ᵀ  1] M_in(P) [x̄ᵀ  1]ᵀ = [xᵀ  1] P [xᵀ  1]ᵀ`. -/
theorem ANN.liftedState_quadForm_liftInMatrix (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ) (x : Fin Φ.inDim → ℝ) :
    augVec (ANN.stackedState Φ φ x) ⬝ᵥ
        ANN.liftInMatrix Φ P *ᵥ augVec (ANN.stackedState Φ φ x) =
      augQuadForm P x := by
  rw [ANN.liftInMatrix_def, dotProduct_transpose_mul_mul_mulVec, ann_liftIn_mulVec_augVec,
    augQuadForm_def]

/-- Activation QC congruence lifting matrix `M_mid(Q)` (`Theorem III.1`, `\eqref{eq:sum}`). -/
def ANN.liftMidMatrix (Φ : NeuralNetwork.ANN)
    (Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ) :
    Matrix (ANNStackedIdx Φ ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
  let L : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
    Matrix.fromBlocks (stackRows (ANN.compactA Φ) (annCompactB Φ))
      (stackRows (Matrix.replicateCol Unit (ANN.compactBVec Φ)) 0) 0 1
  Lᵀ * Q * L

theorem ANN.liftMidMatrix_def (Φ : NeuralNetwork.ANN)
    (Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ) :
    ANN.liftMidMatrix Φ Q =
      (Matrix.fromBlocks (stackRows (ANN.compactA Φ) (annCompactB Φ))
          (stackRows (Matrix.replicateCol Unit (ANN.compactBVec Φ)) 0) 0 1)ᵀ * Q *
        Matrix.fromBlocks (stackRows (ANN.compactA Φ) (annCompactB Φ))
          (stackRows (Matrix.replicateCol Unit (ANN.compactBVec Φ)) 0) 0 1 := by
  unfold ANN.liftMidMatrix; rfl

private lemma ann_liftMid_mulVec_augVec (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    Matrix.fromBlocks (stackRows (ANN.compactA Φ) (annCompactB Φ))
        (stackRows (Matrix.replicateCol Unit (ANN.compactBVec Φ)) 0) 0 1 *ᵥ
      augVec (ANN.stackedState Φ φ x) =
      actAugVec φ (ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x + ANN.compactBVec Φ) := by
  rw [fromBlocks_mulVec_augVec]
  ext ((p | p) | ⟨⟩)
  · simp
  · have hB := congrFun (ANN.compactB_mulVec_stackedState Φ φ x) p
    simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inr, stackRows_inr,
      Matrix.zero_apply, add_zero, actAugVec_inl_inr] at hB ⊢
    exact hB
  · simp

/-- Lifted activation quadratic-form identity
`[x̄ᵀ  1] M_mid(Q) [x̄ᵀ  1]ᵀ = [zᵀ  φ(z)ᵀ  1] Q [zᵀ  φ(z)ᵀ  1]ᵀ` for `z = A x̄ + b`. -/
theorem ANN.liftedState_quadForm_liftMidMatrix (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ)
    (x : Fin Φ.inDim → ℝ) :
    augVec (ANN.stackedState Φ φ x) ⬝ᵥ
        ANN.liftMidMatrix Φ Q *ᵥ augVec (ANN.stackedState Φ φ x) =
      actAugVec φ (ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x + ANN.compactBVec Φ) ⬝ᵥ
        Q *ᵥ actAugVec φ (ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x + ANN.compactBVec Φ) := by
  rw [ANN.liftMidMatrix_def, dotProduct_transpose_mul_mul_mulVec, ann_liftMid_mulVec_augVec]

/-- Output safety QC congruence lifting matrix `M_out(S)` (`Theorem III.1`, `\eqref{eq:sum}`). -/
def ANN.liftOutMatrix (Φ : NeuralNetwork.ANN)
    (S : Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit)
      ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) ℝ) :
    Matrix (ANNStackedIdx Φ ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
  let Eℓ := annSelectorE Φ ⟨Φ.hiddenLength, Nat.sub_lt Φ.length_pos Nat.zero_lt_one⟩
  let L : Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ :=
    Matrix.fromBlocks
      (stackRows (annInSelector Φ) (annOutWeight Φ * Eℓ))
      (stackRows 0 (Matrix.replicateCol Unit (annOutBias Φ))) 0 1
  Lᵀ * S * L

theorem ANN.liftOutMatrix_def (Φ : NeuralNetwork.ANN)
    (S : Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit)
      ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) ℝ) :
    ANN.liftOutMatrix Φ S =
      (Matrix.fromBlocks
          (stackRows (annInSelector Φ)
            (annOutWeight Φ *
              annSelectorE Φ ⟨Φ.hiddenLength, Nat.sub_lt Φ.length_pos Nat.zero_lt_one⟩))
          (stackRows 0 (Matrix.replicateCol Unit (annOutBias Φ))) 0 1 :
          Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ)ᵀ *
        S *
        (Matrix.fromBlocks
          (stackRows (annInSelector Φ)
            (annOutWeight Φ *
              annSelectorE Φ ⟨Φ.hiddenLength, Nat.sub_lt Φ.length_pos Nat.zero_lt_one⟩))
          (stackRows 0 (Matrix.replicateCol Unit (annOutBias Φ))) 0 1 :
          Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ) := by
  unfold ANN.liftOutMatrix; rfl

private lemma ann_liftOut_mulVec_augVec (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) :
    (Matrix.fromBlocks
        (stackRows (annInSelector Φ)
          (annOutWeight Φ *
            annSelectorE Φ ⟨Φ.hiddenLength, Nat.sub_lt Φ.length_pos Nat.zero_lt_one⟩))
        (stackRows 0 (Matrix.replicateCol Unit (annOutBias Φ))) 0 1 :
        Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) (ANNStackedIdx Φ ⊕ Unit) ℝ) *ᵥ
      augVec (ANN.stackedState Φ φ x) =
      outputAugVec x (Φ.realize φ x) := by
  rw [fromBlocks_mulVec_augVec]
  ext ((i | j) | ⟨⟩)
  · simp
  · have hout := congrFun (ANN.outWeight_mulVec_selectorE_add_bias Φ φ x) j
    rw [mulVec_mulVec] at hout
    simp only [augVec_inl, Pi.add_apply, stackRows_mulVec_inr, stackRows_inr,
      Matrix.replicateCol_apply, outputAugVec_inl_inr] at hout ⊢
    exact hout
  · simp

/-- Lifted output quadratic-form identity
`[x̄ᵀ  1] M_out(S) [x̄ᵀ  1]ᵀ = [xᵀ  f(x)ᵀ  1] S [xᵀ  f(x)ᵀ  1]ᵀ`. -/
theorem ANN.liftedState_quadForm_liftOutMatrix (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    (S : Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit)
      ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) ℝ)
    (x : Fin Φ.inDim → ℝ) :
    augVec (ANN.stackedState Φ φ x) ⬝ᵥ
        ANN.liftOutMatrix Φ S *ᵥ augVec (ANN.stackedState Φ φ x) =
      outputAugVec x (Φ.realize φ x) ⬝ᵥ S *ᵥ outputAugVec x (Φ.realize φ x) := by
  rw [ANN.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec, ann_liftOut_mulVec_augVec]

private lemma measurable_chain_realize {m n : ℕ} (c : NeuralNetwork.ANNChain m n)
    {φ : ℝ → ℝ} (hMeas : Measurable φ) :
    Measurable (c.realize φ) := by
  induction c with
  | single L => exact L.continuous_eval.measurable
  | cons head tail ih =>
    refine ih.comp ?_
    rw [measurable_pi_iff]; intro i
    exact hMeas.comp ((measurable_pi_apply i).comp head.continuous_eval.measurable)

private lemma measurable_ann_realize (Φ : NeuralNetwork.ANN) {φ : ℝ → ℝ} (hMeas : Measurable φ) :
    Measurable (Φ.realize φ) :=
  measurable_chain_realize Φ.chain hMeas

/-- **Theorem III.1 (Sufficient Risk-Aware Safety Condition)**: if
`M_in(P) + M_mid(Q) + M_out(S) ≤ 0` for some `-P ∈ ℋ_x`, `Q ∈ 𝒬_φ`, and symmetric `S`, where
`𝒫 = momentAmbiguitySet μ Cov` satisfies `ℋ_x` and `φ` satisfies `𝒬_φ`, then `Φ.realize φ`
satisfies the output risk-aware QC defined by `S` (`\label{thm:sufficient}`, `\eqref{eq:sum}`). -/
theorem ANN.satisfiesOutputRiskAwareQC_of_lmi (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    {μ : EuclideanSpace ℝ (Fin Φ.inDim)} {Cov : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ}
    (hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hMeas : Measurable φ)
    {ℋ_x : Set (Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)}
    {𝒬_φ : Set (Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ)}
    {P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ}
    {Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ}
    {S : Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit)
      ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) ℝ}
    (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ_x)
    (hAct : SatisfiesActivationQC φ 𝒬_φ)
    (hP : -P ∈ ℋ_x) (hQ : Q ∈ 𝒬_φ) (hS : S.IsSymm)
    (hLMI : ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ Q + ANN.liftOutMatrix Φ S ≤ 0) :
    SatisfiesOutputRiskAwareQC (momentAmbiguitySet μ Cov) ε (Φ.realize φ) S := by
  refine satisfiesOutputRiskAwareQC_of_pointwise_le_augQuadForm_of_lt_one
    hCov hε₀ hε₁ hP hIn (measurable_ann_realize Φ hMeas) hS fun x ↦ ?_
  have hquad := Matrix.dotProduct_mulVec_nonpos_of_le_zero hLMI (augVec (ANN.stackedState Φ φ x))
  simp only [add_mulVec, dotProduct_add, ANN.liftedState_quadForm_liftInMatrix,
    ANN.liftedState_quadForm_liftMidMatrix, ANN.liftedState_quadForm_liftOutMatrix] at hquad
  have hmid : 0 ≤
      actAugVec φ (ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x + ANN.compactBVec Φ) ⬝ᵥ
        Q *ᵥ actAugVec φ (ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x + ANN.compactBVec Φ) :=
    ((satisfiesActivationQC_iff.mp hAct) Q hQ).2 _
  rw [augQuadForm_neg]; linarith

end FeedForwardSafety

/-! ### Section III.G: Minimum-Volume Ellipsoidal Safe Set -/

section EllipsoidalSafeSet

/-- Output risk-aware QC specification matrix
`S(E) = diag(Cᵀ E⁻¹ C, -1)` encoding `yᵀ E⁻¹ y - 1 ≤ 0` for `y = C [xᵀ  f(x)ᵀ]ᵀ`
(`\eqref{eq:y}`, `\eqref{eq:ell}`). -/
def ellipsoidSpecMatrix {n m m_y : ℕ}
    (C : Matrix (Fin m_y) (Fin n ⊕ Fin m) ℝ) (E : Matrix (Fin m_y) (Fin m_y) ℝ) :
    Matrix ((Fin n ⊕ Fin m) ⊕ Unit) ((Fin n ⊕ Fin m) ⊕ Unit) ℝ :=
  Matrix.fromBlocks (Cᵀ * E⁻¹ * C) 0 0 (-1)

theorem ellipsoidSpecMatrix_def {n m m_y : ℕ}
    (C : Matrix (Fin m_y) (Fin n ⊕ Fin m) ℝ) (E : Matrix (Fin m_y) (Fin m_y) ℝ) :
    ellipsoidSpecMatrix C E = Matrix.fromBlocks (Cᵀ * E⁻¹ * C) 0 0 (-1) := by
  unfold ellipsoidSpecMatrix; rfl

/-- Symmetry of `ellipsoidSpecMatrix C E` whenever `E` is positive definite. -/
theorem isSymm_ellipsoidSpecMatrix {n m m_y : ℕ}
    (C : Matrix (Fin m_y) (Fin n ⊕ Fin m) ℝ) {E : Matrix (Fin m_y) (Fin m_y) ℝ}
    (hE : E.PosDef) :
    (ellipsoidSpecMatrix C E).IsSymm := by
  have hEinv : (E⁻¹).IsSymm := hE.isHermitian.isSymm.inv
  rw [ellipsoidSpecMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_zero, Matrix.transpose_neg, Matrix.transpose_one,
    Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hEinv.eq, Matrix.mul_assoc]

/-- Exact quadratic-form identity
`[xᵀ  f(x)ᵀ  1] S(E) [xᵀ  f(x)ᵀ  1]ᵀ = (C [xᵀ  f(x)ᵀ]ᵀ)ᵀ E⁻¹ (C [xᵀ  f(x)ᵀ]ᵀ) - 1`. -/
theorem quadForm_ellipsoidSpecMatrix {n m m_y : ℕ}
    (C : Matrix (Fin m_y) (Fin n ⊕ Fin m) ℝ) (E : Matrix (Fin m_y) (Fin m_y) ℝ)
    (x : Fin n → ℝ) (fx : Fin m → ℝ) :
    outputAugVec x fx ⬝ᵥ ellipsoidSpecMatrix C E *ᵥ outputAugVec x fx =
      (C *ᵥ Sum.elim x fx) ⬝ᵥ E⁻¹ *ᵥ (C *ᵥ Sum.elim x fx) - 1 := by
  rw [ellipsoidSpecMatrix_def]
  have hsplit : outputAugVec x fx ⬝ᵥ Matrix.fromBlocks (Cᵀ * E⁻¹ * C) 0 0 (-1) *ᵥ
      outputAugVec x fx =
      Sum.elim x fx ⬝ᵥ (Cᵀ * E⁻¹ * C) *ᵥ Sum.elim x fx +
        (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (-1 : Matrix Unit Unit ℝ) *ᵥ (fun _ : Unit ↦ (1 : ℝ)) := by
    simp only [outputAugVec_def, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
  rw [hsplit, dotProduct_transpose_mul_mul_mulVec]
  simp only [dotProduct, mulVec, Fintype.sum_unique, Matrix.neg_apply, Matrix.one_apply_eq,
    mul_neg, mul_one]
  ring

/-- Equivalence between `[xᵀ  f(x)ᵀ  1] S(E) [xᵀ  f(x)ᵀ  1]ᵀ ≤ 0` and membership of
`y = C [xᵀ  f(x)ᵀ]ᵀ` in the origin-centered `Matrix.quadraticEllipsoid 0 E` (`\eqref{eq:y}`). -/
theorem ellipsoidSpecMatrix_quadForm_le_zero_iff_mem_quadraticEllipsoid {n m m_y : ℕ}
    (C : Matrix (Fin m_y) (Fin n ⊕ Fin m) ℝ) (E : Matrix (Fin m_y) (Fin m_y) ℝ)
    (x : Fin n → ℝ) (fx : Fin m → ℝ) :
    outputAugVec x fx ⬝ᵥ ellipsoidSpecMatrix C E *ᵥ outputAugVec x fx ≤ 0 ↔
      WithLp.toLp 2 (C *ᵥ Sum.elim x fx) ∈
        Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin m_y)) E := by
  rw [quadForm_ellipsoidSpecMatrix, Matrix.mem_quadraticEllipsoid_iff_dotProduct, sub_zero,
    WithLp.ofLp_toLp, sub_nonpos]

/-- **Ellipsoidal Safe-Set Certification** (`\eqref{eq:ell}`): if `E ≻ 0` and
`M_in(P) + M_mid(Q) + M_out(S(E)) ≤ 0` for `-P ∈ ℋ_x` and `Q ∈ 𝒬_φ`, then
`WC-CVaR_{𝒫(μ, Cov), ε}(yᵀ E⁻¹ y - 1) ≤ 0` where `y = C [xᵀ  (Φ.realize φ x)ᵀ]ᵀ`. -/
theorem ANN.ellipsoidSafeSet_of_lmi {m_y : ℕ}
    (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    {μ : EuclideanSpace ℝ (Fin Φ.inDim)} {Cov : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ}
    (hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hMeas : Measurable φ)
    {ℋ_x : Set (Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)}
    {𝒬_φ : Set (Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ)}
    {P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ}
    {Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ}
    (C : Matrix (Fin m_y) (Fin Φ.inDim ⊕ Fin Φ.outDim) ℝ)
    {E : Matrix (Fin m_y) (Fin m_y) ℝ}
    (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ_x)
    (hAct : SatisfiesActivationQC φ 𝒬_φ)
    (hP : -P ∈ ℋ_x) (hQ : Q ∈ 𝒬_φ) (hE : E.PosDef)
    (hLMI : ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ Q +
      ANN.liftOutMatrix Φ (ellipsoidSpecMatrix C E) ≤ 0) :
    wcCvar (momentAmbiguitySet μ Cov) ε
      (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ⬝ᵥ E⁻¹ *ᵥ
          (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) - 1) ≤ 0 := by
  have hOut := satisfiesOutputRiskAwareQC_iff.mp
    (ANN.satisfiesOutputRiskAwareQC_of_lmi Φ φ hCov hε₀ hε₁ hMeas
      hIn hAct hP hQ (isSymm_ellipsoidSpecMatrix C hE) hLMI)
  have hEq : (fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
      outputAugVec x.ofLp (Φ.realize φ x.ofLp) ⬝ᵥ
        ellipsoidSpecMatrix C E *ᵥ outputAugVec x.ofLp (Φ.realize φ x.ofLp)) =
      fun x : EuclideanSpace ℝ (Fin Φ.inDim) ↦
        (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ⬝ᵥ E⁻¹ *ᵥ
          (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) - 1 := by
    ext x; exact quadForm_ellipsoidSpecMatrix C E x.ofLp (Φ.realize φ x.ofLp)
  rw [← hEq]
  exact hOut.2

/-- Convexity of the ellipsoidal LMI feasible set in `(Λ, Q) = (E⁻¹, Q)` (`\eqref{eq:ell}`). -/
theorem ANN.convex_ellipsoidLmi_in_inv {m_y : ℕ}
    (Φ : NeuralNetwork.ANN)
    (P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)
    (C : Matrix (Fin m_y) (Fin Φ.inDim ⊕ Fin Φ.outDim) ℝ) :
    Convex ℝ
      {p : Matrix (Fin m_y) (Fin m_y) ℝ ×
        Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ |
        ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ p.2 +
          ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * p.1 * C) 0 0 (-1)) ≤ 0} := by
  rintro ⟨Λ₁, Q₁⟩ h1 ⟨Λ₂, Q₂⟩ h2 a b ha hb hab
  rw [Set.mem_ofPred_eq] at h1 h2 ⊢
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hmid : ANN.liftMidMatrix Φ (a • Q₁ + b • Q₂) =
      a • ANN.liftMidMatrix Φ Q₁ + b • ANN.liftMidMatrix Φ Q₂ := by
    simp only [ANN.liftMidMatrix_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hblk : Matrix.fromBlocks (Cᵀ * (a • Λ₁ + b • Λ₂) * C) 0 0 (-1 : Matrix Unit Unit ℝ) =
      a • Matrix.fromBlocks (Cᵀ * Λ₁ * C) 0 0 (-1) +
        b • Matrix.fromBlocks (Cᵀ * Λ₂ * C) 0 0 (-1) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul]
    · simp
    · simp
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.neg_apply, Matrix.one_apply_eq, smul_eq_mul]
      linarith
  have hout : ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * (a • Λ₁ + b • Λ₂) * C) 0 0 (-1)) =
      a • ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * Λ₁ * C) 0 0 (-1)) +
        b • ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * Λ₂ * C) 0 0 (-1)) := by
    rw [hblk]
    simp only [ANN.liftOutMatrix_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hcomb : ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ (a • Q₁ + b • Q₂) +
      ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * (a • Λ₁ + b • Λ₂) * C) 0 0 (-1)) =
      a • (ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ Q₁ +
          ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * Λ₁ * C) 0 0 (-1))) +
        b • (ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ Q₂ +
          ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * Λ₂ * C) 0 0 (-1))) := by
    rw [hmid, hout]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hlin : (a + b) * ANN.liftInMatrix Φ P r c = ANN.liftInMatrix Φ P r c := by
      rw [hab, one_mul]
    linarith
  rw [hcomb]
  exact Matrix.convex_setOf_le_zero h1 h2 ha hb hab

/-- Strict convexity of the minimum-volume ellipsoid objective `Λ ↦ -log det Λ` on `{Λ | Λ ≻ 0}`
(`\eqref{eq:ell}`). -/
theorem strictConvexOn_neg_log_det {m_y : ℕ} :
    StrictConvexOn ℝ {Λ : Matrix (Fin m_y) (Fin m_y) ℝ | Λ.PosDef}
      (fun Λ ↦ -Real.log Λ.det) := by
  have hDiv := PaperLib.Matrix.strictConvexOn_logDetDiv_left_real
    (Matrix.PosDef.one : (1 : Matrix (Fin m_y) (Fin m_y) ℝ).PosDef)
  have hAff : ConvexOn ℝ {Λ : Matrix (Fin m_y) (Fin m_y) ℝ | Λ.PosDef}
      (fun Λ : Matrix (Fin m_y) (Fin m_y) ℝ ↦ -Λ.trace + (m_y : ℝ)) := by
    refine ⟨hDiv.1, fun A _ B _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [trace_add, trace_smul, smul_eq_mul]
    linear_combination (m_y : ℝ) * hab.symm
  refine (hDiv.add_convexOn hAff).congr fun Λ _ ↦ ?_
  simp only [Pi.add_apply, PaperLib.Matrix.logDetDiv_real, inv_one, Matrix.mul_one,
    Fintype.card_fin]
  ring

/-- Convexity of the full ellipsoidal safe-set domain `{(Λ, Q) | Λ ≻ 0 ∧ LMI(Λ, Q) ≤ 0}` in
`(Λ, Q) = (E⁻¹, Q)` (`\eqref{eq:ell}`). -/
theorem ANN.convex_ellipsoidFeasibleSet_in_inv {m_y : ℕ}
    (Φ : NeuralNetwork.ANN)
    (P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)
    (C : Matrix (Fin m_y) (Fin Φ.inDim ⊕ Fin Φ.outDim) ℝ) :
    Convex ℝ
      {p : Matrix (Fin m_y) (Fin m_y) ℝ ×
        Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ |
        p.1.PosDef ∧
          ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ p.2 +
            ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * p.1 * C) 0 0 (-1)) ≤ 0} := by
  rintro ⟨Λ₁, Q₁⟩ ⟨h1_pd, h1_lmi⟩ ⟨Λ₂, Q₂⟩ ⟨h2_pd, h2_lmi⟩ a b ha hb hab
  refine ⟨?_, ANN.convex_ellipsoidLmi_in_inv Φ P C h1_lmi h2_lmi ha hb hab⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using h2_pd
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using h1_pd
    · exact (h1_pd.smul ha_pos).add (h2_pd.smul hb_pos)

/-- Ellipsoidal safe-set tail probability bound (`\eqref{eq:ell}`, `\eqref{eq:QC2}`): under the
hypotheses of `ANN.ellipsoidSafeSet_of_lmi`, for every distribution `P_dist ∈ 𝒫(μ, Cov)`,
the probability that `y = C [xᵀ  (Φ.realize φ x)ᵀ]ᵀ` exits `Matrix.quadraticEllipsoid 0 E`
is at most `ε`. -/
theorem ANN.measureReal_notMem_quadraticEllipsoid_le_of_lmi {m_y : ℕ}
    (Φ : NeuralNetwork.ANN) (φ : ℝ → ℝ)
    {μ : EuclideanSpace ℝ (Fin Φ.inDim)} {Cov : Matrix (Fin Φ.inDim) (Fin Φ.inDim) ℝ}
    (_hCov : Cov.PosSemidef) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (_hMeas : Measurable φ)
    {ℋ_x : Set (Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)}
    {𝒬_φ : Set (Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ)}
    {P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ}
    {Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ}
    (C : Matrix (Fin m_y) (Fin Φ.inDim ⊕ Fin Φ.outDim) ℝ)
    {E : Matrix (Fin m_y) (Fin m_y) ℝ}
    (hIn : SatisfiesRiskAwareQCSet (momentAmbiguitySet μ Cov) ε ℋ_x)
    (hAct : SatisfiesActivationQC φ 𝒬_φ)
    (hP : -P ∈ ℋ_x) (hQ : Q ∈ 𝒬_φ) (_hE : E.PosDef)
    (hLMI : ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ Q +
      ANN.liftOutMatrix Φ (ellipsoidSpecMatrix C E) ≤ 0)
    {P_dist : Measure (EuclideanSpace ℝ (Fin Φ.inDim))}
    (hP_dist : P_dist ∈ momentAmbiguitySet μ Cov) :
    P_dist.real {x : EuclideanSpace ℝ (Fin Φ.inDim) |
      WithLp.toLp 2 (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ∉
        Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin m_y)) E} ≤ ε := by
  have hsub : {x : EuclideanSpace ℝ (Fin Φ.inDim) |
      WithLp.toLp 2 (C *ᵥ Sum.elim x.ofLp (Φ.realize φ x.ofLp)) ∉
        Matrix.quadraticEllipsoid (0 : EuclideanSpace ℝ (Fin m_y)) E} ⊆
      {x : EuclideanSpace ℝ (Fin Φ.inDim) | 0 < augQuadForm (-P) x.ofLp} := by
    intro x hx
    rw [Set.mem_ofPred_eq,
      ← ellipsoidSpecMatrix_quadForm_le_zero_iff_mem_quadraticEllipsoid C E x.ofLp
        (Φ.realize φ x.ofLp),
      not_le] at hx
    have hquad :=
      Matrix.dotProduct_mulVec_nonpos_of_le_zero hLMI (augVec (ANN.stackedState Φ φ x.ofLp))
    simp only [add_mulVec, dotProduct_add, ANN.liftedState_quadForm_liftInMatrix,
      ANN.liftedState_quadForm_liftMidMatrix, ANN.liftedState_quadForm_liftOutMatrix] at hquad
    have hmid : 0 ≤
        actAugVec φ (ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x.ofLp + ANN.compactBVec Φ) ⬝ᵥ
          Q *ᵥ actAugVec φ (ANN.compactA Φ *ᵥ ANN.stackedState Φ φ x.ofLp + ANN.compactBVec Φ) :=
      ((satisfiesActivationQC_iff.mp hAct) Q hQ).2 _
    rw [Set.mem_ofPred_eq, augQuadForm_neg]
    linarith
  have := hP_dist.1
  refine (measureReal_mono hsub (measure_ne_top P_dist _)).trans ?_
  exact measureReal_augQuadForm_pos_le_of_satisfiesRiskAwareQC hε₀ hε₁.le
    ((satisfiesRiskAwareQCSet_iff.mp hIn) (-P) hP) hP_dist

/-- Uniqueness of the minimum-volume ellipsoidal safe set `E` (`\eqref{eq:ell}`):
if `(E₁⁻¹, Q₁)` and `(E₂⁻¹, Q₂)` both belong to and minimize `p ↦ -log det p.1` on the
convex feasible set `{(Λ, Q) | Λ ≻ 0 ∧ LMI(Λ, Q) ≤ 0}`, then `E₁ = E₂`. -/
theorem ANN.eq_of_isMinOn_ellipsoidFeasibleSet {m_y : ℕ}
    (Φ : NeuralNetwork.ANN)
    (P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ)
    (C : Matrix (Fin m_y) (Fin Φ.inDim ⊕ Fin Φ.outDim) ℝ)
    {E₁ E₂ : Matrix (Fin m_y) (Fin m_y) ℝ}
    {Q₁ Q₂ : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ}
    (hE₁ : E₁.PosDef) (hE₂ : E₂.PosDef)
    (hmem₁ : (E₁⁻¹, Q₁) ∈ {p : Matrix (Fin m_y) (Fin m_y) ℝ ×
        Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ |
      p.1.PosDef ∧
        ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ p.2 +
          ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * p.1 * C) 0 0 (-1)) ≤ 0})
    (hmem₂ : (E₂⁻¹, Q₂) ∈ {p : Matrix (Fin m_y) (Fin m_y) ℝ ×
        Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ |
      p.1.PosDef ∧
        ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ p.2 +
          ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * p.1 * C) 0 0 (-1)) ≤ 0})
    (hmin₁ : IsMinOn (fun p ↦ -Real.log p.1.det)
      {p : Matrix (Fin m_y) (Fin m_y) ℝ ×
        Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ |
        p.1.PosDef ∧
          ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ p.2 +
            ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * p.1 * C) 0 0 (-1)) ≤ 0}
      (E₁⁻¹, Q₁))
    (hmin₂ : IsMinOn (fun p ↦ -Real.log p.1.det)
      {p : Matrix (Fin m_y) (Fin m_y) ℝ ×
        Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
          ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ |
        p.1.PosDef ∧
          ANN.liftInMatrix Φ P + ANN.liftMidMatrix Φ p.2 +
            ANN.liftOutMatrix Φ (Matrix.fromBlocks (Cᵀ * p.1 * C) 0 0 (-1)) ≤ 0}
      (E₂⁻¹, Q₂)) :
    E₁ = E₂ := by
  have hinv_eq : E₁⁻¹ = E₂⁻¹ := by
    by_contra hne
    have hmem_mid := ANN.convex_ellipsoidFeasibleSet_in_inv Φ P C hmem₁ hmem₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hle_mid : -Real.log (E₁⁻¹).det ≤
        -Real.log ((1 / 2 : ℝ) • E₁⁻¹ + (1 / 2 : ℝ) • E₂⁻¹).det := hmin₁ hmem_mid
    have heq_obj : -Real.log (E₁⁻¹).det = -Real.log (E₂⁻¹).det :=
      le_antisymm (hmin₁ hmem₂) (hmin₂ hmem₁)
    have hlt := strictConvexOn_neg_log_det.2 hmem₁.1 hmem₂.1 hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at hlt
    linarith
  calc E₁ = E₁⁻¹⁻¹ :=
        (Matrix.nonsing_inv_nonsing_inv E₁ (isUnit_iff_ne_zero.mpr hE₁.det_pos.ne')).symm
    _ = E₂⁻¹⁻¹ := congrArg Inv.inv hinv_eq
    _ = E₂ := Matrix.nonsing_inv_nonsing_inv E₂ (isUnit_iff_ne_zero.mpr hE₂.det_pos.ne')

end EllipsoidalSafeSet

end Papers.arxiv_2509_17413

end
