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

public import Papers.arxiv_2509_17413.Applications
public import Papers.arxiv_2509_17413.ReluQC

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses for Feed-Forward and LTI Safety

Constructs concrete `Fin 2` intended-domain joint non-vacuity witnesses certifying the main LMI
safety verification and closed-loop LTI reachability theorems of Masako Kishida,
*"Distributionally Robust Safety Verification of Neural Networks via Worst-Case CVaR"*,
`arXiv:2509.17413v1`, using only standard Lean axioms, together with shared quadratic-form
helpers:
* `isSymm_transpose_mul_mul`, `inv_smul_one`, `quadForm_smul_one`, `fromBlocks_unit_mulVec`,
  `quadForm_fromBlocks_diag`, `quadForm_ellipsoidBlock`, `dotProduct_reindexActQC_mulVec`,
  `quadForm_reluQCMatrix_diag`, `witness_ann_in_ok`: shared quadratic-form and symmetry helpers.
* `witnessReLUNet`, `witness_joint_safety_and_ellipsoid_certification`: joint safety and
  ellipsoidal safe-set witness for `ANN.satisfiesOutputRiskAwareQC_of_lmi` and
  `ANN.ellipsoidSafeSet_of_lmi`.
* `witness_lti_reachability_certification`: closed-loop LTI reachability witness for
  `ANN.ltiReachabilityEllipsoid_of_lmi` using `reachabilityA` and `reachabilityB`.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2509_17413

/-! ### Shared Quadratic-Form and Symmetry Helpers -/

section WitnessHelpers

/-- Congruence preservation of matrix symmetry under `Lᵀ * H * L`. -/
theorem isSymm_transpose_mul_mul {m n : Type*} [Fintype m]
    {L : Matrix m n ℝ} {H : Matrix m m ℝ} (hH : H.IsSymm) : (Lᵀ * H * L).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH.eq, Matrix.mul_assoc]

/-- Inverse of a nonzero scalar multiple of the identity matrix. -/
theorem inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℝ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Quadratic form of a scalar multiple of the identity matrix. -/
theorem quadForm_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (z : ι → ℝ) :
    z ⬝ᵥ (c • (1 : Matrix ι ι ℝ)) *ᵥ z = c * (z ⬝ᵥ z) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Block-triangular `(A, B; 0, 1)` matrix-vector product on `n ⊕ Unit`. -/
theorem fromBlocks_unit_mulVec {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m Unit ℝ) (v : n ⊕ Unit → ℝ) :
    (Matrix.fromBlocks A B 0 (1 : Matrix Unit Unit ℝ)) *ᵥ v =
      Sum.elim (A *ᵥ (v ∘ Sum.inl) + B *ᵥ (v ∘ Sum.inr)) (fun _ ↦ v (Sum.inr ())) := by
  rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Matrix.one_mulVec]
  rfl

/-- Quadratic form of a block-diagonal matrix `diag(A, c)` on `ι ⊕ Unit`. -/
theorem quadForm_fromBlocks_diag {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (c : ℝ) (u : ι → ℝ) (t : ℝ) :
    Sum.elim u (fun _ : Unit ↦ t) ⬝ᵥ
        Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ ↦ c) *ᵥ Sum.elim u (fun _ : Unit ↦ t) =
      u ⬝ᵥ A *ᵥ u + c * t ^ 2 := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl,
    Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  ring

/-- Quadratic form of the ellipsoidal output specification block `diag(Cᵀ E⁻¹ C, -1)`. -/
theorem quadForm_ellipsoidBlock {ι : Type*} [Fintype ι] {m_y : ℕ}
    (C : Matrix (Fin m_y) ι ℝ) (Einv : Matrix (Fin m_y) (Fin m_y) ℝ)
    (u : ι → ℝ) (t : ℝ) :
    Sum.elim u (fun _ : Unit ↦ t) ⬝ᵥ
        Matrix.fromBlocks (Cᵀ * Einv * C) 0 0 (-1) *ᵥ Sum.elim u (fun _ : Unit ↦ t) =
      (C *ᵥ u) ⬝ᵥ Einv *ᵥ (C *ᵥ u) - t ^ 2 := by
  have hneg : (-1 : Matrix Unit Unit ℝ) = Matrix.of fun _ _ ↦ (-1 : ℝ) := by ext ⟨⟩ ⟨⟩; simp
  rw [hneg, quadForm_fromBlocks_diag, dotProduct_transpose_mul_mul_mulVec]; ring

/-- Quadratic form evaluation for `reindexActQC e Q`. -/
theorem dotProduct_reindexActQC_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (Q : Matrix ((α ⊕ α) ⊕ Unit) ((α ⊕ α) ⊕ Unit) ℝ)
    (v : (β ⊕ β) ⊕ Unit → ℝ) :
    v ⬝ᵥ reindexActQC e Q *ᵥ v =
      (v ∘ Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)) ⬝ᵥ
        Q *ᵥ (v ∘ Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)) := by
  set eAug : (α ⊕ α) ⊕ Unit ≃ (β ⊕ β) ⊕ Unit :=
    Equiv.sumCongr (Equiv.sumCongr e e) (Equiv.refl Unit)
  have hEntry (p q : (β ⊕ β) ⊕ Unit) :
      reindexActQC e Q p q = Q (eAug.symm p) (eAug.symm q) := by
    rw [reindexActQC_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [dotProduct, mulVec, Function.comp_apply]
  simp_rw [hEntry]
  rw [← Equiv.sum_comp eAug]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Equiv.sum_comp eAug]; simp only [Equiv.symm_apply_apply]

/-- Quadratic form evaluation for diagonal ReLU QC multiplier `reluQCMatrix lam 0 0 0`. -/
theorem quadForm_reluQCMatrix_diag {d : ℕ} (lam u w : Fin d → ℝ) (t : ℝ) :
    Sum.elim (Sum.elim u w) (fun _ : Unit ↦ t) ⬝ᵥ
        reluQCMatrix lam 0 0 0 *ᵥ Sum.elim (Sum.elim u w) (fun _ : Unit ↦ t) =
      2 * ∑ i : Fin d, lam i * (u i * w i - w i ^ 2) := by
  let T := reluMultiplierT lam (0 : Fin d → Fin d → ℝ)
  have hT (i j : Fin d) : T i j = if i = j then lam i else 0 := by simp [T, reluMultiplierT_apply]
  have hTs : T.IsSymm := isSymm_reluMultiplierT lam 0
  have h1 : (∑ i : Fin d, u i * ∑ j : Fin d, T i j * w j) = ∑ i : Fin d, lam i * (u i * w i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hT, Ne.symm hj])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [hT]; ring
  have h2 : (∑ i : Fin d, w i * ∑ j : Fin d, Tᵀ i j * u j) = ∑ i : Fin d, lam i * (u i * w i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hTs.apply, hT, Ne.symm hj])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [hT]; ring
  have h3 : (∑ i : Fin d, w i * ∑ j : Fin d, ((-2 : ℝ) • T) i j * w j) =
      -2 * ∑ i : Fin d, lam i * w i ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hT, Ne.symm hj])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [hT]; ring
  simp only [reluQCMatrix_def, dotProduct, mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
    Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.transpose_apply, stackRows_inl, stackRows_inr, Matrix.replicateCol_apply,
    Pi.zero_apply, neg_zero, add_zero, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  change (∑ i : Fin d, u i * ∑ j : Fin d, T i j * w j) +
      ∑ i : Fin d, w i * ((∑ j : Fin d, Tᵀ i j * u j) + ∑ j : Fin d, ((-2 : ℝ) • T) i j * w j) =
      2 * ∑ i : Fin d, lam i * (u i * w i - w i ^ 2)
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3]; simp only [mul_sub, Finset.sum_sub_distrib]; ring

end WitnessHelpers

/-! ### Canonical Feed-Forward `NeuralNetwork.ANN` Witnesses -/

section ANNWitness

/-- Hidden affine layer `x ↦ I₂ x` for the canonical `Fin 2` ReLU witness network. -/
@[expose] def witnessLayer0 : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩

theorem witnessLayer0_def : witnessLayer0 = (⟨1, 0⟩ : NeuralNetwork.AffineLayer 2 2) := rfl

/-- Output affine layer `y ↦ y₀ + y₁` for the canonical `Fin 2` ReLU witness network. -/
@[expose] def witnessLayer1 : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of fun _ _ ↦ 1, 0⟩

theorem witnessLayer1_def :
    witnessLayer1 = (⟨Matrix.of fun _ _ ↦ 1, 0⟩ : NeuralNetwork.AffineLayer 2 1) := rfl

/-- Canonical 1-hidden-layer ReLU feed-forward network `x ↦ relu (x 0) + relu (x 1)`. -/
@[expose] def witnessReLUNet : NeuralNetwork.ANN :=
  ⟨2, 1, NeuralNetwork.ANNChain.cons witnessLayer0 (NeuralNetwork.ANNChain.single witnessLayer1)⟩

theorem witnessReLUNet_def :
    witnessReLUNet = ⟨2, 1, NeuralNetwork.ANNChain.cons witnessLayer0
      (NeuralNetwork.ANNChain.single witnessLayer1)⟩ := rfl

/-- Exact realization formula `witnessReLUNet.realize relu x 0 = relu (x 0) + relu (x 1)`. -/
theorem witnessReLUNet_realize_apply (x : Fin 2 → ℝ) :
    witnessReLUNet.realize relu x ⟨0, by decide⟩ = relu (x 0) + relu (x 1) := by
  have hmk := NeuralNetwork.ANN.realize_mk 2 1
    (NeuralNetwork.ANNChain.cons witnessLayer0 (NeuralNetwork.ANNChain.single witnessLayer1))
    relu x
  have hch := NeuralNetwork.ANNChain.realize_cons witnessLayer0
    (NeuralNetwork.ANNChain.single witnessLayer1) relu x
  have hs := NeuralNetwork.ANNChain.realize_single witnessLayer1 relu
    (NeuralNetwork.multidimAct relu (witnessLayer0.eval x))
  have h0 : witnessReLUNet.realize relu x ⟨0, by decide⟩ =
      witnessLayer1.eval (NeuralNetwork.multidimAct relu (witnessLayer0.eval x)) (0 : Fin 1) :=
    congrFun (hmk.trans (hch.trans hs)) ⟨0, by decide⟩
  rw [h0, NeuralNetwork.AffineLayer.eval_apply, witnessLayer1_def]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, NeuralNetwork.multidimAct_apply,
    NeuralNetwork.AffineLayer.eval_apply, witnessLayer0_def]

/-- Equivalence identifying `Fin 2` with `ANNHiddenIdx witnessReLUNet`. -/
def actAugWitnessEquiv : Fin 2 ≃ ANNHiddenIdx witnessReLUNet where
  toFun i := ⟨⟨0, by decide⟩, i⟩
  invFun p := ⟨p.2.val, by
    rcases p with ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    obtain rfl : k = 0 := by have hk1 : witnessReLUNet.hiddenLength = 1 := rfl; omega
    exact hj⟩
  left_inv _ := Fin.ext rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
    obtain rfl : k = 0 := by have hk1 : witnessReLUNet.hiddenLength = 1 := rfl; omega
    rfl

/-- Input QC matrix `P = diag(-I₂, 1)` for the `Fin 2` witness (`Cov = (1/4)I₂`, `ε = 1/2`). -/
def witnessInputP : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ := reachabilityInputP 1

theorem witnessInputP_def : witnessInputP = reachabilityInputP 1 := by unfold witnessInputP; rfl

/-- Reindexed ReLU activation QC matrix `Q ∈ reindexActQC actAugWitnessEquiv '' reluQCSet 2`. -/
def witnessReluQ :
    Matrix ((ANNHiddenIdx witnessReLUNet ⊕ ANNHiddenIdx witnessReLUNet) ⊕ Unit)
      ((ANNHiddenIdx witnessReLUNet ⊕ ANNHiddenIdx witnessReLUNet) ⊕ Unit) ℝ :=
  reindexActQC actAugWitnessEquiv (reluQCMatrix (d := 2) 1 0 0 0)

theorem witnessReluQ_def :
    witnessReluQ = reindexActQC actAugWitnessEquiv (reluQCMatrix (d := 2) 1 0 0 0) := by
  unfold witnessReluQ; rfl

/-- Output projection `C = [0  I₁]` selecting `y = Φ(x)`. -/
def witnessOutputC : Matrix (Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromCols 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem witnessOutputC_def :
    witnessOutputC = Matrix.fromCols 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  unfold witnessOutputC; rfl

/-- Positive-definite ellipsoidal safe-set shape matrix `E = [[2]]` for `witnessReLUNet`. -/
def witnessOutputE : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1

theorem witnessOutputE_def :
    witnessOutputE = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by unfold witnessOutputE; rfl

/-- Positive-definite closed-loop LTI ellipsoidal reachability shape matrix `E = 4 I₂`. -/
def witnessReachE : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1

theorem witnessReachE_def :
    witnessReachE = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by unfold witnessReachE; rfl

private lemma isSymm_ann_liftIn (Φ : NeuralNetwork.ANN)
    {P : Matrix (Fin Φ.inDim ⊕ Unit) (Fin Φ.inDim ⊕ Unit) ℝ} (hP : P.IsSymm) :
    (ANN.liftInMatrix Φ P).IsSymm := by rw [ANN.liftInMatrix_def]; exact isSymm_transpose_mul_mul hP

private lemma isSymm_ann_liftMid (Φ : NeuralNetwork.ANN)
    {Q : Matrix ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit)
      ((ANNHiddenIdx Φ ⊕ ANNHiddenIdx Φ) ⊕ Unit) ℝ} (hQ : Q.IsSymm) :
    (ANN.liftMidMatrix Φ Q).IsSymm := by
      rw [ANN.liftMidMatrix_def]; exact isSymm_transpose_mul_mul hQ

private lemma isSymm_ann_liftOut (Φ : NeuralNetwork.ANN)
    {S : Matrix ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit)
      ((Fin Φ.inDim ⊕ Fin Φ.outDim) ⊕ Unit) ℝ} (hS : S.IsSymm) :
    (ANN.liftOutMatrix Φ S).IsSymm := by
      rw [ANN.liftOutMatrix_def]; exact isSymm_transpose_mul_mul hS

private abbrev annIdx0 (i : Fin 2) : ANNStackedIdx witnessReLUNet := ⟨⟨0, Nat.zero_lt_two⟩, i⟩
private abbrev annIdx1 (i : Fin 2) : ANNStackedIdx witnessReLUNet := ⟨⟨1, Nat.one_lt_two⟩, i⟩

private lemma witness_ann_inSelector_mulVec (u : ANNStackedIdx witnessReLUNet → ℝ) :
    annInSelector witnessReLUNet *ᵥ u = fun i : Fin 2 ↦ u (annIdx0 i) := by
  ext i
  have hi : (annInSelector witnessReLUNet *ᵥ u) i =
      (annSelectorE witnessReLUNet ⟨0, witnessReLUNet.length_pos⟩ *ᵥ u)
        (i.cast witnessReLUNet.dimAt_zero.symm) := by
    simp only [Matrix.mulVec, dotProduct, annInSelector_apply]
  rw [hi, annSelectorE_mulVec_apply]; fin_cases i <;> rfl

private lemma witness_ann_liftIn_quadForm (v : ANNStackedIdx witnessReLUNet ⊕ Unit → ℝ) :
    v ⬝ᵥ ANN.liftInMatrix witnessReLUNet witnessInputP *ᵥ v =
      -(v (Sum.inl (annIdx0 0)) ^ 2 + v (Sum.inl (annIdx0 1)) ^ 2) + v (Sum.inr ()) ^ 2 := by
  let x : Fin 2 → ℝ := fun i ↦ v (Sum.inl (annIdx0 i))
  have hInSel : annInSelector witnessReLUNet *ᵥ (v ∘ Sum.inl) = x :=
    witness_ann_inSelector_mulVec (v ∘ Sum.inl)
  have hmul : (Matrix.fromBlocks (annInSelector witnessReLUNet) 0 0 1 :
      Matrix (Fin 2 ⊕ Unit) (ANNStackedIdx witnessReLUNet ⊕ Unit) ℝ) *ᵥ v =
      Sum.elim x (fun _ ↦ v (Sum.inr ())) := by
    change (Matrix.fromBlocks (annInSelector witnessReLUNet) 0 0 (1 : Matrix Unit Unit ℝ)) *ᵥ v =
      _
    rw [fromBlocks_unit_mulVec, Matrix.zero_mulVec, add_zero, hInSel]; rfl
  have hLift : ANN.liftInMatrix witnessReLUNet witnessInputP =
      (Matrix.fromBlocks (annInSelector witnessReLUNet) 0 0 1 :
        Matrix (Fin 2 ⊕ Unit) (ANNStackedIdx witnessReLUNet ⊕ Unit) ℝ)ᵀ * witnessInputP *
        (Matrix.fromBlocks (annInSelector witnessReLUNet) 0 0 1 :
          Matrix (Fin 2 ⊕ Unit) (ANNStackedIdx witnessReLUNet ⊕ Unit) ℝ) :=
    ANN.liftInMatrix_def witnessReLUNet witnessInputP
  rw [hLift, dotProduct_transpose_mul_mul_mulVec, hmul, witnessInputP_def,
    reachabilityInputP_def, quadForm_fromBlocks_diag, neg_mulVec, one_mulVec, dotProduct_neg]
  simp [dotProduct, Fin.sum_univ_two, x]; ring

private lemma witness_ann_liftMid_quadForm (v : ANNStackedIdx witnessReLUNet ⊕ Unit → ℝ) :
    v ⬝ᵥ ANN.liftMidMatrix witnessReLUNet witnessReluQ *ᵥ v =
      2 * (v (Sum.inl (annIdx0 0)) * v (Sum.inl (annIdx1 0)) - v (Sum.inl (annIdx1 0)) ^ 2) +
        2 * (v (Sum.inl (annIdx0 1)) * v (Sum.inl (annIdx1 1)) -
          v (Sum.inl (annIdx1 1)) ^ 2) := by
  let x : Fin 2 → ℝ := fun i ↦ v (Sum.inl (annIdx0 i))
  let y : Fin 2 → ℝ := fun i ↦ v (Sum.inl (annIdx1 i))
  let L : Matrix ((ANNHiddenIdx witnessReLUNet ⊕ ANNHiddenIdx witnessReLUNet) ⊕ Unit)
      (ANNStackedIdx witnessReLUNet ⊕ Unit) ℝ :=
    Matrix.fromBlocks (stackRows (ANN.compactA witnessReLUNet) (annCompactB witnessReLUNet))
      (stackRows (Matrix.replicateCol Unit (ANN.compactBVec witnessReLUNet)) 0) 0 1
  have hL : (L *ᵥ v) ∘ Equiv.sumCongr (Equiv.sumCongr actAugWitnessEquiv actAugWitnessEquiv)
      (Equiv.refl Unit) = Sum.elim (Sum.elim x y) (fun _ ↦ v (Sum.inr ())) := by
    dsimp only [L]; rw [fromBlocks_unit_mulVec]
    ext ((i | i) | ⟨⟩)
    · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl,
        Pi.add_apply, stackRows_mulVec_inl]
      have hA := ANN.compactA_mulVec_apply witnessReLUNet (v ∘ Sum.inl) ⟨0, by decide⟩ i
      have hb : (Matrix.replicateCol Unit (ANN.compactBVec witnessReLUNet) *ᵥ (v ∘ Sum.inr))
          ⟨⟨0, by decide⟩, i⟩ = 0 := by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, Matrix.replicateCol_apply,
          ANN.compactBVec_apply]
        change witnessLayer0.bias i * (v ∘ Sum.inr) () = 0; simp [witnessLayer0_def]
      change (ANN.compactA witnessReLUNet *ᵥ (v ∘ Sum.inl)) ⟨⟨0, by decide⟩, i⟩ +
          (Matrix.replicateCol Unit (ANN.compactBVec witnessReLUNet) *ᵥ (v ∘ Sum.inr))
            ⟨⟨0, by decide⟩, i⟩ = x i
      rw [hA, hb, add_zero]
      change (witnessLayer0.weight *ᵥ fun m ↦ (v ∘ Sum.inl) (annIdx0 m)) i = x i
      simp [witnessLayer0_def, x]
    · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, stackRows_mulVec_inr]
      have hB := annCompactB_mulVec_apply witnessReLUNet (v ∘ Sum.inl) ⟨⟨0, by decide⟩, i⟩
      change (annCompactB witnessReLUNet *ᵥ (v ∘ Sum.inl)) ⟨⟨0, by decide⟩, i⟩ +
          ((0 : Matrix (ANNHiddenIdx witnessReLUNet) Unit ℝ) *ᵥ (v ∘ Sum.inr))
            ⟨⟨0, by decide⟩, i⟩ = y i
      rw [hB, Matrix.zero_mulVec, Pi.zero_apply, add_zero]; rfl
    · simp only [Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
        Sum.elim_inr]
  rw [ANN.liftMidMatrix_def, dotProduct_transpose_mul_mul_mulVec, witnessReluQ_def,
    dotProduct_reindexActQC_mulVec, hL, quadForm_reluQCMatrix_diag]
  simp [Fin.sum_univ_two, x, y]; ring

private lemma witness_ann_liftOut_quadForm {m_y : ℕ}
    (C : Matrix (Fin m_y) (Fin witnessReLUNet.inDim ⊕ Fin witnessReLUNet.outDim) ℝ)
    (E : Matrix (Fin m_y) (Fin m_y) ℝ) (v : ANNStackedIdx witnessReLUNet ⊕ Unit → ℝ) :
    v ⬝ᵥ ANN.liftOutMatrix witnessReLUNet (ellipsoidSpecMatrix C E) *ᵥ v =
      (C *ᵥ Sum.elim (fun i : Fin witnessReLUNet.inDim ↦ v (Sum.inl (annIdx0 i)))
          (fun _ : Fin witnessReLUNet.outDim ↦
            v (Sum.inl (annIdx1 0)) + v (Sum.inl (annIdx1 1)))) ⬝ᵥ E⁻¹ *ᵥ
        (C *ᵥ Sum.elim (fun i : Fin witnessReLUNet.inDim ↦ v (Sum.inl (annIdx0 i)))
          (fun _ : Fin witnessReLUNet.outDim ↦
            v (Sum.inl (annIdx1 0)) + v (Sum.inl (annIdx1 1)))) - v (Sum.inr ()) ^ 2 := by
  let x : Fin witnessReLUNet.inDim → ℝ := fun i ↦ v (Sum.inl (annIdx0 i))
  let out : Fin witnessReLUNet.outDim → ℝ :=
    fun _ ↦ v (Sum.inl (annIdx1 0)) + v (Sum.inl (annIdx1 1))
  let Eℓ := annSelectorE witnessReLUNet
    ⟨witnessReLUNet.hiddenLength, Nat.sub_lt witnessReLUNet.length_pos Nat.zero_lt_one⟩
  let L : Matrix ((Fin witnessReLUNet.inDim ⊕ Fin witnessReLUNet.outDim) ⊕ Unit)
      (ANNStackedIdx witnessReLUNet ⊕ Unit) ℝ :=
    Matrix.fromBlocks (stackRows (annInSelector witnessReLUNet) (annOutWeight witnessReLUNet * Eℓ))
      (stackRows 0 (Matrix.replicateCol Unit (annOutBias witnessReLUNet))) 0 1
  have hInSel : annInSelector witnessReLUNet *ᵥ (v ∘ Sum.inl) = x :=
    witness_ann_inSelector_mulVec (v ∘ Sum.inl)
  have hOutSel : (annOutWeight witnessReLUNet * Eℓ) *ᵥ (v ∘ Sum.inl) = out := by
    ext ⟨k, hk⟩
    have hk0 : k = 0 := Nat.lt_one_iff.mp (show k < 1 from hk)
    subst hk0
    have hmv : ((annOutWeight witnessReLUNet * Eℓ) *ᵥ (v ∘ Sum.inl)) ⟨0, hk⟩ =
        (annOutWeight witnessReLUNet *ᵥ (Eℓ *ᵥ (v ∘ Sum.inl))) ⟨0, hk⟩ :=
      congrFun (Matrix.mulVec_mulVec (v ∘ Sum.inl) (annOutWeight witnessReLUNet) Eℓ).symm ⟨0, hk⟩
    rw [hmv, Matrix.mulVec, dotProduct]
    have hs (m : Fin (witnessReLUNet.dimAt witnessReLUNet.hiddenLength)) :
        (Eℓ *ᵥ (v ∘ Sum.inl)) m =
          v (Sum.inl ⟨⟨witnessReLUNet.hiddenLength,
            Nat.sub_lt witnessReLUNet.length_pos Nat.zero_lt_one⟩, m⟩) :=
      annSelectorE_mulVec_apply _ _ _ _
    simp_rw [hs, annOutWeight_apply]
    change (∑ m : Fin 2, witnessLayer1.weight 0 m * v (Sum.inl (annIdx1 m))) =
      v (Sum.inl (annIdx1 0)) + v (Sum.inl (annIdx1 1))
    rw [Fin.sum_univ_two]; simp [witnessLayer1_def]
  have hBias : annOutBias witnessReLUNet = 0 := by
    ext ⟨k, hk⟩; have hk0 : k = 0 := Nat.lt_one_iff.mp (show k < 1 from hk)
    subst hk0; rw [annOutBias_apply]; rfl
  have hL : L *ᵥ v = Sum.elim (Sum.elim x out) (fun _ ↦ v (Sum.inr ())) := by
    dsimp only [L]; rw [fromBlocks_unit_mulVec, hBias]
    ext ((i | j) | ⟨⟩)
    · simp only [Sum.elim_inl, Pi.add_apply]; rw [stackRows_mulVec_inl, hInSel]
      simp [Matrix.mulVec, dotProduct]
    · simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply]; rw [stackRows_mulVec_inr, hOutSel]
      simp [Matrix.mulVec, dotProduct]
    · rfl
  rw [ANN.liftOutMatrix_def, dotProduct_transpose_mul_mul_mulVec, ellipsoidSpecMatrix_def]
  change (L *ᵥ v) ⬝ᵥ Matrix.fromBlocks (Cᵀ * E⁻¹ * C) 0 0 (-1) *ᵥ (L *ᵥ v) = _
  rw [hL, quadForm_ellipsoidBlock]

/-- Valid risk-aware input QC certification for `witnessInputP` with `Cov = (1/4) I₂`
and `ε = 1/2`. -/
theorem witness_ann_in_ok :
    SatisfiesRiskAwareQCSet (momentAmbiguitySet 0 reachabilityCov) (1 / 2)
      {H | SatisfiesRiskAwareQC (momentAmbiguitySet 0 reachabilityCov) (1 / 2) H} ∧
      -witnessInputP ∈ {H | SatisfiesRiskAwareQC (momentAmbiguitySet 0 reachabilityCov)
        (1 / 2) H} ∧ witnessInputP.IsSymm := by
  have hwc := (wcCvar_normSq_reachability (ε := 1 / 2) (by norm_num) (by norm_num)).2
  have h1 : (1 : ℝ) / (2 * (1 / 2)) = 1 := by norm_num
  rw [h1, ← witnessInputP_def] at hwc
  have hPsymm : witnessInputP.IsSymm := by
    rw [witnessInputP_def, reachabilityInputP_def]
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [Matrix.one_apply, eq_comm]
  exact ⟨satisfiesRiskAwareQCSet_iff.mpr fun _ h ↦ h, hwc, hPsymm⟩

private lemma witness_ann_act_ok :
    SatisfiesActivationQC relu (reindexActQC actAugWitnessEquiv '' reluQCSet 2) ∧
      witnessReluQ ∈ reindexActQC actAugWitnessEquiv '' reluQCSet 2 ∧ witnessReluQ.IsSymm := by
  refine ⟨satisfiesActivationQC_reindex actAugWitnessEquiv (satisfiesActivationQC_reluQCSet 2),
    ?_, ?_⟩
  · rw [witnessReluQ_def]
    exact ⟨reluQCMatrix (d := 2) 1 0 0 0, mem_reluQCSet_iff.mpr
      ⟨1, 0, 0, 0, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, rfl⟩, rfl⟩
  · rw [witnessReluQ_def]
    exact isSymm_reindexActQC actAugWitnessEquiv (isSymm_reluQCMatrix 1 0 0 0)

/-- **Joint Safety and Ellipsoidal Safe-Set Witness** (`Theorem III.1` and `\eqref{eq:ell}`):
`witnessReLUNet` certifies both `ANN.satisfiesOutputRiskAwareQC_of_lmi` and
`ANN.ellipsoidSafeSet_of_lmi` on `Fin 2` with `Cov = (1/4)I₂`, `ε = 1/2`, and `E = [[2]] ≻ 0`. -/
theorem witness_joint_safety_and_ellipsoid_certification :
    let Cov := reachabilityCov
    let ε : ℝ := 1 / 2
    let Hx : Set (Matrix (Fin witnessReLUNet.inDim ⊕ Unit)
        (Fin witnessReLUNet.inDim ⊕ Unit) ℝ) :=
      {H | SatisfiesRiskAwareQC (momentAmbiguitySet 0 Cov) ε H}
    let Qphi := reindexActQC actAugWitnessEquiv '' reluQCSet 2
    Cov.PosDef ∧ witnessOutputE.PosDef ∧
      SatisfiesRiskAwareQCSet (momentAmbiguitySet 0 Cov) ε Hx ∧ SatisfiesActivationQC relu Qphi ∧
      -witnessInputP ∈ Hx ∧ witnessReluQ ∈ Qphi ∧
      (ellipsoidSpecMatrix witnessOutputC witnessOutputE).IsSymm ∧
      ANN.liftInMatrix witnessReLUNet witnessInputP +
        ANN.liftMidMatrix witnessReLUNet witnessReluQ +
        ANN.liftOutMatrix witnessReLUNet (ellipsoidSpecMatrix witnessOutputC witnessOutputE) ≤ 0 ∧
      SatisfiesOutputRiskAwareQC (momentAmbiguitySet 0 Cov) ε
        (witnessReLUNet.realize relu) (ellipsoidSpecMatrix witnessOutputC witnessOutputE) ∧
      wcCvar (momentAmbiguitySet 0 Cov) ε
        (fun x : EuclideanSpace ℝ (Fin witnessReLUNet.inDim) ↦
          (witnessOutputC *ᵥ Sum.elim x.ofLp (witnessReLUNet.realize relu x.ofLp)) ⬝ᵥ
            witnessOutputE⁻¹ *ᵥ
              (witnessOutputC *ᵥ Sum.elim x.ofLp (witnessReLUNet.realize relu x.ofLp)) - 1) ≤ 0 ∧
      witnessReLUNet.realize relu ![1, 2] ⟨0, by decide⟩ = 3 := by
  have hCov : reachabilityCov.PosDef := posDef_reachabilityCov
  have hE : witnessOutputE.PosDef := by
    rw [witnessOutputE_def]; exact Matrix.PosDef.one.smul (by norm_num)
  obtain ⟨hIn, hP, hPsymm⟩ := witness_ann_in_ok
  obtain ⟨hAct, hQ, hQsymm⟩ := witness_ann_act_ok
  have hS := isSymm_ellipsoidSpecMatrix witnessOutputC hE
  have hLMI : ANN.liftInMatrix witnessReLUNet witnessInputP +
      ANN.liftMidMatrix witnessReLUNet witnessReluQ +
      ANN.liftOutMatrix witnessReLUNet (ellipsoidSpecMatrix witnessOutputC witnessOutputE) ≤ 0 := by
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨((isSymm_ann_liftIn _ hPsymm).add (isSymm_ann_liftMid _ hQsymm)).add
      (isSymm_ann_liftOut _ hS), fun v ↦ ?_⟩
    simp only [add_mulVec, dotProduct_add, witness_ann_liftIn_quadForm,
      witness_ann_liftMid_quadForm]
    erw [witness_ann_liftOut_quadForm witnessOutputC witnessOutputE v]
    have hEinv : witnessOutputE⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [witnessOutputE_def, inv_smul_one (c := (2 : ℝ)) (by norm_num)]; norm_num
    have hC : (witnessOutputC *ᵥ Sum.elim (fun i : Fin 2 ↦ v (Sum.inl (annIdx0 i)))
        (fun _ : Fin 1 ↦ v (Sum.inl (annIdx1 0)) + v (Sum.inl (annIdx1 1)))) 0 =
        v (Sum.inl (annIdx1 0)) + v (Sum.inl (annIdx1 1)) := by
      simp [witnessOutputC_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hEinv, quadForm_smul_one, dotProduct, Fin.sum_univ_one]; erw [hC]
    have hsq0 := sq_nonneg (v (Sum.inl (annIdx0 0)) - v (Sum.inl (annIdx1 0)))
    have hsq1 := sq_nonneg (v (Sum.inl (annIdx0 1)) - v (Sum.inl (annIdx1 1)))
    have hsq2 := sq_nonneg (v (Sum.inl (annIdx1 0)) - v (Sum.inl (annIdx1 1)))
    linarith
  have hOut := ANN.satisfiesOutputRiskAwareQC_of_lmi witnessReLUNet relu hCov.posSemidef
    (by norm_num) (by norm_num) measurable_relu hIn hAct hP hQ hS hLMI
  have hEll := ANN.ellipsoidSafeSet_of_lmi witnessReLUNet relu hCov.posSemidef
    (by norm_num) (by norm_num) measurable_relu witnessOutputC hIn hAct hP hQ hE hLMI
  have hVal : witnessReLUNet.realize relu ![1, 2] ⟨0, by decide⟩ = 3 := by
    rw [witnessReLUNet_realize_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show relu 1 = NeuralNetwork.relu 1 from rfl, show relu 2 = NeuralNetwork.relu 2 from rfl,
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num),
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hCov, hE, hIn, hAct, hP, hQ, hS, hLMI, hOut, hEll, hVal⟩

/-- **Closed-Loop LTI Ellipsoidal Reachability Witness (Section IV.A)**: using `reachabilityA`,
`reachabilityB`, `witnessReLUNet`, `Cov = (1/4)I₂`, `ε = 1/2`, and `E = 4I₂ ≻ 0`, certifies
`ANN.ltiReachabilityEllipsoid_of_lmi`. -/
theorem witness_lti_reachability_certification :
    reachabilityCov.PosDef ∧ witnessReachE.PosDef ∧
      ANN.liftInMatrix witnessReLUNet witnessInputP +
        ANN.liftMidMatrix witnessReLUNet witnessReluQ +
        ANN.liftOutMatrix witnessReLUNet
          (ellipsoidSpecMatrix (ltiOutputMatrix reachabilityA reachabilityB) witnessReachE) ≤ 0 ∧
      wcCvar (momentAmbiguitySet 0 reachabilityCov) (1 / 2)
        (fun x : EuclideanSpace ℝ (Fin witnessReLUNet.inDim) ↦
          let xNext := ltiNextState reachabilityA reachabilityB (witnessReLUNet.realize relu) x.ofLp
          xNext ⬝ᵥ witnessReachE⁻¹ *ᵥ xNext - 1) ≤ 0 ∧
      ltiNextState reachabilityA reachabilityB (witnessReLUNet.realize relu) ![1, 2] 0 = -2.8 := by
  have hCov : reachabilityCov.PosDef := posDef_reachabilityCov
  have hE : witnessReachE.PosDef := by
    rw [witnessReachE_def]; exact Matrix.PosDef.one.smul (by norm_num)
  obtain ⟨hIn, hP, hPsymm⟩ := witness_ann_in_ok
  obtain ⟨hAct, hQ, hQsymm⟩ := witness_ann_act_ok
  have hS := isSymm_ellipsoidSpecMatrix (ltiOutputMatrix reachabilityA reachabilityB) hE
  have hLMI : ANN.liftInMatrix witnessReLUNet witnessInputP +
      ANN.liftMidMatrix witnessReLUNet witnessReluQ +
      ANN.liftOutMatrix witnessReLUNet
        (ellipsoidSpecMatrix (ltiOutputMatrix reachabilityA reachabilityB) witnessReachE) ≤ 0 := by
    rw [Matrix.le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨((isSymm_ann_liftIn _ hPsymm).add (isSymm_ann_liftMid _ hQsymm)).add
      (isSymm_ann_liftOut _ hS), fun v ↦ ?_⟩
    simp only [add_mulVec, dotProduct_add, witness_ann_liftIn_quadForm,
      witness_ann_liftMid_quadForm]
    erw [witness_ann_liftOut_quadForm (ltiOutputMatrix reachabilityA reachabilityB) witnessReachE v]
    set x0 := v (Sum.inl (annIdx0 0)); set x1 := v (Sum.inl (annIdx0 1))
    set y0 := v (Sum.inl (annIdx1 0)); set y1 := v (Sum.inl (annIdx1 1))
    let xVec : Fin 2 → ℝ := fun i ↦ v (Sum.inl (annIdx0 i))
    let outVec : Fin 1 → ℝ := fun _ ↦ y0 + y1
    have hC0 : (ltiOutputMatrix reachabilityA reachabilityB *ᵥ Sum.elim xVec outVec) 0 =
        0.2 * x0 - y0 - y1 := by
      rw [ltiOutputMatrix_mulVec_elim]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xVec, outVec, x0]; ring
    have hC1 : (ltiOutputMatrix reachabilityA reachabilityB *ᵥ Sum.elim xVec outVec) 1 =
        0.1 * x0 + 0.3 * x1 := by
      rw [ltiOutputMatrix_mulVec_elim]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, xVec, outVec, x0, x1]
    have hEinv : witnessReachE⁻¹ = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [witnessReachE_def, inv_smul_one (c := (4 : ℝ)) (by norm_num)]; norm_num
    have hV : ltiOutputMatrix reachabilityA reachabilityB *ᵥ Sum.elim xVec outVec =
        ![0.2 * x0 - y0 - y1, 0.1 * x0 + 0.3 * x1] := by
      ext k; fin_cases k <;> [exact hC0; exact hC1]
    erw [hV, hEinv, quadForm_smul_one, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    set u0 := x0 - y0; set u1 := x1 - y1
    have h3 : (0.2 * u0 + (-0.8) * y0 + (-1) * y1) ^ 2 ≤
        3 * ((0.2 * u0) ^ 2 + ((-0.8) * y0) ^ 2 + ((-1) * y1) ^ 2) := by
      nlinarith [sq_nonneg (0.2 * u0 - (-0.8) * y0), sq_nonneg (0.2 * u0 - (-1) * y1),
        sq_nonneg ((-0.8) * y0 - (-1) * y1)]
    have h4 : (0.1 * u0 + 0.3 * u1 + 0.1 * y0 + 0.3 * y1) ^ 2 ≤
        4 * ((0.1 * u0) ^ 2 + (0.3 * u1) ^ 2 + (0.1 * y0) ^ 2 + (0.3 * y1) ^ 2) := by
      nlinarith [sq_nonneg (0.1 * u0 - 0.3 * u1), sq_nonneg (0.1 * u0 - 0.1 * y0),
        sq_nonneg (0.1 * u0 - 0.3 * y1), sq_nonneg (0.3 * u1 - 0.1 * y0),
        sq_nonneg (0.3 * u1 - 0.3 * y1), sq_nonneg (0.1 * y0 - 0.3 * y1)]
    rw [show 0.2 * x0 - y0 - y1 = 0.2 * u0 + (-0.8) * y0 + (-1) * y1 by dsimp [u0]; ring,
      show 0.1 * x0 + 0.3 * x1 = 0.1 * u0 + 0.3 * u1 + 0.1 * y0 + 0.3 * y1 by
        dsimp [u0, u1]; ring]
    nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg y0, sq_nonneg y1]
  have hReach := ANN.ltiReachabilityEllipsoid_of_lmi witnessReLUNet relu hCov.posSemidef
    (by norm_num) (by norm_num) measurable_relu reachabilityA reachabilityB hIn hAct hP hQ hE hLMI
  have hNext : ltiNextState reachabilityA reachabilityB (witnessReLUNet.realize relu) ![1, 2] 0 =
      -2.8 := by
    rw [show ltiNextState reachabilityA reachabilityB (witnessReLUNet.realize relu) ![1, 2] =
      reachabilityA *ᵥ ![1, 2] + reachabilityB *ᵥ witnessReLUNet.realize relu ![1, 2] from
        ltiNextState_def _ _ _ _]
    have hr : witnessReLUNet.realize relu ![1, 2] ⟨0, by decide⟩ = relu 1 + relu 2 := by
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using witnessReLUNet_realize_apply ![1, 2]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, reachabilityA_apply, reachabilityB_apply,
      Fin.isValue]
    erw [hr]
    rw [show relu 1 = NeuralNetwork.relu 1 from rfl, show relu 2 = NeuralNetwork.relu 2 from rfl,
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num),
      NeuralNetwork.relu_eq_self_of_nonneg (by norm_num)]
    norm_num
  exact ⟨hCov, hE, hLMI, hReach, hNext⟩

end ANNWitness

end Papers.arxiv_2509_17413

end
