module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kusch, Steffen Schotthöfer, Alexandra
   Walter, "An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical
   Low-Rank Training", arXiv:2502.03006, https://arxiv.org/abs/2502.03006, DOI:
   https://doi.org/10.1137/25m1730673. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Optimization.FirstOrder.Smoothness
public import TauCeti.Dynamics.Flow.OfLipschitz
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Definitions and Core API for Augmented Backward-Corrected PSI (`arXiv:2502.03006`)

This module formalizes the foundational definitions, Frobenius inner-product and low-rank
tangent-space geometry, continuous and discrete dynamical low-rank integrators, and standing
assumptions from Sections 2–4 and Section 5.1 of Jonas Kusch, Steffen Schotthöfer, and Alexandra
Walter, *"An Augmented Backward-Corrected Projector Splitting Integrator for Dynamical Low-Rank
Training"* (`arXiv:2502.03006`, `Augmented_backward_corr_PSI.tex`):

* **Section 2.1**: Feed-forward neural networks (`FeedForwardNet`), empirical full-dataset and
  mini-batch loss/gradient operators with exact uniform-batch unbiasedness
  (`mean_miniBatchLoss_eq_fullDatasetLoss`, `mean_miniBatchGrad_eq_fullDatasetGrad`), stochastic
  gradient descent (`sgdStep`), and continuous gradient flow (`lipschitzWith_neg_grad`,
  `gradFlow`).
* **Section 2.2**: Fixed-rank manifold (`lowRankManifold`), orthonormal column-space projectors
  (`basisProj`), Frobenius trace/adjoint/isometry lemmas (`frobenius_inner_eq_trace`,
  `frobenius_norm_sq_eq_trace`, `frobenius_inner_mul_right`, `frobenius_inner_mul_left`,
  `norm_left_mul_of_orthonormal`, `norm_right_mul_transpose_of_orthonormal`,
  `norm_mul_of_orthonormal`), factored tangent-space projections (`factoredTangentProj`,
  `mul_colProj_eq_zero_of_mul_eq_zero`, `rowProj_mul_eq_zero_of_mul_eq_zero`,
  `rank_factored_of_isUnit`, `colProj_factored_of_isUnit`, `rowProj_factored_of_isUnit`,
  `lowRankTangentProj_factored_of_isUnit`), variational tangent projection
  (`norm_sub_sq_eq_norm_sub_lowRankTangentProj_sq_add`, `norm_sub_lowRankTangentProj_le`), and
  flat submanifolds (`submanifoldK`, `submanifoldS`, `submanifoldL`).
* **Section 3**: Continuous step relations for fixed-rank BUG (`IsBUGStep`), original PSI
  (`IsPSIStep`), and backward-corrected PSI (`IsBCPSIStep`).
* **Section 4**: Orthonormal range augmentation (`IsOrthoAugmentation`, `canonicalOrthoAug`),
  continuous abc-PSI (`IsContABCPSIStep`), matrix chain-rule identities
  (`hasFDerivAt_comp_right_transpose`, `hasFDerivAt_comp_left_transpose`, `hasDerivAt_mul_const`,
  `hasDerivAt_const_mul`, `hasDerivAt_const_mul_transpose`, `hasDerivAt_comp_hasFDerivAt`), and
  discrete Algorithm 1 (`ABCPSIState`, `abcPSIStep`, `abcPSIIter`, `abcPSIStep_preTrunc_eq`,
  `norm_abcPSIStep_trunc_le`, `lowRankTangentProj_basisProj_aug_eq`,
  `norm_lowRankTangentProj_le_norm_basisProj_aug`).
* **Section 5.1**: Tangent-residual equivalence (`norm_sub_lowRankTangentProj_le_iff_exists_decomp`)
  and singular-core extension (`norm_compl_basisProj_mul_le_of_rank_residual`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_03006

open Filter Set Topology
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

/-! ### 1. Section 2.1: Neural Network Training, Mini-Batch Expectations, SGD & Gradient Flow -/

/-- An $L$-layer feed-forward neural network with layer dimensions `dims : Fin (L + 1) → ℕ`. -/
structure FeedForwardNet {L : ℕ} (dims : Fin (L + 1) → ℕ) where
  /-- Layer weight matrices $W^l$ for $l = 0, \dots, L - 1$. -/
  weights : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ
  /-- Layer bias vectors $b^l$ for $l = 0, \dots, L - 1$. -/
  biases : (l : Fin L) → Fin (dims l.succ) → ℝ
  /-- Layer activation functions $\sigma_l$. -/
  activations : (l : Fin L) → (Fin (dims l.succ) → ℝ) → (Fin (dims l.succ) → ℝ)

/-- Bias-free feed-forward neural network constructor setting `biases := 0`. -/
def FeedForwardNet.ofWeights {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (weights : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (activations : (l : Fin L) → (Fin (dims l.succ) → ℝ) → (Fin (dims l.succ) → ℝ)) :
    FeedForwardNet dims := ⟨weights, 0, activations⟩

theorem FeedForwardNet.ofWeights_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (weights : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (activations : (l : Fin L) → (Fin (dims l.succ) → ℝ) → (Fin (dims l.succ) → ℝ)) :
    FeedForwardNet.ofWeights weights activations = ⟨weights, 0, activations⟩ := by rfl

@[simp] theorem FeedForwardNet.ofWeights_weights {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (weights : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (activations : (l : Fin L) → (Fin (dims l.succ) → ℝ) → (Fin (dims l.succ) → ℝ)) :
    (FeedForwardNet.ofWeights weights activations).weights = weights := by rfl

@[simp] theorem FeedForwardNet.ofWeights_biases {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (weights : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (activations : (l : Fin L) → (Fin (dims l.succ) → ℝ) → (Fin (dims l.succ) → ℝ)) :
    (FeedForwardNet.ofWeights weights activations).biases = 0 := by rfl

@[simp] theorem FeedForwardNet.ofWeights_activations {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (weights : (l : Fin L) → Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (activations : (l : Fin L) → (Fin (dims l.succ) → ℝ) → (Fin (dims l.succ) → ℝ)) :
    (FeedForwardNet.ofWeights weights activations).activations = activations := by rfl

/-- Recursive layer evaluation $a^k(x) \in \mathbb{R}^{n_k}$ for $0 \le k \le L$. -/
def FeedForwardNet.evalLayer {L : ℕ} {dims : Fin (L + 1) → ℕ} (N : FeedForwardNet dims) :
    (k : ℕ) → (hk : k ≤ L) → (Fin (dims 0) → ℝ) → (Fin (dims ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ)
  | 0, _, x => x ∘ Fin.cast (congrArg dims (Fin.ext (Nat.zero_mod (L + 1)).symm))
  | k + 1, hk, x =>
      let l : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      N.activations l (N.weights l *ᵥ N.evalLayer k (Nat.le_of_succ_le hk) x + N.biases l)

@[simp] theorem FeedForwardNet.evalLayer_zero {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (N : FeedForwardNet dims) (hk : 0 ≤ L) (x : Fin (dims 0) → ℝ) :
    N.evalLayer 0 hk x =
      x ∘ Fin.cast (congrArg dims (Fin.ext (Nat.zero_mod (L + 1)).symm)) := by rfl

@[simp] theorem FeedForwardNet.evalLayer_succ {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (N : FeedForwardNet dims) (k : ℕ) (hk : k + 1 ≤ L) (x : Fin (dims 0) → ℝ) :
    N.evalLayer (k + 1) hk x =
      let l : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      N.activations l (N.weights l *ᵥ N.evalLayer k (Nat.le_of_succ_le hk) x + N.biases l) := by rfl

/-- Full feed-forward network evaluation $\mathcal{N}(x) = a^L(x) \in \mathbb{R}^{n_L}$. -/
def FeedForwardNet.eval {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (N : FeedForwardNet dims) (x : Fin (dims 0) → ℝ) : Fin (dims (Fin.last L)) → ℝ :=
  N.evalLayer L le_rfl x

theorem FeedForwardNet.eval_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (N : FeedForwardNet dims) : N.eval = N.evalLayer L le_rfl := by rfl

@[simp] theorem FeedForwardNet.eval_apply {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (N : FeedForwardNet dims) (x : Fin (dims 0) → ℝ) :
    N.eval x = N.evalLayer L le_rfl x := by rfl

/-- Empirical full-dataset loss $\mathcal{L}(W; \mathcal{X}, \mathcal{Y}) = \frac{1}{s}\sum_{j=1}^s
\mathcal{L}(W; x_j, y_j)$. -/
noncomputable def fullDatasetLoss {W_type X Y : Type*} {s : ℕ}
    (sampleLoss : W_type → X → Y → ℝ) (dataX : Fin s → X) (dataY : Fin s → Y) (W : W_type) : ℝ :=
  (s : ℝ)⁻¹ * ∑ j : Fin s, sampleLoss W (dataX j) (dataY j)

theorem fullDatasetLoss_def {W_type X Y : Type*} {s : ℕ}
    (sampleLoss : W_type → X → Y → ℝ) (dataX : Fin s → X) (dataY : Fin s → Y) :
    fullDatasetLoss sampleLoss dataX dataY =
      fun W ↦ (s : ℝ)⁻¹ * ∑ j : Fin s, sampleLoss W (dataX j) (dataY j) := by rfl

@[simp] theorem fullDatasetLoss_apply {W_type X Y : Type*} {s : ℕ}
    (sampleLoss : W_type → X → Y → ℝ) (dataX : Fin s → X) (dataY : Fin s → Y) (W : W_type) :
    fullDatasetLoss sampleLoss dataX dataY W =
      (s : ℝ)⁻¹ * ∑ j : Fin s, sampleLoss W (dataX j) (dataY j) := by rfl

/-- Mini-batch loss $\ell(W; \mathcal{X}_\xi, \mathcal{Y}_\xi) = \frac{1}{b}\sum_{i=1}^b
\mathcal{L}(W; x_{\xi_i}, y_{\xi_i})$. -/
noncomputable def miniBatchLoss {W_type X Y : Type*} {s b : ℕ}
    (sampleLoss : W_type → X → Y → ℝ) (dataX : Fin s → X) (dataY : Fin s → Y)
    (ξ : Fin b → Fin s) (W : W_type) : ℝ :=
  (b : ℝ)⁻¹ * ∑ i : Fin b, sampleLoss W (dataX (ξ i)) (dataY (ξ i))

theorem miniBatchLoss_def {W_type X Y : Type*} {s b : ℕ}
    (sampleLoss : W_type → X → Y → ℝ) (dataX : Fin s → X) (dataY : Fin s → Y)
    (ξ : Fin b → Fin s) :
    miniBatchLoss sampleLoss dataX dataY ξ =
      fun W ↦ (b : ℝ)⁻¹ * ∑ i : Fin b, sampleLoss W (dataX (ξ i)) (dataY (ξ i)) := by rfl

@[simp] theorem miniBatchLoss_apply {W_type X Y : Type*} {s b : ℕ}
    (sampleLoss : W_type → X → Y → ℝ) (dataX : Fin s → X) (dataY : Fin s → Y)
    (ξ : Fin b → Fin s) (W : W_type) :
    miniBatchLoss sampleLoss dataX dataY ξ W =
      (b : ℝ)⁻¹ * ∑ i : Fin b, sampleLoss W (dataX (ξ i)) (dataY (ξ i)) := by rfl

/-- Empirical full-dataset gradient $\frac{1}{s}\sum_{j=1}^s \nabla_W \mathcal{L}(W; x_j, y_j)$. -/
noncomputable def fullDatasetGrad {W_type X Y E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (sampleGrad : W_type → X → Y → E) (dataX : Fin s → X) (dataY : Fin s → Y) (W : W_type) : E :=
  (s : ℝ)⁻¹ • ∑ j : Fin s, sampleGrad W (dataX j) (dataY j)

theorem fullDatasetGrad_def {W_type X Y E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (sampleGrad : W_type → X → Y → E) (dataX : Fin s → X) (dataY : Fin s → Y) :
    fullDatasetGrad sampleGrad dataX dataY =
      fun W ↦ (s : ℝ)⁻¹ • ∑ j : Fin s, sampleGrad W (dataX j) (dataY j) := by rfl

@[simp] theorem fullDatasetGrad_apply {W_type X Y E : Type*} [AddCommGroup E] [Module ℝ E] {s : ℕ}
    (sampleGrad : W_type → X → Y → E) (dataX : Fin s → X) (dataY : Fin s → Y) (W : W_type) :
    fullDatasetGrad sampleGrad dataX dataY W =
      (s : ℝ)⁻¹ • ∑ j : Fin s, sampleGrad W (dataX j) (dataY j) := by rfl

/-- Mini-batch gradient $\frac{1}{b}\sum_{i=1}^b \nabla_W \mathcal{L}(W; x_{\xi_i}, y_{\xi_i})$. -/
noncomputable def miniBatchGrad {W_type X Y E : Type*} [AddCommGroup E] [Module ℝ E] {s b : ℕ}
    (sampleGrad : W_type → X → Y → E) (dataX : Fin s → X) (dataY : Fin s → Y)
    (ξ : Fin b → Fin s) (W : W_type) : E :=
  (b : ℝ)⁻¹ • ∑ i : Fin b, sampleGrad W (dataX (ξ i)) (dataY (ξ i))

theorem miniBatchGrad_def {W_type X Y E : Type*} [AddCommGroup E] [Module ℝ E] {s b : ℕ}
    (sampleGrad : W_type → X → Y → E) (dataX : Fin s → X) (dataY : Fin s → Y)
    (ξ : Fin b → Fin s) :
    miniBatchGrad sampleGrad dataX dataY ξ =
      fun W ↦ (b : ℝ)⁻¹ • ∑ i : Fin b, sampleGrad W (dataX (ξ i)) (dataY (ξ i)) := by rfl

@[simp] theorem miniBatchGrad_apply {W_type X Y E : Type*} [AddCommGroup E] [Module ℝ E] {s b : ℕ}
    (sampleGrad : W_type → X → Y → E) (dataX : Fin s → X) (dataY : Fin s → Y)
    (ξ : Fin b → Fin s) (W : W_type) :
    miniBatchGrad sampleGrad dataX dataY ξ W =
      (b : ℝ)⁻¹ • ∑ i : Fin b, sampleGrad W (dataX (ξ i)) (dataY (ξ i)) := by rfl

/-- Exact unbiasedness of uniform-batch vector/matrix gradients over `ξ : Fin b → Fin s`. -/
theorem mean_miniBatchGrad_eq_fullDatasetGrad {W_type X Y E : Type*}
    [AddCommGroup E] [Module ℝ E] {s b : ℕ} [NeZero s] [NeZero b]
    (sampleGrad : W_type → X → Y → E) (dataX : Fin s → X) (dataY : Fin s → Y) (W : W_type) :
    (Fintype.card (Fin b → Fin s) : ℝ)⁻¹ •
        ∑ ξ : Fin b → Fin s, miniBatchGrad sampleGrad dataX dataY ξ W =
      fullDatasetGrad sampleGrad dataX dataY W := by
  let f : Fin s → E := fun j ↦ sampleGrad W (dataX j) (dataY j)
  have hslot : ∀ i : Fin b, ∑ ξ : Fin b → Fin s, f (ξ i) =
      ((Fintype.card (Fin b → Fin s) : ℝ) * (s : ℝ)⁻¹) • ∑ j : Fin s, f j := by
    intro i
    let e := Equiv.piSplitAt i (fun _ : Fin b ↦ Fin s)
    let R := {k : Fin b // k ≠ i} → Fin s
    have hcard : (Fintype.card (Fin b → Fin s) : ℝ) = (s : ℝ) * (Fintype.card R : ℝ) := by
      have hNat : Fintype.card (Fin b → Fin s) = s * Fintype.card R :=
        (Fintype.card_congr e).trans ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin]))
      exact_mod_cast hNat
    have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    have hsum : ∑ ξ : Fin b → Fin s, f (ξ i) = (Fintype.card R : ℝ) • ∑ j : Fin s, f j := by
      calc ∑ ξ : Fin b → Fin s, f (ξ i)
          = ∑ p : Fin s × R, f p.1 := Fintype.sum_equiv e _ (fun p ↦ f p.1) (fun _ ↦ rfl)
        _ = ∑ j : Fin s, ∑ _r : R, f j := Fintype.sum_prod_type _
        _ = (Fintype.card R : ℝ) • ∑ j : Fin s, f j := by
              simp [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul, Finset.smul_sum]
    rw [hsum, hcard]
    congr 1
    field_simp [hs]
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hN : (Fintype.card (Fin b → Fin s) : ℝ) ≠ 0 := by
    have : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [miniBatchGrad_apply, fullDatasetGrad_apply, ← Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [f, hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1; field_simp [hb, hN]

/-- Exact unbiasedness of uniform-batch scalar losses over `ξ : Fin b → Fin s`. -/
theorem mean_miniBatchLoss_eq_fullDatasetLoss {W_type X Y : Type*} {s b : ℕ}
    [NeZero s] [NeZero b] (sampleLoss : W_type → X → Y → ℝ)
    (dataX : Fin s → X) (dataY : Fin s → Y) (W : W_type) :
    (Fintype.card (Fin b → Fin s) : ℝ)⁻¹ *
        ∑ ξ : Fin b → Fin s, miniBatchLoss sampleLoss dataX dataY ξ W =
      fullDatasetLoss sampleLoss dataX dataY W :=
  mean_miniBatchGrad_eq_fullDatasetGrad sampleLoss dataX dataY W

/-- Fréchet derivative of `fullDatasetLoss` in terms of `fullDatasetGrad`. -/
theorem hasFDerivAt_fullDatasetLoss {E X Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : ℕ} (sampleLoss : E → X → Y → ℝ) (sampleGrad : E → X → Y → E)
    (dataX : Fin s → X) (dataY : Fin s → Y) (W : E)
    (hgrad : ∀ j : Fin s, HasFDerivAt (fun W' ↦ sampleLoss W' (dataX j) (dataY j))
      (innerSL ℝ (sampleGrad W (dataX j) (dataY j))) W) :
    HasFDerivAt (fullDatasetLoss sampleLoss dataX dataY)
      (innerSL ℝ (fullDatasetGrad sampleGrad dataX dataY W)) W := by
  have hsum : HasFDerivAt (fun W' ↦ ∑ j : Fin s, sampleLoss W' (dataX j) (dataY j))
      (∑ j : Fin s, innerSL ℝ (sampleGrad W (dataX j) (dataY j))) W :=
    HasFDerivAt.fun_sum fun j _ ↦ hgrad j
  convert hsum.const_smul (s : ℝ)⁻¹ using 1
  · ext W'; simp [fullDatasetLoss_apply, smul_eq_mul]
  · rw [fullDatasetGrad_apply, map_smul, map_sum]

/-- Fréchet derivative of `miniBatchLoss` in terms of `miniBatchGrad`. -/
theorem hasFDerivAt_miniBatchLoss {E X Y : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s b : ℕ} (sampleLoss : E → X → Y → ℝ) (sampleGrad : E → X → Y → E)
    (dataX : Fin s → X) (dataY : Fin s → Y) (ξ : Fin b → Fin s) (W : E)
    (hgrad : ∀ j : Fin s, HasFDerivAt (fun W' ↦ sampleLoss W' (dataX j) (dataY j))
      (innerSL ℝ (sampleGrad W (dataX j) (dataY j))) W) :
    HasFDerivAt (miniBatchLoss sampleLoss dataX dataY ξ)
      (innerSL ℝ (miniBatchGrad sampleGrad dataX dataY ξ W)) W := by
  have hsum : HasFDerivAt (fun W' ↦ ∑ i : Fin b, sampleLoss W' (dataX (ξ i)) (dataY (ξ i)))
      (∑ i : Fin b, innerSL ℝ (sampleGrad W (dataX (ξ i)) (dataY (ξ i)))) W :=
    HasFDerivAt.fun_sum fun i _ ↦ hgrad (ξ i)
  convert hsum.const_smul (b : ℝ)⁻¹ using 1
  · ext W'; simp [miniBatchLoss_apply, smul_eq_mul]
  · rw [miniBatchGrad_apply, map_smul, map_sum]

/-- One stochastic gradient descent step $W_{k+1} = W_k - h \, g(W_k)$. -/
def sgdStep {m n : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := W - h • g W

theorem sgdStep_def {m n : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ) : sgdStep g h = fun W ↦ W - h • g W := by rfl

@[simp] theorem sgdStep_apply {m n : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) : sgdStep g h W = W - h • g W := by rfl

/-- Negative gradient vector field `-g` is `c_l.toNNReal`-Lipschitz under `HasLipschitzGrad`. -/
theorem lipschitzWith_neg_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c_l : ℝ} {ℓ : E → ℝ} {g : E → E} (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) :
    LipschitzWith c_l.toNNReal (-g) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Pi.neg_apply, Pi.neg_apply, dist_neg_neg, dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal c_l hsmooth.nonneg]
  exact hsmooth.lipschitz x y

section GradFlow

variable {m n : ℕ} {c_l : ℝ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
  {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}

/-- Continuous gradient flow $W(t)$ solving $\dot{W}(t) = -g(W(t))$, $W(0) = W_0$
(`\eqref{eq:gradflow}`). -/
noncomputable def gradFlow (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t : ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth) t W₀

theorem gradFlow_def (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t : ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    gradFlow hsmooth t W₀ =
      TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth) t W₀ := by rfl

@[simp] theorem gradFlow_zero (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) : gradFlow hsmooth 0 W₀ = W₀ :=
  (TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth)).map_zero' W₀

theorem gradFlow_add (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t₁ t₂ : ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    gradFlow hsmooth (t₁ + t₂) W₀ = gradFlow hsmooth t₁ (gradFlow hsmooth t₂ W₀) :=
  (TauCeti.flowOfLipschitz (-g) (lipschitzWith_neg_grad hsmooth)).map_add t₁ t₂ W₀

theorem hasDerivAt_gradFlow (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t : ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun τ ↦ gradFlow hsmooth τ W₀) (-g (gradFlow hsmooth t W₀)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_neg_grad hsmooth) W₀ t

theorem gradFlow_eq_sub_integral (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t : ℝ)
    (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    gradFlow hsmooth t W₀ = W₀ - ∫ τ in (0 : ℝ)..t, g (gradFlow hsmooth τ W₀) := by
  have hint := TauCeti.flowOfLipschitz_eq_add_integral (lipschitzWith_neg_grad hsmooth) W₀ t
  rw [gradFlow_def] at ⊢
  rw [hint]
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, sub_eq_add_neg]; rfl

theorem gradFlow_eq_sub_intervalIntegral (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g)
    (t₀ t₁ : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    gradFlow hsmooth t₁ W₀ =
      gradFlow hsmooth t₀ W₀ - ∫ τ in t₀..t₁, g (gradFlow hsmooth τ W₀) := by
  have hdiff : Differentiable ℝ (fun τ ↦ gradFlow hsmooth τ W₀) :=
    fun τ ↦ (hasDerivAt_gradFlow hsmooth τ W₀).differentiableAt
  have hcont : Continuous (fun τ ↦ -g (gradFlow hsmooth τ W₀)) :=
    (hsmooth.continuous_grad.comp hdiff.continuous).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_gradFlow hsmooth τ W₀) (hcont.intervalIntegrable t₀ t₁)
  rw [intervalIntegral.integral_neg] at hftc
  calc gradFlow hsmooth t₁ W₀
      = gradFlow hsmooth t₀ W₀ + (gradFlow hsmooth t₁ W₀ - gradFlow hsmooth t₀ W₀) := by abel
    _ = gradFlow hsmooth t₀ W₀ - ∫ τ in t₀..t₁, g (gradFlow hsmooth τ W₀) := by
          rw [← hftc, sub_eq_add_neg]

theorem norm_gradFlow_sub_gradFlow_le (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (t : ℝ)
    (W₁ W₂ : Matrix (Fin m) (Fin n) ℝ) :
    ‖gradFlow hsmooth t W₁ - gradFlow hsmooth t W₂‖ ≤ Real.exp (c_l * |t|) * ‖W₁ - W₂‖ := by
  have hdist :=
    (TauCeti.lipschitzWith_flowOfLipschitz (lipschitzWith_neg_grad hsmooth) t).dist_le_mul W₁ W₂
  rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_nonneg _),
    Real.coe_toNNReal c_l hsmooth.nonneg] at hdist

theorem norm_gradFlow_sub_gradFlow_time_le {B : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    (t₀ t₁ : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    ‖gradFlow hsmooth t₁ W₀ - gradFlow hsmooth t₀ W₀‖ ≤ B * |t₁ - t₀| := by
  have heq : gradFlow hsmooth t₁ W₀ - gradFlow hsmooth t₀ W₀ =
      -∫ τ in t₀..t₁, g (gradFlow hsmooth τ W₀) := by
    rw [gradFlow_eq_sub_intervalIntegral hsmooth t₀ t₁ W₀]; abel
  rw [heq, norm_neg]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hB _

theorem norm_gradFlow_sub_self_le {B : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad c_l ℓ g) (hB : ∀ W, ‖g W‖ ≤ B)
    (t : ℝ) (W₀ : Matrix (Fin m) (Fin n) ℝ) :
    ‖gradFlow hsmooth t W₀ - W₀‖ ≤ B * |t| := by
  simpa using norm_gradFlow_sub_gradFlow_time_le hsmooth hB 0 t W₀

end GradFlow

/-! ### 2. Section 2.2: Low-Rank Manifold, Projectors, Flat Subspaces & Variational Projection -/

/-- The fixed-rank set $\mathcal{M}_r = \{Y \in \mathbb{R}^{m \times n} \mid
\mathrm{rank}(Y) = r\}$. -/
def lowRankManifold (m n r : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) := {Y | Y.rank = r}

theorem lowRankManifold_def (m n r : ℕ) : lowRankManifold m n r = {Y | Y.rank = r} := by rfl

@[simp] theorem mem_lowRankManifold_iff {m n r : ℕ} {Y : Matrix (Fin m) (Fin n) ℝ} :
    Y ∈ lowRankManifold m n r ↔ Y.rank = r := by rfl

/-- Orthogonal column-space projector $P_U = U U^\top \in \mathbb{R}^{m \times m}$. -/
def basisProj {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin m) ℝ := U * Uᵀ

theorem basisProj_def {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) : basisProj U = U * Uᵀ := by rfl

@[simp] theorem basisProj_transpose {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    (basisProj U)ᵀ = basisProj U := by
  rw [basisProj_def, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem one_sub_basisProj_transpose {m r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    (1 - basisProj U)ᵀ = 1 - basisProj U := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, basisProj_transpose]

/-- Frobenius inner product $\langle A, B \rangle = \mathrm{tr}(A^\top B)$ on real matrices. -/
theorem frobenius_inner_eq_trace {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℝ) A B

/-- Squared Frobenius norm $\|A\|^2 = \mathrm{tr}(A^\top A)$ on real matrices. -/
theorem frobenius_norm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace]

/-- Right-factor adjointness $\langle A, B V^\top \rangle = \langle A V, B \rangle$. -/
theorem frobenius_inner_mul_right {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    ⟪A, B * Vᵀ⟫ = ⟪A * V, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᵀ * B) Vᵀ, Matrix.mul_assoc]

/-- Left-factor adjointness $\langle A, U B \rangle = \langle U^\top A, B \rangle$. -/
theorem frobenius_inner_mul_left {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin r) (Fin n) ℝ) :
    ⟪A, U * B⟫ = ⟪Uᵀ * A, B⟫ := by
  rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

section BasisProjOrthonormal

variable {p m n r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}

theorem basisProj_mul_self_of_orthonormal (hU : U.IsOrthonormalCols) :
    basisProj U * U = U := by
  rw [basisProj_def, Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU, Matrix.mul_one]

theorem transpose_mul_basisProj_of_orthonormal (hU : U.IsOrthonormalCols) :
    Uᵀ * basisProj U = Uᵀ := by
  rw [basisProj_def, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul]

theorem one_sub_basisProj_mul_self_of_orthonormal (hU : U.IsOrthonormalCols) :
    (1 - basisProj U) * U = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, basisProj_mul_self_of_orthonormal hU, sub_self]

theorem basisProj_idem_of_orthonormal (hU : U.IsOrthonormalCols) :
    basisProj U * basisProj U = basisProj U := by
  nth_rw 2 [basisProj_def]
  rw [← Matrix.mul_assoc, basisProj_mul_self_of_orthonormal hU, ← basisProj_def]

theorem one_sub_basisProj_idem_of_orthonormal (hU : U.IsOrthonormalCols) :
    (1 - basisProj U) * (1 - basisProj U) = 1 - basisProj U := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
    basisProj_idem_of_orthonormal hU]
  abel

theorem one_sub_basisProj_mul_eq_zero_iff_exists_mul (hU : U.IsOrthonormalCols)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    (1 - basisProj U) * M = 0 ↔ ∃ R : Matrix (Fin r) (Fin n) ℝ, M = U * R := by
  refine ⟨fun h ↦ ⟨Uᵀ * M, ?_⟩, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    rw [← Matrix.mul_assoc, ← basisProj_def, ← h]
  · rintro ⟨R, rfl⟩
    rw [← Matrix.mul_assoc, one_sub_basisProj_mul_self_of_orthonormal hU, Matrix.zero_mul]

theorem frobenius_inner_basisProj_eq_norm_sq (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin m) (Fin n) ℝ) : ⟪G, basisProj U * G⟫ = ‖basisProj U * G‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_inner_eq_trace, Matrix.transpose_mul,
    basisProj_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (basisProj U) (basisProj U) G,
    basisProj_idem_of_orthonormal hU]

theorem norm_left_mul_of_orthonormal (hU : U.IsOrthonormalCols)
    (C : Matrix (Fin r) (Fin n) ℝ) : ‖U * C‖ = ‖C‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U C, Matrix.isOrthonormalCols_iff.mp hU,
    Matrix.one_mul]

theorem norm_right_mul_transpose_of_orthonormal (hU : U.IsOrthonormalCols)
    (D : Matrix (Fin p) (Fin r) ℝ) : ‖D * Uᵀ‖ = ‖D‖ := by
  rw [← Matrix.frobenius_norm_transpose (D * Uᵀ), Matrix.transpose_mul,
    Matrix.transpose_transpose, norm_left_mul_of_orthonormal hU, Matrix.frobenius_norm_transpose]

theorem norm_transpose_mul_eq_norm_basisProj_mul (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin m) (Fin n) ℝ) : ‖Uᵀ * G‖ = ‖basisProj U * G‖ := by
  rw [basisProj_def, Matrix.mul_assoc, norm_left_mul_of_orthonormal hU]

theorem norm_sq_eq_add_basisProj_mul (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    ‖G‖ ^ 2 = ‖basisProj U * G‖ ^ 2 + ‖(1 - basisProj U) * G‖ ^ 2 := by
  have horth : ⟪basisProj U * G, (1 - basisProj U) * G⟫ = 0 := by
    rw [frobenius_inner_eq_trace, Matrix.transpose_mul, basisProj_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (basisProj U) (1 - basisProj U) G, Matrix.mul_sub, Matrix.mul_one,
      basisProj_idem_of_orthonormal hU, sub_self, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.trace_zero]
  have hsplit : G = basisProj U * G + (1 - basisProj U) * G := by
    rw [Matrix.sub_mul, Matrix.one_mul]; abel
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

theorem norm_basisProj_mul_le (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin m) (Fin n) ℝ) : ‖basisProj U * G‖ ≤ ‖G‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_add_basisProj_mul hU G]; linarith [sq_nonneg ‖(1 - basisProj U) * G‖]

theorem norm_one_sub_basisProj_mul_le (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin m) (Fin n) ℝ) : ‖(1 - basisProj U) * G‖ ≤ ‖G‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_add_basisProj_mul hU G]; linarith [sq_nonneg ‖basisProj U * G‖]

theorem norm_mul_of_orthonormal (hU : U.IsOrthonormalCols)
    (A : Matrix (Fin p) (Fin m) ℝ) : ‖A * U‖ ≤ ‖A‖ := by
  rw [← Matrix.frobenius_norm_transpose (A * U), Matrix.transpose_mul,
    norm_transpose_mul_eq_norm_basisProj_mul hU]
  exact (norm_basisProj_mul_le hU Aᵀ).trans (Matrix.frobenius_norm_transpose A).le

theorem norm_mul_basisProj_le (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin n) (Fin m) ℝ) : ‖G * basisProj U‖ ≤ ‖G‖ := by
  rw [← Matrix.frobenius_norm_transpose (G * basisProj U), Matrix.transpose_mul,
    basisProj_transpose]
  exact (norm_basisProj_mul_le hU Gᵀ).trans (Matrix.frobenius_norm_transpose G).le

theorem norm_mul_one_sub_basisProj_le (hU : U.IsOrthonormalCols)
    (G : Matrix (Fin n) (Fin m) ℝ) : ‖G * (1 - basisProj U)‖ ≤ ‖G‖ := by
  rw [← Matrix.frobenius_norm_transpose (G * (1 - basisProj U)), Matrix.transpose_mul,
    one_sub_basisProj_transpose]
  exact (norm_one_sub_basisProj_mul_le hU Gᵀ).trans (Matrix.frobenius_norm_transpose G).le

end BasisProjOrthonormal

/-- Factored tangent-space projection $P_{(U,V)}(G) = P_U G - P_U G P_V + G P_V$
(`\eqref{eq:PF}`). -/
def factoredTangentProj {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  basisProj U * G - basisProj U * G * basisProj V + G * basisProj V

theorem factoredTangentProj_def {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) : factoredTangentProj U V =
      fun G ↦ basisProj U * G - basisProj U * G * basisProj V + G * basisProj V := by rfl

@[simp] theorem factoredTangentProj_apply {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    factoredTangentProj U V G =
      basisProj U * G - basisProj U * G * basisProj V + G * basisProj V := by rfl

theorem sub_factoredTangentProj_eq {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin m) (Fin n) ℝ) :
    G - factoredTangentProj U V G = (1 - basisProj U) * G * (1 - basisProj V) := by
  rw [factoredTangentProj_apply, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.one_mul]
  abel

/-- Any left annihilator `A * Y = 0` also annihilates `Y.colProj` on the left. -/
theorem mul_colProj_eq_zero_of_mul_eq_zero {m n p : ℕ}
    {A : Matrix (Fin p) (Fin m) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ}
    (hAY : A * Y = 0) : A * Y.colProj = 0 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun v ↦ ?_
  have hmul1 : (A * Y.colProj).toEuclideanLin = A.toEuclideanLin ∘ₗ Y.colProj.toEuclideanLin :=
    Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) A Y.colProj
  have hmul2 : (A * Y).toEuclideanLin = A.toEuclideanLin ∘ₗ Y.toEuclideanLin :=
    Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) A Y
  have hmem : Y.colProj.toEuclideanLin v ∈ LinearMap.range Y.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_colProj]
    exact Submodule.starProjection_apply_mem _ v
  rcases hmem with ⟨x, hx⟩
  rw [hmul1, LinearMap.comp_apply, ← hx, ← LinearMap.comp_apply, ← hmul2, hAY, map_zero,
    LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- Any right annihilator `Y * B = 0` also annihilates `Y.rowProj` on the right. -/
theorem rowProj_mul_eq_zero_of_mul_eq_zero {m n p : ℕ}
    {Y : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hYB : Y * B = 0) : Y.rowProj * B = 0 := by
  apply Matrix.transpose_injective
  rw [Matrix.transpose_zero, Matrix.transpose_mul,
    ← Matrix.conjTranspose_eq_transpose_of_trivial Y.rowProj, Matrix.conjTranspose_rowProj,
    Matrix.rowProj_def, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact mul_colProj_eq_zero_of_mul_eq_zero
    (by rw [← Matrix.transpose_mul, hYB, Matrix.transpose_zero])

theorem rank_factored_of_isUnit {m n r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S) :
    (U * S * Vᵀ).rank = r := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (U * S) Vᵀ).trans
      ((Matrix.rank_mul_le_right U S).trans (Matrix.rank_le_width S))
  · rcases isUnit_iff_exists.mp hS with ⟨S_inv, _, hinv_S⟩
    have hid : (S_inv * Uᵀ) * (U * S * Vᵀ) * V = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      calc (S_inv * Uᵀ) * (U * S * Vᵀ) * V
          = S_inv * (Uᵀ * U) * S * (Vᵀ * V) := by repeat rw [Matrix.mul_assoc]
        _ = 1 := by
              rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.isOrthonormalCols_iff.mp hV,
                Matrix.mul_one, Matrix.mul_one, hinv_S]
    calc r = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by simp [Matrix.rank_one]
      _ = ((S_inv * Uᵀ) * (U * S * Vᵀ) * V).rank := by rw [hid]
      _ ≤ (U * S * Vᵀ).rank :=
            (Matrix.rank_mul_le_left _ V).trans (Matrix.rank_mul_le_right _ _)

theorem colProj_factored_of_isUnit {m n r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S) :
    (U * S * Vᵀ).colProj = basisProj U := by
  rcases isUnit_iff_exists.mp hS with ⟨S_inv, hS_inv, _⟩
  set Y := U * S * Vᵀ
  have h1 : (1 - basisProj U) * Y = 0 := by
    dsimp [Y]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, one_sub_basisProj_mul_self_of_orthonormal hU,
      Matrix.zero_mul, Matrix.zero_mul]
  have hQP : basisProj U * Y.colProj = Y.colProj := by
    have h0 := mul_colProj_eq_zero_of_mul_eq_zero h1
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h0
  have hYM : Y * (V * S_inv) = U := by
    dsimp [Y]
    calc (U * S * Vᵀ) * (V * S_inv)
        = U * (S * ((Vᵀ * V) * S_inv)) := by repeat rw [Matrix.mul_assoc]
      _ = U := by
            rw [Matrix.isOrthonormalCols_iff.mp hV, Matrix.one_mul, hS_inv, Matrix.mul_one]
  have hPQ : Y.colProj * basisProj U = basisProj U := by
    rw [basisProj_def, ← Matrix.mul_assoc, ← hYM, ← Matrix.mul_assoc,
      Matrix.colProj_mul_self_matrix]
  have hPsym : (Y.colProj)ᵀ = Y.colProj := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_colProj Y
  calc Y.colProj = (Y.colProj)ᵀ := hPsym.symm
    _ = (basisProj U * Y.colProj)ᵀ := by rw [hQP]
    _ = Y.colProj * basisProj U := by rw [Matrix.transpose_mul, hPsym, basisProj_transpose]
    _ = basisProj U := hPQ

theorem rowProj_factored_of_isUnit {m n r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S) :
    (U * S * Vᵀ).rowProj = basisProj V := by
  rcases isUnit_iff_exists.mp hS with ⟨S_inv, hS_inv, hinv_S⟩
  have hSt : IsUnit (Sᵀ) := isUnit_iff_exists.mpr ⟨S_invᵀ,
    by rw [← Matrix.transpose_mul, hinv_S, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, hS_inv, Matrix.transpose_one]⟩
  have htr : (U * S * Vᵀ)ᴴ = V * Sᵀ * Uᵀ := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rw [Matrix.rowProj_def, htr]
  exact colProj_factored_of_isUnit hV hU hSt

theorem lowRankTangentProj_factored_of_isUnit {m n r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    {S : Matrix (Fin r) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (hS : IsUnit S)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    (U * S * Vᵀ).lowRankTangentProj G = factoredTangentProj U V G := by
  rw [Matrix.lowRankTangentProj_def, colProj_factored_of_isUnit hU hV hS,
    rowProj_factored_of_isUnit hU hV hS, factoredTangentProj_apply]; abel

/-- Exact Pythagorean identity $\|F - Z\|^2 = \|F - P(Y)F\|^2 + \|P(Y)F - Z\|^2$ on
$\mathcal{T}_Y \mathcal{M}_r$. -/
theorem norm_sub_sq_eq_norm_sub_lowRankTangentProj_sq_add {m n : ℕ}
    (Y F : Matrix (Fin m) (Fin n) ℝ) {Z : Matrix (Fin m) (Fin n) ℝ}
    (hZ : Z ∈ Y.lowRankTangentSubspace) :
    ‖F - Z‖ ^ 2 = ‖F - Y.lowRankTangentProj F‖ ^ 2 + ‖Y.lowRankTangentProj F - Z‖ ^ 2 := by
  have hmem : Y.lowRankTangentProj F - Z ∈ Y.lowRankTangentSubspace :=
    Y.lowRankTangentSubspace.sub_mem (Matrix.lowRankTangentProj_mem_lowRankTangentSubspace Y F) hZ
  have horth_tr : ((F - Y.lowRankTangentProj F)ᴴ * (Y.lowRankTangentProj F - Z)).trace = 0 :=
    ((Matrix.eq_lowRankTangentProj_iff_mem_and_trace_orthogonal
      (L := Y) (H := F) (P := Y.lowRankTangentProj F)).mp rfl).2 _ hmem
  have horth : ⟪F - Y.lowRankTangentProj F, Y.lowRankTangentProj F - Z⟫ = 0 := by
    rw [frobenius_inner_eq_trace, ← Matrix.conjTranspose_eq_transpose_of_trivial]; exact horth_tr
  have hsplit : F - Z = (F - Y.lowRankTangentProj F) + (Y.lowRankTangentProj F - Z) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Variational characterization of `Matrix.lowRankTangentProj` (`\eqref{eq:PF}`). -/
theorem norm_sub_lowRankTangentProj_le {m n : ℕ} (Y F : Matrix (Fin m) (Fin n) ℝ)
    {Z : Matrix (Fin m) (Fin n) ℝ} (hZ : Z ∈ Y.lowRankTangentSubspace) :
    ‖F - Y.lowRankTangentProj F‖ ≤ ‖F - Z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_eq_norm_sub_lowRankTangentProj_sq_add Y F hZ]
  linarith [sq_nonneg ‖Y.lowRankTangentProj F - Z‖]

/-- Flat $K$-step subspace $\mathcal{M}_K = \{K V_0^\top \mid K \in \mathbb{R}^{m \times r}\}$. -/
def submanifoldK {m n r : ℕ} (V₀ : Matrix (Fin n) (Fin r) ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {Y | ∃ K : Matrix (Fin m) (Fin r) ℝ, Y = K * V₀ᵀ}

theorem submanifoldK_def {m n r : ℕ} (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    submanifoldK (m := m) V₀ = {Y | ∃ K : Matrix (Fin m) (Fin r) ℝ, Y = K * V₀ᵀ} := by rfl

@[simp] theorem mem_submanifoldK_iff {m n r : ℕ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {Y : Matrix (Fin m) (Fin n) ℝ} :
    Y ∈ submanifoldK V₀ ↔ ∃ K : Matrix (Fin m) (Fin r) ℝ, Y = K * V₀ᵀ := by rfl

/-- Flat $S$-step subspace $\mathcal{M}_S = \{U_1 S V_0^\top \mid S \in
\mathbb{R}^{r \times r}\}$. -/
def submanifoldS {m n r : ℕ} (U₁ : Matrix (Fin m) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {Y | ∃ S : Matrix (Fin r) (Fin r) ℝ, Y = U₁ * S * V₀ᵀ}

theorem submanifoldS_def {m n r : ℕ} (U₁ : Matrix (Fin m) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) :
    submanifoldS U₁ V₀ = {Y | ∃ S : Matrix (Fin r) (Fin r) ℝ, Y = U₁ * S * V₀ᵀ} := by rfl

@[simp] theorem mem_submanifoldS_iff {m n r : ℕ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {V₀ : Matrix (Fin n) (Fin r) ℝ} {Y : Matrix (Fin m) (Fin n) ℝ} :
    Y ∈ submanifoldS U₁ V₀ ↔ ∃ S : Matrix (Fin r) (Fin r) ℝ, Y = U₁ * S * V₀ᵀ := by rfl

/-- Flat $L$-step subspace $\mathcal{M}_L = \{U_1 L^\top \mid L \in \mathbb{R}^{n \times r}\}$. -/
def submanifoldL {m n r : ℕ} (U₁ : Matrix (Fin m) (Fin r) ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {Y | ∃ L : Matrix (Fin n) (Fin r) ℝ, Y = U₁ * Lᵀ}

theorem submanifoldL_def {m n r : ℕ} (U₁ : Matrix (Fin m) (Fin r) ℝ) :
    submanifoldL (n := n) U₁ = {Y | ∃ L : Matrix (Fin n) (Fin r) ℝ, Y = U₁ * Lᵀ} := by rfl

@[simp] theorem mem_submanifoldL_iff {m n r : ℕ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {Y : Matrix (Fin m) (Fin n) ℝ} :
    Y ∈ submanifoldL U₁ ↔ ∃ L : Matrix (Fin n) (Fin r) ℝ, Y = U₁ * Lᵀ := by rfl

theorem submanifoldS_subset_submanifoldK {m n r : ℕ} (U₁ : Matrix (Fin m) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) : submanifoldS U₁ V₀ ⊆ submanifoldK V₀ := by
  rintro _ ⟨S, rfl⟩; exact ⟨U₁ * S, rfl⟩

theorem submanifoldS_subset_submanifoldL {m n r : ℕ} (U₁ : Matrix (Fin m) (Fin r) ℝ)
    (V₀ : Matrix (Fin n) (Fin r) ℝ) : submanifoldS U₁ V₀ ⊆ submanifoldL U₁ := by
  rintro _ ⟨S, rfl⟩; exact ⟨V₀ * Sᵀ, by simp [Matrix.mul_assoc]⟩

/-! ### 3. Section 3: Continuous BUG, PSI, and bc-PSI Step Relations -/

/-- Continuous fixed-rank BUG step on $[t_0, t_0 + h]$ (`\eqref{eq:dlracontBUG}`). -/
def IsBUGStep {m n r : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ h : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (L : ℝ → Matrix (Fin n) (Fin r) ℝ)
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (V₁ : Matrix (Fin n) (Fin r) ℝ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (Y₁ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧
    U₁.IsOrthonormalCols ∧ V₁.IsOrthonormalCols ∧ K t₀ = U₀ * S₀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
    L t₀ = V₀ * S₀ᵀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
    (1 - basisProj U₁) * K (t₀ + h) = 0 ∧ (1 - basisProj V₁) * L (t₀ + h) = 0 ∧
    S t₀ = U₁ᵀ * U₀ * S₀ * V₀ᵀ * V₁ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt S (-U₁ᵀ * g (U₁ * S t * V₁ᵀ) * V₁) t) ∧
    Y₁ = U₁ * S (t₀ + h) * V₁ᵀ

@[simp] theorem isBUGStep_iff {m n r : ℕ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {U₁ : Matrix (Fin m) (Fin r) ℝ} {V₁ : Matrix (Fin n) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ} :
    IsBUGStep g t₀ h U₀ S₀ V₀ K L U₁ V₁ S Y₁ ↔
      0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧
        U₁.IsOrthonormalCols ∧ V₁.IsOrthonormalCols ∧ K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
        L t₀ = V₀ * S₀ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U₀ * (L t)ᵀ))ᵀ * U₀) t) ∧
        (1 - basisProj U₁) * K (t₀ + h) = 0 ∧ (1 - basisProj V₁) * L (t₀ + h) = 0 ∧
        S t₀ = U₁ᵀ * U₀ * S₀ * V₀ᵀ * V₁ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt S (-U₁ᵀ * g (U₁ * S t * V₁ᵀ) * V₁) t) ∧
        Y₁ = U₁ * S (t₀ + h) * V₁ᵀ := by rfl

/-- Continuous Projector Splitting Integrator (PSI) step (`\eqref{eq:dlracont_PSI}`). -/
def IsPSIStep {m n r : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ h : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (U₁ : Matrix (Fin m) (Fin r) ℝ)
    (S : ℝ → Matrix (Fin r) (Fin r) ℝ) (L : ℝ → Matrix (Fin n) (Fin r) ℝ)
    (Y₁ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ U₁.IsOrthonormalCols ∧
    K t₀ = U₀ * S₀ ∧ (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
    U₁ * S t₀ = K (t₀ + h) ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt S (U₁ᵀ * g (U₁ * S t * V₀ᵀ) * V₀) t) ∧
    L t₀ = V₀ * (S (t₀ + h))ᵀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
    Y₁ = U₁ * (L (t₀ + h))ᵀ

@[simp] theorem isPSIStep_iff {m n r : ℕ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {S : ℝ → Matrix (Fin r) (Fin r) ℝ} {L : ℝ → Matrix (Fin n) (Fin r) ℝ}
    {Y₁ : Matrix (Fin m) (Fin n) ℝ} :
    IsPSIStep g t₀ h U₀ S₀ V₀ K U₁ S L Y₁ ↔
      0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ U₁.IsOrthonormalCols ∧
        K t₀ = U₀ * S₀ ∧ (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
        U₁ * S t₀ = K (t₀ + h) ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt S (U₁ᵀ * g (U₁ * S t * V₀ᵀ) * V₀) t) ∧
        L t₀ = V₀ * (S (t₀ + h))ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
        Y₁ = U₁ * (L (t₀ + h))ᵀ := by rfl

/-- Continuous Backward-Corrected PSI (bc-PSI) step (`\eqref{eq:corr_PSI_all}`). -/
def IsBCPSIStep {m n r : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ h : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (U₁ : Matrix (Fin m) (Fin r) ℝ)
    (L : ℝ → Matrix (Fin n) (Fin r) ℝ) (Y₁ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ U₁.IsOrthonormalCols ∧
    K t₀ = U₀ * S₀ ∧ (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
    (1 - basisProj U₁) * K (t₀ + h) = 0 ∧ L t₀ = V₀ * (U₁ᵀ * U₀ * S₀)ᵀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
    Y₁ = U₁ * (L (t₀ + h))ᵀ

@[simp] theorem isBCPSIStep_iff {m n r : ℕ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ h : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U₁ : Matrix (Fin m) (Fin r) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {Y₁ : Matrix (Fin m) (Fin n) ℝ} :
    IsBCPSIStep g t₀ h U₀ S₀ V₀ K U₁ L Y₁ ↔
      0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ U₁.IsOrthonormalCols ∧
        K t₀ = U₀ * S₀ ∧ (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
        (1 - basisProj U₁) * K (t₀ + h) = 0 ∧ L t₀ = V₀ * (U₁ᵀ * U₀ * S₀)ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U₁ * (L t)ᵀ))ᵀ * U₁) t) ∧
        Y₁ = U₁ * (L (t₀ + h))ᵀ := by rfl

/-! ### 4. Section 4: Rank Augmentation, Continuous abc-PSI, Chain Rule & Discrete Algorithm 1 -/

/-- `U_hat` is an orthonormal augmentation of `[A, B]` if `U_hat` has orthonormal columns and
`basisProj U_hat` absorbs the columns of both `A` and `B`. -/
def IsOrthoAugmentation {m r₁ r₂ r_hat : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) : Prop :=
  U_hat.IsOrthonormalCols ∧ (1 - basisProj U_hat) * A = 0 ∧ (1 - basisProj U_hat) * B = 0

@[simp] theorem isOrthoAugmentation_iff {m r₁ r₂ r_hat : ℕ}
    {A : Matrix (Fin m) (Fin r₁) ℝ} {B : Matrix (Fin m) (Fin r₂) ℝ}
    {U_hat : Matrix (Fin m) (Fin r_hat) ℝ} :
    IsOrthoAugmentation A B U_hat ↔
      U_hat.IsOrthonormalCols ∧ (1 - basisProj U_hat) * A = 0 ∧
        (1 - basisProj U_hat) * B = 0 := by rfl

theorem IsOrthoAugmentation.basisProj_mul_left {m r₁ r₂ r_hat : ℕ}
    {A : Matrix (Fin m) (Fin r₁) ℝ} {B : Matrix (Fin m) (Fin r₂) ℝ}
    {U_hat : Matrix (Fin m) (Fin r_hat) ℝ} (h : IsOrthoAugmentation A B U_hat) :
    basisProj U_hat * A = A := by
  have h1 := h.2.1; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h1

theorem IsOrthoAugmentation.basisProj_mul_right {m r₁ r₂ r_hat : ℕ}
    {A : Matrix (Fin m) (Fin r₁) ℝ} {B : Matrix (Fin m) (Fin r₂) ℝ}
    {U_hat : Matrix (Fin m) (Fin r_hat) ℝ} (h : IsOrthoAugmentation A B U_hat) :
    basisProj U_hat * B = B := by
  have h2 := h.2.2; rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at h2

/-- Horizontal column concatenation $[A \mid B] \in \mathbb{R}^{m \times (r_1 + r_2)}$. -/
def hcatCols {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) : Matrix (Fin m) (Fin (r₁ + r₂)) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (A i) (B i) j

theorem hcatCols_def {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) :
    hcatCols A B = Matrix.of fun i j ↦ Fin.addCases (A i) (B i) j := by rfl

@[simp] theorem hcatCols_castAdd {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (k : Fin r₁) :
    hcatCols A B i (Fin.castAdd r₂ k) = A i k := by simp [hcatCols]

@[simp] theorem hcatCols_natAdd {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) (i : Fin m) (k : Fin r₂) :
    hcatCols A B i (Fin.natAdd r₁ k) = B i k := by simp [hcatCols]

/-- Canonical orthonormal range augmentation $\widehat U = \mathrm{ortho}([A \mid B]) \in
\mathbb{R}^{m \times \min(m, r_1 + r_2)}$ via `Matrix.canonicalThinSVD`. -/
noncomputable def canonicalOrthoAug {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) : Matrix (Fin m) (Fin (min m (r₁ + r₂))) ℝ :=
  (Matrix.canonicalThinSVD (hcatCols A B)).U

theorem canonicalOrthoAug_def {m r₁ r₂ : ℕ} (A : Matrix (Fin m) (Fin r₁) ℝ)
    (B : Matrix (Fin m) (Fin r₂) ℝ) :
    canonicalOrthoAug A B = (Matrix.canonicalThinSVD (hcatCols A B)).U := by rfl

theorem isOrthoAugmentation_canonicalOrthoAug {m r₁ r₂ : ℕ}
    (A : Matrix (Fin m) (Fin r₁) ℝ) (B : Matrix (Fin m) (Fin r₂) ℝ) :
    IsOrthoAugmentation A B (canonicalOrthoAug A B) := by
  rw [canonicalOrthoAug_def]
  set M := hcatCols A B
  set D := Matrix.canonicalThinSVD M
  have hD := (Matrix.CompactSVD.isOrderedThinSVD_def D M).mp
    (Matrix.isOrderedThinSVD_canonicalThinSVD M)
  rcases (Matrix.CompactSVD.isCompactSVD_def D M).mp hD.1 with ⟨hU, _, _, hM⟩
  have hann : (1 - basisProj D.U) * M = 0 := by
    rw [hM, Matrix.CompactSVD.eval_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      one_sub_basisProj_mul_self_of_orthonormal hU, Matrix.zero_mul, Matrix.zero_mul]
  refine ⟨hU, ?_, ?_⟩
  · ext i k
    simpa [Matrix.mul_apply, M] using congr_fun (congr_fun hann i) (Fin.castAdd r₂ k)
  · ext i k
    simpa [Matrix.mul_apply, M] using congr_fun (congr_fun hann i) (Fin.natAdd r₁ k)

/-- Continuous Augmented Backward-Corrected PSI (abc-PSI) step (`\eqref{eq:abc_aug_bcpsi_all}`). -/
def IsContABCPSIStep {m n r r_hat : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (t₀ h ϑ : ℝ)
    (U₀ : Matrix (Fin m) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (K : ℝ → Matrix (Fin m) (Fin r) ℝ) (U_hat : Matrix (Fin m) (Fin r_hat) ℝ)
    (L : ℝ → Matrix (Fin n) (Fin r_hat) ℝ) (Y_hat₁ Y₁ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ K t₀ = U₀ * S₀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
    IsOrthoAugmentation U₀ (K (t₀ + h)) U_hat ∧ L t₀ = V₀ * (U_hatᵀ * U₀ * S₀)ᵀ ∧
    (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U_hat * (L t)ᵀ))ᵀ * U_hat) t) ∧
    Y_hat₁ = U_hat * (L (t₀ + h))ᵀ ∧ ‖Y_hat₁ - Y₁‖ ≤ ϑ

@[simp] theorem isContABCPSIStep_iff {m n r r_hat : ℕ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {t₀ h ϑ : ℝ}
    {U₀ : Matrix (Fin m) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix (Fin n) (Fin r) ℝ}
    {K : ℝ → Matrix (Fin m) (Fin r) ℝ} {U_hat : Matrix (Fin m) (Fin r_hat) ℝ}
    {L : ℝ → Matrix (Fin n) (Fin r_hat) ℝ} {Y_hat₁ Y₁ : Matrix (Fin m) (Fin n) ℝ} :
    IsContABCPSIStep g t₀ h ϑ U₀ S₀ V₀ K U_hat L Y_hat₁ Y₁ ↔
      0 ≤ h ∧ U₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ K t₀ = U₀ * S₀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt K (-g (K t * V₀ᵀ) * V₀) t) ∧
        IsOrthoAugmentation U₀ (K (t₀ + h)) U_hat ∧ L t₀ = V₀ * (U_hatᵀ * U₀ * S₀)ᵀ ∧
        (∀ t ∈ Set.Icc t₀ (t₀ + h), HasDerivAt L (-(g (U_hat * (L t)ᵀ))ᵀ * U_hat) t) ∧
        Y_hat₁ = U_hat * (L (t₀ + h))ᵀ ∧ ‖Y_hat₁ - Y₁‖ ≤ ϑ := by rfl

private noncomputable def frobInnerCLM {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun Δ ↦ ⟪G, Δ⟫
      map_add' := fun Δ₁ Δ₂ ↦ inner_add_right G Δ₁ Δ₂
      map_smul' := fun (c : ℝ) Δ ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, frobenius_inner_eq_trace, Matrix.mul_smul,
          Matrix.trace_smul] }
    ‖G‖ fun Δ ↦ norm_inner_le_norm G Δ

private theorem norm_frobenius_transpose_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
    Matrix.matrixFrobNorm_def, Matrix.matrixFrobNorm_def, Finset.sum_comm]
  rfl

private noncomputable def mulRightCLM {m n r : ℕ} (B : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A * B
      map_add' := fun A₁ A₂ ↦ Matrix.add_mul A₁ A₂ B
      map_smul' := fun (c : ℝ) A ↦ Matrix.smul_mul c A B }
    ‖B‖ fun A ↦ by
      rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
        ← Matrix.matrixFrobNorm_eq_frobenius_norm]
      refine (Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm A B).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_matrixFrobNorm B)
        (Matrix.matrixFrobNorm_nonneg A)

private noncomputable def mulLeftCLM {m n r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ A * B
      map_add' := fun B₁ B₂ ↦ Matrix.mul_add A B₁ B₂
      map_smul' := fun (c : ℝ) B ↦ Matrix.mul_smul A c B }
    ‖A‖ fun B ↦ by
      rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
        ← Matrix.matrixFrobNorm_eq_frobenius_norm]
      exact (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul A B).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_matrixFrobNorm A)
          (Matrix.matrixFrobNorm_nonneg B))

private noncomputable def mulLeftTransposeCLM {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ U * Lᵀ
      map_add' := fun L₁ L₂ ↦ by rw [Matrix.transpose_add, Matrix.mul_add]
      map_smul' := fun (c : ℝ) L ↦ by rw [Matrix.transpose_smul, Matrix.mul_smul]; rfl }
    ‖U‖ fun L ↦ by
      rw [← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm,
        ← Matrix.matrixFrobNorm_eq_frobenius_norm]
      refine (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul U Lᵀ).trans ?_
      rw [Matrix.matrixFrobNorm_eq_frobenius_norm, Matrix.matrixFrobNorm_eq_frobenius_norm,
        Matrix.matrixFrobNorm_eq_frobenius_norm, norm_frobenius_transpose_eq]
      exact mul_le_mul_of_nonneg_right (by
        rw [← Matrix.matrixFrobNorm_eq_frobenius_norm]
        exact Matrix.l2_opNorm_le_matrixFrobNorm U) (norm_nonneg L)

private theorem hasFDerivAt_frobenius_bridge {m n : ℕ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {G x : Matrix (Fin m) (Fin n) ℝ}
    (hℓ : @HasFDerivAt ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _ ℓ (innerSL ℝ G) x) :
    HasFDerivAt ℓ (frobInnerCLM G) x := by
  have h := @HasFDerivAt.isLittleO ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ ℓ (innerSL ℝ G) x hℓ
  exact HasFDerivAt.of_isLittleO (h.congr_left fun x' ↦ by simp [frobInnerCLM])

/-- Chain-rule identity $\nabla_K \ell(K V_0^\top) = \nabla \ell(K V_0^\top) V_0$. -/
theorem hasFDerivAt_comp_right_transpose {m n r : ℕ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (K : Matrix (Fin m) (Fin r) ℝ) (V₀ : Matrix (Fin n) (Fin r) ℝ)
    (hℓ : @HasFDerivAt ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _ ℓ
      (innerSL ℝ (g (K * V₀ᵀ))) (K * V₀ᵀ)) :
    @HasFDerivAt ℝ _ (Matrix (Fin m) (Fin r) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _
      (fun K' : Matrix (Fin m) (Fin r) ℝ ↦ ℓ (K' * V₀ᵀ))
      (innerSL ℝ (g (K * V₀ᵀ) * V₀)) K := by
  let T := mulRightCLM (m := m) V₀ᵀ
  have hcomp : HasFDerivAt (fun K' : Matrix (Fin m) (Fin r) ℝ ↦ ℓ (K' * V₀ᵀ))
      ((frobInnerCLM (g (K * V₀ᵀ))).comp T) K :=
    (hasFDerivAt_frobenius_bridge hℓ).comp K T.hasFDerivAt
  have heq : ∀ H : Matrix (Fin m) (Fin r) ℝ,
      ((frobInnerCLM (g (K * V₀ᵀ))).comp T) H =
        ((innerSL ℝ (g (K * V₀ᵀ) * V₀)) : Matrix (Fin m) (Fin r) ℝ → ℝ) H := fun H ↦ by
    change ⟪g (K * V₀ᵀ), H * V₀ᵀ⟫ = ⟪g (K * V₀ᵀ) * V₀, H⟫
    rw [frobenius_inner_mul_right, real_inner_comm]
  exact @HasFDerivAt.of_isLittleO ℝ _ (Matrix (Fin m) (Fin r) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _
    (fun K' : Matrix (Fin m) (Fin r) ℝ ↦ ℓ (K' * V₀ᵀ)) (innerSL ℝ (g (K * V₀ᵀ) * V₀)) K
    (hcomp.isLittleO.congr_left fun K' ↦ congrArg (ℓ (K' * V₀ᵀ) - ℓ (K * V₀ᵀ) - ·) (heq (K' - K)))

/-- Chain-rule identity $\nabla_L \ell(\widehat U L^\top) = \nabla \ell(\widehat U L^\top)^\top
\widehat U$. -/
theorem hasFDerivAt_comp_left_transpose {m n r_hat : ℕ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) (L : Matrix (Fin n) (Fin r_hat) ℝ)
    (hℓ : @HasFDerivAt ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _ ℓ
      (innerSL ℝ (g (U_hat * Lᵀ))) (U_hat * Lᵀ)) :
    @HasFDerivAt ℝ _ (Matrix (Fin n) (Fin r_hat) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _
      (fun L' : Matrix (Fin n) (Fin r_hat) ℝ ↦ ℓ (U_hat * L'ᵀ))
      (innerSL ℝ ((g (U_hat * Lᵀ))ᵀ * U_hat)) L := by
  let T : Matrix (Fin n) (Fin r_hat) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    mulLeftTransposeCLM (n := n) U_hat
  have hcomp : HasFDerivAt (fun L' : Matrix (Fin n) (Fin r_hat) ℝ ↦ ℓ (U_hat * L'ᵀ))
      ((frobInnerCLM (g (U_hat * Lᵀ))).comp T) L :=
    (hasFDerivAt_frobenius_bridge hℓ).comp L T.hasFDerivAt
  have heq : ∀ H : Matrix (Fin n) (Fin r_hat) ℝ,
      ((frobInnerCLM (g (U_hat * Lᵀ))).comp T) H =
        ((innerSL ℝ ((g (U_hat * Lᵀ))ᵀ * U_hat)) : Matrix (Fin n) (Fin r_hat) ℝ → ℝ) H := by
    intro H
    change ⟪g (U_hat * Lᵀ), U_hat * Hᵀ⟫ = ⟪(g (U_hat * Lᵀ))ᵀ * U_hat, H⟫
    rw [frobenius_inner_eq_trace, frobenius_inner_eq_trace,
      ← Matrix.trace_transpose ((g (U_hat * Lᵀ))ᵀ * (U_hat * Hᵀ))]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.mul_assoc H U_hatᵀ (g (U_hat * Lᵀ)),
      Matrix.trace_mul_comm H (U_hatᵀ * g (U_hat * Lᵀ))]
  exact @HasFDerivAt.of_isLittleO ℝ _ (Matrix (Fin n) (Fin r_hat) ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _
    (fun L' : Matrix (Fin n) (Fin r_hat) ℝ ↦ ℓ (U_hat * L'ᵀ))
    (innerSL ℝ ((g (U_hat * Lᵀ))ᵀ * U_hat)) L
    (hcomp.isLittleO.congr_left fun L' ↦ congrArg (ℓ (U_hat * L'ᵀ) - ℓ (U_hat * Lᵀ) - ·)
      (heq (L' - L)))

theorem hasDerivAt_mul_const {m n r : ℕ} {f : ℝ → Matrix (Fin m) (Fin r) ℝ}
    {f' : Matrix (Fin m) (Fin r) ℝ} {t : ℝ} (hf : HasDerivAt f f' t)
    (B : Matrix (Fin r) (Fin n) ℝ) : HasDerivAt (fun s ↦ f s * B) (f' * B) t :=
  ((mulRightCLM B).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv rfl

theorem hasDerivAt_const_mul {m n r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    {f : ℝ → Matrix (Fin r) (Fin n) ℝ} {f' : Matrix (Fin r) (Fin n) ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ A * f s) (A * f') t :=
  ((mulLeftCLM A).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv rfl

theorem hasDerivAt_const_mul_transpose {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ)
    {L : ℝ → Matrix (Fin n) (Fin r) ℝ} {L' : Matrix (Fin n) (Fin r) ℝ} {t : ℝ}
    (hL : HasDerivAt L L' t) : HasDerivAt (fun s ↦ U * (L s)ᵀ) (U * L'ᵀ) t :=
  ((mulLeftTransposeCLM U).hasFDerivAt.comp_hasDerivAt t hL).congr_deriv rfl

theorem hasDerivAt_comp_hasFDerivAt {m n : ℕ} {ℓ : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {Y : ℝ → Matrix (Fin m) (Fin n) ℝ} {Y' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hℓ : @HasFDerivAt ℝ _ (Matrix (Fin m) (Fin n) ℝ) _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule _ ℝ _ _ _ ℓ
      (innerSL ℝ (g (Y t))) (Y t))
    (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s ↦ ℓ (Y s)) ⟪g (Y t), Y'⟫ t :=
  ((hasFDerivAt_frobenius_bridge hℓ).comp_hasDerivAt t hY).congr_deriv rfl

/-- Explicit Euler $K$-step $K_{k+1} = K_k - h \, g(K_k V_k^\top) V_k$ in Algorithm 1. -/
def abcEulerKStep {m n r : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ) (K : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin m) (Fin r) ℝ := K - h • (g (K * Vᵀ) * V)

theorem abcEulerKStep_def {m n r : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ) : abcEulerKStep (r := r) g h = fun K V ↦ K - h • (g (K * Vᵀ) * V) := by rfl

@[simp] theorem abcEulerKStep_apply {m n r : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (h : ℝ)
    (K : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ) :
    abcEulerKStep g h K V = K - h • (g (K * Vᵀ) * V) := by rfl

/-- Augmented $L$-step initialization $L_k = V_k K_k^\top \widehat U_{k+1}$ in Algorithm 1. -/
def abcInitL {m n r r_hat : ℕ} (K : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) :
    Matrix (Fin n) (Fin r_hat) ℝ := V * Kᵀ * U_hat

theorem abcInitL_def {m n r r_hat : ℕ} :
    abcInitL (m := m) (n := n) (r := r) (r_hat := r_hat) =
      fun K V U_hat ↦ V * Kᵀ * U_hat := by rfl

@[simp] theorem abcInitL_apply {m n r r_hat : ℕ} (K : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) :
    abcInitL K V U_hat = V * Kᵀ * U_hat := by rfl

/-- Explicit Euler $L$-step $L_{k+1} = L_k - h \, g(\widehat U_{k+1} L_k^\top)^\top
\widehat U_{k+1}$ in Algorithm 1. -/
def abcEulerLStep {m n r_hat : ℕ} (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ) (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) (L : Matrix (Fin n) (Fin r_hat) ℝ) :
    Matrix (Fin n) (Fin r_hat) ℝ := L - h • ((g (U_hat * Lᵀ))ᵀ * U_hat)

theorem abcEulerLStep_def {m n r_hat : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (h : ℝ) :
    abcEulerLStep (r_hat := r_hat) g h =
      fun U_hat L ↦ L - h • ((g (U_hat * Lᵀ))ᵀ * U_hat) := by rfl

@[simp] theorem abcEulerLStep_apply {m n r_hat : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (h : ℝ)
    (U_hat : Matrix (Fin m) (Fin r_hat) ℝ) (L : Matrix (Fin n) (Fin r_hat) ℝ) :
    abcEulerLStep g h U_hat L = L - h • ((g (U_hat * Lᵀ))ᵀ * U_hat) := by rfl

/-- Bundled rank-adaptive low-rank state $(r, K, V)$ for Algorithm 1 (`\label{algo:aPSI}`). -/
structure ABCPSIState (m n : ℕ) where
  /-- Current low-rank dimension $r_k$. -/
  r : ℕ
  /-- Left factor $K_k \in \mathbb{R}^{m \times r_k}$. -/
  K : Matrix (Fin m) (Fin r) ℝ
  /-- Right orthonormal factor $V_k \in \mathbb{R}^{n \times r_k}$. -/
  V : Matrix (Fin n) (Fin r) ℝ
  /-- Orthonormality of the columns of $V_k$. -/
  hV : V.IsOrthonormalCols

/-- Full matrix realization $Y_k = K_k V_k^\top \in \mathbb{R}^{m \times n}$. -/
def ABCPSIState.eval {m n : ℕ} (st : ABCPSIState m n) : Matrix (Fin m) (Fin n) ℝ :=
  st.K * st.Vᵀ

theorem ABCPSIState.eval_def {m n : ℕ} (st : ABCPSIState m n) : st.eval = st.K * st.Vᵀ := by rfl

@[simp] theorem ABCPSIState.eval_mk {m n r : ℕ} (K : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin r) ℝ) (hV : V.IsOrthonormalCols) :
    (ABCPSIState.mk r K V hV).eval = K * Vᵀ := by rfl

private theorem isOrthonormalCols_submatrix_castLE {p q r' : ℕ}
    {Q : Matrix (Fin p) (Fin q) ℝ} (hQ : Q.IsOrthonormalCols) (hr' : r' ≤ q) :
    (Q.submatrix id (Fin.castLE hr')).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢; ext a b
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using
    congr_fun (congr_fun hQ (Fin.castLE hr' a)) (Fin.castLE hr' b)

private theorem exists_svd_trunc_rank {q : ℕ} (s : Fin q → ℝ) (τ : ℝ) :
    ∃ r' : ℕ, r' ≤ q ∧ ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ r' ≤ i.1), (s i) ^ 2 ≤
      (max 0 τ) ^ 2 * ∑ i : Fin q, (s i) ^ 2 := by
  refine ⟨q, le_rfl, ?_⟩
  have hemp : Finset.univ.filter (fun i : Fin q ↦ q ≤ i.1) = ∅ := by
    ext i; simp [Nat.not_le.mpr i.2]
  rw [hemp, Finset.sum_empty]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Minimal SVD truncation rank $r' \le q$ satisfying the relative tail threshold in Algorithm 1. -/
noncomputable def svdTruncRank {q : ℕ} (s : Fin q → ℝ) (τ : ℝ) : ℕ := by
  classical
  exact Nat.find (exists_svd_trunc_rank s τ)

theorem svdTruncRank_le {q : ℕ} (s : Fin q → ℝ) (τ : ℝ) : svdTruncRank s τ ≤ q := by
  classical
  exact (Nat.find_spec (exists_svd_trunc_rank s τ)).1

theorem sum_tail_sq_svdTruncRank_le {q : ℕ} (s : Fin q → ℝ) (τ : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ svdTruncRank s τ ≤ i.1), (s i) ^ 2 ≤
      (max 0 τ) ^ 2 * ∑ i : Fin q, (s i) ^ 2 := by
  classical
  have hspec := (Nat.find_spec (exists_svd_trunc_rank s τ)).2
  simpa [svdTruncRank] using hspec

/-- One iteration of discrete Algorithm 1 (`\label{algo:aPSI}`), returning $(\widehat Y_{k+1},
\mathrm{st}_{k+1})$. -/
noncomputable def abcPSIStep {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (h τ : ℝ)
    (st : ABCPSIState m n) : Matrix (Fin m) (Fin n) ℝ × ABCPSIState m n :=
  let K₁ := abcEulerKStep g h st.K st.V
  let U_hat := canonicalOrthoAug st.K K₁
  let L₀ := abcInitL st.K st.V U_hat
  let L₁ := abcEulerLStep g h U_hat L₀
  let D := Matrix.canonicalThinSVD L₁
  let hr' : svdTruncRank D.s τ ≤ min n (min m (st.r + st.r)) := svdTruncRank_le D.s τ
  let hD := (Matrix.CompactSVD.isOrderedThinSVD_def D L₁).mp
    (Matrix.isOrderedThinSVD_canonicalThinSVD L₁)
  let hDU := ((Matrix.CompactSVD.isCompactSVD_def D L₁).mp hD.1).1
  (U_hat * L₁ᵀ,
    ⟨svdTruncRank D.s τ,
      U_hat * D.V.submatrix id (Fin.castLE hr') * Matrix.diagonal (D.s ∘ Fin.castLE hr'),
      D.U.submatrix id (Fin.castLE hr'), isOrthonormalCols_submatrix_castLE hDU hr'⟩)

@[simp] theorem abcPSIStep_fst {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (h τ : ℝ) (st : ABCPSIState m n) :
    (abcPSIStep g h τ st).1 =
      let U_hat := canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)
      U_hat * (abcEulerLStep g h U_hat (abcInitL st.K st.V U_hat))ᵀ := by rfl

/-- Multi-step Algorithm 1 state sequence with step-dependent gradient `g k`, step size `h k`, and
truncation tolerance `τ k`. -/
noncomputable def abcPSIIter {m n : ℕ}
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h τ : ℕ → ℝ) (st₀ : ABCPSIState m n) : ℕ → ABCPSIState m n
  | 0 => st₀
  | k + 1 => (abcPSIStep (g k) (h k) (τ k) (abcPSIIter g h τ st₀ k)).2

@[simp] theorem abcPSIIter_zero {m n : ℕ}
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h τ : ℕ → ℝ) (st₀ : ABCPSIState m n) : abcPSIIter g h τ st₀ 0 = st₀ := by rfl

@[simp] theorem abcPSIIter_succ {m n : ℕ}
    (g : ℕ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h τ : ℕ → ℝ) (st₀ : ABCPSIState m n) (k : ℕ) :
    abcPSIIter g h τ st₀ (k + 1) =
      (abcPSIStep (g k) (h k) (τ k) (abcPSIIter g h τ st₀ k)).2 := by rfl

/-- Pre-truncation update identity `\eqref{eq:T3_begin}` for Algorithm 1:
$\widehat Y_{k+1} = Y_k - h \, P_{\widehat U_{k+1}} g(Y_k)$. -/
theorem abcPSIStep_preTrunc_eq {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (h τ : ℝ)
    (st : ABCPSIState m n) :
    (abcPSIStep g h τ st).1 =
      st.eval -
        h • (basisProj (canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)) * g st.eval) := by
  rw [abcPSIStep_fst]
  dsimp only
  set U_hat := canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)
  have haug := isOrthoAugmentation_canonicalOrthoAug st.K (abcEulerKStep g h st.K st.V)
  have hL0 : U_hat * (abcInitL st.K st.V U_hat)ᵀ = st.eval := by
    calc U_hat * (abcInitL st.K st.V U_hat)ᵀ
        = (U_hat * U_hatᵀ) * st.K * st.Vᵀ := by simp [abcInitL_apply, Matrix.mul_assoc]
      _ = st.eval := by rw [← basisProj_def, haug.basisProj_mul_left, ABCPSIState.eval_def]
  rw [abcEulerLStep_apply, hL0, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.mul_smul, hL0,
    ← Matrix.mul_assoc, ← basisProj_def]

/-- Relative Frobenius truncation bound $\|\widehat Y_{k+1} - Y_{k+1}\| \le \tau \|\widehat
Y_{k+1}\|$ for Algorithm 1 whenever $0 \le \tau$. -/
theorem norm_abcPSIStep_trunc_le {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) (h : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (st : ABCPSIState m n) :
    ‖(abcPSIStep g h τ st).1 - (abcPSIStep g h τ st).2.eval‖ ≤
      τ * ‖(abcPSIStep g h τ st).1‖ := by
  classical
  let K₁ := abcEulerKStep g h st.K st.V
  let U_hat := canonicalOrthoAug st.K K₁
  let L₀ := abcInitL st.K st.V U_hat
  let L₁ := abcEulerLStep g h U_hat L₀
  let r_aug := min m (st.r + st.r)
  let q := min n r_aug
  let D := Matrix.canonicalThinSVD L₁
  let r' := svdTruncRank D.s τ
  have hr' : r' ≤ q := svdTruncRank_le D.s τ
  have haug := isOrthoAugmentation_canonicalOrthoAug st.K K₁
  have hD := (Matrix.CompactSVD.isOrderedThinSVD_def D L₁).mp
    (Matrix.isOrderedThinSVD_canonicalThinSVD L₁)
  rcases (Matrix.CompactSVD.isCompactSVD_def D L₁).mp hD.1 with ⟨hDU, hDV, hDs, hL₁_eq⟩
  let D_trunc : Matrix.CompactSVD n r_aug r' :=
    ⟨D.U.submatrix id (Fin.castLE hr'), D.s ∘ Fin.castLE hr', D.V.submatrix id (Fin.castLE hr')⟩
  let D_tail : Matrix.CompactSVD n r_aug q :=
    ⟨D.U, fun i ↦ if r' ≤ i.1 then D.s i else 0, D.V⟩
  have htail_svd : D_tail.IsCompactSVD D_tail.eval :=
    (Matrix.CompactSVD.isCompactSVD_def D_tail D_tail.eval).mpr
      ⟨hDU, hDV, fun i ↦ by dsimp [D_tail]; split_ifs; exacts [hDs i, le_rfl], rfl⟩
  have hsub_eval : L₁ - D_trunc.eval = D_tail.eval := by
    ext i j
    rw [Matrix.sub_apply, hL₁_eq, Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply,
      Matrix.CompactSVD.eval_apply]
    have hsplit : ∑ k : Fin q, D.U i k * D.s k * D.V j k =
        (∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ k.1 < r'), D.U i k * D.s k * D.V j k) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ r' ≤ k.1), D.U i k * D.s k * D.V j k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin q ↦ k.1 < r')]
      congr 2; ext k; simp
    have hhead : ∑ k : Fin r', D_trunc.U i k * D_trunc.s k * D_trunc.V j k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ k.1 < r'), D.U i k * D.s k * D.V j k :=
      Finset.sum_bij (fun k _ ↦ Fin.castLE hr' k) (fun k _ ↦ by simp [k.2])
        (fun _ _ _ _ hab ↦ Fin.castLE_inj.mp hab)
        (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    have htail : ∑ k : Fin q, D_tail.U i k * D_tail.s k * D_tail.V j k =
        ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ r' ≤ k.1), D.U i k * D.s k * D.V j k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [D_tail]; split_ifs <;> ring
    linarith
  have hst_eval : (abcPSIStep g h τ st).2.eval = U_hat * D_trunc.evalᵀ := by
    change U_hat * D.V.submatrix id (Fin.castLE hr') * Matrix.diagonal (D.s ∘ Fin.castLE hr') *
        (D.U.submatrix id (Fin.castLE hr'))ᵀ =
      U_hat * D_trunc.evalᵀ
    simp [D_trunc, Matrix.CompactSVD.eval_def, Matrix.mul_assoc]
  have hfst_eval : (abcPSIStep g h τ st).1 = U_hat * L₁ᵀ := rfl
  rw [hfst_eval, hst_eval, ← Matrix.mul_sub, ← Matrix.transpose_sub,
    norm_left_mul_of_orthonormal haug.1, Matrix.frobenius_norm_transpose, hsub_eval,
    norm_left_mul_of_orthonormal haug.1, Matrix.frobenius_norm_transpose]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hτ (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace,
    ← htail_svd.sum_sq_eq_trace_transpose_mul_self, ← hD.1.sum_sq_eq_trace_transpose_mul_self]
  have hsum_tail : ∑ k : Fin q, (D_tail.s k) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin q ↦ r' ≤ k.1), (D.s k) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [D_tail]; split_ifs <;> ring
  rw [hsum_tail, ← max_eq_right hτ]
  convert sum_tail_sq_svdTruncRank_le D.s τ

/-- Exact preservation of a rank-`1` pre-truncation iterate `(abcPSIStep g h τ st).1` under
singular-value truncation whenever `0 ≤ τ < 1`. -/
theorem abcPSIStep_eval_eq_fst_of_rank_one {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (h : ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (st : ABCPSIState m n)
    (hrk : (abcPSIStep g h τ st).1.rank = 1) :
    (abcPSIStep g h τ st).2.eval = (abcPSIStep g h τ st).1 := by
  classical
  let K₁ := abcEulerKStep g h st.K st.V
  let U_hat := canonicalOrthoAug st.K K₁
  let L₀ := abcInitL st.K st.V U_hat
  let L₁ := abcEulerLStep g h U_hat L₀
  let r_aug := min m (st.r + st.r)
  let q := min n r_aug
  let D := Matrix.canonicalThinSVD L₁
  let r' := svdTruncRank D.s τ
  have hr' : r' ≤ q := svdTruncRank_le D.s τ
  have haug := isOrthoAugmentation_canonicalOrthoAug st.K K₁
  have hD : D.IsOrderedThinSVD L₁ :=
    (Matrix.CompactSVD.isOrderedThinSVD_def D L₁).mp
      (Matrix.isOrderedThinSVD_canonicalThinSVD L₁)
  rcases (Matrix.CompactSVD.isCompactSVD_def D L₁).mp hD.1 with ⟨_, _, hDs, hL₁_eq⟩
  have hfst_eval : (abcPSIStep g h τ st).1 = U_hat * L₁ᵀ := rfl
  have hU : U_hatᵀ * (abcPSIStep g h τ st).1 = L₁ᵀ := by
    rw [hfst_eval, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp haug.1, Matrix.one_mul]
  have hle1 : L₁ᵀ.rank ≤ 1 := by
    rw [← hU, ← hrk]; exact Matrix.rank_mul_le_right U_hatᵀ (abcPSIStep g h τ st).1
  have hle2 : 1 ≤ L₁ᵀ.rank := by
    rw [← hrk, hfst_eval]; exact Matrix.rank_mul_le_right U_hat L₁ᵀ
  have hL₁_rank : L₁.rank = 1 := by
    rw [← Matrix.rank_transpose L₁]; exact le_antisymm hle1 hle2
  have hn_ge : 1 ≤ n := by
    rw [← hL₁_rank]; simpa only [Fintype.card_fin] using L₁.rank_le_card_height
  have hr_aug_ge : 1 ≤ r_aug := by
    rw [← hL₁_rank]; simpa only [Fintype.card_fin] using L₁.rank_le_card_width
  have h0q : 0 < q := by dsimp [q]; omega
  let i0 : Fin q := ⟨0, h0q⟩
  have hs0 : 0 < D.s i0 :=
    (hD.singularValues_pos_iff_lt_rank i0).mpr (by rw [hL₁_rank]; exact Nat.zero_lt_one)
  have hsi_zero : ∀ i : Fin q, 1 ≤ i.1 → D.s i = 0 := fun i hi ↦ by
    have hnot : ¬ (0 < D.s i) := by rw [hD.singularValues_pos_iff_lt_rank i, hL₁_rank]; omega
    exact le_antisymm (not_lt.mp hnot) (hDs i)
  have hr'_pos : 1 ≤ r' := by
    by_contra hlt
    have hr'0 : r' = 0 := by omega
    have htail := sum_tail_sq_svdTruncRank_le D.s τ
    change ∑ i ∈ Finset.univ.filter (fun i : Fin q ↦ r' ≤ i.1), D.s i ^ 2 ≤
        (max 0 τ) ^ 2 * ∑ i : Fin q, D.s i ^ 2 at htail
    have hfilt : Finset.univ.filter (fun i : Fin q ↦ r' ≤ i.1) = Finset.univ := by
      ext i; simp [hr'0]
    rw [hfilt, max_eq_right hτ0] at htail
    have hS_pos : 0 < ∑ i : Fin q, D.s i ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_pos hs0)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0))
    have hτ_sq : τ ^ 2 < 1 := by nlinarith
    nlinarith
  let D_trunc : Matrix.CompactSVD n r_aug r' :=
    ⟨D.U.submatrix id (Fin.castLE hr'), D.s ∘ Fin.castLE hr', D.V.submatrix id (Fin.castLE hr')⟩
  have hD_trunc_eq : D_trunc.eval = L₁ := by
    rw [hL₁_eq]; ext a b
    rw [Matrix.CompactSVD.eval_apply, Matrix.CompactSVD.eval_apply]
    let j0 : Fin r' := ⟨0, lt_of_lt_of_le zero_lt_one hr'_pos⟩
    have h1 : ∑ k : Fin r', D_trunc.U a k * D_trunc.s k * D_trunc.V b k =
        D.U a i0 * D.s i0 * D.V b i0 := by
      rw [Finset.sum_eq_single j0]
      · simp [D_trunc, j0, i0]
      · intro k _ hk
        have hk1 : 1 ≤ (Fin.castLE hr' k).1 :=
          Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hk (Fin.ext h0))
        simp [D_trunc, hsi_zero _ hk1]
      · intro hmem; exact absurd (Finset.mem_univ j0) hmem
    have h2 : ∑ k : Fin q, D.U a k * D.s k * D.V b k = D.U a i0 * D.s i0 * D.V b i0 := by
      rw [Finset.sum_eq_single i0]
      · intro k _ hk
        exact by simp [hsi_zero k (Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hk (Fin.ext h0)))]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    exact h1.trans h2.symm
  have hst_eval : (abcPSIStep g h τ st).2.eval = U_hat * D_trunc.evalᵀ := by
    change U_hat * D.V.submatrix id (Fin.castLE hr') * Matrix.diagonal (D.s ∘ Fin.castLE hr') *
        (D.U.submatrix id (Fin.castLE hr'))ᵀ = U_hat * D_trunc.evalᵀ
    simp [D_trunc, Matrix.CompactSVD.eval_def, Matrix.mul_assoc]
  rw [hst_eval, hD_trunc_eq, hfst_eval]

/-- Tangent-projection invariance $P(Y)(P_{\widehat U} g(Y)) = P(Y) g(Y)$ under augmented range
projection (used in Theorem 5.7), without any full-rank assumption on $K$. -/
theorem lowRankTangentProj_basisProj_aug_eq {m n r r_hat : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {h : ℝ} (hh : h ≠ 0) (K : Matrix (Fin m) (Fin r) ℝ)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols)
    {U_hat : Matrix (Fin m) (Fin r_hat) ℝ}
    (haug : IsOrthoAugmentation K (abcEulerKStep g h K V) U_hat) :
    (K * Vᵀ).lowRankTangentProj (basisProj U_hat * g (K * Vᵀ)) =
      (K * Vᵀ).lowRankTangentProj (g (K * Vᵀ)) := by
  set Y := K * Vᵀ
  have hgV : (1 - basisProj U_hat) * g Y * V = 0 := by
    have hsub : (1 - basisProj U_hat) * K - (1 - basisProj U_hat) * abcEulerKStep g h K V = 0 := by
      rw [haug.2.1, haug.2.2, sub_self]
    rw [abcEulerKStep_apply, Matrix.mul_sub, sub_sub_cancel, Matrix.mul_smul, smul_eq_zero] at hsub
    simpa [Matrix.mul_assoc, hh] using hsub
  have hcol : Y.colProj * (1 - basisProj U_hat) = 0 := by
    have htr := congrArg Matrix.transpose (mul_colProj_eq_zero_of_mul_eq_zero (Y := Y) (by
      dsimp [Y]; rw [← Matrix.mul_assoc, haug.2.1, Matrix.zero_mul]))
    have hPsym : (Y.colProj)ᵀ = Y.colProj := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_colProj Y
    simpa [Matrix.transpose_mul, hPsym, one_sub_basisProj_transpose] using htr
  have hrow : basisProj V * Y.rowProj = Y.rowProj := by
    have htr := congrArg Matrix.transpose (rowProj_mul_eq_zero_of_mul_eq_zero (Y := Y) (by
      dsimp [Y]
      calc K * Vᵀ * (1 - basisProj V) = K * ((1 - basisProj V) * V)ᵀ := by
              rw [Matrix.transpose_mul, one_sub_basisProj_transpose, Matrix.mul_assoc]
        _ = 0 := by rw [one_sub_basisProj_mul_self_of_orthonormal hV, Matrix.transpose_zero,
            Matrix.mul_zero]))
    have hRsym : (Y.rowProj)ᵀ = Y.rowProj := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.conjTranspose_rowProj Y
    rwa [Matrix.transpose_zero, Matrix.transpose_mul, one_sub_basisProj_transpose, hRsym,
      Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at htr
  have hgRow : ((1 - basisProj U_hat) * g Y) * Y.rowProj = 0 := by
    rw [← hrow, basisProj_def]
    calc ((1 - basisProj U_hat) * g Y) * (V * Vᵀ * Y.rowProj)
        = ((1 - basisProj U_hat) * g Y * V) * (Vᵀ * Y.rowProj) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgV, Matrix.zero_mul]
  apply sub_eq_zero.mp
  rw [← Matrix.lowRankTangentProj_sub]
  have hdiff : basisProj U_hat * g Y - g Y = -((1 - basisProj U_hat) * g Y) := by
    rw [Matrix.sub_mul, Matrix.one_mul]; abel
  rw [hdiff, Matrix.lowRankTangentProj_neg, Matrix.lowRankTangentProj_def]
  have h1 : Y.colProj * ((1 - basisProj U_hat) * g Y) = 0 := by
    rw [← Matrix.mul_assoc, hcol, Matrix.zero_mul]
  simp [h1, hgRow]

/-- Tangent-projection norm domination $\|P(Y) g(Y)\| \le \|P_{\widehat U} g(Y)\|$. -/
theorem norm_lowRankTangentProj_le_norm_basisProj_aug {m n r r_hat : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    {h : ℝ} (hh : h ≠ 0) (K : Matrix (Fin m) (Fin r) ℝ)
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols)
    {U_hat : Matrix (Fin m) (Fin r_hat) ℝ}
    (haug : IsOrthoAugmentation K (abcEulerKStep g h K V) U_hat) :
    ‖(K * Vᵀ).lowRankTangentProj (g (K * Vᵀ))‖ ≤ ‖basisProj U_hat * g (K * Vᵀ)‖ := by
  rw [← lowRankTangentProj_basisProj_aug_eq g hh K hV haug,
    ← Matrix.matrixFrobNorm_eq_frobenius_norm, ← Matrix.matrixFrobNorm_eq_frobenius_norm]
  exact Matrix.matrixFrobNorm_lowRankTangentProj_le (K * Vᵀ) (basisProj U_hat * g (K * Vᵀ))

/-! ### 5. Section 5.1: Standing Assumptions A1–A4 & Residual Density Lemma -/

/-- Assumption A4 equivalence: $\|g(Y) - P(Y)g(Y)\| \le \varepsilon \iff \exists M \in
\mathcal{T}_Y \mathcal{M}_r,\; \|g(Y) - M\| \le \varepsilon$. -/
theorem norm_sub_lowRankTangentProj_le_iff_exists_decomp {m n : ℕ}
    (g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin n) ℝ) (ε : ℝ) :
    ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε ↔
      ∃ M ∈ Y.lowRankTangentSubspace, ‖g Y - M‖ ≤ ε :=
  ⟨fun h ↦ ⟨Y.lowRankTangentProj (g Y),
    Matrix.lowRankTangentProj_mem_lowRankTangentSubspace Y (g Y), h⟩,
   fun ⟨_, hM, hle⟩ ↦ (norm_sub_lowRankTangentProj_le Y (g Y) hM).trans hle⟩

/-- **Residual density lemma** (Section 5.1): if `g` is continuous and $\|g(Y) - P(Y)g(Y)\| \le
\varepsilon$ holds for all rank-$r$ matrices $Y \in \mathcal{M}_r$, then $\|(I - U U^\top)
g(U S V^\top) (I - V V^\top)\| \le \varepsilon$ holds for EVERY core $S \in \mathbb{R}^{r \times r}$
whenever $U$ and $V$ have orthonormal columns. -/
theorem norm_compl_basisProj_mul_le_of_rank_residual {m n r : ℕ}
    {g : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {ε : ℝ} (hg : Continuous g)
    (hres : ∀ Y : Matrix (Fin m) (Fin n) ℝ, Y.rank = r →
      ‖g Y - Y.lowRankTangentProj (g Y)‖ ≤ ε)
    {U : Matrix (Fin m) (Fin r) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) (S : Matrix (Fin r) (Fin r) ℝ) :
    ‖(1 - basisProj U) * g (U * S * Vᵀ) * (1 - basisProj V)‖ ≤ ε := by
  classical
  let p : Polynomial ℝ := (-S).charpoly
  have hp : p ≠ 0 := (Matrix.charpoly_monic (-S)).ne_zero
  have hex_unit : ∀ η > (0 : ℝ), ∃ t ∈ Set.Ioo 0 η, IsUnit (S + t • 1) := by
    intro η hη
    obtain ⟨t, ht_mem, ht_not_root⟩ :=
      (Set.Ioo_infinite hη).exists_notMem_finset p.roots.toFinset
    have heval_ne : p.eval t ≠ 0 := fun h0 ↦
      ht_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0))
    have hdet : p.eval t = (S + t • (1 : Matrix (Fin r) (Fin r) ℝ)).det := by
      rw [Matrix.eval_charpoly (-S) t]; congr 1; ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, add_comm]
    exact ⟨t, ht_mem, (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (hdet ▸ heval_ne))⟩
  let seq : ℕ → ℝ := fun k ↦
    Classical.choose (hex_unit ((k : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity)))
  have hseq : ∀ k : ℕ, seq k ∈ Set.Ioo 0 ((k : ℝ) + 1)⁻¹ ∧ IsUnit (S + seq k • 1) :=
    fun k ↦ Classical.choose_spec (hex_unit ((k : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity)))
  have hseq_tendsto : Tendsto seq atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (fun k ↦ (hseq k).1.1.le) (fun k ↦ (hseq k).1.2.le)
  let F : ℝ → ℝ := fun t ↦ ‖(1 - basisProj U) * g (U * (S + t • 1) * Vᵀ) * (1 - basisProj V)‖
  have hF_cont : Continuous F := by unfold F; fun_prop
  have hF_le : ∀ k : ℕ, F (seq k) ≤ ε := fun k ↦ by
    set Yk := U * (S + seq k • 1) * Vᵀ
    have hsub : (1 - basisProj U) * g Yk * (1 - basisProj V) =
        g Yk - Yk.lowRankTangentProj (g Yk) := by
      rw [lowRankTangentProj_factored_of_isUnit hU hV (hseq k).2 (g Yk), sub_factoredTangentProj_eq]
    dsimp [F]; rw [hsub]; exact hres Yk (rank_factored_of_isUnit hU hV (hseq k).2)
  have hF0 : F 0 = ‖(1 - basisProj U) * g (U * S * Vᵀ) * (1 - basisProj V)‖ := by simp [F]
  rw [← hF0]
  exact le_of_tendsto (hF_cont.continuousAt.tendsto.comp hseq_tendsto)
    (Filter.Eventually.of_forall hF_le)

end Papers.arxiv_2502_03006
