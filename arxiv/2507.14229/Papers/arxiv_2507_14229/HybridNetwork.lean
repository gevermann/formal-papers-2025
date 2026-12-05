module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanja Stojanović, Žiga Lesar, CIril Bohak,
   "Using Modular Arithmetic Optimized Neural Networks To Crack Affine Cryptographic Schemes
   Efficiently", arXiv:2507.14229, https://arxiv.org/abs/2507.14229. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.PredictionMarket.LMSR
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2507_14229.StatisticalFeatures
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Dense
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Modular-Statistical Neural Network and Cross-Entropy Objective

Formalizes Section 3.1 (`\label{subsec:ANN}`, `main.tex:238-320`) and Figure 1
(`\label{fig:diagram}`, `main.tex:268-311`) of arXiv:2507.14229:

- Dense linear and Dense + ReLU layers built directly on `TauCeti.Neuromanifold.dense` and
  `TauCeti.Neuromanifold.reluActivation`.
- **Modular Branch** (`main.tex:253-259`): learnable symbol embedding `ℤ_m → ℝ^{embedDim}`
  (`m = 26`, `embedDim = 16`), embedding matrix of shape `L × embedDim`, flattening to
  `ℝ^{L * embedDim}` (`16L`), followed by two fully connected layers with ReLU activation
  (`hiddenDim = 128`).
- **Statistical Branch** (`main.tex:262-266`): two fully connected layers with ReLU activation
  mapping the normalized letter-frequency vector `S ∈ ℝ^m` (`S ∈ ℝ²⁶`) to `ℝ^{hiddenDim}`.
- **Fusion Head** (`main.tex:313`): concatenation of both hidden vectors (`2 * hiddenDim = 256`)
  passed through a final dense layer without activation outputting `|AffineKey m|` logits
  (`312` for `m = 26`, indexed via `affineKey26EquivFin312 : AffineKey 26 ≃ Fin 312`).
- **Training Objective & Prediction** (`main.tex:313, 317`): softmax probabilities, cross-entropy
  loss, convexity, exact Fréchet derivative, shift invariance, and argmax-logit / minimum-loss
  equivalence, built directly on `Cslib.GameTheory.PredictionMarket.lmsrCost` and `lmsrPrice`.
- Parameter-count scaling (`hybridParamCount`), continuity, non-negativity of hidden branches,
  and a non-degenerate witness on the exact paper dimensions `(m = 26, embedDim = 16, hiddenDim =
  128, 312 logits)`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_14229

open Cslib.GameTheory.PredictionMarket
open TauCeti.Neuromanifold

/-- Embedding dimension `d_emb = 16` used in the modular branch (`main.tex:255`). -/
@[expose] def paperEmbedDim : ℕ := 16

/-- Hidden layer width `H = 128` used in both branches (`main.tex:257-258, 264-265, 319`). -/
@[expose] def paperHiddenDim : ℕ := 128

/-- Number of output logits `312 = φ(26) * 26` corresponding to all affine keys over `ℤ₂₆`
(`main.tex:288, 313`). -/
@[expose] def paperOutputLogits : ℕ := 312

/-- Fully connected (dense) affine layer `x ↦ W *ᵥ x + b`, directly reusing
`TauCeti.Neuromanifold.dense`. -/
def denseLayer {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ) (x : ι → ℝ) : ο → ℝ :=
  dense (W, b) x

/-- Fully connected layer followed by coordinatewise ReLU activation `max 0 (W *ᵥ x + b)`,
directly reusing `TauCeti.Neuromanifold.dense` and `TauCeti.Neuromanifold.reluActivation`. -/
def denseReluLayer {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ) (x : ι → ℝ) : ο → ℝ :=
  reluActivation () (dense (W, b) x)

/-- Coordinate evaluation of `denseLayer`. -/
theorem denseLayer_apply {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ)
    (x : ι → ℝ) (i : ο) :
    denseLayer W b x i = ∑ j, W i j * x j + b i :=
  dense_apply_apply W b x i

/-- Coordinate evaluation of `denseReluLayer`. -/
theorem denseReluLayer_apply {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ)
    (x : ι → ℝ) (i : ο) :
    denseReluLayer W b x i = max 0 (∑ j, W i j * x j + b i) := by
  unfold denseReluLayer
  rw [reluActivation_apply, dense_apply_apply]

/-- Every output coordinate of a Dense + ReLU layer is non-negative. -/
theorem denseReluLayer_nonneg {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ)
    (x : ι → ℝ) (i : ο) :
    0 ≤ denseReluLayer W b x i := by
  rw [denseReluLayer_apply]
  exact le_max_left 0 _

/-- A dense linear layer is continuous in its input vector. -/
@[fun_prop]
theorem continuous_denseLayer {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ) :
    Continuous (denseLayer W b) := by
  rw [continuous_pi_iff]
  intro i
  have hfun : (fun x : ι → ℝ ↦ denseLayer W b x i) =
      fun x ↦ (∑ j : ι, W i j * x j) + b i := by
    funext x
    exact denseLayer_apply W b x i
  rw [hfun]
  fun_prop

/-- A Dense + ReLU layer is continuous in its input vector. -/
@[fun_prop]
theorem continuous_denseReluLayer {ι ο : Type*} [Fintype ι] (W : Matrix ο ι ℝ) (b : ο → ℝ) :
    Continuous (denseReluLayer W b) := by
  rw [continuous_pi_iff]
  intro i
  have hfun : (fun x : ι → ℝ ↦ denseReluLayer W b x i) =
      fun x ↦ max 0 (denseLayer W b x i) := by
    funext x
    rw [denseReluLayer_apply, denseLayer_apply]
  rw [hfun]
  exact continuous_const.max ((continuous_apply i).comp (continuous_denseLayer W b))

/-- Parameters of the Modular Branch (`main.tex:253-259`, Fig. 1):
an embedding table `ℤ_m → ℝ^{embedDim}`, followed by two Dense + ReLU layers of widths
`L * embedDim → hiddenDim → hiddenDim`. -/
@[ext]
structure ModularBranchParams (m L embedDim hiddenDim : ℕ) where
  /-- Learnable embedding table mapping each symbol `c ∈ ℤ_m` to an `embedDim`-vector. -/
  embed : ZMod m → Fin embedDim → ℝ
  /-- First dense layer weight matrix (`hiddenDim × (L * embedDim)`). -/
  w1 : Matrix (Fin hiddenDim) (Fin (L * embedDim)) ℝ
  /-- First dense layer bias vector (`hiddenDim`). -/
  b1 : Fin hiddenDim → ℝ
  /-- Second dense layer weight matrix (`hiddenDim × hiddenDim`). -/
  w2 : Matrix (Fin hiddenDim) (Fin hiddenDim) ℝ
  /-- Second dense layer bias vector (`hiddenDim`). -/
  b2 : Fin hiddenDim → ℝ

/-- Embedding layer of the modular branch: maps ciphertext sequence `C : Fin L → ZMod m` to the
`L × embedDim` embedding matrix (`main.tex:255`). -/
def embedSeq {m L embedDim : ℕ} (embed : ZMod m → Fin embedDim → ℝ)
    (c : Fin L → ZMod m) : Matrix (Fin L) (Fin embedDim) ℝ :=
  Matrix.of fun i j ↦ embed (c i) j

/-- Flattening map from an `L × embedDim` embedding matrix to a single vector of length
`L * embedDim` (`16L` in the paper, `main.tex:256`). -/
def flattenEmbedding {L embedDim : ℕ} (M : Matrix (Fin L) (Fin embedDim) ℝ) :
    Fin (L * embedDim) → ℝ :=
  fun idx ↦ M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Flattening preserves every matrix entry at its row-major `finProdFinEquiv` index. -/
@[simp]
theorem flattenEmbedding_finProdFinEquiv {L embedDim : ℕ} (M : Matrix (Fin L) (Fin embedDim) ℝ)
    (i : Fin L) (j : Fin embedDim) :
    flattenEmbedding M (finProdFinEquiv (i, j)) = M i j := by
  simp [flattenEmbedding]

/-- Forward pass of the Modular Branch (`main.tex:253-259`):
`Embed → Flatten → Dense1 + ReLU → Dense2 + ReLU`. -/
def modularBranchForward {m L embedDim hiddenDim : ℕ}
    (params : ModularBranchParams m L embedDim hiddenDim)
    (c : Fin L → ZMod m) : Fin hiddenDim → ℝ :=
  let flat := flattenEmbedding (embedSeq params.embed c)
  let h1 := denseReluLayer params.w1 params.b1 flat
  denseReluLayer params.w2 params.b2 h1

/-- Every coordinate output by the modular branch is non-negative (due to ReLU activation). -/
theorem modularBranchForward_nonneg {m L embedDim hiddenDim : ℕ}
    (params : ModularBranchParams m L embedDim hiddenDim)
    (c : Fin L → ZMod m) (i : Fin hiddenDim) :
    0 ≤ modularBranchForward params c i :=
  denseReluLayer_nonneg params.w2 params.b2 _ i

/-- Parameters of the Statistical Branch (`main.tex:262-266`, Fig. 1):
two Dense + ReLU layers mapping the letter frequency vector `S ∈ ℝ^m` (`m = 26`) to
`hiddenDim` (`128`). -/
@[ext]
structure StatisticalBranchParams (m hiddenDim : ℕ) where
  /-- First dense layer weight matrix (`hiddenDim × ℤ_m`). -/
  w1 : Matrix (Fin hiddenDim) (ZMod m) ℝ
  /-- First dense layer bias vector (`hiddenDim`). -/
  b1 : Fin hiddenDim → ℝ
  /-- Second dense layer weight matrix (`hiddenDim × hiddenDim`). -/
  w2 : Matrix (Fin hiddenDim) (Fin hiddenDim) ℝ
  /-- Second dense layer bias vector (`hiddenDim`). -/
  b2 : Fin hiddenDim → ℝ

/-- Forward pass of the Statistical Branch (`main.tex:262-266`):
`Dense1 + ReLU → Dense2 + ReLU` on the normalized letter frequency vector `S : ZMod m → ℝ`. -/
def statisticalBranchForward {m hiddenDim : ℕ} [NeZero m]
    (params : StatisticalBranchParams m hiddenDim)
    (s : ZMod m → ℝ) : Fin hiddenDim → ℝ :=
  let h1 := denseReluLayer params.w1 params.b1 s
  denseReluLayer params.w2 params.b2 h1

/-- Every coordinate output by the statistical branch is non-negative (due to ReLU activation). -/
theorem statisticalBranchForward_nonneg {m hiddenDim : ℕ} [NeZero m]
    (params : StatisticalBranchParams m hiddenDim)
    (s : ZMod m → ℝ) (i : Fin hiddenDim) :
    0 ≤ statisticalBranchForward params s i :=
  denseReluLayer_nonneg params.w2 params.b2 _ i

/-- The statistical branch is continuous in the letter-frequency vector `S ∈ ℝ^m`. -/
@[fun_prop]
theorem continuous_statisticalBranchForward {m hiddenDim : ℕ} [NeZero m]
    (params : StatisticalBranchParams m hiddenDim) :
    Continuous (statisticalBranchForward params) :=
  (continuous_denseReluLayer params.w2 params.b2).comp
    (continuous_denseReluLayer params.w1 params.b1)

/-- Concatenation of two `hiddenDim`-dimensional feature vectors into `Fin hiddenDim ⊕ Fin
hiddenDim → ℝ` (`main.tex:313`). -/
def concatHidden {hiddenDim : ℕ} (u v : Fin hiddenDim → ℝ) :
    Fin hiddenDim ⊕ Fin hiddenDim → ℝ :=
  Sum.elim u v

/-- Left-branch projection of `concatHidden`. -/
@[simp]
theorem concatHidden_inl {hiddenDim : ℕ} (u v : Fin hiddenDim → ℝ) (i : Fin hiddenDim) :
    concatHidden u v (Sum.inl i) = u i := by
  rfl

/-- Right-branch projection of `concatHidden`. -/
@[simp]
theorem concatHidden_inr {hiddenDim : ℕ} (u v : Fin hiddenDim → ℝ) (i : Fin hiddenDim) :
    concatHidden u v (Sum.inr i) = v i := by
  rfl

/-- Full parameters of the Hybrid Modular-Statistical Neural Network
(Section 3.1, `main.tex:249-319`, Figure 1 `\label{fig:diagram}`). -/
@[ext]
structure HybridAffineNetParams (m L embedDim hiddenDim : ℕ) where
  /-- Modular branch processing the raw ciphertext sequence `C ∈ (ℤ_m)^L`. -/
  modular : ModularBranchParams m L embedDim hiddenDim
  /-- Statistical branch processing the letter frequency vector `S ∈ ℝ^m`. -/
  statistical : StatisticalBranchParams m hiddenDim
  /-- Final fusion layer weights (`|AffineKey m| × (2 * hiddenDim)`), without activation. -/
  finalW : Matrix (AffineKey m) (Fin hiddenDim ⊕ Fin hiddenDim) ℝ
  /-- Final fusion layer bias vector (`|AffineKey m|`). -/
  finalB : AffineKey m → ℝ

/-- Full hybrid network forward pass given raw ciphertext `c` and statistical feature vector `s`,
producing unnormalized logits over all valid affine keys `AffineKey m` (`main.tex:313`). -/
def hybridForward {m L embedDim hiddenDim : ℕ} [NeZero m]
    (net : HybridAffineNetParams m L embedDim hiddenDim)
    (c : Fin L → ZMod m) (s : ZMod m → ℝ) : AffineKey m → ℝ :=
  let hMod := modularBranchForward net.modular c
  let hStat := statisticalBranchForward net.statistical s
  denseLayer net.finalW net.finalB (concatHidden hMod hStat)

/-- End-to-end hybrid network forward pass from a raw ciphertext sequence `c : Fin L → ZMod m`,
computing the letter frequency vector `S = letterFreq c` internally as in Figure 1
(`\label{fig:diagram}`, `main.tex:268-311`). -/
noncomputable def hybridForwardOfCiphertext {m L embedDim hiddenDim : ℕ} [NeZero m]
    (net : HybridAffineNetParams m L embedDim hiddenDim)
    (c : Fin L → ZMod m) : AffineKey m → ℝ :=
  hybridForward net c (letterFreq c)

/-- Indexed `Fin 312 → ℝ` logit output vector for the paper's `m = 26` architecture
(`main.tex:288, 313`). -/
noncomputable def hybridForwardLogits312 {L embedDim hiddenDim : ℕ}
    (net : HybridAffineNetParams 26 L embedDim hiddenDim)
    (c : Fin L → ZMod 26) : Fin 312 → ℝ :=
  fun i ↦ hybridForwardOfCiphertext net c (affineKey26EquivFin312.symm i)

/-- For fixed ciphertext `c`, the hybrid network output is continuous in the statistical feature
vector `s ∈ ℝ^m`. -/
@[fun_prop]
theorem continuous_hybridForward_stat {m L embedDim hiddenDim : ℕ} [NeZero m]
    (net : HybridAffineNetParams m L embedDim hiddenDim)
    (c : Fin L → ZMod m) :
    Continuous (fun s : ZMod m → ℝ ↦ hybridForward net c s) := by
  have hconcat : Continuous (fun s : ZMod m → ℝ ↦
      concatHidden (modularBranchForward net.modular c)
        (statisticalBranchForward net.statistical s)) := by
    rw [continuous_pi_iff]
    rintro (i | i)
    · simpa only [concatHidden_inl] using continuous_const
    · have hfun : (fun s : ZMod m → ℝ ↦
          concatHidden (modularBranchForward net.modular c)
            (statisticalBranchForward net.statistical s) (Sum.inr i)) =
          (fun p : Fin hiddenDim → ℝ ↦ p i) ∘ statisticalBranchForward net.statistical := rfl
      rw [hfun]
      exact (continuous_apply i).comp (continuous_statisticalBranchForward net.statistical)
  exact (continuous_denseLayer net.finalW net.finalB).comp hconcat

/-- Exact trainable scalar parameter count of `ModularBranchParams m L embedDim hiddenDim`. -/
def modularBranchParamCount (m L embedDim hiddenDim : ℕ) : ℕ :=
  m * embedDim + (hiddenDim * (L * embedDim) + hiddenDim) + (hiddenDim * hiddenDim + hiddenDim)

/-- Exact trainable scalar parameter count of `StatisticalBranchParams m hiddenDim`. -/
def statisticalBranchParamCount (m hiddenDim : ℕ) : ℕ :=
  (hiddenDim * m + hiddenDim) + (hiddenDim * hiddenDim + hiddenDim)

/-- Exact trainable scalar parameter count of the fusion output layer for alphabet size `m`. -/
def fusionHeadParamCount (m hiddenDim : ℕ) : ℕ :=
  (Nat.totient m * m) * (2 * hiddenDim) + Nat.totient m * m

/-- Exact total scalar parameter count of `HybridAffineNetParams m L embedDim hiddenDim`. -/
def hybridParamCount (m L embedDim hiddenDim : ℕ) : ℕ :=
  modularBranchParamCount m L embedDim hiddenDim +
    statisticalBranchParamCount m hiddenDim +
    fusionHeadParamCount m hiddenDim

/-- Exact affine scaling of total parameter count in ciphertext length `L` for the paper's
architecture (`m = 26`, `embedDim = 16`, `hiddenDim = 128`, `312` output logits):
`hybridParamCount 26 L 16 128 = 2048 * L + 117208`. -/
theorem hybridParamCount_paper (L : ℕ) :
    hybridParamCount alphabetSize L paperEmbedDim paperHiddenDim = 2048 * L + 117208 := by
  unfold hybridParamCount modularBranchParamCount statisticalBranchParamCount fusionHeadParamCount
    alphabetSize paperEmbedDim paperHiddenDim
  rw [totient_26]
  ring

/-- Softmax class probability `softmax(ℓ)_k = exp(ℓ_k) / ∑_j exp(ℓ_j)`, directly reusing
`Cslib.GameTheory.PredictionMarket.lmsrPrice` at unit temperature `b = 1` (`main.tex:313, 317`). -/
noncomputable def softmaxProb {α : Type*} [Fintype α] (logits : α → ℝ) (k : α) : ℝ :=
  lmsrPrice 1 logits k

/-- Multi-class cross-entropy loss `ℒ(ℓ, k) = log (∑_j exp(ℓ_j)) - ℓ_k` between predicted logits
`ℓ : α → ℝ` and true key class `k : α` (`main.tex:313, 317`), built directly on
`Cslib.GameTheory.PredictionMarket.lmsrCost`. -/
noncomputable def crossEntropyLoss {α : Type*} [Fintype α] (logits : α → ℝ) (target : α) : ℝ :=
  lmsrCost 1 logits - logits target

/-- Predicted key decision rule (`main.tex:317`): a key `k` is predicted by logits `ℓ` when it
attains the highest logit (`∀ j, ℓ j ≤ ℓ k`). -/
def IsPredictedKey {α : Type*} (logits : α → ℝ) (k : α) : Prop :=
  ∀ j : α, logits j ≤ logits k

/-- Closed-form softmax formula `softmaxProb ℓ k = exp(ℓ_k) / ∑_j exp(ℓ_j)`. -/
theorem softmaxProb_eq_exp_div_sum {α : Type*} [Fintype α] (logits : α → ℝ) (k : α) :
    softmaxProb logits k = Real.exp (logits k) / ∑ j : α, Real.exp (logits j) := by
  unfold softmaxProb
  rw [lmsrPrice_apply]
  simp only [div_one]

/-- Every softmax probability is strictly positive on a nonempty class set. -/
theorem softmaxProb_pos {α : Type*} [Fintype α] [Nonempty α] (logits : α → ℝ) (k : α) :
    0 < softmaxProb logits k :=
  lmsrPrice_pos 1 logits k

/-- Softmax probabilities sum to `1` over all classes. -/
theorem sum_softmaxProb_eq_one {α : Type*} [Fintype α] [Nonempty α] (logits : α → ℝ) :
    ∑ k : α, softmaxProb logits k = 1 :=
  sum_lmsrPrice 1 logits

/-- On any class set of size at least `2` (in particular the `312` affine keys over `ℤ₂₆`),
every softmax probability is strictly less than `1`. -/
theorem softmaxProb_lt_one {α : Type*} [Fintype α] [Nontrivial α] (logits : α → ℝ) (k : α) :
    softmaxProb logits k < 1 := by
  classical
  obtain ⟨j, hj⟩ := exists_ne k
  have hsum : ∑ i : α, softmaxProb logits i = 1 := sum_softmaxProb_eq_one logits
  have hle : softmaxProb logits k + softmaxProb logits j ≤ ∑ i : α, softmaxProb logits i := by
    have hpair : ({k, j} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (fun i _ _ ↦ (softmaxProb_pos logits i).le)
    rw [Finset.sum_pair hj.symm] at hsub
    exact hsub
  have hjpos : 0 < softmaxProb logits j := softmaxProb_pos logits j
  linarith

/-- Negative log-likelihood identity: `crossEntropyLoss logits target = -log(softmaxProb logits
target)` (`main.tex:317`). -/
theorem crossEntropyLoss_eq_neg_log_softmax {α : Type*} [Fintype α] [Nonempty α]
    (logits : α → ℝ) (target : α) :
    crossEntropyLoss logits target = -Real.log (softmaxProb logits target) := by
  unfold crossEntropyLoss softmaxProb
  have h := sub_lmsrCost_eq_mul_log_lmsrPrice (b := 1) zero_lt_one logits target
  linarith

/-- Cross-entropy loss is always non-negative on any nonempty finite class set. -/
theorem crossEntropyLoss_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (logits : α → ℝ) (target : α) :
    0 ≤ crossEntropyLoss logits target := by
  rw [crossEntropyLoss_eq_neg_log_softmax]
  have hle : softmaxProb logits target ≤ 1 := by
    have hsum := sum_softmaxProb_eq_one logits
    have hmem : target ∈ (Finset.univ : Finset α) := Finset.mem_univ target
    have hsingle := Finset.single_le_sum (fun i _ ↦ (softmaxProb_pos logits i).le) hmem
    linarith
  have hlog : Real.log (softmaxProb logits target) ≤ 0 :=
    Real.log_nonpos (softmaxProb_pos logits target).le hle
  linarith

/-- Cross-entropy loss is strictly positive whenever there are at least `2` key classes
(in particular for `AffineKey 26` with `312` classes). -/
theorem crossEntropyLoss_pos {α : Type*} [Fintype α] [Nontrivial α]
    (logits : α → ℝ) (target : α) :
    0 < crossEntropyLoss logits target := by
  rw [crossEntropyLoss_eq_neg_log_softmax]
  have hlog : Real.log (softmaxProb logits target) < 0 :=
    Real.log_neg (softmaxProb_pos logits target) (softmaxProb_lt_one logits target)
  linarith

/-- Shift invariance of softmax probabilities under uniform logit translation. -/
theorem softmaxProb_add_const {α : Type*} [Fintype α] (logits : α → ℝ) (c : ℝ) (k : α) :
    softmaxProb (fun j ↦ logits j + c) k = softmaxProb logits k := by
  unfold softmaxProb
  exact congrFun (lmsrPrice_add_const (b := 1) logits c) k

/-- Shift invariance of cross-entropy loss under uniform logit translation. -/
theorem crossEntropyLoss_add_const {α : Type*} [Fintype α] [Nonempty α]
    (logits : α → ℝ) (c : ℝ) (target : α) :
    crossEntropyLoss (fun j ↦ logits j + c) target = crossEntropyLoss logits target := by
  unfold crossEntropyLoss
  rw [lmsrCost_add_const (b := 1) zero_lt_one logits c]
  ring

/-- At uniform zero logits, cross-entropy loss equals `log |α|`. -/
theorem crossEntropyLoss_zero {α : Type*} [Fintype α] (target : α) :
    crossEntropyLoss (0 : α → ℝ) target = Real.log (Fintype.card α) := by
  unfold crossEntropyLoss
  rw [lmsrCost_zero]
  simp

/-- At uniform zero logits over `AffineKey 26`, the cross-entropy baseline loss equals `log 312`. -/
theorem crossEntropyLoss_zero_affineKey_26 (target : AffineKey 26) :
    crossEntropyLoss (0 : AffineKey 26 → ℝ) target = Real.log 312 := by
  rw [crossEntropyLoss_zero, card_affineKey_26]
  norm_num

/-- Cross-entropy loss is convex in the output logit vector (directly reusing
`Cslib.GameTheory.PredictionMarket.convexOn_lmsrCost`). -/
theorem convexOn_crossEntropyLoss {α : Type*} [Fintype α] [Nonempty α] (target : α) :
    ConvexOn ℝ (Set.univ : Set (α → ℝ)) (fun logits ↦ crossEntropyLoss logits target) := by
  have h1 : ConvexOn ℝ (Set.univ : Set (α → ℝ)) (lmsrCost 1) :=
    convexOn_lmsrCost (b := 1) zero_lt_one
  have h2 : ConvexOn ℝ (Set.univ : Set (α → ℝ)) (fun logits : α → ℝ ↦ -(logits target)) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b _ _ _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hsum := h1.add h2
  convert hsum using 1
  funext logits
  unfold crossEntropyLoss
  simp only [Pi.add_apply]
  ring

/-- Exact Fréchet derivative of cross-entropy loss with respect to the output logits:
`D_ℓ ℒ(ℓ, target)(v) = v ⬝ᵥ softmax(ℓ) - v target`. -/
theorem hasFDerivAt_crossEntropyLoss {α : Type*} [Fintype α] [Nonempty α]
    (logits : α → ℝ) (target : α) :
    HasFDerivAt (fun q : α → ℝ ↦ crossEntropyLoss q target)
      (dotCLM (softmaxProb logits) - ContinuousLinearMap.proj (R := ℝ) target) logits := by
  have h1 : HasFDerivAt (lmsrCost 1) (dotCLM (softmaxProb logits)) logits :=
    hasFDerivAt_lmsrCost (b := 1) zero_lt_one logits
  have h2 : HasFDerivAt (fun q : α → ℝ ↦ q target)
      (ContinuousLinearMap.proj (R := ℝ) target) logits :=
    hasFDerivAt_apply target logits
  convert h1.sub h2 using 1
  funext q
  rfl

/-- A key achieves the maximum logit if and only if it maximizes the softmax probability. -/
theorem isPredictedKey_iff_max_softmax {α : Type*} [Fintype α] [Nonempty α]
    (logits : α → ℝ) (k : α) :
    IsPredictedKey logits k ↔ ∀ j : α, softmaxProb logits j ≤ softmaxProb logits k := by
  have hden : 0 < ∑ i : α, Real.exp (logits i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos (logits i)) Finset.univ_nonempty
  constructor
  · intro hk j
    rw [softmaxProb_eq_exp_div_sum, softmaxProb_eq_exp_div_sum]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hk j)) hden.le
  · intro hk j
    have h := hk j
    rw [softmaxProb_eq_exp_div_sum, softmaxProb_eq_exp_div_sum] at h
    exact Real.exp_le_exp.mp ((div_le_div_iff_of_pos_right hden).mp h)

/-- A key achieves the maximum logit if and only if it minimizes the cross-entropy loss across all
candidate keys. -/
theorem isPredictedKey_iff_min_crossEntropy {α : Type*} [Fintype α]
    (logits : α → ℝ) (k : α) :
    IsPredictedKey logits k ↔ ∀ j : α, crossEntropyLoss logits k ≤ crossEntropyLoss logits j := by
  constructor
  · intro hk j
    unfold crossEntropyLoss
    linarith [hk j]
  · intro hk j
    have h := hk j
    unfold crossEntropyLoss at h
    linarith

/-- On any nonempty finite key space (in particular `AffineKey m` for `[NeZero m]`), there always
exists a predicted key attaining the maximum logit. -/
theorem exists_isPredictedKey {α : Type*} [Finite α] [Nonempty α] (logits : α → ℝ) :
    ∃ k : α, IsPredictedKey logits k := by
  have := Fintype.ofFinite α
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ logits Finset.univ_nonempty
  exact ⟨k, fun j ↦ hk j (Finset.mem_univ j)⟩

/-- Concrete non-degenerate end-to-end witness at the paper's exact architecture widths
(`m = 26`, `embedDim = 16`, `hiddenDim = 128`, `312` key classes): constructs an explicit hybrid
network whose modular and statistical branch activations are non-negative, whose output uniquely
predicts the non-trivial key `k = (5, 8) ∈ AffineKey 26`, and whose cross-entropy loss is strictly
positive and strictly smaller at `k` than at the identity key `1 = (1, 0)`. -/
theorem hybridNet_26_witness :
    ∃ (net : HybridAffineNetParams 26 4 paperEmbedDim paperHiddenDim)
      (c : Fin 4 → ZMod 26)
      (k : AffineKey 26),
      k ≠ 1 ∧
      (∀ i, 0 ≤ modularBranchForward net.modular c i) ∧
      (∀ i, 0 ≤ statisticalBranchForward net.statistical (letterFreq c) i) ∧
      IsPredictedKey (hybridForwardOfCiphertext net c) k ∧
      0 < crossEntropyLoss (hybridForwardOfCiphertext net c) k ∧
      crossEntropyLoss (hybridForwardOfCiphertext net c) k <
        crossEntropyLoss (hybridForwardOfCiphertext net c) 1 := by
  classical
  have hu5 : IsUnit (5 : ZMod 26) := (ZMod.isUnit_iff_coprime 5 26).mpr (by decide)
  let k : AffineKey 26 := ⟨hu5.unit, 8⟩
  have hk_ne : k ≠ 1 := by
    intro h
    have h1 : ((hu5.unit : (ZMod 26)ˣ) : ZMod 26) = 1 :=
      congrArg (fun x ↦ (x.mul : ZMod 26)) h
    have h51 : (5 : ZMod 26) = 1 := by simpa using h1
    exact absurd h51 (by decide)
  have : Nontrivial (AffineKey 26) := ⟨⟨k, 1, hk_ne⟩⟩
  let modP : ModularBranchParams 26 4 paperEmbedDim paperHiddenDim :=
    { embed := fun _ _ ↦ 1
      w1 := 0
      b1 := fun _ ↦ 1
      w2 := 0
      b2 := fun _ ↦ 1 }
  let statP : StatisticalBranchParams 26 paperHiddenDim :=
    { w1 := 0
      b1 := fun _ ↦ 1
      w2 := 0
      b2 := fun _ ↦ 1 }
  let net : HybridAffineNetParams 26 4 paperEmbedDim paperHiddenDim :=
    { modular := modP
      statistical := statP
      finalW := 0
      finalB := fun key ↦ if key = k then 2 else 0 }
  let c : Fin 4 → ZMod 26 := ![2, 2, 17, 17]
  have hlogits : ∀ key : AffineKey 26,
      hybridForwardOfCiphertext net c key = if key = k then 2 else 0 := by
    intro key
    unfold hybridForwardOfCiphertext hybridForward
    rw [denseLayer_apply]
    simp [net]
  refine ⟨net, c, k, hk_ne, modularBranchForward_nonneg net.modular c,
    statisticalBranchForward_nonneg net.statistical (letterFreq c), ?_, ?_, ?_⟩
  · intro j
    rw [hlogits j, hlogits k]
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  · exact crossEntropyLoss_pos (hybridForwardOfCiphertext net c) k
  · unfold crossEntropyLoss
    rw [hlogits k, hlogits 1]
    simp only [↓reduceIte, hk_ne.symm]
    norm_num

end Papers.arxiv_2507_14229
