module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Mindrinos, Nikolaos Pallikarakis,
   Nikolaos L Tsitsas, "Inverse Electromagnetic Scattering for Doubly-Connected Cylinders using
   Convolutional Neural Networks", arXiv:2511.20681v2, https://arxiv.org/abs/2511.20681v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20681.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Circular CNN Pipeline, Losses, Regularity, Shift Equivariance, and Appendix A Architectures

Formalizes the end-to-end multi-channel 1D circular convolutional neural network (CNN) pipeline,
regularization and training loss functionals, norm-clipped optimizer update, $C^\infty$ smoothness,
stride-`1` cyclic angular shift equivariance, and the concrete Appendix A network specifications
for inverse electromagnetic scattering.

## Main declarations

* **Pipeline evaluation and simplex output properties** (Sections 3.3--3.5):
  `Papers.arxiv_2511_20681.convSeqOutTime_pos`, `Papers.arxiv_2511_20681.convOutTime_pos`,
  `Papers.arxiv_2511_20681.convSeqOutTime_eq_of_stride_one`,
  `Papers.arxiv_2511_20681.evalConvStack`, `Papers.arxiv_2511_20681.evalAttentionOpt`,
  `Papers.arxiv_2511_20681.evalBottleneck`, `Papers.arxiv_2511_20681.evalFeatureMap`,
  `Papers.arxiv_2511_20681.invertedDropout`,
  `Papers.arxiv_2511_20681.invertedDropout_train_zero_all_true`,
  `Papers.arxiv_2511_20681.evalDenseHidden`, `Papers.arxiv_2511_20681.evalDenseStack`,
  `Papers.arxiv_2511_20681.evalCircularCNNLogits`, `Papers.arxiv_2511_20681.evalCircularCNN`,
  `Papers.arxiv_2511_20681.evalCircularCNN_isSimplexWeightOn`,
  `Papers.arxiv_2511_20681.evalCircularCNN_softmax_pos`,
  `Papers.arxiv_2511_20681.evalCircularCNN_regression_eq_logits`.
* **Regularization, losses, and optimizer step** (Sections 3.4--3.5):
  `Papers.arxiv_2511_20681.denseL2RegPenalty`,
  `Papers.arxiv_2511_20681.denseL2RegPenalty_cons_eq_sum_sq`,
  `Papers.arxiv_2511_20681.denseL2RegPenalty_nonneg`,
  `Papers.arxiv_2511_20681.categoricalCrossEntropy`,
  `Papers.arxiv_2511_20681.categoricalCrossEntropy_nonneg`,
  `Papers.arxiv_2511_20681.categoricalCrossEntropy_oneHot`,
  `Papers.arxiv_2511_20681.categoricalCrossEntropy_nonneg_of_evalCircularCNN`,
  `Papers.arxiv_2511_20681.mseLoss`, `Papers.arxiv_2511_20681.mseLoss_eq_sum_sq`,
  `Papers.arxiv_2511_20681.mseLoss_nonneg`, `Papers.arxiv_2511_20681.mseLoss_eq_zero_iff`,
  `Papers.arxiv_2511_20681.adamClipStep`, `Papers.arxiv_2511_20681.norm_adamClipStep_sub_le`,
  `Papers.arxiv_2511_20681.adamClipStep_eq_of_norm_le`.
* **Smoothness and cyclic shift equivariance**:
  `Papers.arxiv_2511_20681.contDiff_evalFeatureMap`,
  `Papers.arxiv_2511_20681.contDiff_evalCircularCNNLogits`,
  `Papers.arxiv_2511_20681.contDiff_evalCircularCNN`,
  `Papers.arxiv_2511_20681.pointwiseConv1D_circShiftSeq`,
  `Papers.arxiv_2511_20681.evalConvStack_circShiftSeq`,
  `Papers.arxiv_2511_20681.evalAttentionOpt_circShiftSeq`,
  `Papers.arxiv_2511_20681.evalFeatureMap_circShiftSeq`,
  `Papers.arxiv_2511_20681.evalFeatureMap_circShiftSeq_apply`.
* **Appendix A specifications and concrete witnesses**:
  `Papers.arxiv_2511_20681.tabAp1Spec`, `Papers.arxiv_2511_20681.tabAp2Spec`,
  `Papers.arxiv_2511_20681.tabAp4Spec`, `Papers.arxiv_2511_20681.tabAp7Spec`,
  `Papers.arxiv_2511_20681.tabAp10Spec`, `Papers.arxiv_2511_20681.tabAp1Spec_dims`,
  `Papers.arxiv_2511_20681.tabAp2Spec_dims`, `Papers.arxiv_2511_20681.tabAp4Spec_dims`,
  `Papers.arxiv_2511_20681.tabAp7Spec_dims`, `Papers.arxiv_2511_20681.tabAp10Spec_dims`,
  `Papers.arxiv_2511_20681.tabAp_weights_nonempty_and_eval_witness`.

## Source correspondence

Corresponds to `main_v2.tex`:
* Section 3.3 (`CNNmeth`, `meth_cnn`, `attention`):
  `convSeqOutTime_pos`, `convOutTime_pos`, `convSeqOutTime_eq_of_stride_one`, `evalConvStack`,
  `evalAttentionOpt`, `evalBottleneck`, `evalFeatureMap`, `pointwiseConv1D_circShiftSeq`,
  `evalConvStack_circShiftSeq`, `evalAttentionOpt_circShiftSeq`, `evalFeatureMap_circShiftSeq`,
  `evalFeatureMap_circShiftSeq_apply`.
* Section 3.4 (`meth_mlp`):
  `invertedDropout`, `invertedDropout_train_zero_all_true`, `evalDenseHidden`, `evalDenseStack`,
  `denseL2RegPenalty`, `denseL2RegPenalty_cons_eq_sum_sq`, `denseL2RegPenalty_nonneg`,
  `evalCircularCNNLogits`, `evalCircularCNN`, `evalCircularCNN_isSimplexWeightOn`,
  `evalCircularCNN_softmax_pos`, `evalCircularCNN_regression_eq_logits`.
* Section 3.5 (`meth_train`):
  `categoricalCrossEntropy`, `categoricalCrossEntropy_nonneg`,
  `categoricalCrossEntropy_oneHot`, `categoricalCrossEntropy_nonneg_of_evalCircularCNN`,
  `mseLoss`, `mseLoss_eq_sum_sq`, `mseLoss_nonneg`, `mseLoss_eq_zero_iff`,
  `adamClipStep`, `norm_adamClipStep_sub_le`, `adamClipStep_eq_of_norm_le`,
  `contDiff_evalFeatureMap`, `contDiff_evalCircularCNNLogits`, `contDiff_evalCircularCNN`.
* Appendix A Tables A.1, A.2, A.4, A.7, A.10: `tabAp1Spec`, `tabAp2Spec`, `tabAp4Spec`,
  `tabAp7Spec`, `tabAp10Spec`, `tabAp1Spec_dims`, `tabAp2Spec_dims`, `tabAp4Spec_dims`,
  `tabAp7Spec_dims`, `tabAp10Spec_dims`, `tabAp_weights_nonempty_and_eval_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2511_20681

open scoped Matrix Matrix.Norms.Frobenius

/-! ### Section 1: Layer Positivity Helpers and Operator Pipeline -/

section Pipeline

/-- Passing a strictly positive sequence length `T` through convolutional layers with strictly
positive strides produces a strictly positive output angular sequence length `convSeqOutTime`. -/
theorem convSeqOutTime_pos {T : ℕ} (hT : 0 < T) :
    ∀ (layers : List ConvLayerSpec), (∀ l ∈ layers, 0 < l.stride) →
      0 < convSeqOutTime T layers
  | [], _ => by
    rw [convSeqOutTime_nil]
    exact hT
  | layer :: rest, hS => by
    rw [convSeqOutTime_cons]
    have hLayer : 0 < layer.stride := hS layer List.mem_cons_self
    have hRest : ∀ l ∈ rest, 0 < l.stride := fun l hl ↦ hS l (List.mem_cons_of_mem _ hl)
    exact convSeqOutTime_pos (NeuralNetwork.convOutLen_pos hT hLayer) rest hRest

/-- Strict positivity of `spec.convOutTime` whenever `0 < spec.inTime` and every layer in
`spec.convLayers` has positive stride. -/
theorem convOutTime_pos {spec : CircularCNNSpec} (hT : 0 < spec.inTime)
    (hConv : ∀ l ∈ spec.convLayers, 0 < l.stride) : 0 < spec.convOutTime := by
  rw [CircularCNNSpec.convOutTime_eq]
  exact convSeqOutTime_pos hT spec.convLayers hConv

/-- If every layer in `layers` has stride `1`, `convSeqOutTime T layers` equals `T`. -/
theorem convSeqOutTime_eq_of_stride_one (T : ℕ) :
    ∀ (layers : List ConvLayerSpec), (∀ l ∈ layers, l.stride = 1) →
      convSeqOutTime T layers = T
  | [], _ => by
    rw [convSeqOutTime_nil]
  | layer :: rest, hS => by
    rw [convSeqOutTime_cons, hS layer List.mem_cons_self, NeuralNetwork.convOutLen_one]
    exact convSeqOutTime_eq_of_stride_one T rest fun l hl ↦ hS l (List.mem_cons_of_mem _ hl)

/-- Recursive evaluation of a `ConvStack` applying `NeuralNetwork.circularConv1D` with Swish
activation at each layer, returning `Matrix (Fin (convSeqOutTime T layers)) (Fin C_out) ℝ`. -/
noncomputable def evalConvStack {T C_in C_out : ℕ} {layers : List ConvLayerSpec}
    (hT : 0 < T) (hl : ∀ l ∈ layers, 0 < l.kernelSize ∧ 0 < l.stride)
    (stack : ConvStack C_in C_out layers) (X : Matrix (Fin T) (Fin C_in) ℝ) :
    Matrix (Fin (convSeqOutTime T layers)) (Fin C_out) ℝ :=
  go stack hT hl X
where
  /-- Recursive helper evaluating `ConvStack` with varying sequence length `T'`. -/
  go : ∀ {C_in' : ℕ} {layers' : List ConvLayerSpec},
      ConvStack C_in' C_out layers' → ∀ {T' : ℕ}, (0 < T') →
      (∀ l ∈ layers', 0 < l.kernelSize ∧ 0 < l.stride) →
      Matrix (Fin T') (Fin C_in') ℝ →
      Matrix (Fin (convSeqOutTime T' layers')) (Fin C_out) ℝ
    | _, _, .nil, _, _, _, X => X
    | _, _, .cons layer kernel tail, _, hT', hl', X =>
      let hl0 := hl' layer List.mem_cons_self
      let Y := NeuralNetwork.circularConv1D layer.stride hT' hl0.1 hl0.2 kernel
        NeuralNetwork.swish X
      go tail (NeuralNetwork.convOutLen_pos hT' hl0.2)
        (fun l hmem ↦ hl' l (List.mem_cons_of_mem _ hmem)) Y

@[simp, grind =]
lemma evalConvStack_nil {T C : ℕ} (hT : 0 < T)
    (hl : ∀ l ∈ ([] : List ConvLayerSpec), 0 < l.kernelSize ∧ 0 < l.stride)
    (X : Matrix (Fin T) (Fin C) ℝ) : evalConvStack hT hl ConvStack.nil X = X := rfl

@[simp, grind =]
lemma evalConvStack_cons {T C_in C_out : ℕ} (layer : ConvLayerSpec)
    {rest : List ConvLayerSpec} (hT : 0 < T)
    (hl : ∀ l ∈ layer :: rest, 0 < l.kernelSize ∧ 0 < l.stride)
    (kernel : NeuralNetwork.ConvKernel layer.filters layer.kernelSize C_in)
    (tail : ConvStack layer.filters C_out rest) (X : Matrix (Fin T) (Fin C_in) ℝ) :
    evalConvStack hT hl (ConvStack.cons layer kernel tail) X =
      evalConvStack (NeuralNetwork.convOutLen_pos hT (hl layer List.mem_cons_self).2)
        (fun l hmem ↦ hl l (List.mem_cons_of_mem _ hmem)) tail
        (NeuralNetwork.circularConv1D layer.stride hT (hl layer List.mem_cons_self).1
          (hl layer List.mem_cons_self).2 kernel NeuralNetwork.swish X) := rfl

/-- Optional SE channel attention evaluation: applies `NeuralNetwork.applyAttention` when
`spec.useAttention = true` and `weights.attention = some block`, and acts as the identity
otherwise. -/
noncomputable def evalAttentionOpt (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (hT : 0 < spec.convOutTime) (hK : 0 < spec.attnMixKernelSize)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ :=
  match spec.useAttention, weights.attention with
  | true, some block => NeuralNetwork.applyAttention block hT hK spec.layerNormEps X
  | _, _ => X

/-- Definitional expansion of `evalAttentionOpt`. -/
lemma evalAttentionOpt_def (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (hT : 0 < spec.convOutTime) (hK : 0 < spec.attnMixKernelSize)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    evalAttentionOpt spec weights hT hK X = match spec.useAttention, weights.attention with
      | true, some block => NeuralNetwork.applyAttention block hT hK spec.layerNormEps X
      | _, _ => X := rfl

/-- When `spec.useAttention = false`, `evalAttentionOpt` returns its input unchanged. -/
lemma evalAttentionOpt_of_false {spec : CircularCNNSpec} (weights : CircularCNNWeights spec)
    (hT : 0 < spec.convOutTime) (hK : 0 < spec.attnMixKernelSize)
    (hFalse : spec.useAttention = false)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    evalAttentionOpt spec weights hT hK X = X := by rw [evalAttentionOpt_def, hFalse]

/-- When `weights.attention = none`, `evalAttentionOpt` returns its input unchanged. -/
lemma evalAttentionOpt_of_none (spec : CircularCNNSpec) {weights : CircularCNNWeights spec}
    (hT : 0 < spec.convOutTime) (hK : 0 < spec.attnMixKernelSize)
    (hNone : weights.attention = none)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    evalAttentionOpt spec weights hT hK X = X := by
  rw [evalAttentionOpt_def, hNone]; cases spec.useAttention <;> rfl

/-- When `spec.useAttention = true` and `weights.attention = some block`, `evalAttentionOpt`
evaluates `NeuralNetwork.applyAttention block`. -/
lemma evalAttentionOpt_of_true_some {spec : CircularCNNSpec} {weights : CircularCNNWeights spec}
    {block : NeuralNetwork.ChannelAttentionBlock
      spec.convOutChannels spec.attnMixKernelSize spec.attnHiddenChannels}
    (hT : 0 < spec.convOutTime) (hK : 0 < spec.attnMixKernelSize)
    (hTrue : spec.useAttention = true) (hSome : weights.attention = some block)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    evalAttentionOpt spec weights hT hK X =
      NeuralNetwork.applyAttention block hT hK spec.layerNormEps X := by
  rw [evalAttentionOpt_def, hTrue, hSome]

/-- Pointwise `1 × 1` bottleneck convolution `X ↦ swish (X W^(b) + b^(b))` realized via
`NeuralNetwork.pointwiseConv1D` with transposed bottleneck weight matrix. -/
noncomputable def evalBottleneck (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    Matrix (Fin spec.convOutTime) (Fin spec.bottleneckChannels) ℝ :=
  NeuralNetwork.pointwiseConv1D weights.bottleneck.weightᵀ weights.bottleneck.bias
    NeuralNetwork.swish X

/-- Definitional expansion of `evalBottleneck`. -/
lemma evalBottleneck_def (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    evalBottleneck spec weights X = NeuralNetwork.pointwiseConv1D
      weights.bottleneck.weightᵀ weights.bottleneck.bias NeuralNetwork.swish X := rfl

@[simp, grind =]
lemma evalBottleneck_apply (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ)
    (i : Fin spec.convOutTime) (n : Fin spec.bottleneckChannels) :
    evalBottleneck spec weights X i n = NeuralNetwork.swish
      ((∑ c : Fin spec.convOutChannels, weights.bottleneck.weight c n * X i c) +
        weights.bottleneck.bias n) := rfl

/-- Convolutional, optional attention, and bottleneck feature extractor
`evalBottleneck ∘ evalAttentionOpt ∘ evalConvStack`. -/
noncomputable def evalFeatureMap (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (hT : 0 < spec.inTime) (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hK : 0 < spec.attnMixKernelSize) (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    Matrix (Fin spec.convOutTime) (Fin spec.bottleneckChannels) ℝ :=
  evalBottleneck spec weights (evalAttentionOpt spec weights
    (convOutTime_pos hT fun l hl ↦ (hConv l hl).2) hK (evalConvStack hT hConv weights.convStack X))

/-- Definitional expansion of `evalFeatureMap`. -/
lemma evalFeatureMap_def (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (hT : 0 < spec.inTime) (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hK : 0 < spec.attnMixKernelSize) (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    evalFeatureMap spec weights hT hConv hK X = evalBottleneck spec weights
      (evalAttentionOpt spec weights (convOutTime_pos hT fun l hl ↦ (hConv l hl).2) hK
        (evalConvStack hT hConv weights.convStack X)) := rfl

/-- Inverted dropout layer: acts as the identity in `.eval` mode, and applies mask-scaled
survival `(if mask i then h i / (1 - p) else 0)` in `.train` mode. -/
noncomputable def invertedDropout (mode : NetworkRunMode) (p : ℝ) {d : ℕ}
    (mask : Fin d → Bool) (h : Fin d → ℝ) : Fin d → ℝ :=
  match mode with
  | .eval => h
  | .train => fun i ↦ if mask i then h i / (1 - p) else 0

/-- Definitional expansion of `invertedDropout`. -/
lemma invertedDropout_def (mode : NetworkRunMode) (p : ℝ) {d : ℕ}
    (mask : Fin d → Bool) (h : Fin d → ℝ) :
    invertedDropout mode p mask h =
      match mode with
      | .eval => h
      | .train => fun i ↦ if mask i then h i / (1 - p) else 0 := rfl

@[simp, grind =]
lemma invertedDropout_eval (p : ℝ) {d : ℕ} (mask : Fin d → Bool) (h : Fin d → ℝ) :
    invertedDropout .eval p mask h = h := rfl

@[simp, grind =]
lemma invertedDropout_train_apply (p : ℝ) {d : ℕ} (mask : Fin d → Bool)
    (h : Fin d → ℝ) (i : Fin d) :
    invertedDropout .train p mask h i = if mask i then h i / (1 - p) else 0 := rfl

/-- With zero dropout rate (`p = 0`) and an all-`true` keep mask, training-mode inverted dropout
reduces to the identity map. -/
theorem invertedDropout_train_zero_all_true {d : ℕ} (h : Fin d → ℝ) :
    invertedDropout .train 0 (fun _ ↦ true) h = h := by
  ext i
  simp

/-- Single hidden dense block `Dropout(LayerNorm(swish(A h)), p)`. -/
noncomputable def evalDenseHidden (mode : NetworkRunMode) (eps : ℝ)
    {inDim : ℕ} {layer : DenseLayerSpec} (params : DenseHiddenParams inDim layer)
    (mask : Fin layer.nodes → Bool) (h : Fin inDim → ℝ) : Fin layer.nodes → ℝ :=
  invertedDropout mode layer.dropoutRate mask
    (NeuralNetwork.layerNormVec eps params.normScale params.normShift
      (WithLp.toLp 2 (NeuralNetwork.multidimAct NeuralNetwork.swish (params.affine.eval h)))).ofLp

/-- Definitional expansion of `evalDenseHidden`. -/
lemma evalDenseHidden_def (mode : NetworkRunMode) (eps : ℝ)
    {inDim : ℕ} {layer : DenseLayerSpec} (params : DenseHiddenParams inDim layer)
    (mask : Fin layer.nodes → Bool) (h : Fin inDim → ℝ) :
    evalDenseHidden mode eps params mask h =
      invertedDropout mode layer.dropoutRate mask
        (NeuralNetwork.layerNormVec eps params.normScale params.normShift
          (WithLp.toLp 2
            (NeuralNetwork.multidimAct NeuralNetwork.swish (params.affine.eval h)))).ofLp := rfl

@[simp, grind =]
lemma evalDenseHidden_eval (eps : ℝ) {inDim : ℕ} {layer : DenseLayerSpec}
    (params : DenseHiddenParams inDim layer) (mask : Fin layer.nodes → Bool) (h : Fin inDim → ℝ) :
    evalDenseHidden .eval eps params mask h =
      (NeuralNetwork.layerNormVec eps params.normScale params.normShift
        (WithLp.toLp 2
          (NeuralNetwork.multidimAct NeuralNetwork.swish (params.affine.eval h)))).ofLp := rfl

/-- Sequential evaluation of a `DenseStack` with matching `DropoutMasks`. -/
noncomputable def evalDenseStack (mode : NetworkRunMode) (eps : ℝ)
    {inDim : ℕ} {layers : List DenseLayerSpec}
    (stack : DenseStack inDim layers) (masks : DropoutMasks layers)
    (h : Fin inDim → ℝ) : Fin (denseSeqOutDim inDim layers) → ℝ :=
  go stack masks h
where
  /-- Recursive helper evaluating `DenseStack` layer by layer. -/
  go : ∀ {inDim' : ℕ} {layers' : List DenseLayerSpec},
      DenseStack inDim' layers' → DropoutMasks layers' →
      (Fin inDim' → ℝ) → Fin (denseSeqOutDim inDim' layers') → ℝ
    | _, _, .nil => fun _ h ↦ h
    | _, _, .cons head tail => fun masks h ↦
      match masks with
      | .cons mask restMasks =>
        let res := go tail restMasks (evalDenseHidden mode eps head mask h)
        res

@[simp, grind =]
lemma evalDenseStack_nil (mode : NetworkRunMode) (eps : ℝ) {inDim : ℕ} (h : Fin inDim → ℝ) :
    evalDenseStack mode eps DenseStack.nil DropoutMasks.nil h = h := rfl

@[simp, grind =]
lemma evalDenseStack_cons (mode : NetworkRunMode) (eps : ℝ) {inDim : ℕ}
    {layer : DenseLayerSpec} {rest : List DenseLayerSpec}
    (head : DenseHiddenParams inDim layer) (tail : DenseStack layer.nodes rest)
    (mask : Fin layer.nodes → Bool) (restMasks : DropoutMasks rest) (h : Fin inDim → ℝ) :
    evalDenseStack mode eps (DenseStack.cons head tail) (DropoutMasks.cons mask restMasks) h =
      evalDenseStack mode eps tail restMasks (evalDenseHidden mode eps head mask h) := rfl

section CircularCNNEval

variable (spec : CircularCNNSpec) (weights : CircularCNNWeights spec) (mode : NetworkRunMode)
  (masks : DropoutMasks spec.denseLayers) (hT : 0 < spec.inTime)
  (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
  (hK : 0 < spec.attnMixKernelSize)

/-- End-to-end Circular CNN logit map prior to optional classification softmax:
`convStack → attention → bottleneck → flattenSeq → denseStack → outputLayer`. -/
noncomputable def evalCircularCNNLogits
    (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) : Fin spec.outDim → ℝ :=
  let flat := (NeuralNetwork.flattenSeq spec.convOutTime spec.bottleneckChannels
    (evalFeatureMap spec weights hT hConv hK X)).ofLp
  weights.outputLayer.eval (evalDenseStack mode spec.layerNormEps weights.denseStack masks flat)

/-- Definitional expansion of `evalCircularCNNLogits`. -/
lemma evalCircularCNNLogits_def (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    evalCircularCNNLogits spec weights mode masks hT hConv hK X = weights.outputLayer.eval
      (evalDenseStack mode spec.layerNormEps weights.denseStack masks
        (NeuralNetwork.flattenSeq spec.convOutTime spec.bottleneckChannels
          (evalFeatureMap spec weights hT hConv hK X)).ofLp) := rfl

/-- Full end-to-end Circular CNN evaluation `N_θ(X)`: applies `Finset.univ.softmax` when
`spec.isClassification = true` and returns raw regression logits when `false`. -/
noncomputable def evalCircularCNN
    (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) : Fin spec.outDim → ℝ :=
  let logits := evalCircularCNNLogits spec weights mode masks hT hConv hK X
  if spec.isClassification then Finset.univ.softmax logits else logits

/-- Definitional expansion of `evalCircularCNN`. -/
lemma evalCircularCNN_def (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    evalCircularCNN spec weights mode masks hT hConv hK X = if spec.isClassification then
      Finset.univ.softmax (evalCircularCNNLogits spec weights mode masks hT hConv hK X)
      else evalCircularCNNLogits spec weights mode masks hT hConv hK X := rfl

/-- In classification mode (`spec.isClassification = true`), `evalCircularCNN` applies
`Finset.univ.softmax` to `evalCircularCNNLogits`. -/
lemma evalCircularCNN_classification_eq (hCls : spec.isClassification = true)
    (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    evalCircularCNN spec weights mode masks hT hConv hK X =
      Finset.univ.softmax (evalCircularCNNLogits spec weights mode masks hT hConv hK X) := by
  rw [evalCircularCNN_def, ite_eq_left_iff]
  exact fun hNot ↦ absurd hCls hNot

/-- In classification mode with `0 < spec.outDim`, `evalCircularCNN` produces a probability
simplex weight vector (`Finset.univ.IsSimplexWeightOn`). -/
theorem evalCircularCNN_isSimplexWeightOn (hCls : spec.isClassification = true)
    (hOut : 0 < spec.outDim) (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    Finset.univ.IsSimplexWeightOn (evalCircularCNN spec weights mode masks hT hConv hK X) := by
  have hne : (Finset.univ : Finset (Fin spec.outDim)).Nonempty := ⟨⟨0, hOut⟩, Finset.mem_univ _⟩
  rw [evalCircularCNN_classification_eq spec weights mode masks hT hConv hK hCls X]
  exact Finset.isSimplexWeightOn_softmax hne _

/-- In classification mode with `0 < spec.outDim`, every predicted class probability of
`evalCircularCNN` is strictly positive. -/
theorem evalCircularCNN_softmax_pos (hCls : spec.isClassification = true) (hOut : 0 < spec.outDim)
    (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) (k : Fin spec.outDim) :
    0 < evalCircularCNN spec weights mode masks hT hConv hK X k := by
  have hne : (Finset.univ : Finset (Fin spec.outDim)).Nonempty := ⟨⟨0, hOut⟩, Finset.mem_univ _⟩
  rw [evalCircularCNN_classification_eq spec weights mode masks hT hConv hK hCls X]
  exact Finset.softmax_pos hne _ k

/-- In regression mode (`spec.isClassification = false`), `evalCircularCNN` coincides identically
with `evalCircularCNNLogits`. -/
theorem evalCircularCNN_regression_eq_logits (hReg : spec.isClassification = false)
    (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    evalCircularCNN spec weights mode masks hT hConv hK X =
      evalCircularCNNLogits spec weights mode masks hT hConv hK X := by
  rw [evalCircularCNN_def, hReg]
  rfl

end CircularCNNEval

end Pipeline

/-! ### Section 2: Regularization, Loss Functions, and Optimizer Step -/

section LossesAndOptimizer

/-- L2 weight regularization penalty `∑_m λ_reg^(m) ‖W^(m)‖_F^2` over a `DenseStack`. -/
noncomputable def denseL2RegPenalty :
    {inDim : ℕ} → {layers : List DenseLayerSpec} → DenseStack inDim layers → ℝ
  | _, [], .nil => 0
  | _, layer :: _, .cons head tail =>
    layer.l2Reg * ‖head.affine.weight‖ ^ 2 + denseL2RegPenalty tail

@[simp, grind =]
lemma denseL2RegPenalty_nil {inDim : ℕ} :
    denseL2RegPenalty (DenseStack.nil : DenseStack inDim []) = 0 := rfl

@[simp, grind =]
lemma denseL2RegPenalty_cons {inDim : ℕ} {layer : DenseLayerSpec} {rest : List DenseLayerSpec}
    (head : DenseHiddenParams inDim layer) (tail : DenseStack layer.nodes rest) :
    denseL2RegPenalty (DenseStack.cons head tail) =
      layer.l2Reg * ‖head.affine.weight‖ ^ 2 + denseL2RegPenalty tail := rfl

private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    ‖W‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, W i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq W, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (W i j)).symm

/-- Entrywise squared-sum expansion for one step of `denseL2RegPenalty`. -/
theorem denseL2RegPenalty_cons_eq_sum_sq {inDim : ℕ} {layer : DenseLayerSpec}
    {rest : List DenseLayerSpec} (head : DenseHiddenParams inDim layer)
    (tail : DenseStack layer.nodes rest) :
    denseL2RegPenalty (DenseStack.cons head tail) =
      layer.l2Reg * ∑ i : Fin layer.nodes, ∑ j : Fin inDim, head.affine.weight i j ^ 2 +
        denseL2RegPenalty tail := by
  rw [denseL2RegPenalty_cons, frobenius_norm_sq_eq_sum_sq]

/-- Nonnegativity of `denseL2RegPenalty` whenever every layer regularization weight satisfies
`0 ≤ l.l2Reg`. -/
theorem denseL2RegPenalty_nonneg :
    ∀ {inDim : ℕ} {layers : List DenseLayerSpec} (stack : DenseStack inDim layers),
      (∀ l ∈ layers, 0 ≤ l.l2Reg) → 0 ≤ denseL2RegPenalty stack
  | _, [], .nil, _ => by rw [denseL2RegPenalty_nil]
  | _, layer :: _, .cons _ tail, hReg => by
    rw [denseL2RegPenalty_cons]
    exact add_nonneg (mul_nonneg (hReg layer List.mem_cons_self) (sq_nonneg _))
      (denseL2RegPenalty_nonneg tail fun l hl ↦ hReg l (List.mem_cons_of_mem _ hl))

/-- Categorical cross-entropy loss
`-(1 / N) ∑_{n=0}^{N-1} ∑_{k=0}^{K-1} y_{n,k} log(p_{n,k})`. -/
noncomputable def categoricalCrossEntropy {N K : ℕ} (y p : Fin N → Fin K → ℝ) : ℝ :=
  -(1 / (N : ℝ)) * ∑ n : Fin N, ∑ k : Fin K, y n k * Real.log (p n k)

/-- Definitional expansion of `categoricalCrossEntropy`. -/
lemma categoricalCrossEntropy_def {N K : ℕ} (y p : Fin N → Fin K → ℝ) :
    categoricalCrossEntropy y p =
      -(1 / (N : ℝ)) * ∑ n : Fin N, ∑ k : Fin K, y n k * Real.log (p n k) := rfl

/-- Nonnegativity of `categoricalCrossEntropy` when every target vector `y n` is a probability
simplex weight and every predicted probability satisfies `0 < p n k ∧ p n k ≤ 1`. -/
theorem categoricalCrossEntropy_nonneg {N K : ℕ} {y p : Fin N → Fin K → ℝ}
    (hy : ∀ n, Finset.univ.IsSimplexWeightOn (y n)) (hp : ∀ n k, 0 < p n k ∧ p n k ≤ 1) :
    0 ≤ categoricalCrossEntropy y p := by
  rw [categoricalCrossEntropy_def]
  have hSumNonpos : ∑ n : Fin N, ∑ k : Fin K, y n k * Real.log (p n k) ≤ 0 := by
    refine Finset.sum_nonpos fun n _ ↦ Finset.sum_nonpos fun k _ ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos
      (((Finset.isSimplexWeightOn_iff.mp (hy n)).1) k (Finset.mem_univ k))
      (Real.log_nonpos (hp n k).1.le (hp n k).2)
  calc 0 ≤ (1 / (N : ℝ)) * -(∑ n : Fin N, ∑ k : Fin K, y n k * Real.log (p n k)) :=
        mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg N)) (neg_nonneg.mpr hSumNonpos)
    _ = -(1 / (N : ℝ)) * ∑ n : Fin N, ∑ k : Fin K, y n k * Real.log (p n k) := by ring

/-- Exact one-hot specialization of `categoricalCrossEntropy`: when `y n = Pi.single (target n) 1`,
the cross-entropy reduces to `-(1 / N) ∑_n log(p_{n, target n})`. -/
theorem categoricalCrossEntropy_oneHot {N K : ℕ} (target : Fin N → Fin K) (p : Fin N → Fin K → ℝ) :
    categoricalCrossEntropy (fun n ↦ Pi.single (target n) (1 : ℝ)) p =
      -(1 / (N : ℝ)) * ∑ n : Fin N, Real.log (p n (target n)) := by
  rw [categoricalCrossEntropy_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  classical
  have hterm : ∀ k : Fin K, (Pi.single (target n) (1 : ℝ) : Fin K → ℝ) k * Real.log (p n k) =
      if k = target n then Real.log (p n k) else 0 := fun k ↦ by
    by_cases hk : k = target n
    · subst hk; simp
    · simp [hk]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- For a classification `CircularCNNSpec` with `0 < spec.outDim`, `categoricalCrossEntropy`
evaluated on network predictions and simplex labels is always nonnegative. -/
theorem categoricalCrossEntropy_nonneg_of_evalCircularCNN {N : ℕ} (spec : CircularCNNSpec)
    (weights : CircularCNNWeights spec) (mode : NetworkRunMode)
    (masks : DropoutMasks spec.denseLayers) (hT : 0 < spec.inTime)
    (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hK : 0 < spec.attnMixKernelSize) (hCls : spec.isClassification = true)
    (hOut : 0 < spec.outDim) (X : Fin N → Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ)
    {y : Fin N → Fin spec.outDim → ℝ} (hy : ∀ n, Finset.univ.IsSimplexWeightOn (y n)) :
    0 ≤ categoricalCrossEntropy y
      (fun n ↦ evalCircularCNN spec weights mode masks hT hConv hK (X n)) := by
  refine categoricalCrossEntropy_nonneg hy fun n k ↦
    ⟨evalCircularCNN_softmax_pos spec weights mode masks hT hConv hK hCls hOut (X n) k, ?_⟩
  rw [evalCircularCNN_classification_eq spec weights mode masks hT hConv hK hCls (X n)]
  exact Finset.softmax_le_one _ (Finset.mem_univ k)

/-- Mean squared error loss `(1 / N) ∑_{n=0}^{N-1} ‖ŝ_n - s_n‖_2^2` in Euclidean norm. -/
noncomputable def mseLoss {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ ^ 2

/-- Definitional expansion of `mseLoss`. -/
lemma mseLoss_def {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    mseLoss sPred sTrue =
      (1 / (N : ℝ)) * ∑ n : Fin N, ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ ^ 2 :=
  rfl

/-- Coordinate squared-sum formula for `mseLoss`. -/
theorem mseLoss_eq_sum_sq {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) :
    mseLoss sPred sTrue =
      (1 / (N : ℝ)) * ∑ n : Fin N, ∑ j : Fin P, (sPred n j - sTrue n j) ^ 2 := by
  rw [mseLoss_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- `mseLoss` is always nonnegative. -/
theorem mseLoss_nonneg {N P : ℕ} (sPred sTrue : Fin N → Fin P → ℝ) : 0 ≤ mseLoss sPred sTrue := by
  rw [mseLoss_def]
  exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Definiteness of `mseLoss`: for `0 < N`, `mseLoss sPred sTrue = 0 ↔ sPred = sTrue`. -/
theorem mseLoss_eq_zero_iff {N P : ℕ} (hN : 0 < N) (sPred sTrue : Fin N → Fin P → ℝ) :
    mseLoss sPred sTrue = 0 ↔ sPred = sTrue := by
  have hInvPos : 0 < (1 : ℝ) / (N : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr hN)
  rw [mseLoss_def, mul_eq_zero, or_iff_right hInvPos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ?_, fun h n _ ↦ by rw [h, sub_self, norm_zero, sq, mul_zero]⟩
  ext n j
  have hn : ‖WithLp.toLp 2 (sPred n) - WithLp.toLp 2 (sTrue n)‖ = 0 :=
    sq_eq_zero_iff.mp (h n (Finset.mem_univ n))
  exact congrArg (fun v : EuclideanSpace ℝ (Fin P) ↦ v j) (sub_eq_zero.mp (norm_eq_zero.mp hn))

/-- Gradient-clipped optimizer update `θ_{t+1} = θ_t - α • clipNorm(g, γ)`. -/
noncomputable def adamClipStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (theta grad : E) (alpha gamma : ℝ) : E :=
  theta - alpha • NeuralNetwork.clipNorm grad gamma

/-- Definitional expansion of `adamClipStep`. -/
lemma adamClipStep_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (theta grad : E) (alpha gamma : ℝ) :
    adamClipStep theta grad alpha gamma = theta - alpha • NeuralNetwork.clipNorm grad gamma := rfl

/-- Step-size bound: when `0 ≤ α` and `0 ≤ γ`, `‖adamClipStep θ g α γ - θ‖ ≤ α * γ`. -/
theorem norm_adamClipStep_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (theta grad : E) {alpha gamma : ℝ} (hAlpha : 0 ≤ alpha) (hGamma : 0 ≤ gamma) :
    ‖adamClipStep theta grad alpha gamma - theta‖ ≤ alpha * gamma := by
  rw [adamClipStep_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hAlpha]
  exact mul_le_mul_of_nonneg_left (NeuralNetwork.norm_clipNorm_le grad hGamma) hAlpha

/-- When `‖grad‖ ≤ γ`, gradient clipping is inactive and `adamClipStep` reduces to `θ - α • g`. -/
theorem adamClipStep_eq_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (theta grad : E) (alpha : ℝ) {gamma : ℝ} (hNorm : ‖grad‖ ≤ gamma) :
    adamClipStep theta grad alpha gamma = theta - alpha • grad := by
  rw [adamClipStep_def, NeuralNetwork.clipNorm_eq_self hNorm]

end LossesAndOptimizer

/-! ### Section 3: Smoothness and Cyclic Shift Equivariance -/

section SmoothnessAndEquivariance

private lemma contDiff_evalConvStack {k : WithTop ℕ∞} :
    ∀ {T C_in C_out : ℕ} {layers : List ConvLayerSpec} (hT : 0 < T)
      (hl : ∀ l ∈ layers, 0 < l.kernelSize ∧ 0 < l.stride)
      (stack : ConvStack C_in C_out layers), ContDiff ℝ k (evalConvStack hT hl stack)
  | _, C, _, [], hT, hl, .nil => by
    have hFun : evalConvStack hT hl (ConvStack.nil : ConvStack C C []) = id :=
      funext fun X ↦ evalConvStack_nil hT hl X
    rw [hFun]; exact contDiff_id
  | T, _, _, layer :: _, hT, hl, .cons _ kernel tail => by
    have hFun : evalConvStack hT hl (ConvStack.cons layer kernel tail) =
        evalConvStack (NeuralNetwork.convOutLen_pos hT (hl layer List.mem_cons_self).2)
          (fun l hmem ↦ hl l (List.mem_cons_of_mem _ hmem)) tail ∘
          NeuralNetwork.circularConv1D (T := T) layer.stride hT
            (hl layer List.mem_cons_self).1 (hl layer List.mem_cons_self).2
            kernel NeuralNetwork.swish :=
      funext fun X ↦ evalConvStack_cons layer hT hl kernel tail X
    rw [hFun]
    exact (contDiff_evalConvStack _ _ tail).comp (NeuralNetwork.contDiff_circularConv1D
      layer.stride hT (hl layer List.mem_cons_self).1 (hl layer List.mem_cons_self).2
      kernel NeuralNetwork.contDiff_swish)

private lemma contDiff_evalAttentionOpt (spec : CircularCNNSpec)
    (weights : CircularCNNWeights spec) (hT : 0 < spec.convOutTime)
    (hK : 0 < spec.attnMixKernelSize) (hEps : 0 < spec.layerNormEps) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalAttentionOpt spec weights hT hK) := by
  have hFun : evalAttentionOpt spec weights hT hK = match spec.useAttention, weights.attention with
      | true, some block => NeuralNetwork.applyAttention block hT hK spec.layerNormEps
      | _, _ => id := by
    ext X i c; simp only [evalAttentionOpt_def]
    cases spec.useAttention <;> cases weights.attention <;> rfl
  rw [hFun]
  cases spec.useAttention with
  | false => exact contDiff_id
  | true =>
    cases weights.attention with
    | none => exact contDiff_id
    | some block => exact NeuralNetwork.contDiff_applyAttention block hT hK hEps

/-- Smoothness (`C^⊤`) of the convolutional + attention + bottleneck feature map
`evalFeatureMap` when `0 < spec.inTime`, `0 < spec.attnMixKernelSize`, `0 < spec.layerNormEps`,
and every convolutional layer has positive kernel size and stride. -/
theorem contDiff_evalFeatureMap (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (hT : 0 < spec.inTime) (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hK : 0 < spec.attnMixKernelSize) (hEps : 0 < spec.layerNormEps) :
    ContDiff ℝ ⊤ (evalFeatureMap spec weights hT hConv hK) := by
  have hBot : ContDiff ℝ (⊤ : WithTop ℕ∞) (evalBottleneck spec weights) :=
    NeuralNetwork.contDiff_pointwiseConv1D weights.bottleneck.weightᵀ weights.bottleneck.bias
      NeuralNetwork.contDiff_swish
  exact hBot.comp ((contDiff_evalAttentionOpt spec weights
    (convOutTime_pos hT fun l hl ↦ (hConv l hl).2) hK hEps (k := ⊤)).comp
    (contDiff_evalConvStack hT hConv weights.convStack (k := ⊤)))

private lemma contDiff_evalDenseHidden {eps : ℝ} (hEps : 0 < eps) {inDim : ℕ}
    {layer : DenseLayerSpec} (params : DenseHiddenParams inDim layer)
    (mask : Fin layer.nodes → Bool) {k : WithTop ℕ∞} :
    ContDiff ℝ k (evalDenseHidden .eval eps params mask) := by
  have hFun : evalDenseHidden .eval eps params mask = fun h ↦ (NeuralNetwork.layerNormVec eps
      params.normScale params.normShift (WithLp.toLp 2
        (NeuralNetwork.multidimAct NeuralNetwork.swish (params.affine.eval h)))).ofLp := by
    ext h i; rw [evalDenseHidden_eval]
  rw [hFun]
  exact (PiLp.contDiff_ofLp (p := 2)).comp ((NeuralNetwork.contDiff_layerNormVec hEps
    params.normScale params.normShift).comp ((PiLp.contDiff_toLp (p := 2)).comp
      ((NeuralNetwork.contDiff_multidimAct NeuralNetwork.contDiff_swish).comp
        params.affine.contDiff_eval)))

private lemma contDiff_evalDenseStack {eps : ℝ} (hEps : 0 < eps) {k : WithTop ℕ∞} :
    ∀ {inDim : ℕ} {layers : List DenseLayerSpec}
      (stack : DenseStack inDim layers) (masks : DropoutMasks layers),
      ContDiff ℝ k (evalDenseStack .eval eps stack masks)
  | inDim, [], .nil, .nil => by
    have hFun :
        evalDenseStack .eval eps (DenseStack.nil : DenseStack inDim []) DropoutMasks.nil = id :=
      funext fun h ↦ evalDenseStack_nil .eval eps h
    rw [hFun]; exact contDiff_id
  | _, _ :: _, .cons head tail, .cons mask restMasks => by
    have hFun : evalDenseStack .eval eps (DenseStack.cons head tail)
        (DropoutMasks.cons mask restMasks) =
        evalDenseStack .eval eps tail restMasks ∘ evalDenseHidden .eval eps head mask :=
      funext fun h ↦ evalDenseStack_cons .eval eps head tail mask restMasks h
    rw [hFun]
    exact (contDiff_evalDenseStack hEps tail restMasks).comp
      (contDiff_evalDenseHidden hEps head mask)

/-- Smoothness (`C^⊤`) of `evalCircularCNNLogits` in `.eval` mode under positivity of
`spec.inTime`, `spec.attnMixKernelSize`, `spec.layerNormEps`, and all convolutional kernel sizes
and strides. -/
theorem contDiff_evalCircularCNNLogits (spec : CircularCNNSpec)
    (weights : CircularCNNWeights spec) (masks : DropoutMasks spec.denseLayers)
    (hT : 0 < spec.inTime) (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hK : 0 < spec.attnMixKernelSize) (hEps : 0 < spec.layerNormEps) :
    ContDiff ℝ ⊤ (evalCircularCNNLogits spec weights .eval masks hT hConv hK) := by
  let hEquiv :=
    (NeuralNetwork.flattenSeq spec.convOutTime spec.bottleneckChannels).toContinuousLinearEquiv
  have hLinear : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (NeuralNetwork.flattenSeq spec.convOutTime spec.bottleneckChannels) := hEquiv.contDiff
  have hFlat : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun M : Matrix (Fin spec.convOutTime) (Fin spec.bottleneckChannels) ℝ ↦
        (NeuralNetwork.flattenSeq spec.convOutTime spec.bottleneckChannels M).ofLp) :=
    (PiLp.contDiff_ofLp (p := 2)).comp hLinear
  have hMLP : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun v : Fin spec.flattenDim → ℝ ↦
      weights.outputLayer.eval
        (evalDenseStack .eval spec.layerNormEps weights.denseStack masks v)) :=
    weights.outputLayer.contDiff_eval.comp (contDiff_evalDenseStack hEps weights.denseStack masks)
  exact hMLP.comp (hFlat.comp (contDiff_evalFeatureMap spec weights hT hConv hK hEps))

private lemma contDiff_finset_softmax {d : ℕ} (hd : 0 < d) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Finset.univ.softmax : (Fin d → ℝ) → Fin d → ℝ) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine contDiff_pi.mpr fun i ↦ ?_
  have hFun : (fun f : Fin d → ℝ ↦ Finset.univ.softmax f i) =
      fun f : Fin d → ℝ ↦ Real.exp (f i) / ∑ j : Fin d, Real.exp (f j) := by
    ext f; rw [Finset.softmax_apply]
  rw [hFun]
  exact (Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i)).div
    (ContDiff.sum fun j _ ↦ Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j))
    fun f ↦ (Finset.sum_exp_pos hne f).ne'

/-- Smoothness (`C^⊤`) of `evalCircularCNN` in `.eval` mode with respect to the input
`X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ`, provided `0 < spec.inTime`,
`0 < spec.attnMixKernelSize`, `0 < spec.layerNormEps`, every convolutional layer has positive
kernel size and stride, and `0 < spec.outDim` whenever `spec.isClassification = true`. -/
theorem contDiff_evalCircularCNN (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (masks : DropoutMasks spec.denseLayers) (hT : 0 < spec.inTime)
    (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hK : 0 < spec.attnMixKernelSize) (hEps : 0 < spec.layerNormEps)
    (hOut : spec.isClassification = true → 0 < spec.outDim) :
    ContDiff ℝ ⊤ (evalCircularCNN spec weights .eval masks hT hConv hK) := by
  have hLogits := contDiff_evalCircularCNNLogits spec weights masks hT hConv hK hEps
  cases hCls : spec.isClassification with
  | false =>
    have hFun : evalCircularCNN spec weights .eval masks hT hConv hK =
        evalCircularCNNLogits spec weights .eval masks hT hConv hK := by
      ext X i; rw [evalCircularCNN_regression_eq_logits spec weights .eval masks hT hConv hK hCls X]
    rw [hFun]; exact hLogits
  | true =>
    have hFun : evalCircularCNN spec weights .eval masks hT hConv hK = fun X ↦
        Finset.univ.softmax (evalCircularCNNLogits spec weights .eval masks hT hConv hK X) := by
      ext X i; rw [evalCircularCNN_classification_eq spec weights .eval masks hT hConv hK hCls X]
    rw [hFun]; exact (contDiff_finset_softmax (hOut hCls)).comp hLogits

/-- Pointwise `1 × 1` convolution commutes with cyclic angular shifts `circShiftSeq`. -/
theorem pointwiseConv1D_circShiftSeq {T C N_f : ℕ}
    (W : Matrix (Fin N_f) (Fin C) ℝ) (b : Fin N_f → ℝ) (φ : ℝ → ℝ) (δ : ℕ)
    (X : Matrix (Fin T) (Fin C) ℝ) :
    NeuralNetwork.pointwiseConv1D W b φ (NeuralNetwork.circShiftSeq T C δ X) =
      NeuralNetwork.circShiftSeq T N_f δ (NeuralNetwork.pointwiseConv1D W b φ X) := by
  ext i n
  simp only [NeuralNetwork.pointwiseConv1D_apply, NeuralNetwork.circShiftSeq_apply]

private lemma circularConv1D_circShiftSeq_of_stride_one {T K C N_f S : ℕ}
    (hT : 0 < T) (hK : 0 < K) (hS : 0 < S) (hOne : S = 1)
    (W : NeuralNetwork.ConvKernel N_f K C) (φ : ℝ → ℝ) (δ : ℕ) (X : Matrix (Fin T) (Fin C) ℝ) :
    NeuralNetwork.circularConv1D S hT hK hS W φ (NeuralNetwork.circShiftSeq T C δ X) =
      NeuralNetwork.circShiftSeq (NeuralNetwork.convOutLen T S) N_f δ
        (NeuralNetwork.circularConv1D S hT hK hS W φ X) := by
  subst hOne; exact NeuralNetwork.circularConv1D_circShiftSeq hT hK W φ δ X

/-- If every layer in `layers` has stride `1`, `evalConvStack` commutes with `circShiftSeq`. -/
theorem evalConvStack_circShiftSeq :
    ∀ {T C_in C_out : ℕ} {layers : List ConvLayerSpec} (hT : 0 < T)
      (hl : ∀ l ∈ layers, 0 < l.kernelSize ∧ 0 < l.stride), (∀ l ∈ layers, l.stride = 1) →
      ∀ (stack : ConvStack C_in C_out layers) (δ : ℕ) (X : Matrix (Fin T) (Fin C_in) ℝ),
      evalConvStack hT hl stack (NeuralNetwork.circShiftSeq T C_in δ X) =
        NeuralNetwork.circShiftSeq (convSeqOutTime T layers) C_out δ
          (evalConvStack hT hl stack X)
  | _, _, _, [], hT, hl, _, .nil, _, _ => by rw [evalConvStack_nil, evalConvStack_nil]; rfl
  | _, _, _, layer :: _, hT, hl, hStride, .cons _ kernel tail, δ, X => by
    simp only [evalConvStack_cons, convSeqOutTime_cons]
    have hl0 := hl layer List.mem_cons_self
    rw [circularConv1D_circShiftSeq_of_stride_one hT hl0.1 hl0.2
      (hStride layer List.mem_cons_self) kernel NeuralNetwork.swish δ X]
    exact evalConvStack_circShiftSeq (NeuralNetwork.convOutLen_pos hT hl0.2)
      (fun l hmem ↦ hl l (List.mem_cons_of_mem _ hmem))
      (fun l hmem ↦ hStride l (List.mem_cons_of_mem _ hmem)) tail δ _

/-- `evalAttentionOpt` commutes with cyclic angular shifts `circShiftSeq`. -/
theorem evalAttentionOpt_circShiftSeq (spec : CircularCNNSpec)
    (weights : CircularCNNWeights spec) (hT : 0 < spec.convOutTime)
    (hK : 0 < spec.attnMixKernelSize) (δ : ℕ)
    (X : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ) :
    evalAttentionOpt spec weights hT hK
        (NeuralNetwork.circShiftSeq spec.convOutTime spec.convOutChannels δ X) =
      NeuralNetwork.circShiftSeq spec.convOutTime spec.convOutChannels δ
        (evalAttentionOpt spec weights hT hK X) := by
  rw [evalAttentionOpt_def, evalAttentionOpt_def]
  cases spec.useAttention with
  | false => rfl
  | true =>
    cases weights.attention with
    | none => rfl
    | some block =>
      exact NeuralNetwork.applyAttention_circShiftSeq block hT hK spec.layerNormEps δ X

/-- Full feature-extractor equivariance: when every convolutional layer has stride `1`,
`evalFeatureMap` commutes with `NeuralNetwork.circShiftSeq`. -/
theorem evalFeatureMap_circShiftSeq (spec : CircularCNNSpec) (weights : CircularCNNWeights spec)
    (hT : 0 < spec.inTime) (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hStride : ∀ l ∈ spec.convLayers, l.stride = 1) (hK : 0 < spec.attnMixKernelSize)
    (δ : ℕ) (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ) :
    evalFeatureMap spec weights hT hConv hK
        (NeuralNetwork.circShiftSeq spec.inTime spec.inChannels δ X) =
      NeuralNetwork.circShiftSeq spec.convOutTime spec.bottleneckChannels δ
        (evalFeatureMap spec weights hT hConv hK X) := by
  let Y : Matrix (Fin spec.convOutTime) (Fin spec.convOutChannels) ℝ :=
    evalConvStack hT hConv weights.convStack X
  have hStack : evalConvStack hT hConv weights.convStack
        (NeuralNetwork.circShiftSeq spec.inTime spec.inChannels δ X) =
      NeuralNetwork.circShiftSeq spec.convOutTime spec.convOutChannels δ Y :=
    evalConvStack_circShiftSeq hT hConv hStride weights.convStack δ X
  change evalBottleneck spec weights (evalAttentionOpt spec weights _ hK
      (evalConvStack hT hConv weights.convStack
        (NeuralNetwork.circShiftSeq spec.inTime spec.inChannels δ X))) =
    NeuralNetwork.circShiftSeq spec.convOutTime spec.bottleneckChannels δ
      (evalBottleneck spec weights (evalAttentionOpt spec weights _ hK Y))
  rw [hStack, evalAttentionOpt_circShiftSeq]
  exact pointwiseConv1D_circShiftSeq weights.bottleneck.weightᵀ weights.bottleneck.bias
    NeuralNetwork.swish δ _

/-- Entrywise cyclic shift equivariance of `evalFeatureMap` indexed on `Fin spec.inTime` via
`convSeqOutTime_eq_of_stride_one`. -/
theorem evalFeatureMap_circShiftSeq_apply (spec : CircularCNNSpec)
    (weights : CircularCNNWeights spec) (hT : 0 < spec.inTime)
    (hConv : ∀ l ∈ spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
    (hStride : ∀ l ∈ spec.convLayers, l.stride = 1) (hK : 0 < spec.attnMixKernelSize)
    (δ : ℕ) (X : Matrix (Fin spec.inTime) (Fin spec.inChannels) ℝ)
    (i : Fin spec.inTime) (c : Fin spec.bottleneckChannels) :
    let hTime : spec.convOutTime = spec.inTime := by
      rw [CircularCNNSpec.convOutTime_eq]
      exact convSeqOutTime_eq_of_stride_one spec.inTime spec.convLayers hStride
    evalFeatureMap spec weights hT hConv hK
        (NeuralNetwork.circShiftSeq spec.inTime spec.inChannels δ X) (i.cast hTime.symm) c =
      evalFeatureMap spec weights hT hConv hK X
        ((NeuralNetwork.circShiftEquiv spec.inTime δ i).cast hTime.symm) c := by
  intro hTime
  rw [evalFeatureMap_circShiftSeq spec weights hT hConv hStride hK δ X,
    NeuralNetwork.circShiftSeq_apply]
  congr 1; ext
  simp only [NeuralNetwork.circShiftEquiv_apply, Fin.val_cast]
  rw [← Int.ofNat_inj, NeuralNetwork.intCast_circularIndex,
    NeuralNetwork.intCast_circularIndex, hTime]

end SmoothnessAndEquivariance

/-! ### Section 4: Appendix A Architecture Specifications and Witnesses -/

section AppendixASpecs

/-- Circular CNN specification for 3-class obstacle classification:
input `(32, 2)`, convs `(64, 5, 1), (64, 5, 2), (64, 7, 1)`, bottleneck `16`, dense `(128, 0.2),
(64, 0.1)`, output `3` with softmax. -/
def tabAp1Spec : CircularCNNSpec :=
  { inTime := 32, inChannels := 2
    convLayers :=
      [ { filters := 64, kernelSize := 5, stride := 1 },
        { filters := 64, kernelSize := 5, stride := 2 },
        { filters := 64, kernelSize := 7, stride := 1 } ]
    useAttention := false, attnMixKernelSize := 3, attnReduction := 1, layerNormEps := 1e-3
    bottleneckChannels := 16
    denseLayers :=
      [ { nodes := 128, dropoutRate := 0.2, l2Reg := 0 },
        { nodes := 64, dropoutRate := 0.1, l2Reg := 0 } ]
    outDim := 3, isClassification := true }

/-- Circular CNN specification for peanut-shaped obstacle regression:
input `(32, 2)`, convs `(64, 5, 1), (64, 5, 2)`, bottleneck `16`, dense `(64, 0)`, output `5`. -/
def tabAp2Spec : CircularCNNSpec :=
  { inTime := 32, inChannels := 2
    convLayers :=
      [ { filters := 64, kernelSize := 5, stride := 1 },
        { filters := 64, kernelSize := 5, stride := 2 } ]
    useAttention := false, attnMixKernelSize := 3, attnReduction := 1, layerNormEps := 1e-3
    bottleneckChannels := 16
    denseLayers := [ { nodes := 64, dropoutRate := 0, l2Reg := 0 } ]
    outDim := 5, isClassification := false }

/-- Circular CNN specification for kite-shaped obstacle regression:
input `(32, 2)`, convs `(64, 5, 1), (64, 5, 2)`, bottleneck `16`, dense `(64, 0)`, output `6`. -/
def tabAp4Spec : CircularCNNSpec :=
  { inTime := 32, inChannels := 2
    convLayers :=
      [ { filters := 64, kernelSize := 5, stride := 1 },
        { filters := 64, kernelSize := 5, stride := 2 } ]
    useAttention := false, attnMixKernelSize := 3, attnReduction := 1, layerNormEps := 1e-3
    bottleneckChannels := 16
    denseLayers := [ { nodes := 64, dropoutRate := 0, l2Reg := 0 } ]
    outDim := 6, isClassification := false }

/-- Circular CNN specification for fixed-impedance star regression:
input `(128, 4)`, convs `(128, 5, 1), (128, 5, 2), (128, 15, 1), (128, 31, 1)`, bottleneck `64`,
dense `(256, 0.1), (128, 0)`, output `13`. -/
def tabAp7Spec : CircularCNNSpec :=
  { inTime := 128, inChannels := 4
    convLayers :=
      [ { filters := 128, kernelSize := 5, stride := 1 },
        { filters := 128, kernelSize := 5, stride := 2 },
        { filters := 128, kernelSize := 15, stride := 1 },
        { filters := 128, kernelSize := 31, stride := 1 } ]
    useAttention := false, attnMixKernelSize := 3, attnReduction := 1, layerNormEps := 1e-3
    bottleneckChannels := 64
    denseLayers :=
      [ { nodes := 256, dropoutRate := 0.1, l2Reg := 0 },
        { nodes := 128, dropoutRate := 0, l2Reg := 0 } ]
    outDim := 13, isClassification := false }

/-- Circular CNN specification for variable-impedance star regression:
input `(128, 8)`, convs `(128, 5, 1), (128, 5, 2), (128, 15, 1), (128, 31, 1)`, SE attention
`(K_mix = 3, r = 8)`, bottleneck `64`, dense `(512, 0.3, 1e-4), (256, 0.2, 1e-4),
(128, 0.1, 1e-4)`, output `14`. -/
def tabAp10Spec : CircularCNNSpec :=
  { inTime := 128, inChannels := 8
    convLayers :=
      [ { filters := 128, kernelSize := 5, stride := 1 },
        { filters := 128, kernelSize := 5, stride := 2 },
        { filters := 128, kernelSize := 15, stride := 1 },
        { filters := 128, kernelSize := 31, stride := 1 } ]
    useAttention := true, attnMixKernelSize := 3, attnReduction := 8, layerNormEps := 1e-3
    bottleneckChannels := 64
    denseLayers :=
      [ { nodes := 512, dropoutRate := 0.3, l2Reg := 1e-4 },
        { nodes := 256, dropoutRate := 0.2, l2Reg := 1e-4 },
        { nodes := 128, dropoutRate := 0.1, l2Reg := 1e-4 } ]
    outDim := 14, isClassification := false }

/-- Exact derived dimensions of `tabAp1Spec` (`T₃ = 16`, `C₃ = 64`, `d₀ = 256`, `d₂ = 64`,
`d_out = 3`). -/
theorem tabAp1Spec_dims :
    tabAp1Spec.convOutTime = 16 ∧ tabAp1Spec.convOutChannels = 64 ∧
      tabAp1Spec.flattenDim = 256 ∧ tabAp1Spec.mlpOutDim = 64 ∧
      tabAp1Spec.outDim = 3 ∧ tabAp1Spec.isClassification = true := by
  simp only [CircularCNNSpec.convOutTime_eq, CircularCNNSpec.convOutChannels_eq,
    CircularCNNSpec.flattenDim_eq, CircularCNNSpec.mlpOutDim_eq, tabAp1Spec, convSeqOutTime_cons,
    convSeqOutTime_nil, convSeqOutChannels_cons, convSeqOutChannels_nil, denseSeqOutDim_cons,
    denseSeqOutDim_nil, NeuralNetwork.convOutLen_def]
  norm_num

/-- Exact derived dimensions of `tabAp2Spec` (`T₂ = 16`, `C₂ = 64`, `d₀ = 256`, `d₁ = 64`,
`d_out = 5`). -/
theorem tabAp2Spec_dims :
    tabAp2Spec.convOutTime = 16 ∧ tabAp2Spec.convOutChannels = 64 ∧
      tabAp2Spec.flattenDim = 256 ∧ tabAp2Spec.mlpOutDim = 64 ∧
      tabAp2Spec.outDim = 5 ∧ tabAp2Spec.isClassification = false := by
  simp only [CircularCNNSpec.convOutTime_eq, CircularCNNSpec.convOutChannels_eq,
    CircularCNNSpec.flattenDim_eq, CircularCNNSpec.mlpOutDim_eq, tabAp2Spec, convSeqOutTime_cons,
    convSeqOutTime_nil, convSeqOutChannels_cons, convSeqOutChannels_nil, denseSeqOutDim_cons,
    denseSeqOutDim_nil, NeuralNetwork.convOutLen_def]
  norm_num

/-- Exact derived dimensions of `tabAp4Spec` (`T₂ = 16`, `C₂ = 64`, `d₀ = 256`, `d₁ = 64`,
`d_out = 6`). -/
theorem tabAp4Spec_dims :
    tabAp4Spec.convOutTime = 16 ∧ tabAp4Spec.convOutChannels = 64 ∧
      tabAp4Spec.flattenDim = 256 ∧ tabAp4Spec.mlpOutDim = 64 ∧
      tabAp4Spec.outDim = 6 ∧ tabAp4Spec.isClassification = false := by
  simp only [CircularCNNSpec.convOutTime_eq, CircularCNNSpec.convOutChannels_eq,
    CircularCNNSpec.flattenDim_eq, CircularCNNSpec.mlpOutDim_eq, tabAp4Spec, convSeqOutTime_cons,
    convSeqOutTime_nil, convSeqOutChannels_cons, convSeqOutChannels_nil, denseSeqOutDim_cons,
    denseSeqOutDim_nil, NeuralNetwork.convOutLen_def]
  norm_num

/-- Exact derived dimensions of `tabAp7Spec` (`T₄ = 64`, `C₄ = 128`, `d₀ = 4096`, `d₂ = 128`,
`d_out = 13`). -/
theorem tabAp7Spec_dims :
    tabAp7Spec.convOutTime = 64 ∧ tabAp7Spec.convOutChannels = 128 ∧
      tabAp7Spec.flattenDim = 4096 ∧ tabAp7Spec.mlpOutDim = 128 ∧
      tabAp7Spec.outDim = 13 ∧ tabAp7Spec.isClassification = false := by
  simp only [CircularCNNSpec.convOutTime_eq, CircularCNNSpec.convOutChannels_eq,
    CircularCNNSpec.flattenDim_eq, CircularCNNSpec.mlpOutDim_eq, tabAp7Spec, convSeqOutTime_cons,
    convSeqOutTime_nil, convSeqOutChannels_cons, convSeqOutChannels_nil, denseSeqOutDim_cons,
    denseSeqOutDim_nil, NeuralNetwork.convOutLen_def]
  norm_num

/-- Exact derived dimensions of `tabAp10Spec` (`T₄ = 64`, `C₄ = 128`, `C_L / r = 16`,
`d₀ = 4096`, `d₃ = 128`, `d_out = 14`). -/
theorem tabAp10Spec_dims :
    tabAp10Spec.convOutTime = 64 ∧ tabAp10Spec.convOutChannels = 128 ∧
      tabAp10Spec.attnHiddenChannels = 16 ∧ tabAp10Spec.flattenDim = 4096 ∧
      tabAp10Spec.mlpOutDim = 128 ∧ tabAp10Spec.outDim = 14 ∧
      tabAp10Spec.isClassification = false := by
  simp only [CircularCNNSpec.convOutTime_eq, CircularCNNSpec.convOutChannels_eq,
    CircularCNNSpec.attnHiddenChannels_eq, CircularCNNSpec.flattenDim_eq,
    CircularCNNSpec.mlpOutDim_eq, tabAp10Spec, convSeqOutTime_cons, convSeqOutTime_nil,
    convSeqOutChannels_cons, convSeqOutChannels_nil, denseSeqOutDim_cons, denseSeqOutDim_nil,
    NeuralNetwork.convOutLen_def]
  norm_num

private def unitConvKernel (N_f K C : ℕ) : NeuralNetwork.ConvKernel N_f K C :=
  { weight := fun _ _ _ ↦ 1, bias := fun _ ↦ 0 }

private def unitDenseHidden (inDim : ℕ) (layer : DenseLayerSpec) :
    DenseHiddenParams inDim layer :=
  { affine := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 0 }
    normScale := fun _ ↦ 1, normShift := fun _ ↦ 0 }

private def unitAffineLayer (m n : ℕ) : NeuralNetwork.AffineLayer m n :=
  { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 0 }

/-- Concrete nontrivial weight and evaluation witnesses for `tabAp1Spec` (classification) and
`tabAp10Spec` (attention-equipped variable-impedance regression): constructs nonzero parameter
collections, verifies probability simplex output and `C^⊤` smoothness for `tabAp1Spec`, and
verifies active attention, strictly positive L2 penalty, `C^⊤` smoothness, and regression logit
evaluation for `tabAp10Spec`. -/
theorem tabAp_weights_nonempty_and_eval_witness :
    ∃ (w1 : CircularCNNWeights tabAp1Spec) (m1 : DropoutMasks tabAp1Spec.denseLayers)
      (X1 : Matrix (Fin tabAp1Spec.inTime) (Fin tabAp1Spec.inChannels) ℝ)
      (hT1 : 0 < tabAp1Spec.inTime)
      (hC1 : ∀ l ∈ tabAp1Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
      (hK1 : 0 < tabAp1Spec.attnMixKernelSize)
      (w10 : CircularCNNWeights tabAp10Spec) (m10 : DropoutMasks tabAp10Spec.denseLayers)
      (X10 : Matrix (Fin tabAp10Spec.inTime) (Fin tabAp10Spec.inChannels) ℝ)
      (hT10 : 0 < tabAp10Spec.inTime)
      (hC10 : ∀ l ∈ tabAp10Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride)
      (hK10 : 0 < tabAp10Spec.attnMixKernelSize),
      w1.outputLayer.weight ≠ 0 ∧
      Finset.univ.IsSimplexWeightOn (evalCircularCNN tabAp1Spec w1 .eval m1 hT1 hC1 hK1 X1) ∧
      ContDiff ℝ ⊤ (evalCircularCNN tabAp1Spec w1 .eval m1 hT1 hC1 hK1) ∧
      w10.attention.isSome = true ∧
      0 < denseL2RegPenalty w10.denseStack ∧
      ContDiff ℝ ⊤ (evalCircularCNN tabAp10Spec w10 .eval m10 hT10 hC10 hK10) ∧
      evalCircularCNN tabAp10Spec w10 .eval m10 hT10 hC10 hK10 X10 =
        evalCircularCNNLogits tabAp10Spec w10 .eval m10 hT10 hC10 hK10 X10 := by
  let w1 : CircularCNNWeights tabAp1Spec :=
    { convStack :=
        ConvStack.cons { filters := 64, kernelSize := 5, stride := 1 } (unitConvKernel 64 5 2)
          (ConvStack.cons { filters := 64, kernelSize := 5, stride := 2 } (unitConvKernel 64 5 64)
            (ConvStack.cons { filters := 64, kernelSize := 7, stride := 1 }
              (unitConvKernel 64 7 64) ConvStack.nil))
      attention := none
      bottleneck := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 0 }
      denseStack :=
        DenseStack.cons (unitDenseHidden 256 { nodes := 128, dropoutRate := 0.2, l2Reg := 0 })
          (DenseStack.cons (unitDenseHidden 128 { nodes := 64, dropoutRate := 0.1, l2Reg := 0 })
            DenseStack.nil)
      outputLayer := unitAffineLayer 64 3 }
  let m1 : DropoutMasks tabAp1Spec.denseLayers :=
    DropoutMasks.cons (fun _ ↦ true) (DropoutMasks.cons (fun _ ↦ true) DropoutMasks.nil)
  let X1 : Matrix (Fin tabAp1Spec.inTime) (Fin tabAp1Spec.inChannels) ℝ := Matrix.of fun _ _ ↦ 1
  have hT1 : 0 < tabAp1Spec.inTime := by simp [tabAp1Spec]
  have hC1 : ∀ l ∈ tabAp1Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride := by
    intro l hl
    simp only [tabAp1Spec, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> norm_num
  have hK1 : 0 < tabAp1Spec.attnMixKernelSize := by simp [tabAp1Spec]
  let attn10 : NeuralNetwork.ChannelAttentionBlock 128 3 16 :=
    { mixKernel := unitConvKernel 128 3 128, normScale := fun _ ↦ 1, normShift := fun _ ↦ 0
      squeezeLayer := unitAffineLayer 128 16, exciteLayer := unitAffineLayer 16 128 }
  let ds10 : DenseStack 4096
      [ { nodes := 512, dropoutRate := 0.3, l2Reg := 1e-4 },
        { nodes := 256, dropoutRate := 0.2, l2Reg := 1e-4 },
        { nodes := 128, dropoutRate := 0.1, l2Reg := 1e-4 } ] :=
    DenseStack.cons (unitDenseHidden 4096 { nodes := 512, dropoutRate := 0.3, l2Reg := 1e-4 })
      (DenseStack.cons (unitDenseHidden 512 { nodes := 256, dropoutRate := 0.2, l2Reg := 1e-4 })
        (DenseStack.cons (unitDenseHidden 256 { nodes := 128, dropoutRate := 0.1, l2Reg := 1e-4 })
          DenseStack.nil))
  let w10 : CircularCNNWeights tabAp10Spec :=
    { convStack :=
        ConvStack.cons { filters := 128, kernelSize := 5, stride := 1 } (unitConvKernel 128 5 8)
          (ConvStack.cons { filters := 128, kernelSize := 5, stride := 2 }
            (unitConvKernel 128 5 128)
            (ConvStack.cons { filters := 128, kernelSize := 15, stride := 1 }
              (unitConvKernel 128 15 128)
              (ConvStack.cons { filters := 128, kernelSize := 31, stride := 1 }
                (unitConvKernel 128 31 128) ConvStack.nil)))
      attention := some attn10
      bottleneck := { weight := Matrix.of fun _ _ ↦ 1, bias := fun _ ↦ 0 }
      denseStack := ds10
      outputLayer := unitAffineLayer 128 14 }
  let m10 : DropoutMasks tabAp10Spec.denseLayers :=
    DropoutMasks.cons (fun _ ↦ true)
      (DropoutMasks.cons (fun _ ↦ true) (DropoutMasks.cons (fun _ ↦ true) DropoutMasks.nil))
  let X10 : Matrix (Fin tabAp10Spec.inTime) (Fin tabAp10Spec.inChannels) ℝ :=
    Matrix.of fun _ _ ↦ 1
  have hT10 : 0 < tabAp10Spec.inTime := by simp [tabAp10Spec]
  have hC10 : ∀ l ∈ tabAp10Spec.convLayers, 0 < l.kernelSize ∧ 0 < l.stride := by
    intro l hl
    simp only [tabAp10Spec, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> norm_num
  have hK10 : 0 < tabAp10Spec.attnMixKernelSize := by simp [tabAp10Spec]
  refine ⟨w1, m1, X1, hT1, hC1, hK1, w10, m10, X10, hT10, hC10, hK10, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro hZero
    have h00 := congrFun (congrFun hZero ⟨0, by decide⟩) ⟨0, by decide⟩
    simp only [w1, unitAffineLayer, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  · exact evalCircularCNN_isSimplexWeightOn tabAp1Spec w1 .eval m1 hT1 hC1 hK1 rfl
      (by simp [tabAp1Spec]) X1
  · exact contDiff_evalCircularCNN tabAp1Spec w1 m1 hT1 hC1 hK1 (by norm_num [tabAp1Spec])
      (fun _ ↦ by simp [tabAp1Spec])
  · have hPen : denseL2RegPenalty w10.denseStack = denseL2RegPenalty ds10 := rfl
    rw [hPen]
    dsimp only [ds10]
    rw [denseL2RegPenalty_cons_eq_sum_sq]
    have hRest : 0 ≤ denseL2RegPenalty
        (DenseStack.cons (unitDenseHidden 512 { nodes := 256, dropoutRate := 0.2, l2Reg := 1e-4 })
          (DenseStack.cons (unitDenseHidden 256 { nodes := 128, dropoutRate := 0.1, l2Reg := 1e-4 })
            DenseStack.nil)) := by
      refine denseL2RegPenalty_nonneg _ fun l hl ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> norm_num
    have hHead : 0 < (1e-4 : ℝ) * ∑ i : Fin 512, ∑ j : Fin 4096,
        (unitDenseHidden 4096 { nodes := 512, dropoutRate := 0.3, l2Reg := 1e-4 }).affine.weight
          i j ^ 2 := by
      have hSq : (0 : ℝ) < ∑ i : Fin 512, ∑ j : Fin 4096, (1 : ℝ) ^ 2 :=
        Finset.sum_pos (fun _ _ ↦ Finset.sum_pos (fun _ _ ↦ by norm_num)
          ⟨0, Finset.mem_univ _⟩) ⟨0, Finset.mem_univ _⟩
      simpa [unitDenseHidden] using mul_pos (by norm_num : (0 : ℝ) < 1e-4) hSq
    linarith
  · exact contDiff_evalCircularCNN tabAp10Spec w10 m10 hT10 hC10 hK10 (by norm_num [tabAp10Spec])
      (fun h ↦ by simp [tabAp10Spec] at h)
  · exact evalCircularCNN_regression_eq_logits tabAp10Spec w10 .eval m10 hT10 hC10 hK10 rfl X10

end AppendixASpecs

end Papers.arxiv_2511_20681
