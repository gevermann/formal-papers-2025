module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Finley Devlin, Jaron Sanders, "Dropout
   Neural Network Training Viewed from a Percolation Perspective", arXiv:2512.13853 (v3),
   https://arxiv.org/abs/2512.13853v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13853.LayeredPercolation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration

/-!
# Bias-Free Networks, Empirical Loss Gradients, and Modified Dropout

This module formalizes Section 4.2 of Finley Devlin and Jaron Sanders, *Dropout Neural Network
Training
Viewed from a Percolation Perspective* (`arXiv:2512.13853v3`), establishing the two sufficient
mechanisms for the zero-update condition on disconnected dropout realizations:

1. **Networks without biases**: feedforward neural networks without
   biases whose activations satisfy $\sigma_\ell(0) = 0$, trained
   with mini-batch empirical loss gradient estimators, satisfy
   `HasZeroUpdatesOnNoPath` for every dropout filter.
2. **Modified dropout**: replacing a dropout filter $f$ by the
   path-conditioned filter $\tilde{f} := \mathbf{1}_E f$ unconditionally satisfies
   `HasZeroUpdatesOnNoPath` for arbitrary architectures (including biases and general activations)
   and arbitrary gradient estimators, while decomposing the dropout risk $D(w)$ and modified
   dropout risk $\tilde{D}(w)$ across the percolation event $E$.

## Main declarations

- `Papers.arxiv_2512_13853.HasZeroAtOriginActivations`,
  `Papers.arxiv_2512_13853.IsBiasFreeParams`,
  `Papers.arxiv_2512_13853.zeroBiasParams`,
  `Papers.arxiv_2512_13853.evalBiasFree`,
  `Papers.arxiv_2512_13853.evalBiasFree_zero_input`,
  `Papers.arxiv_2512_13853.evalBiasFree_eq_zero_of_connectedOutputs_empty`: bias-free network
  architectures and evaluation $F^{\mathrm{nobias}}(x, w)$.
- `Papers.arxiv_2512_13853.empiricalGradEst`,
  `Papers.arxiv_2512_13853.biasFreeEmpiricalGradEst`: mini-batch empirical loss gradient
  estimators.
- `Papers.arxiv_2512_13853.hasZeroUpdatesOnNoPath_of_biasFree`,
  `Papers.arxiv_2512_13853.hasZeroUpdatesOnNoPath_empiricalGradEst_of_isBiasFreeFilter`:
  verification of `HasZeroUpdatesOnNoPath` for bias-free networks.
- `Papers.arxiv_2512_13853.modifiedFilter`,
  `Papers.arxiv_2512_13853.pathEvent_modifiedFilter`,
  `Papers.arxiv_2512_13853.hasZeroUpdatesOnNoPath_modifiedFilter`: modified dropout filter
  $\tilde{f} = \mathbf{1}_E f$ and unconditional zero-update property.
- `Papers.arxiv_2512_13853.dropoutRisk`,
  `Papers.arxiv_2512_13853.dropoutPathRisk`,
  `Papers.arxiv_2512_13853.dropoutNoPathRisk`,
  `Papers.arxiv_2512_13853.modifiedDropoutRisk`,
  `Papers.arxiv_2512_13853.dropoutRisk_eq_decomp`,
  `Papers.arxiv_2512_13853.dropoutNoPathRisk_eq_zero_input`,
  `Papers.arxiv_2512_13853.modifiedDropoutRisk_eq_decomp`: dropout risk and modified dropout
  risk decompositions.
- `Papers.arxiv_2512_13853.linearDeepArch`,
  `Papers.arxiv_2512_13853.sqLoss`,
  `Papers.arxiv_2512_13853.differentiable_evalBiasFree_comp_toEuclideanSymm`,
  `Papers.arxiv_2512_13853.hasZeroUpdatesOnNoPath_sqLoss_of_biasFree`,
  `Papers.arxiv_2512_13853.hasZeroUpdatesOnNoPath_linearDeepArch_sqLoss`: Fréchet
  differentiability of smooth bias-free neural networks on parameter space and concrete deep
  multi-layer neural network instantiations under standard Lean axioms.

## Source correspondence

- `breakdown_dropout.tex`:
  `\label{sec:4:interpretation}`,
  `\label{eq:4:mod}` (lines 175–319).
- `remaining_proofs.tex`:
  proof of `\label{lemma:4:no_bias_works}` (lines 562–567).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_13853

open scoped BigOperators
open MeasureTheory ProbabilityTheory NeuralNetwork

/-! ### Section 4.2.1: Bias-Free Networks and Zero-at-Origin Activations -/

/-- Activation condition $\sigma_\ell(0) = 0$ at every non-input layer
$\ell \in \{1, \dots, L + 1\}$ of a feedforward neural network. -/
def HasZeroAtOriginActivations {L : ℕ} (arch : Architecture L) : Prop :=
  ∀ ℓ : Fin (L + 1), arch.activation ℓ 0 = 0

@[simp]
lemma hasZeroAtOriginActivations_iff {L : ℕ} (arch : Architecture L) :
    HasZeroAtOriginActivations arch ↔ ∀ ℓ : Fin (L + 1), arch.activation ℓ 0 = 0 := by
  rfl

/-- Parameter condition $b_\ell = 0$ at every layer $\ell \in \{1, \dots, L + 1\}$, specifying a
parameter vector without biases. -/
def IsBiasFreeParams {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) : Prop :=
  ∀ ℓ : Fin (L + 1), (w ℓ).bias = 0

@[simp]
lemma isBiasFreeParams_iff {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    IsBiasFreeParams w ↔ ∀ ℓ : Fin (L + 1), (w ℓ).bias = 0 := by
  rfl

lemma isBiasFreeParams_zero {L : ℕ} {arch : Architecture L} :
    IsBiasFreeParams (0 : NetworkParams arch) := by
  intro ℓ
  exact AffineLayer.zero_bias

lemma isBiasFreeParams_hadamard_left {L : ℕ} {arch : Architecture L} {f : NetworkParams arch}
    (hf : IsBiasFreeParams f) (w : NetworkParams arch) :
    IsBiasFreeParams (hadamard f w) := by
  rw [isBiasFreeParams_iff] at hf ⊢
  intro ℓ
  ext j
  simp [hf ℓ]

lemma isBiasFreeParams_hadamard_right {L : ℕ} {arch : Architecture L} (f : NetworkParams arch)
    {w : NetworkParams arch} (hw : IsBiasFreeParams w) :
    IsBiasFreeParams (hadamard f w) := by
  rw [hadamard_comm]
  exact isBiasFreeParams_hadamard_left hw f

/-- Projection of a parameter vector $w \in \mathcal{W}$ onto its bias-free weight tuple
$(A_1, \dots, A_{L + 1})$ by setting all layer biases to zero. -/
def zeroBiasParams {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    NetworkParams arch :=
  fun ℓ ↦ { weight := (w ℓ).weight, bias := 0 }

lemma zeroBiasParams_def {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    zeroBiasParams w = fun ℓ ↦ { weight := (w ℓ).weight, bias := 0 } := by
  rfl

@[simp]
lemma zeroBiasParams_weight {L : ℕ} {arch : Architecture L} (w : NetworkParams arch)
    (ℓ : Fin (L + 1)) :
    (zeroBiasParams w ℓ).weight = (w ℓ).weight := by
  rfl

@[simp]
lemma zeroBiasParams_bias {L : ℕ} {arch : Architecture L} (w : NetworkParams arch)
    (ℓ : Fin (L + 1)) :
    (zeroBiasParams w ℓ).bias = 0 := by
  rfl

lemma isBiasFreeParams_zeroBiasParams {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    IsBiasFreeParams (zeroBiasParams w) :=
  fun _ ↦ rfl

lemma zeroBiasParams_eq_self_of_isBiasFreeParams {L : ℕ} {arch : Architecture L}
    {w : NetworkParams arch} (hw : IsBiasFreeParams w) :
    zeroBiasParams w = w := by
  ext ℓ j i
  · rfl
  · simp [hw ℓ]

@[simp]
lemma zeroBiasParams_zeroBiasParams {L : ℕ} {arch : Architecture L} (w : NetworkParams arch) :
    zeroBiasParams (zeroBiasParams w) = zeroBiasParams w :=
  zeroBiasParams_eq_self_of_isBiasFreeParams (isBiasFreeParams_zeroBiasParams w)

lemma zeroBiasParams_hadamard {L : ℕ} {arch : Architecture L} (f w : NetworkParams arch) :
    zeroBiasParams (hadamard f w) = hadamard f (zeroBiasParams w) := by
  ext ℓ j i <;> simp

@[simp]
lemma isReachableAt_zeroBiasParams {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    ∀ (ℓ : Fin (L + 2)) (j : Fin (arch.width ℓ)),
      IsReachableAt arch (zeroBiasParams w) ℓ j ↔ IsReachableAt arch w ℓ j := by
  refine Fin.induction ?_ ?_
  · intro j
    simp
  · intro ℓ ih j
    simp only [isReachableAt_succ, zeroBiasParams_weight]
    exact exists_congr fun i ↦ and_congr_left fun _ ↦ ih i

@[simp]
lemma connectedOutputs_zeroBiasParams {L : ℕ} (arch : Architecture L) (w : NetworkParams arch) :
    connectedOutputs arch (zeroBiasParams w) = connectedOutputs arch w := by
  ext j
  simp only [mem_connectedOutputs, isReachableAt_zeroBiasParams]

/-- Bias-free feedforward neural network evaluation
$F^{\mathrm{nobias}}(x, w) = (\sigma_{L + 1} \circ A_{L + 1} \circ \dots \circ \sigma_1 \circ
A_1)(x)$. -/
def evalBiasFree {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (x : Fin (arch.width 0) → ℝ) : Fin (arch.width (Fin.last (L + 1))) → ℝ :=
  eval arch (zeroBiasParams w) x

lemma evalBiasFree_def {L : ℕ} (arch : Architecture L) (w : NetworkParams arch)
    (x : Fin (arch.width 0) → ℝ) :
    evalBiasFree arch w x = eval arch (zeroBiasParams w) x := by
  rfl

/-- When $w \in \mathcal{W}$ has zero biases, `evalBiasFree arch w x` coincides with standard
feedforward evaluation `eval arch w x`. -/
theorem evalBiasFree_eq_eval_of_isBiasFreeParams {L : ℕ} {arch : Architecture L}
    {w : NetworkParams arch} (hw : IsBiasFreeParams w) (x : Fin (arch.width 0) → ℝ) :
    evalBiasFree arch w x = eval arch w x := by
  rw [evalBiasFree_def, zeroBiasParams_eq_self_of_isBiasFreeParams hw]

private lemma evalUpTo_zero_input_of_isBiasFreeParams {L : ℕ} {arch : Architecture L}
    (hAct : HasZeroAtOriginActivations arch) {w : NetworkParams arch}
    (hw : IsBiasFreeParams w) :
    ∀ ℓ : Fin (L + 2), evalUpTo arch w ℓ 0 = 0 := by
  refine Fin.induction ?_ ?_
  · exact evalUpTo_zero arch w 0
  · intro ℓ ih
    rw [evalUpTo_succ, ih]
    ext j
    rw [layerMap_apply]
    have hBias : (w ℓ).bias j = 0 := by
      rw [hw ℓ]
      rfl
    simp [hBias, hAct ℓ]

/-- For a bias-free parameter vector $w$ and activations satisfying $\sigma_\ell(0) = 0$, the
network maps the zero input to zero: $F(0, w) = 0$. -/
theorem eval_zero_input_of_isBiasFreeParams {L : ℕ} {arch : Architecture L}
    (hAct : HasZeroAtOriginActivations arch) {w : NetworkParams arch}
    (hw : IsBiasFreeParams w) :
    eval arch w 0 = 0 := by
  rw [eval_def]
  exact evalUpTo_zero_input_of_isBiasFreeParams hAct hw (Fin.last (L + 1))

/-- Under $\sigma_\ell(0) = 0$ for all $\ell$, bias-free network evaluation maps the zero input to
zero for every parameter vector $w \in \mathcal{W}$: $F^{\mathrm{nobias}}(0, w) = 0$. -/
theorem evalBiasFree_zero_input {L : ℕ} {arch : Architecture L}
    (hAct : HasZeroAtOriginActivations arch) (w : NetworkParams arch) :
    evalBiasFree arch w 0 = 0 := by
  rw [evalBiasFree_def]
  exact eval_zero_input_of_isBiasFreeParams hAct (isBiasFreeParams_zeroBiasParams w)

/-- If $\sigma_\ell(0) = 0$ for all $\ell$ and $G(F(\cdot, w))$ has no input-to-output path, then
the bias-free network output vanishes identically for every input $x$:
$F^{\mathrm{nobias}}(x, w) = 0$. -/
theorem evalBiasFree_eq_zero_of_connectedOutputs_empty {L : ℕ} {arch : Architecture L}
    (hAct : HasZeroAtOriginActivations arch) {w : NetworkParams arch}
    (hC : connectedOutputs arch w = ∅) (x : Fin (arch.width 0) → ℝ) :
    evalBiasFree arch w x = 0 := by
  have hC' : connectedOutputs arch (zeroBiasParams w) = ∅ := by
    rwa [connectedOutputs_zeroBiasParams]
  rw [evalBiasFree_def, eval_eq_eval_zero_of_connectedOutputs_empty arch (zeroBiasParams w) hC' x,
    ← evalBiasFree_def, evalBiasFree_zero_input hAct]

/-- If $\sigma_\ell(0) = 0$ for all $\ell$, $w$ has zero biases, and $G(F(\cdot, w))$ has no
input-to-output path, then $F(x, w) = 0$ for every input $x$. -/
theorem eval_eq_zero_of_connectedOutputs_empty_of_isBiasFreeParams {L : ℕ}
    {arch : Architecture L} (hAct : HasZeroAtOriginActivations arch) {w : NetworkParams arch}
    (hw : IsBiasFreeParams w) (hC : connectedOutputs arch w = ∅)
    (x : Fin (arch.width 0) → ℝ) :
    eval arch w x = 0 := by
  rw [← evalBiasFree_eq_eval_of_isBiasFreeParams hw,
    evalBiasFree_eq_zero_of_connectedOutputs_empty hAct hC]

/-! ### Section 4.2.1: Empirical Loss Gradient Estimators and Zero Updates on Disconnected Graphs -/

/-- Mini-batch empirical loss gradient estimator
$g(w, z) = \lvert I(z) \rvert^{-1} \sum_{i \in I(z)} \nabla_w \ell(F(X_i(z), w), Y_i(z))$ for a
general feedforward neural network. -/
noncomputable def empiricalGradEst {L m : ℕ} (arch : Architecture L) {Ξ Y : Type*}
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → Y → ℝ)
    (X : Fin m → Ξ → Fin (arch.width 0) → ℝ) (target : Fin m → Ξ → Y)
    (batch : Ξ → Finset (Fin m)) (w : NetworkParams arch) (z : Ξ) :
    NetworkParams arch :=
  ((batch z).card : ℝ)⁻¹ •
    ∑ i ∈ batch z,
      paramGrad arch (fun v ↦ loss (eval arch v (X i z)) (target i z)) w

lemma empiricalGradEst_def {L m : ℕ} (arch : Architecture L) {Ξ Y : Type*}
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → Y → ℝ)
    (X : Fin m → Ξ → Fin (arch.width 0) → ℝ) (target : Fin m → Ξ → Y)
    (batch : Ξ → Finset (Fin m)) (w : NetworkParams arch) (z : Ξ) :
    empiricalGradEst arch loss X target batch w z =
      ((batch z).card : ℝ)⁻¹ •
        ∑ i ∈ batch z,
          paramGrad arch (fun v ↦ loss (eval arch v (X i z)) (target i z)) w := by
  rfl

/-- Mini-batch empirical loss gradient estimator
$g(w, z) = \lvert I(z) \rvert^{-1} \sum_{i \in I(z)} \nabla_w \ell(F^{\mathrm{nobias}}(X_i(z), w),
Y_i(z))$ for a bias-free feedforward neural network. -/
noncomputable def biasFreeEmpiricalGradEst {L m : ℕ} (arch : Architecture L) {Ξ Y : Type*}
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → Y → ℝ)
    (X : Fin m → Ξ → Fin (arch.width 0) → ℝ) (target : Fin m → Ξ → Y)
    (batch : Ξ → Finset (Fin m)) (w : NetworkParams arch) (z : Ξ) :
    NetworkParams arch :=
  ((batch z).card : ℝ)⁻¹ •
    ∑ i ∈ batch z,
      paramGrad arch (fun v ↦ loss (evalBiasFree arch v (X i z)) (target i z)) w

lemma biasFreeEmpiricalGradEst_def {L m : ℕ} (arch : Architecture L) {Ξ Y : Type*}
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → Y → ℝ)
    (X : Fin m → Ξ → Fin (arch.width 0) → ℝ) (target : Fin m → Ξ → Y)
    (batch : Ξ → Finset (Fin m)) (w : NetworkParams arch) (z : Ξ) :
    biasFreeEmpiricalGradEst arch loss X target batch w z =
      ((batch z).card : ℝ)⁻¹ •
        ∑ i ∈ batch z,
          paramGrad arch (fun v ↦ loss (evalBiasFree arch v (X i z)) (target i z)) w := by
  rfl

lemma hadamard_sum_right {L : ℕ} {arch : Architecture L} {ι : Type*} (f : NetworkParams arch)
    (s : Finset ι) (u : ι → NetworkParams arch) :
    hadamard f (∑ i ∈ s, u i) = ∑ i ∈ s, hadamard f (u i) := by
  rw [← hadamardCLM_apply, map_sum]
  simp only [hadamardCLM_apply]

/-- Bias-free feedforward neural networks whose activations satisfy $\sigma_\ell(0) = 0$ and whose
sample losses are Fréchet differentiable on parameter space satisfy `HasZeroUpdatesOnNoPath` for
every filter $f : \Omega \to \mathcal{W}$ under the mini-batch empirical gradient estimator. -/
theorem hasZeroUpdatesOnNoPath_of_biasFree {Ω Ξ Y : Type*} {L m : ℕ} {arch : Architecture L}
    (hAct : HasZeroAtOriginActivations arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → Y → ℝ)
    (X : Fin m → Ξ → Fin (arch.width 0) → ℝ) (target : Fin m → Ξ → Y)
    (batch : Ξ → Finset (Fin m))
    (hDiff : ∀ (i : Fin m) (z : Ξ) (v : NetworkParams arch),
      DifferentiableAt ℝ
        ((fun u ↦ loss (evalBiasFree arch u (X i z)) (target i z)) ∘ (toEuclideanCLM arch).symm)
        (toEuclidean arch v))
    (f : Ω → NetworkParams arch) :
    HasZeroUpdatesOnNoPath arch f (biasFreeEmpiricalGradEst arch loss X target batch) := by
  rw [hasZeroUpdatesOnNoPath_iff]
  intro ω hEmpty w z
  rw [biasFreeEmpiricalGradEst_def, hadamard_smul_right, hadamard_sum_right]
  have hSum :
      ∑ i ∈ batch z,
        hadamard (f ω)
          (paramGrad arch (fun v ↦ loss (evalBiasFree arch v (X i z)) (target i z))
            (hadamard (f ω) w)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hadamard_paramGrad_comp arch (f ω) w (hDiff i z (hadamard (f ω) w))]
    have hConst :
        (fun w' : NetworkParams arch ↦
          loss (evalBiasFree arch (hadamard (f ω) w') (X i z)) (target i z)) =
          fun _ ↦ loss 0 (target i z) := by
      ext w'
      rw [evalBiasFree_eq_zero_of_connectedOutputs_empty hAct
        (connectedOutputs_hadamard_eq_empty_of_left hEmpty w') (X i z)]
    rw [hConst, paramGrad_const]
  rw [hSum, smul_zero]

/-- When every realization of the filter $f(\omega)$ has zero biases and $\sigma_\ell(0) = 0$ for
all $\ell$, the general mini-batch empirical gradient estimator `empiricalGradEst` directly
satisfies `HasZeroUpdatesOnNoPath`. -/
theorem hasZeroUpdatesOnNoPath_empiricalGradEst_of_isBiasFreeFilter {Ω Ξ Y : Type*} {L m : ℕ}
    {arch : Architecture L} (hAct : HasZeroAtOriginActivations arch)
    {f : Ω → NetworkParams arch} (hfBias : ∀ ω : Ω, IsBiasFreeParams (f ω))
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → Y → ℝ)
    (X : Fin m → Ξ → Fin (arch.width 0) → ℝ) (target : Fin m → Ξ → Y)
    (batch : Ξ → Finset (Fin m))
    (hDiff : ∀ (i : Fin m) (z : Ξ) (v : NetworkParams arch),
      DifferentiableAt ℝ
        ((fun u ↦ loss (eval arch u (X i z)) (target i z)) ∘ (toEuclideanCLM arch).symm)
        (toEuclidean arch v)) :
    HasZeroUpdatesOnNoPath arch f (empiricalGradEst arch loss X target batch) := by
  rw [hasZeroUpdatesOnNoPath_iff]
  intro ω hEmpty w z
  rw [empiricalGradEst_def, hadamard_smul_right, hadamard_sum_right]
  have hSum :
      ∑ i ∈ batch z,
        hadamard (f ω)
          (paramGrad arch (fun v ↦ loss (eval arch v (X i z)) (target i z))
            (hadamard (f ω) w)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hadamard_paramGrad_comp arch (f ω) w (hDiff i z (hadamard (f ω) w))]
    have hConst :
        (fun w' : NetworkParams arch ↦
          loss (eval arch (hadamard (f ω) w') (X i z)) (target i z)) =
          fun _ ↦ loss 0 (target i z) := by
      ext w'
      rw [eval_eq_zero_of_connectedOutputs_empty_of_isBiasFreeParams hAct
        (isBiasFreeParams_hadamard_left (hfBias ω) w')
        (connectedOutputs_hadamard_eq_empty_of_left hEmpty w') (X i z)]
    rw [hConst, paramGrad_const]
  rw [hSum, smul_zero]

/-! ### Section 4.2.2: Modified Dropout and Risk Decompositions -/

/-- Path-conditioned modified dropout filter $\tilde{f}(\omega) := \mathbf{1}_E(\omega) f(\omega)$,
where $E = \{ \omega : \lvert \mathcal{C}(G(F(\cdot, f(\omega)))) \rvert > 0 \}$ is the
input-to-output percolation event. -/
noncomputable def modifiedFilter {Ω : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) : Ω → NetworkParams arch :=
  (pathEvent arch f).indicator f

lemma modifiedFilter_def {Ω : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) :
    modifiedFilter arch f = (pathEvent arch f).indicator f := by
  rfl

lemma modifiedFilter_of_mem {Ω : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) {ω : Ω} (hω : ω ∈ pathEvent arch f) :
    modifiedFilter arch f ω = f ω :=
  Set.indicator_of_mem hω f

lemma modifiedFilter_of_notMem {Ω : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) {ω : Ω} (hω : ω ∉ pathEvent arch f) :
    modifiedFilter arch f ω = 0 :=
  Set.indicator_of_notMem hω f

lemma isBinaryFilter_modifiedFilter {Ω : Type*} {L : ℕ} {arch : Architecture L}
    {f : Ω → NetworkParams arch} {ω : Ω} (hf : IsBinaryFilter (f ω)) :
    IsBinaryFilter (modifiedFilter arch f ω) := by
  by_cases hω : ω ∈ pathEvent arch f
  · rwa [modifiedFilter_of_mem arch f hω]
  · rw [modifiedFilter_of_notMem arch f hω]
    exact isBinaryFilter_zero

lemma measurable_modifiedFilter {Ω : Type*} [MeasurableSpace Ω] {L : ℕ} (arch : Architecture L)
    {f : Ω → NetworkParams arch} (hf : Measurable f) :
    Measurable (modifiedFilter arch f) :=
  hf.indicator (measurableSet_pathEvent arch hf)

@[simp]
lemma pathEvent_modifiedFilter {Ω : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) :
    pathEvent arch (modifiedFilter arch f) = pathEvent arch f := by
  ext ω
  by_cases hω : ω ∈ pathEvent arch f
  · rw [mem_pathEvent, modifiedFilter_of_mem arch f hω, ← mem_pathEvent]
  · refine ⟨fun hMod ↦ False.elim ?_, fun h ↦ False.elim (hω h)⟩
    rw [mem_pathEvent, modifiedFilter_of_notMem arch f hω, connectedOutputs_zero] at hMod
    exact Finset.not_nonempty_empty hMod

/-- Modified dropout filters $\tilde{f} = \mathbf{1}_E f$ unconditionally satisfy
`HasZeroUpdatesOnNoPath` for every architecture (including arbitrary biases and activations),
every filter $f$, and every gradient estimator $g$. -/
theorem hasZeroUpdatesOnNoPath_modifiedFilter {Ω Ξ : Type*} {L : ℕ} (arch : Architecture L)
    (f : Ω → NetworkParams arch) (g : NetworkParams arch → Ξ → NetworkParams arch) :
    HasZeroUpdatesOnNoPath arch (modifiedFilter arch f) g := by
  rw [hasZeroUpdatesOnNoPath_iff]
  intro ω hEmpty w z
  have hNotMem : ω ∉ pathEvent arch (modifiedFilter arch f) := by
    rw [mem_pathEvent, hEmpty]
    exact Finset.not_nonempty_empty
  rw [pathEvent_modifiedFilter] at hNotMem
  rw [modifiedFilter_of_notMem arch f hNotMem, hadamard_zero_left]

/-- Expected dropout risk $D(w) := \mathbb{E}[\ell(F(X, f \odot w), Y)]$ on $(\Omega, \mu)$. -/
noncomputable def dropoutRisk {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) : ℝ :=
  ∫ ω, loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω) ∂μ

lemma dropoutRisk_def {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) :
    dropoutRisk arch f loss X Y μ w =
      ∫ ω, loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω) ∂μ := by
  rfl

/-- Conditional dropout risk $D_{\mathrm{path}}(w) := \mathbb{E}[\ell(F(X, f \odot w), Y) \mid E]$
given the percolation event $E = \{ \lvert \mathcal{C}(G(F(\cdot, f))) \rvert > 0 \}$. -/
noncomputable def dropoutPathRisk {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) : ℝ :=
  ⨍ ω in pathEvent arch f, loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω) ∂μ

lemma dropoutPathRisk_def {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) :
    dropoutPathRisk arch f loss X Y μ w =
      ⨍ ω in pathEvent arch f, loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω) ∂μ := by
  rfl

/-- Conditional dropout risk
$D_{\mathrm{no\ path}}(w) := \mathbb{E}[\ell(F(X, f \odot w), Y) \mid E^c]$ given the complement
$E^c$ of the percolation event. -/
noncomputable def dropoutNoPathRisk {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) : ℝ :=
  ⨍ ω in (pathEvent arch f)ᶜ, loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω) ∂μ

lemma dropoutNoPathRisk_def {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) :
    dropoutNoPathRisk arch f loss X Y μ w =
      ⨍ ω in (pathEvent arch f)ᶜ, loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω) ∂μ := by
  rfl

/-- Expected modified dropout risk $\tilde{D}(w) := \mathbb{E}[\ell(F(X, \tilde{f} \odot w), Y)]$
for the modified dropout filter $\tilde{f} = \mathbf{1}_E f$. -/
noncomputable def modifiedDropoutRisk {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) : ℝ :=
  dropoutRisk arch (modifiedFilter arch f) loss X Y μ w

lemma modifiedDropoutRisk_def {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) (f : Ω → NetworkParams arch)
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) :
    modifiedDropoutRisk arch f loss X Y μ w =
      dropoutRisk arch (modifiedFilter arch f) loss X Y μ w := by
  rfl

private lemma measureReal_mul_setAverage_eq_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (s : Set Ω) (g : Ω → ℝ) :
    μ.real s * ⨍ ω in s, g ω ∂μ = ∫ ω in s, g ω ∂μ := by
  rw [setAverage_eq, smul_eq_mul]
  by_cases hs : μ s = 0
  · rw [Measure.real_def, hs, ENNReal.toReal_zero, zero_mul,
      Measure.restrict_eq_zero.mpr hs, integral_zero_measure]
  · have hRealNe : μ.real s ≠ 0 := by
      rw [Measure.real_def]
      exact ENNReal.toReal_ne_zero.mpr ⟨hs, measure_ne_top μ s⟩
    rw [← mul_assoc, mul_inv_cancel₀ hRealNe, one_mul]

/-- Total-probability decomposition of the dropout risk across the percolation event
$E = \{ \lvert \mathcal{C}(G(F(\cdot, f))) \rvert > 0 \}$: letting $\theta = \mu(E)$,
$D(w) = \theta D_{\mathrm{path}}(w) + (1 - \theta) D_{\mathrm{no\ path}}(w)$. -/
theorem dropoutRisk_eq_decomp {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) {f : Ω → NetworkParams arch}
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w : NetworkParams arch)
    (hf : Measurable f)
    (hInt : Integrable (fun ω ↦ loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω)) μ) :
    dropoutRisk arch f loss X Y μ w =
      μ.real (pathEvent arch f) * dropoutPathRisk arch f loss X Y μ w +
        (1 - μ.real (pathEvent arch f)) * dropoutNoPathRisk arch f loss X Y μ w := by
  have hE : MeasurableSet (pathEvent arch f) := measurableSet_pathEvent arch hf
  rw [dropoutRisk_def, dropoutPathRisk_def, dropoutNoPathRisk_def,
    ← probReal_compl_eq_one_sub hE,
    measureReal_mul_setAverage_eq_setIntegral,
    measureReal_mul_setAverage_eq_setIntegral,
    integral_add_compl hE hInt]

/-- Input independence of the no-path conditional dropout risk: on the complement $E^c$ of the
percolation event, the input $X$ has no path to the output layer, so
$D_{\mathrm{no\ path}}(w) = \mathbb{E}[\ell(F(0, f \odot w), Y) \mid E^c]$. -/
theorem dropoutNoPathRisk_eq_zero_input {Ω β : Type*} [MeasurableSpace Ω] {L : ℕ}
    (arch : Architecture L) {f : Ω → NetworkParams arch}
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    (w : NetworkParams arch) (hf : Measurable f) :
    dropoutNoPathRisk arch f loss X Y μ w =
      ⨍ ω in (pathEvent arch f)ᶜ, loss (eval arch (hadamard (f ω) w) 0) (Y ω) ∂μ := by
  rw [dropoutNoPathRisk_def]
  refine setAverage_congr_fun (measurableSet_pathEvent arch hf).compl
    (Filter.Eventually.of_forall fun ω hω ↦ ?_)
  have hEmpty : connectedOutputs arch (f ω) = ∅ := by
    rw [Set.mem_compl_iff, mem_pathEvent, Finset.not_nonempty_iff_eq_empty] at hω
    exact hω
  rw [eval_eq_eval_zero_of_connectedOutputs_empty arch (hadamard (f ω) w)
    (connectedOutputs_hadamard_eq_empty_of_left hEmpty w) (X ω)]

/-- Decomposition of the modified dropout risk $\tilde{D}(w)$ when the dropout filter $f$ is
independent of the data pair $(X, Y)$: letting $\theta = \mu(E)$,
$\tilde{D}(w) = \theta D_{\mathrm{path}}(w) + (1 - \theta) \mathbb{E}[\ell(F(X, 0), Y)]$, showing
that the $(1 - \theta)$ no-path contribution is constant with respect to the network parameters
$w$. -/
theorem modifiedDropoutRisk_eq_decomp {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {L : ℕ} (arch : Architecture L) {f : Ω → NetworkParams arch}
    (loss : (Fin (arch.width (Fin.last (L + 1))) → ℝ) → β → ℝ)
    (X : Ω → Fin (arch.width 0) → ℝ) (Y : Ω → β) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w : NetworkParams arch)
    (hf : Measurable f)
    (hIndep : IndepFun f (fun ω ↦ (X ω, Y ω)) μ)
    (hLoss : Measurable (Function.uncurry loss))
    (hInt : Integrable (fun ω ↦ loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω)) μ)
    (hInt0 : Integrable (fun ω ↦ loss (eval arch 0 (X ω)) (Y ω)) μ) :
    modifiedDropoutRisk arch f loss X Y μ w =
      μ.real (pathEvent arch f) * dropoutPathRisk arch f loss X Y μ w +
        (1 - μ.real (pathEvent arch f)) * ∫ ω, loss (eval arch 0 (X ω)) (Y ω) ∂μ := by
  let E : Set Ω := pathEvent arch f
  have hE : MeasurableSet E := measurableSet_pathEvent arch hf
  have hPointwise :
      (fun ω ↦ loss (eval arch (hadamard (modifiedFilter arch f ω) w) (X ω)) (Y ω)) =
        fun ω ↦
          E.indicator (fun ω ↦ loss (eval arch (hadamard (f ω) w) (X ω)) (Y ω)) ω +
            Eᶜ.indicator (fun ω ↦ loss (eval arch 0 (X ω)) (Y ω)) ω := by
    ext ω
    by_cases hω : ω ∈ E
    · simp [E, hω, modifiedFilter_of_mem arch f hω]
    · simp [E, hω, modifiedFilter_of_notMem arch f hω]
  rw [modifiedDropoutRisk_def, dropoutRisk_def, hPointwise,
    integral_add (hInt.indicator hE) (hInt0.indicator hE.compl),
    integral_indicator hE, integral_indicator hE.compl,
    dropoutPathRisk_def, measureReal_mul_setAverage_eq_setIntegral]
  congr 1
  let φ : NetworkParams arch → ℝ :=
    ({ v : NetworkParams arch | (connectedOutputs arch v).Nonempty }ᶜ).indicator (fun _ ↦ (1 : ℝ))
  let ψ : (Fin (arch.width 0) → ℝ) × β → ℝ :=
    fun p ↦ loss (eval arch 0 p.1) p.2
  have hφ : Measurable φ :=
    measurable_const.indicator (measurableSet_connectedOutputs_nonempty arch).compl
  have hψEq : ψ = fun p : (Fin (arch.width 0) → ℝ) × β ↦ loss (eval arch 0 0) p.2 := by
    ext p
    dsimp [ψ]
    rw [eval_eq_eval_zero_of_connectedOutputs_empty arch 0 (connectedOutputs_zero arch) p.1]
  have hψ : Measurable ψ := by
    rw [hψEq]
    exact hLoss.comp (measurable_const.prodMk measurable_snd)
  have hIndepComp : (φ ∘ f) ⟂ᵢ[μ] (ψ ∘ fun ω ↦ (X ω, Y ω)) :=
    hIndep.comp hφ hψ
  have hPhiEq : φ ∘ f = Eᶜ.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hω : ω ∈ E
    · have hMem : (connectedOutputs arch (f ω)).Nonempty := (mem_pathEvent arch f ω).mp hω
      have hNotCompl : f ω ∉ { v : NetworkParams arch | (connectedOutputs arch v).Nonempty }ᶜ :=
        fun hc ↦ hc hMem
      have hNotComplE : ω ∉ Eᶜ := fun hc ↦ hc hω
      simp only [Function.comp_apply, φ, Set.indicator_of_notMem hNotCompl,
        Set.indicator_of_notMem hNotComplE]
    · have hNotMem : ¬ (connectedOutputs arch (f ω)).Nonempty :=
        fun hm ↦ hω ((mem_pathEvent arch f ω).mpr hm)
      have hCompl : f ω ∈ { v : NetworkParams arch | (connectedOutputs arch v).Nonempty }ᶜ :=
        hNotMem
      have hComplE : ω ∈ Eᶜ := hω
      simp only [Function.comp_apply, φ, Set.indicator_of_mem hCompl,
        Set.indicator_of_mem hComplE, Pi.one_apply]
  have hMulEq :
      Eᶜ.indicator (fun ω ↦ loss (eval arch 0 (X ω)) (Y ω)) =
        (φ ∘ f) * (ψ ∘ fun ω ↦ (X ω, Y ω)) := by
    rw [hPhiEq]
    ext ω
    by_cases hω : ω ∈ E <;> simp [ψ, hω]
  have hIndInt :=
    hIndepComp.integral_mul_eq_mul_integral (hφ.comp hf).aestronglyMeasurable
      hInt0.aestronglyMeasurable
  rw [← integral_indicator hE.compl, hMulEq, hIndInt, hPhiEq,
    integral_indicator_one hE.compl, probReal_compl_eq_one_sub hE]
  rfl

/-! ### Smooth Network Differentiability and Non-Vacuity on Deep Neural Networks -/

private lemma differentiable_ofLp_coord {ι : Type*} [Finite ι] (idx : ι) :
    Differentiable ℝ (fun u : EuclideanSpace ℝ ι ↦ u.ofLp idx) := by
  cases nonempty_fintype ι
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj idx).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap
  exact L.differentiable

private lemma differentiable_evalUpTo_of_coords {L : ℕ} (arch : Architecture L)
    (hActDiff : ∀ ℓ : Fin (L + 1), Differentiable ℝ (arch.activation ℓ))
    {φ : EuclideanSpace ℝ (ParamIndex arch) → NetworkParams arch}
    (hW : ∀ ℓ j i, Differentiable ℝ (fun u ↦ (φ u ℓ).weight j i))
    (hB : ∀ ℓ j, Differentiable ℝ (fun u ↦ (φ u ℓ).bias j))
    (x : Fin (arch.width 0) → ℝ) :
    ∀ ℓ : Fin (L + 2), Differentiable ℝ (fun u ↦ evalUpTo arch (φ u) ℓ x) := by
  refine Fin.induction ?_ ?_
  · simpa only [evalUpTo_zero] using differentiable_const x
  · intro ℓ ih
    rw [differentiable_pi]
    intro j
    have hPrev : ∀ i : Fin (arch.width ℓ.castSucc),
        Differentiable ℝ (fun u ↦ evalUpTo arch (φ u) ℓ.castSucc x i) :=
      differentiable_pi.mp ih
    have hSum :
        Differentiable ℝ
          ((∑ i : Fin (arch.width ℓ.castSucc),
            (fun u ↦ (φ u ℓ).weight j i) *
              (fun u ↦ evalUpTo arch (φ u) ℓ.castSucc x i)) +
            fun u ↦ (φ u ℓ).bias j) :=
      (Differentiable.sum fun i _ ↦ (hW ℓ j i).mul (hPrev i)).add (hB ℓ j)
    have hStep :
        (fun u ↦ evalUpTo arch (φ u) ℓ.succ x j) =
          arch.activation ℓ ∘
            ((∑ i : Fin (arch.width ℓ.castSucc),
              (fun u ↦ (φ u ℓ).weight j i) *
                (fun u ↦ evalUpTo arch (φ u) ℓ.castSucc x i)) +
              fun u ↦ (φ u ℓ).bias j) := by
      ext u
      simp [evalUpTo_succ, layerMap_apply, Finset.sum_apply]
    rw [hStep]
    exact (hActDiff ℓ).comp hSum

/-- For any feedforward architecture whose layer activations are differentiable on $\mathbb{R}$,
full network evaluation $w \mapsto F(x, w)$ transported to `EuclideanSpace ℝ (ParamIndex arch)` is
Fréchet differentiable for every input $x$. -/
theorem differentiable_eval_comp_toEuclideanSymm {L : ℕ} (arch : Architecture L)
    (hActDiff : ∀ ℓ : Fin (L + 1), Differentiable ℝ (arch.activation ℓ))
    (x : Fin (arch.width 0) → ℝ) :
    Differentiable ℝ (fun u ↦ eval arch ((toEuclideanCLM arch).symm u) x) := by
  have hW : ∀ ℓ j i,
      Differentiable ℝ (fun u ↦ (((toEuclideanCLM arch).symm u) ℓ).weight j i) := by
    intro ℓ j i
    have hEq : (fun u : EuclideanSpace ℝ (ParamIndex arch) ↦
        (((toEuclideanCLM arch).symm u) ℓ).weight j i) =
        fun u ↦ u.ofLp (⟨ℓ, Sum.inl (j, i)⟩ : ParamIndex arch) := by
      ext u
      rw [← toEuclidean_ofLp_inl arch ((toEuclideanCLM arch).symm u) ℓ j i,
        coe_toEuclideanCLM_symm, LinearEquiv.apply_symm_apply]
    rw [hEq]
    exact differentiable_ofLp_coord (⟨ℓ, Sum.inl (j, i)⟩ : ParamIndex arch)
  have hB : ∀ ℓ j,
      Differentiable ℝ (fun u ↦ (((toEuclideanCLM arch).symm u) ℓ).bias j) := by
    intro ℓ j
    have hEq : (fun u : EuclideanSpace ℝ (ParamIndex arch) ↦
        (((toEuclideanCLM arch).symm u) ℓ).bias j) =
        fun u ↦ u.ofLp (⟨ℓ, Sum.inr j⟩ : ParamIndex arch) := by
      ext u
      rw [← toEuclidean_ofLp_inr arch ((toEuclideanCLM arch).symm u) ℓ j,
        coe_toEuclideanCLM_symm, LinearEquiv.apply_symm_apply]
    rw [hEq]
    exact differentiable_ofLp_coord (⟨ℓ, Sum.inr j⟩ : ParamIndex arch)
  simpa only [eval_def] using
    differentiable_evalUpTo_of_coords arch hActDiff hW hB x (Fin.last (L + 1))

/-- For any feedforward architecture whose layer activations are differentiable on $\mathbb{R}$,
bias-free network evaluation $w \mapsto F^{\mathrm{nobias}}(x, w)$ transported to
`EuclideanSpace ℝ (ParamIndex arch)` is Fréchet differentiable for every input $x$. -/
theorem differentiable_evalBiasFree_comp_toEuclideanSymm {L : ℕ} (arch : Architecture L)
    (hActDiff : ∀ ℓ : Fin (L + 1), Differentiable ℝ (arch.activation ℓ))
    (x : Fin (arch.width 0) → ℝ) :
    Differentiable ℝ (fun u ↦ evalBiasFree arch ((toEuclideanCLM arch).symm u) x) := by
  have hW : ∀ ℓ j i,
      Differentiable ℝ
        (fun u ↦ (zeroBiasParams ((toEuclideanCLM arch).symm u) ℓ).weight j i) := by
    intro ℓ j i
    have hEq : (fun u : EuclideanSpace ℝ (ParamIndex arch) ↦
        (zeroBiasParams ((toEuclideanCLM arch).symm u) ℓ).weight j i) =
        fun u ↦ u.ofLp (⟨ℓ, Sum.inl (j, i)⟩ : ParamIndex arch) := by
      ext u
      rw [zeroBiasParams_weight,
        ← toEuclidean_ofLp_inl arch ((toEuclideanCLM arch).symm u) ℓ j i,
        coe_toEuclideanCLM_symm, LinearEquiv.apply_symm_apply]
    rw [hEq]
    exact differentiable_ofLp_coord (⟨ℓ, Sum.inl (j, i)⟩ : ParamIndex arch)
  have hB : ∀ ℓ j,
      Differentiable ℝ
        (fun u ↦ (zeroBiasParams ((toEuclideanCLM arch).symm u) ℓ).bias j) := by
    intro ℓ j
    simpa only [zeroBiasParams_bias, Pi.zero_apply] using differentiable_const (0 : ℝ)
  simpa only [evalBiasFree_def, eval_def] using
    differentiable_evalUpTo_of_coords arch hActDiff hW hB x (Fin.last (L + 1))

/-- Squared-error loss $\ell(\hat{y}, y) := \frac{1}{2} \sum_{j = 1}^d (\hat{y}_j - y_j)^2$ on
$\mathbb{R}^d$. -/
noncomputable def sqLoss {d : ℕ} (yHat y : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin d, (yHat j - y j) ^ 2

lemma sqLoss_def {d : ℕ} (yHat y : Fin d → ℝ) :
    sqLoss yHat y = (1 / 2 : ℝ) * ∑ j : Fin d, (yHat j - y j) ^ 2 := by
  rfl

/-- Joint Fréchet differentiability of `sqLoss` on $(\mathbb{R}^d) \times (\mathbb{R}^d)$. -/
theorem differentiable_sqLoss_uncurry {d : ℕ} :
    Differentiable ℝ (Function.uncurry (sqLoss (d := d))) := by
  let diffCoord (j : Fin d) : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    ((fun v : Fin d → ℝ ↦ v j) ∘ Prod.fst) - ((fun v : Fin d → ℝ ↦ v j) ∘ Prod.snd)
  have hEq : Function.uncurry (sqLoss (d := d)) =
      (fun _ : (Fin d → ℝ) × (Fin d → ℝ) ↦ (1 / 2 : ℝ)) *
        ∑ j : Fin d, diffCoord j * diffCoord j := by
    ext p
    simp [Function.uncurry, sqLoss_def, diffCoord, Finset.sum_apply, sq]
  rw [hEq]
  refine (differentiable_const (1 / 2 : ℝ)).mul (Differentiable.sum fun j _ ↦ ?_)
  have hj : Differentiable ℝ (diffCoord j) :=
    ((differentiable_apply j).comp differentiable_fst).sub
      ((differentiable_apply j).comp differentiable_snd)
  exact hj.mul hj

/-- Differentiability of `sqLoss` with respect to the predicted output vector $\hat{y}$. -/
theorem differentiable_sqLoss_left {d : ℕ} (y : Fin d → ℝ) :
    Differentiable ℝ (fun yHat : Fin d → ℝ ↦ sqLoss yHat y) :=
  differentiable_sqLoss_uncurry.comp (differentiable_id.prodMk (differentiable_const y))

/-- Joint continuity of `sqLoss` on $(\mathbb{R}^d) \times (\mathbb{R}^d)$. -/
theorem continuous_sqLoss_uncurry {d : ℕ} :
    Continuous (Function.uncurry (sqLoss (d := d))) :=
  differentiable_sqLoss_uncurry.continuous

/-- Joint Borel measurability of `sqLoss` on $(\mathbb{R}^d) \times (\mathbb{R}^d)$. -/
theorem measurable_sqLoss_uncurry {d : ℕ} :
    Measurable (Function.uncurry (sqLoss (d := d))) :=
  continuous_sqLoss_uncurry.measurable

/-- Fréchet differentiability of the squared-error sample objective
$w \mapsto \ell_{\mathrm{sq}}(F^{\mathrm{nobias}}(x, w), y)$ on `EuclideanSpace` for any
architecture with differentiable activations. -/
theorem differentiable_sqLoss_evalBiasFree {L : ℕ} (arch : Architecture L)
    (hActDiff : ∀ ℓ : Fin (L + 1), Differentiable ℝ (arch.activation ℓ))
    (x : Fin (arch.width 0) → ℝ) (y : Fin (arch.width (Fin.last (L + 1))) → ℝ) :
    Differentiable ℝ
      (((fun u ↦ sqLoss (evalBiasFree arch u x) y)) ∘ (toEuclideanCLM arch).symm) :=
  (differentiable_sqLoss_left y).comp
    (differentiable_evalBiasFree_comp_toEuclideanSymm arch hActDiff x)

/-- Unconditional specialization of `hasZeroUpdatesOnNoPath_of_biasFree` to squared-error loss on
any bias-free architecture whose activations satisfy $\sigma_\ell(0) = 0$ and are differentiable
on $\mathbb{R}$. -/
theorem hasZeroUpdatesOnNoPath_sqLoss_of_biasFree {Ω Ξ : Type*} {L m : ℕ}
    {arch : Architecture L} (hAct : HasZeroAtOriginActivations arch)
    (hActDiff : ∀ ℓ : Fin (L + 1), Differentiable ℝ (arch.activation ℓ))
    (X : Fin m → Ξ → Fin (arch.width 0) → ℝ)
    (target : Fin m → Ξ → Fin (arch.width (Fin.last (L + 1))) → ℝ)
    (batch : Ξ → Finset (Fin m)) (f : Ω → NetworkParams arch) :
    HasZeroUpdatesOnNoPath arch f (biasFreeEmpiricalGradEst arch sqLoss X target batch) :=
  hasZeroUpdatesOnNoPath_of_biasFree hAct sqLoss X target batch
    (fun i z v ↦
      differentiable_sqLoss_evalBiasFree arch hActDiff (X i z) (target i z)
        (toEuclidean arch v))
    f

/-- Constant-width feedforward architecture of depth $L$ and width $W$ with identity activations
$\sigma_\ell(x) = x$. -/
abbrev linearDeepArch (L W : ℕ) : Architecture L :=
  constWidthArch L W (fun _ x ↦ x)

lemma hasZeroAtOriginActivations_linearDeepArch (L W : ℕ) :
    HasZeroAtOriginActivations (linearDeepArch L W) :=
  fun _ ↦ rfl

lemma differentiable_activation_linearDeepArch (L W : ℕ) (ℓ : Fin (L + 1)) :
    Differentiable ℝ ((linearDeepArch L W).activation ℓ) :=
  differentiable_id

/-- Concrete deep multi-layer neural network specialization of `\label{lemma:4:no_bias_works}`:
for any depth $L$ (in particular `IsDeep L` when $L \ge 2$) and width $W$, the identity-activation
architecture `linearDeepArch L W` trained with squared-error mini-batch SGD satisfies
`HasZeroUpdatesOnNoPath` for every dropout filter $f$ (including dropconnect `bondFilterParams` and
original neuron-level dropout `siteFilterParams`). -/
theorem hasZeroUpdatesOnNoPath_linearDeepArch_sqLoss {Ω Ξ : Type*} (L W m : ℕ)
    (X : Fin m → Ξ → Fin W → ℝ) (target : Fin m → Ξ → Fin W → ℝ)
    (batch : Ξ → Finset (Fin m)) (f : Ω → NetworkParams (linearDeepArch L W)) :
    HasZeroUpdatesOnNoPath (linearDeepArch L W) f
      (biasFreeEmpiricalGradEst (linearDeepArch L W) sqLoss X target batch) :=
  hasZeroUpdatesOnNoPath_sqLoss_of_biasFree
    (hasZeroAtOriginActivations_linearDeepArch L W)
    (differentiable_activation_linearDeepArch L W)
    X target batch f

end Papers.arxiv_2512_13853
