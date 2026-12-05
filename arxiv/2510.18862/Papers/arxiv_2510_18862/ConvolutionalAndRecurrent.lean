module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsemo Aristide, "The algebra and the
   geometry aspect of Deep learning", arXiv:2510.18862v1, https://arxiv.org/abs/2510.18862.
   Original paper copyright (c) 2025 Tsemo Aristide, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2510_18862.MatrixCalculus
public import Papers.arxiv_2510_18862.Perceptron

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Convolutional Neural Networks, Recurrent Networks, Attention, and Transformers

Formalization of multi-channel two-dimensional convolutional operators, zero padding, max and
average pooling, batch normalization, tensor flattening, recurrent neural networks with
backpropagation through time (BPTT) Jacobian products and vanishing/exploding spectral bounds,
LSTM and GRU gating equations, scaled dot-product attention, and single-head Transformer blocks
from Tsemo Aristide, *The algebra and the geometry aspect of Deep learning*, using only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* **Convolutional layers**: `convOutDim`, `convOutDim_mul_add_lt`, `convOutDim_eq_floor_add_one`,
  `conv2d`, `ℝ`-linearity in both the input tensor (`conv2dLinearMap`) and the kernel tensor
  (`conv2dKernelLinearMap`), and parameter economy `convParamCount` with the `224 × 224` comparison
  (`convParamCount_imagenet_lt_dense`).
* **Padding, pooling, batch normalization, and flatten**: `zeroPad2d` (`zeroPad2dLinearMap`),
  `maxPool2d` (`maxPool2d_mono`, `le_maxPool2d`), `avgPool2d` (`avgPool2dLinearMap`,
  `avgPool2d_le_maxPool2d`), `batchNorm` and `batchNormNormalized`
  (`featureMean_batchNormNormalized`, `featureVariance_batchNormNormalized`), and `flattenEquiv`.
* **Simple RNN and BPTT Jacobian product**: `SimpleRnnParams`, `rnnPreAct`, `rnnHiddenState`,
  `rnnOutput`, `rnnStepJacobian`, `rnnJacobianProd`, exact Fréchet derivative
  `hasFDerivAt_rnnEvolvedHidden` and future-loss chain rule `hasFDerivAt_rnnFutureLoss`, plus
  spectral norm bounds `rnn_jacobianProd_norm_bound` covering exponential decay when `M < 1` and
  exponential growth when `M > 1`.
* **LSTM and GRU**: `LstmParams`, `LstmState`, `lstmStep` (`lstmStep_c_eq_hadamard`), strict
  `(0, 1)` gate bounds, `lstm_hidden_abs_lt_one`, `GruParams`, `gruStep`,
  `gru_update_gate_mem_Ioo`, and convex-combination structure `gruStep_convex_comb`.
* **Scaled dot-product attention and single-head Transformer**: `attentionScoreMatrix`,
  `attentionWeights`, `scaledDotProductAttention`, rowwise simplex positivity and convex-hull
  representation `scaledDotProductAttention_row_eq_convex_comb`, `SingleHeadTransformerParams`,
  `feedForwardRow`, `transformerBlock`, and a concrete `2 × 2` non-vacuity witness
  (`transformer_nonvacuity_two_by_two`).
-/

public section

namespace Papers.arxiv_2510_18862

open scoped InnerProductSpace Matrix

/-! ### Multi-Channel 2D Convolution and Parameter Economy -/

section Convolution

variable {C_in C_out m n p s : ℕ}

/-- Spatial output dimension `⌊(m - p) / s⌋ + 1` of a 1D convolution or pooling window of size `p`
and stride `s` on an input of length `m`. -/
def convOutDim (m p s : ℕ) : ℕ := (m - p) / s + 1

/-- Definitional unfolding of `convOutDim`. -/
@[simp]
theorem convOutDim_eq (m p s : ℕ) : convOutDim m p s = (m - p) / s + 1 := by rfl

/-- The output spatial dimension `convOutDim m p s` is always strictly positive. -/
theorem convOutDim_pos (m p s : ℕ) : 0 < convOutDim m p s := by
  rw [convOutDim_eq]; exact Nat.succ_pos _

/-- Index safety for strided sliding windows: whenever `i < convOutDim m p s`, `u < p`, `p ≤ m`,
and `0 < s`, the shifted input coordinate `i * s + u` lies strictly below `m`. -/
theorem convOutDim_mul_add_lt {i u : ℕ} (hi : i < convOutDim m p s) (hu : u < p)
    (hm : p ≤ m) (hs : 0 < s) : i * s + u < m := by
  rw [convOutDim_eq] at hi
  have hmul : i * s ≤ m - p := (Nat.le_div_iff_mul_le hs).mp (Nat.lt_succ_iff.mp hi)
  omega

/-- Agreement between natural-number division in `convOutDim m p s` and the real floor formula
`⌊((m : ℝ) - p) / s⌋ + 1` when `p ≤ m` and `0 < s`. -/
theorem convOutDim_eq_floor_add_one (hm : p ≤ m) (hs : 0 < s) :
    (convOutDim m p s : ℤ) = ⌊((m : ℝ) - (p : ℝ)) / (s : ℝ)⌋ + 1 := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hq : ⌊((m : ℝ) - (p : ℝ)) / (s : ℝ)⌋ = (((m - p) / s : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, ← Nat.cast_sub hm]
    have hdiv_le : ((m - p) / s) * s ≤ m - p := Nat.div_mul_le_self (m - p) s
    have hlt_div : m - p < ((m - p) / s + 1) * s := by
      calc m - p = s * ((m - p) / s) + (m - p) % s := (Nat.div_add_mod (m - p) s).symm
        _ < s * ((m - p) / s) + s := Nat.add_lt_add_left (Nat.mod_lt (m - p) hs) _
        _ = ((m - p) / s + 1) * s := by ring
    exact ⟨(le_div_iff₀ hsR).mpr (by exact_mod_cast hdiv_le),
      (div_lt_iff₀ hsR).mpr (by exact_mod_cast hlt_div)⟩
  rw [convOutDim_eq, hq]; push_cast; ring

/-- Multi-channel two-dimensional discrete convolution (cross-correlation) of an input tensor
`I : Fin C_in → Fin m → Fin n → ℝ` by a filter tensor `K : Fin C_out → Fin C_in → Fin p → Fin p → ℝ`
with stride `s > 0`. -/
def conv2d (I : Fin C_in → Fin m → Fin n → ℝ)
    (K : Fin C_out → Fin C_in → Fin p → Fin p → ℝ) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    Fin C_out → Fin (convOutDim m p s) → Fin (convOutDim n p s) → ℝ :=
  fun d i j ↦ ∑ c : Fin C_in, ∑ u : Fin p, ∑ v : Fin p,
    I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
      ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩ * K d c u v

/-- Unapplied definitional equation for `conv2d`. -/
theorem conv2d_def (I : Fin C_in → Fin m → Fin n → ℝ)
    (K : Fin C_out → Fin C_in → Fin p → Fin p → ℝ) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    conv2d I K hm hn hs = fun d i j ↦ ∑ c : Fin C_in, ∑ u : Fin p, ∑ v : Fin p,
      I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
        ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩ * K d c u v := by rfl

/-- Pointwise evaluation formula for `conv2d`. -/
@[simp]
theorem conv2d_apply (I : Fin C_in → Fin m → Fin n → ℝ)
    (K : Fin C_out → Fin C_in → Fin p → Fin p → ℝ) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s)
    (d : Fin C_out) (i : Fin (convOutDim m p s)) (j : Fin (convOutDim n p s)) :
    conv2d I K hm hn hs d i j = ∑ c : Fin C_in, ∑ u : Fin p, ∑ v : Fin p,
      I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
        ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩ * K d c u v := by rfl

/-- `conv2d` with a fixed kernel `K` packaged as an `ℝ`-linear map in the input tensor `I`. -/
def conv2dLinearMap (K : Fin C_out → Fin C_in → Fin p → Fin p → ℝ)
    (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    (Fin C_in → Fin m → Fin n → ℝ) →ₗ[ℝ]
      (Fin C_out → Fin (convOutDim m p s) → Fin (convOutDim n p s) → ℝ) where
  toFun I := conv2d I K hm hn hs
  map_add' I₁ I₂ := by
    ext d i j; simp only [conv2d_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r I := by
    ext d i j
    simp only [conv2d_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

/-- Evaluation of `conv2dLinearMap` at an input tensor `I`. -/
@[simp]
theorem conv2dLinearMap_apply (K : Fin C_out → Fin C_in → Fin p → Fin p → ℝ)
    (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) (I : Fin C_in → Fin m → Fin n → ℝ) :
    conv2dLinearMap K hm hn hs I = conv2d I K hm hn hs := by rfl

/-- `conv2d` with a fixed input tensor `I` packaged as an `ℝ`-linear map in the kernel `K`. -/
def conv2dKernelLinearMap (I : Fin C_in → Fin m → Fin n → ℝ)
    (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    (Fin C_out → Fin C_in → Fin p → Fin p → ℝ) →ₗ[ℝ]
      (Fin C_out → Fin (convOutDim m p s) → Fin (convOutDim n p s) → ℝ) where
  toFun K := conv2d I K hm hn hs
  map_add' K₁ K₂ := by
    ext d i j; simp only [conv2d_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r K := by
    ext d i j
    simp only [conv2d_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun u _ ↦
      Finset.sum_congr rfl fun v _ ↦ by ring

/-- Evaluation of `conv2dKernelLinearMap` at a kernel tensor `K`. -/
@[simp]
theorem conv2dKernelLinearMap_apply (I : Fin C_in → Fin m → Fin n → ℝ)
    (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) (K : Fin C_out → Fin C_in → Fin p → Fin p → ℝ) :
    conv2dKernelLinearMap I hm hn hs K = conv2d I K hm hn hs := by rfl

/-- Number of learnable parameters (weights plus one bias per output channel) in a 2D convolutional
layer with `C_in` input channels, `C_out` output channels, and `p × p` filters. -/
def convParamCount (C_in C_out p : ℕ) : ℕ := C_out * C_in * p ^ 2 + C_out

/-- Definitional formula for `convParamCount`. -/
@[simp]
theorem convParamCount_eq (C_in C_out p : ℕ) :
    convParamCount C_in C_out p = C_out * C_in * p ^ 2 + C_out := by rfl

/-- Parameter economy of a single-channel `p × p` filter (`p ≤ 7`) compared to a single dense
neuron on a `224 × 224` grayscale image: `convParamCount 1 1 7 = 50 < 50177 = 224 * 224 + 1`. -/
theorem convParamCount_imagenet_lt_dense :
    convParamCount 1 1 7 = 50 ∧ 224 * 224 + 1 = 50177 ∧
      convParamCount 1 1 7 < 224 * 224 + 1 ∧
      ∀ p : ℕ, p ≤ 7 → convParamCount 1 1 p ≤ 50 ∧ convParamCount 1 1 p < 224 * 224 + 1 := by
  refine ⟨by decide, by decide, by decide, fun p hp ↦ ?_⟩
  rw [convParamCount_eq]
  have hp2 : p ^ 2 ≤ 49 := by nlinarith
  omega

end Convolution

/-! ### Zero Padding, Pooling, Batch Normalization, and Flattening -/

section Layers

variable {C_in m n p s : ℕ}

/-- Two-dimensional symmetric zero-padding of border width `d` embedding an input tensor
`I : Fin C_in → Fin m → Fin n → ℝ` into `Fin C_in → Fin (m + 2 * d) → Fin (n + 2 * d) → ℝ`. -/
def zeroPad2d (d : ℕ) (I : Fin C_in → Fin m → Fin n → ℝ) :
    Fin C_in → Fin (m + 2 * d) → Fin (n + 2 * d) → ℝ :=
  fun c i j ↦
    if h : (d ≤ i.1 ∧ i.1 < m + d) ∧ (d ≤ j.1 ∧ j.1 < n + d) then
      I c ⟨i.1 - d, by omega⟩ ⟨j.1 - d, by omega⟩
    else 0

/-- Unapplied definitional equation for `zeroPad2d`. -/
theorem zeroPad2d_def (d : ℕ) (I : Fin C_in → Fin m → Fin n → ℝ) :
    zeroPad2d d I = fun c i j ↦
      if h : (d ≤ i.1 ∧ i.1 < m + d) ∧ (d ≤ j.1 ∧ j.1 < n + d) then
        I c ⟨i.1 - d, by omega⟩ ⟨j.1 - d, by omega⟩
      else 0 := by rfl

/-- Pointwise evaluation formula for `zeroPad2d`. -/
@[simp]
theorem zeroPad2d_apply (d : ℕ) (I : Fin C_in → Fin m → Fin n → ℝ)
    (c : Fin C_in) (i : Fin (m + 2 * d)) (j : Fin (n + 2 * d)) :
    zeroPad2d d I c i j =
      if h : (d ≤ i.1 ∧ i.1 < m + d) ∧ (d ≤ j.1 ∧ j.1 < n + d) then
        I c ⟨i.1 - d, by omega⟩ ⟨j.1 - d, by omega⟩
      else 0 := by rfl

/-- On interior shifted coordinates `(u + d, v + d)`, `zeroPad2d d I` recovers `I c u v`. -/
theorem zeroPad2d_shift (d : ℕ) (I : Fin C_in → Fin m → Fin n → ℝ)
    (c : Fin C_in) (u : Fin m) (v : Fin n) :
    zeroPad2d d I c ⟨u.1 + d, by omega⟩ ⟨v.1 + d, by omega⟩ = I c u v := by
  simp

/-- Outside the interior box `[d, m + d) × [d, n + d)`, `zeroPad2d d I` evaluates to `0`. -/
theorem zeroPad2d_eq_zero_of_not_interior (d : ℕ) (I : Fin C_in → Fin m → Fin n → ℝ)
    (c : Fin C_in) (i : Fin (m + 2 * d)) (j : Fin (n + 2 * d))
    (hout : ¬ ((d ≤ i.1 ∧ i.1 < m + d) ∧ (d ≤ j.1 ∧ j.1 < n + d))) :
    zeroPad2d d I c i j = 0 := by
  simp [zeroPad2d_apply, hout]

/-- Zero-padding of width `d` is an `ℝ`-linear embedding of tensors. -/
def zeroPad2dLinearMap (d : ℕ) :
    (Fin C_in → Fin m → Fin n → ℝ) →ₗ[ℝ]
      (Fin C_in → Fin (m + 2 * d) → Fin (n + 2 * d) → ℝ) where
  toFun := zeroPad2d d
  map_add' I₁ I₂ := by ext c i j; simp only [zeroPad2d_apply, Pi.add_apply]; split_ifs <;> simp
  map_smul' r I := by
    ext c i j; simp only [zeroPad2d_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Evaluation of `zeroPad2dLinearMap` at an input tensor `I`. -/
@[simp]
theorem zeroPad2dLinearMap_apply (d : ℕ) (I : Fin C_in → Fin m → Fin n → ℝ) :
    zeroPad2dLinearMap d I = zeroPad2d d I := by rfl

/-- Two-dimensional channelwise max pooling with nonempty window size `p > 0` and stride `s > 0`. -/
noncomputable def maxPool2d (I : Fin C_in → Fin m → Fin n → ℝ)
    (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    Fin C_in → Fin (convOutDim m p s) → Fin (convOutDim n p s) → ℝ :=
  fun c i j ↦
    Finset.univ.sup' ⟨(⟨0, hp⟩, ⟨0, hp⟩), Finset.mem_univ _⟩ fun uv : Fin p × Fin p ↦
      I c ⟨i.1 * s + uv.1.1, convOutDim_mul_add_lt i.2 uv.1.2 hm hs⟩
        ⟨j.1 * s + uv.2.1, convOutDim_mul_add_lt j.2 uv.2.2 hn hs⟩

/-- Unapplied definitional equation for `maxPool2d`. -/
theorem maxPool2d_def (I : Fin C_in → Fin m → Fin n → ℝ)
    (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    maxPool2d I hp hm hn hs = fun c i j ↦
      Finset.univ.sup' ⟨(⟨0, hp⟩, ⟨0, hp⟩), Finset.mem_univ _⟩ fun uv : Fin p × Fin p ↦
        I c ⟨i.1 * s + uv.1.1, convOutDim_mul_add_lt i.2 uv.1.2 hm hs⟩
          ⟨j.1 * s + uv.2.1, convOutDim_mul_add_lt j.2 uv.2.2 hn hs⟩ := by rfl

/-- Pointwise evaluation formula for `maxPool2d`. -/
@[simp]
theorem maxPool2d_apply (I : Fin C_in → Fin m → Fin n → ℝ)
    (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s)
    (c : Fin C_in) (i : Fin (convOutDim m p s)) (j : Fin (convOutDim n p s)) :
    maxPool2d I hp hm hn hs c i j =
      Finset.univ.sup' ⟨(⟨0, hp⟩, ⟨0, hp⟩), Finset.mem_univ _⟩ fun uv : Fin p × Fin p ↦
        I c ⟨i.1 * s + uv.1.1, convOutDim_mul_add_lt i.2 uv.1.2 hm hs⟩
          ⟨j.1 * s + uv.2.1, convOutDim_mul_add_lt j.2 uv.2.2 hn hs⟩ := by rfl

/-- Every entry inside the `(i, j)` pooling window is bounded above by `maxPool2d`. -/
theorem le_maxPool2d (I : Fin C_in → Fin m → Fin n → ℝ)
    (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s)
    (c : Fin C_in) (i : Fin (convOutDim m p s)) (j : Fin (convOutDim n p s)) (u v : Fin p) :
    I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
      ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩ ≤
      maxPool2d I hp hm hn hs c i j := by
  rw [maxPool2d_apply]
  exact Finset.le_sup'
    (fun uv : Fin p × Fin p ↦
      I c ⟨i.1 * s + uv.1.1, convOutDim_mul_add_lt i.2 uv.1.2 hm hs⟩
        ⟨j.1 * s + uv.2.1, convOutDim_mul_add_lt j.2 uv.2.2 hn hs⟩)
    (Finset.mem_univ (u, v))

/-- Pointwise monotonicity of `maxPool2d`: if `I₁ ≤ I₂` entrywise, then
`maxPool2d I₁ ≤ maxPool2d I₂`. -/
theorem maxPool2d_mono {I₁ I₂ : Fin C_in → Fin m → Fin n → ℝ}
    (hI : ∀ c x y, I₁ c x y ≤ I₂ c x y) (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s)
    (c : Fin C_in) (i : Fin (convOutDim m p s)) (j : Fin (convOutDim n p s)) :
    maxPool2d I₁ hp hm hn hs c i j ≤ maxPool2d I₂ hp hm hn hs c i j := by
  rw [maxPool2d_apply]
  exact Finset.sup'_le _ _ fun uv _ ↦ (hI c _ _).trans (le_maxPool2d I₂ hp hm hn hs c i j uv.1 uv.2)

/-- Two-dimensional channelwise average pooling with window size `p` and stride `s > 0`. -/
noncomputable def avgPool2d (I : Fin C_in → Fin m → Fin n → ℝ)
    (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    Fin C_in → Fin (convOutDim m p s) → Fin (convOutDim n p s) → ℝ :=
  fun c i j ↦ ((p : ℝ) ^ 2)⁻¹ * ∑ u : Fin p, ∑ v : Fin p,
    I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
      ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩

/-- Unapplied definitional equation for `avgPool2d`. -/
theorem avgPool2d_def (I : Fin C_in → Fin m → Fin n → ℝ)
    (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    avgPool2d I hm hn hs = fun c i j ↦ ((p : ℝ) ^ 2)⁻¹ * ∑ u : Fin p, ∑ v : Fin p,
      I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
        ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩ := by rfl

/-- Pointwise evaluation formula for `avgPool2d`. -/
@[simp]
theorem avgPool2d_apply (I : Fin C_in → Fin m → Fin n → ℝ)
    (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s)
    (c : Fin C_in) (i : Fin (convOutDim m p s)) (j : Fin (convOutDim n p s)) :
    avgPool2d I hm hn hs c i j = ((p : ℝ) ^ 2)⁻¹ * ∑ u : Fin p, ∑ v : Fin p,
      I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
        ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩ := by rfl

/-- Average pooling packaged as an `ℝ`-linear map on multi-channel 2D tensors. -/
noncomputable def avgPool2dLinearMap (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s) :
    (Fin C_in → Fin m → Fin n → ℝ) →ₗ[ℝ]
      (Fin C_in → Fin (convOutDim m p s) → Fin (convOutDim n p s) → ℝ) where
  toFun I := avgPool2d I hm hn hs
  map_add' I₁ I₂ := by
    ext c i j; simp only [avgPool2d_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' r I := by
    ext c i j
    simp only [avgPool2d_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Evaluation of `avgPool2dLinearMap` at an input tensor `I`. -/
@[simp]
theorem avgPool2dLinearMap_apply (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s)
    (I : Fin C_in → Fin m → Fin n → ℝ) :
    avgPool2dLinearMap hm hn hs I = avgPool2d I hm hn hs := by rfl

/-- Average pooling never exceeds max pooling on any nonempty `p × p` window (`0 < p`). -/
theorem avgPool2d_le_maxPool2d (I : Fin C_in → Fin m → Fin n → ℝ)
    (hp : 0 < p) (hm : p ≤ m) (hn : p ≤ n) (hs : 0 < s)
    (c : Fin C_in) (i : Fin (convOutDim m p s)) (j : Fin (convOutDim n p s)) :
    avgPool2d I hm hn hs c i j ≤ maxPool2d I hp hm hn hs c i j := by
  rw [avgPool2d_apply]
  have hpR : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  have hsum : (∑ u : Fin p, ∑ v : Fin p,
      I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
        ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩) ≤
      (p : ℝ) ^ 2 * maxPool2d I hp hm hn hs c i j := by
    calc (∑ u : Fin p, ∑ v : Fin p,
          I c ⟨i.1 * s + u.1, convOutDim_mul_add_lt i.2 u.2 hm hs⟩
            ⟨j.1 * s + v.1, convOutDim_mul_add_lt j.2 v.2 hn hs⟩)
        ≤ ∑ _u : Fin p, ∑ _v : Fin p, maxPool2d I hp hm hn hs c i j :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
            le_maxPool2d I hp hm hn hs c i j u v
      _ = (p : ℝ) ^ 2 * maxPool2d I hp hm hn hs c i j := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpR.le)).trans_eq
    (inv_mul_cancel_left₀ hpR.ne' _)

/-- Standardized intermediate representation `x̂_i = (x_i - μ_B) / √(σ_B^2 + ε)` in batch
normalization (`γ = 1, β = 0`). -/
noncomputable def batchNormNormalized {N : ℕ} (x : Fin N → ℝ) (ε : ℝ) : Fin N → ℝ :=
  fun i ↦ (x i - featureMean x) / Real.sqrt (featureVariance x + ε)

/-- Pointwise evaluation formula for `batchNormNormalized`. -/
@[simp]
theorem batchNormNormalized_apply {N : ℕ} (x : Fin N → ℝ) (ε : ℝ) (i : Fin N) :
    batchNormNormalized x ε i =
      (x i - featureMean x) / Real.sqrt (featureVariance x + ε) := by rfl

/-- Batch normalization map `y_i = γ * ((x_i - μ_B) / √(σ_B^2 + ε)) + β` on a batch `x : Fin N → ℝ`
with numerical stability parameter `ε`, scale `γ`, and shift `β`. -/
noncomputable def batchNorm {N : ℕ} (x : Fin N → ℝ) (ε γ β : ℝ) : Fin N → ℝ :=
  fun i ↦ γ * ((x i - featureMean x) / Real.sqrt (featureVariance x + ε)) + β

/-- Unapplied definitional equation for `batchNorm`. -/
theorem batchNorm_def {N : ℕ} (x : Fin N → ℝ) (ε γ β : ℝ) :
    batchNorm x ε γ β =
      fun i ↦ γ * ((x i - featureMean x) / Real.sqrt (featureVariance x + ε)) + β := by rfl

/-- Pointwise evaluation formula for `batchNorm`. -/
@[simp]
theorem batchNorm_apply {N : ℕ} (x : Fin N → ℝ) (ε γ β : ℝ) (i : Fin N) :
    batchNorm x ε γ β i =
      γ * ((x i - featureMean x) / Real.sqrt (featureVariance x + ε)) + β := by rfl

/-- With unit scale `γ = 1` and zero shift `β = 0`, `batchNorm` coincides with
`batchNormNormalized`. -/
@[simp]
theorem batchNorm_one_zero {N : ℕ} (x : Fin N → ℝ) (ε : ℝ) :
    batchNorm x ε 1 0 = batchNormNormalized x ε := by ext i; simp

private lemma featureVariance_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ featureVariance x := by
  rw [featureVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Nat.cast_nonneg N)

/-- For any nonempty batch (`0 < N`), the normalized batch `batchNormNormalized x ε` has empirical
mean `0`. -/
theorem featureMean_batchNormNormalized {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (ε : ℝ) :
    featureMean (batchNormNormalized x ε) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [featureMean_def]
  simp only [batchNormNormalized_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [featureMean_def, mul_div_cancel₀ _ hNne, sub_self, zero_div, zero_div]

/-- For any nonempty batch (`0 < N`) and `0 < ε`, the empirical variance of
`batchNormNormalized x ε` equals `featureVariance x / (featureVariance x + ε)` and is strictly
less than `1`. -/
theorem featureVariance_batchNormNormalized {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    featureVariance (batchNormNormalized x ε) =
      featureVariance x / (featureVariance x + ε) ∧
      featureVariance (batchNormNormalized x ε) < 1 := by
  have hvar_nonneg : 0 ≤ featureVariance x := featureVariance_nonneg x
  have hden_pos : 0 < featureVariance x + ε := by linarith
  have hsq : Real.sqrt (featureVariance x + ε) ^ 2 = featureVariance x + ε :=
    Real.sq_sqrt hden_pos.le
  have heq : featureVariance (batchNormNormalized x ε) =
      featureVariance x / (featureVariance x + ε) := by
    rw [featureVariance_def, featureMean_batchNormNormalized hN x ε]
    simp only [sub_zero, batchNormNormalized_apply, div_pow, ← Finset.sum_div]
    rw [div_right_comm, ← featureVariance_def, hsq]
  exact ⟨heq, by rw [heq, div_lt_one hden_pos]; linarith⟩

/-- For any nonempty batch (`0 < N`), `batchNorm x ε γ β` has empirical mean `β`. -/
theorem featureMean_batchNorm {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) (ε γ β : ℝ) :
    featureMean (batchNorm x ε γ β) = β := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrewrite : batchNorm x ε γ β = fun i ↦ γ * batchNormNormalized x ε i + β := by
    ext i; simp [batchNorm_apply, batchNormNormalized_apply]
  rw [hrewrite, featureMean_def]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have h0 := featureMean_batchNormNormalized hN x ε
  rw [featureMean_def] at h0
  have hsum0 : ∑ i : Fin N, batchNormNormalized x ε i = 0 :=
    (div_eq_zero_iff.mp h0).resolve_right hNne
  rw [hsum0, mul_zero, zero_add, mul_div_cancel_left₀ β hNne]

/-- The `ℝ`-linear isomorphism flattening a three-dimensional feature map tensor
`Fin C → Fin H → Fin W → ℝ` into a vector indexed by `Fin C × Fin H × Fin W`. -/
def flattenEquiv (C H W : ℕ) :
    (Fin C → Fin H → Fin W → ℝ) ≃ₗ[ℝ] (Fin C × Fin H × Fin W → ℝ) where
  toFun T p := T p.1 p.2.1 p.2.2
  invFun v c h w := v (c, h, w)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `flattenEquiv` on a 3D tensor `T` and triple `(c, h, w)`. -/
@[simp]
theorem flattenEquiv_apply (C H W : ℕ) (T : Fin C → Fin H → Fin W → ℝ)
    (p : Fin C × Fin H × Fin W) : flattenEquiv C H W T p = T p.1 p.2.1 p.2.2 := by rfl

/-- Evaluation of `(flattenEquiv C H W).symm` on a flattened vector `v`. -/
@[simp]
theorem flattenEquiv_symm_apply (C H W : ℕ) (v : Fin C × Fin H × Fin W → ℝ)
    (c : Fin C) (h : Fin H) (w : Fin W) :
    (flattenEquiv C H W).symm v c h w = v (c, h, w) := by rfl

end Layers

/-! ### Simple Recurrent Neural Network and BPTT Jacobian Product -/

section SimpleRNN

variable {d_x d_h d_y : ℕ}

/-- Learnable parameters `(W_{xh}, W_{hh}, W_{hy}, b_h, b_y)` of a simple recurrent neural network
with input dimension `d_x`, hidden state dimension `d_h`, and output dimension `d_y`. -/
structure SimpleRnnParams (d_x d_h d_y : ℕ) where
  /-- Input-to-hidden weight matrix `W_{xh} ∈ M_{d_h × d_x}(ℝ)`. -/
  W_xh : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Hidden-to-hidden recurrent weight matrix `W_{hh} ∈ M_{d_h × d_h}(ℝ)`. -/
  W_hh : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Hidden-to-output weight matrix `W_{hy} ∈ M_{d_y × d_h}(ℝ)`. -/
  W_hy : Matrix (Fin d_y) (Fin d_h) ℝ
  /-- Hidden-state bias vector `b_h ∈ ℝ^{d_h}`. -/
  b_h : Fin d_h → ℝ
  /-- Output bias vector `b_y ∈ ℝ^{d_y}`. -/
  b_y : Fin d_y → ℝ

/-- Single-step pre-activation `W_{xh} x_t + W_{hh} h_{t-1} + b_h` of a simple RNN. -/
def rnnStepPreAct (P : SimpleRnnParams d_x d_h d_y)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  P.W_xh.mulVec x_t + P.W_hh.mulVec h_prev + P.b_h

/-- Coordinatewise evaluation of `rnnStepPreAct`. -/
@[simp]
theorem rnnStepPreAct_apply (P : SimpleRnnParams d_x d_h d_y)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    rnnStepPreAct P x_t h_prev r =
      (P.W_xh.mulVec x_t) r + (P.W_hh.mulVec h_prev) r + P.b_h r := by rfl

/-- Single-step hidden state transition `h_t = σ(W_{xh} x_t + W_{hh} h_{t-1} + b_h)`. -/
def rnnStep (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ σ (rnnStepPreAct P x_t h_prev r)

/-- Coordinatewise evaluation of `rnnStep`. -/
@[simp]
theorem rnnStep_apply (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    rnnStep σ P x_t h_prev r = σ (rnnStepPreAct P x_t h_prev r) := by rfl

/-- Recursive hidden-state trajectory `h_t` of a simple RNN initialized at `h_{-1} = 0`, so that
`h_0 = σ(W_{xh} x_0 + W_{hh} 0 + b_h)` and `h_{t+1} = σ(W_{xh} x_{t+1} + W_{hh} h_t + b_h)`. -/
def rnnHiddenState (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) : ℕ → Fin d_h → ℝ
  | 0 => rnnStep σ P (x 0) 0
  | t + 1 => rnnStep σ P (x (t + 1)) (rnnHiddenState σ P x t)

/-- Initial hidden state `h_0` of `rnnHiddenState` from `h_{-1} = 0`. -/
@[simp]
theorem rnnHiddenState_zero (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y) (x : ℕ → Fin d_x → ℝ) :
    rnnHiddenState σ P x 0 = rnnStep σ P (x 0) 0 := by rfl

/-- Recursive step `h_{t+1}` of `rnnHiddenState`. -/
@[simp]
theorem rnnHiddenState_succ (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) :
    rnnHiddenState σ P x (t + 1) = rnnStep σ P (x (t + 1)) (rnnHiddenState σ P x t) := by rfl

/-- Pre-activation trajectory `a_t = W_{xh} x_t + W_{hh} h_{t-1} + b_h` (with `h_{-1} = 0` at
`t = 0`). -/
def rnnPreAct (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) : ℕ → Fin d_h → ℝ
  | 0 => rnnStepPreAct P (x 0) 0
  | t + 1 => rnnStepPreAct P (x (t + 1)) (rnnHiddenState σ P x t)

/-- Initial pre-activation `a_0` of `rnnPreAct`. -/
@[simp]
theorem rnnPreAct_zero (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y) (x : ℕ → Fin d_x → ℝ) :
    rnnPreAct σ P x 0 = rnnStepPreAct P (x 0) 0 := by rfl

/-- Recursive pre-activation `a_{t+1} = W_{xh} x_{t+1} + W_{hh} h_t + b_h`. -/
@[simp]
theorem rnnPreAct_succ (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) :
    rnnPreAct σ P x (t + 1) = rnnStepPreAct P (x (t + 1)) (rnnHiddenState σ P x t) := by rfl

/-- Every hidden state `h_t` equals `σ` applied entrywise to `a_t = rnnPreAct σ P x t`. -/
theorem rnnHiddenState_eq_map_rnnPreAct (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) :
    rnnHiddenState σ P x t = fun r ↦ σ (rnnPreAct σ P x t r) := by cases t <;> rfl

/-- Output sequence `y_t = ϕ(W_{hy} h_t + b_y)` of a simple RNN. -/
def rnnOutput (σ ϕ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) : Fin d_y → ℝ :=
  fun r ↦ ϕ ((P.W_hy.mulVec (rnnHiddenState σ P x t) + P.b_y) r)

/-- Unapplied definitional equation for `rnnOutput`. -/
theorem rnnOutput_def (σ ϕ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) :
    rnnOutput σ ϕ P x t =
      fun r ↦ ϕ ((P.W_hy.mulVec (rnnHiddenState σ P x t) + P.b_y) r) := by rfl

/-- Coordinatewise evaluation of `rnnOutput`. -/
@[simp]
theorem rnnOutput_apply (σ ϕ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) (r : Fin d_y) :
    rnnOutput σ ϕ P x t r =
      ϕ ((P.W_hy.mulVec (rnnHiddenState σ P x t)) r + P.b_y r) := by rfl

/-- Hidden state at step `k` obtained by clamping the hidden state at time `t` to `h` and evolving
forward via `rnnStep σ P` along `x_{t+1}, …, x_k`. -/
def rnnEvolvedHidden (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) (h : Fin d_h → ℝ) : ℕ → Fin d_h → ℝ
  | 0 => h
  | m + 1 => if m < t then h else rnnStep σ P (x (m + 1)) (rnnEvolvedHidden σ P x t h m)

/-- For `k ≤ t`, `rnnEvolvedHidden σ P x t h k` equals the clamped vector `h`. -/
theorem rnnEvolvedHidden_of_le (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) {t k : ℕ} (hk : k ≤ t) (h : Fin d_h → ℝ) :
    rnnEvolvedHidden σ P x t h k = h := by
  cases k with
  | zero => rfl
  | succ m => simp [rnnEvolvedHidden, Nat.lt_of_succ_le hk]

/-- At `k = t`, `rnnEvolvedHidden` evaluates to `h`. -/
@[simp]
theorem rnnEvolvedHidden_self (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (t : ℕ) (h : Fin d_h → ℝ) :
    rnnEvolvedHidden σ P x t h t = h :=
  rnnEvolvedHidden_of_le σ P x le_rfl h

/-- For `t ≤ m`, `rnnEvolvedHidden` advances by one recurrent step from `m` to `m + 1`. -/
theorem rnnEvolvedHidden_succ_of_ge (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) {t m : ℕ} (htm : t ≤ m) (h : Fin d_h → ℝ) :
    rnnEvolvedHidden σ P x t h (m + 1) =
      rnnStep σ P (x (m + 1)) (rnnEvolvedHidden σ P x t h m) := by
  simp [rnnEvolvedHidden, not_lt.mpr htm]

/-- Along the true trajectory `h = rnnHiddenState σ P x t`, `rnnEvolvedHidden` reproduces
`rnnHiddenState σ P x k` for every future step `k ≥ t`. -/
theorem rnnEvolvedHidden_rnnHiddenState (σ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) {t k : ℕ} (htk : t ≤ k) :
    rnnEvolvedHidden σ P x t (rnnHiddenState σ P x t) k = rnnHiddenState σ P x k := by
  induction k with
  | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htk; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le htk with rfl | hlt
    · exact rnnEvolvedHidden_self σ P x (m + 1) _
    · have htm : t ≤ m := Nat.lt_succ_iff.mp hlt
      rw [rnnEvolvedHidden_succ_of_ge σ P x htm, ih htm, rnnHiddenState_succ]

/-- Single-step hidden-to-hidden Jacobian matrix `∂h_j / ∂h_{j-1} = diag(ϕ'(a_j)) * W_{hh}`. -/
def rnnStepJacobian (ϕ' : ℝ → ℝ) (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ)
    (a : Fin d_h → ℝ) : Matrix (Fin d_h) (Fin d_h) ℝ :=
  Matrix.diagonal (fun r ↦ ϕ' (a r)) * W_hh

/-- Unapplied definitional equation for `rnnStepJacobian`. -/
theorem rnnStepJacobian_def (ϕ' : ℝ → ℝ) (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ) (a : Fin d_h → ℝ) :
    rnnStepJacobian ϕ' W_hh a = Matrix.diagonal (fun r ↦ ϕ' (a r)) * W_hh := by rfl

/-- Entrywise evaluation of `rnnStepJacobian`: entry `(r, s)` equals `ϕ'(a r) * W_{hh} r s`. -/
@[simp]
theorem rnnStepJacobian_apply (ϕ' : ℝ → ℝ) (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ)
    (a : Fin d_h → ℝ) (r s : Fin d_h) :
    rnnStepJacobian ϕ' W_hh a r s = ϕ' (a r) * W_hh r s := by
  rw [rnnStepJacobian_def, Matrix.diagonal_mul]

/-- Right-to-left ordered BPTT Jacobian product
`∂h_k / ∂h_t = (diag(ϕ'(a_k)) W_{hh}) ⋯ (diag(ϕ'(a_{t+1})) W_{hh})` for `t ≤ k`. -/
def rnnJacobianProd (ϕ' : ℝ → ℝ) (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ)
    (a : ℕ → Fin d_h → ℝ) (t : ℕ) : ℕ → Matrix (Fin d_h) (Fin d_h) ℝ
  | 0 => 1
  | m + 1 =>
      if m < t then 1 else rnnStepJacobian ϕ' W_hh (a (m + 1)) * rnnJacobianProd ϕ' W_hh a t m

/-- For `k ≤ t`, `rnnJacobianProd` is the identity matrix `1`. -/
theorem rnnJacobianProd_of_le (ϕ' : ℝ → ℝ) (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ)
    (a : ℕ → Fin d_h → ℝ) {t k : ℕ} (hk : k ≤ t) :
    rnnJacobianProd ϕ' W_hh a t k = 1 := by
  cases k with
  | zero => rfl
  | succ m => simp [rnnJacobianProd, Nat.lt_of_succ_le hk]

/-- At `k = t`, `rnnJacobianProd` equals the identity matrix `1`. -/
@[simp]
theorem rnnJacobianProd_self (ϕ' : ℝ → ℝ) (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ)
    (a : ℕ → Fin d_h → ℝ) (t : ℕ) :
    rnnJacobianProd ϕ' W_hh a t t = 1 :=
  rnnJacobianProd_of_le ϕ' W_hh a le_rfl

/-- For `t ≤ m`, `rnnJacobianProd` left-multiplies by `rnnStepJacobian ϕ' W_hh (a (m + 1))`. -/
theorem rnnJacobianProd_succ_of_ge (ϕ' : ℝ → ℝ) (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ)
    (a : ℕ → Fin d_h → ℝ) {t m : ℕ} (htm : t ≤ m) :
    rnnJacobianProd ϕ' W_hh a t (m + 1) =
      rnnStepJacobian ϕ' W_hh (a (m + 1)) * rnnJacobianProd ϕ' W_hh a t m := by
  simp [rnnJacobianProd, not_lt.mpr htm]

/-- Continuous linear map on `Fin d_h → ℝ` associated to matrix-vector multiplication by `M`. -/
noncomputable def matrixMulVecCLM (M : Matrix (Fin d_h) (Fin d_h) ℝ) :
    (Fin d_h → ℝ) →L[ℝ] (Fin d_h → ℝ) :=
  (Matrix.mulVecLin M).toContinuousLinearMap

/-- Evaluation of `matrixMulVecCLM M` on a vector `v` equals `M.mulVec v`. -/
@[simp]
theorem matrixMulVecCLM_apply (M : Matrix (Fin d_h) (Fin d_h) ℝ) (v : Fin d_h → ℝ) :
    matrixMulVecCLM M v = M.mulVec v := by rfl

private lemma matrixMulVecCLM_one (d_h : ℕ) :
    matrixMulVecCLM (1 : Matrix (Fin d_h) (Fin d_h) ℝ) =
      ContinuousLinearMap.id ℝ (Fin d_h → ℝ) := by
  ext v r; simp [matrixMulVecCLM_apply]

private lemma matrixMulVecCLM_mul (M₁ M₂ : Matrix (Fin d_h) (Fin d_h) ℝ) :
    (matrixMulVecCLM M₁).comp (matrixMulVecCLM M₂) = matrixMulVecCLM (M₁ * M₂) := by
  ext v r; simp [matrixMulVecCLM_apply, Matrix.mulVec_mulVec]

/-- Single-step Fréchet derivative of `rnnStep`: if `ϕ` has derivative `ϕ'` everywhere, then
`h_{j-1} ↦ rnnStep ϕ P x_j h_{j-1}` has Fréchet derivative
`matrixMulVecCLM (rnnStepJacobian ϕ' P.W_hh (rnnStepPreAct P x_j h_prev))` at `h_prev`. -/
theorem hasFDerivAt_rnnStep {ϕ ϕ' : ℝ → ℝ} (hϕ : ∀ z : ℝ, HasDerivAt ϕ (ϕ' z) z)
    (P : SimpleRnnParams d_x d_h d_y) (x_j : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) :
    HasFDerivAt (rnnStep ϕ P x_j)
      (matrixMulVecCLM (rnnStepJacobian ϕ' P.W_hh (rnnStepPreAct P x_j h_prev))) h_prev := by
  rw [hasFDerivAt_pi']
  intro r
  let rowCLM : (Fin d_h → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj r).comp (matrixMulVecCLM P.W_hh)
  have hpre : HasFDerivAt (fun h : Fin d_h → ℝ ↦ rnnStepPreAct P x_j h r) rowCLM h_prev := by
    have hfun : (fun h : Fin d_h → ℝ ↦ rnnStepPreAct P x_j h r) =
        fun h ↦ (P.W_hh.mulVec h) r + ((P.W_xh.mulVec x_j) r + P.b_h r) := by
      funext h; simp only [rnnStepPreAct_apply]; ring
    rw [hfun]; exact rowCLM.hasFDerivAt.add_const _
  have hfn : (fun h : Fin d_h → ℝ ↦ rnnStep ϕ P x_j h r) =
      ϕ ∘ fun h : Fin d_h → ℝ ↦ rnnStepPreAct P x_j h r := by
    funext h; exact rnnStep_apply ϕ P x_j h r
  rw [hfn]
  convert (hϕ (rnnStepPreAct P x_j h_prev r)).comp_hasFDerivAt h_prev hpre using 1
  ext v
  simp [rowCLM, rnnStepJacobian_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]

/-- Exact BPTT Jacobian product theorem: for any `t ≤ k` and differentiable activation `ϕ` with
derivative `ϕ'`, the Fréchet derivative of `h ↦ rnnEvolvedHidden ϕ P x t h k` at the true hidden
state `h_t = rnnHiddenState ϕ P x t` is multiplication by
`rnnJacobianProd ϕ' P.W_hh (rnnPreAct ϕ P x) t k`. -/
theorem hasFDerivAt_rnnEvolvedHidden {ϕ ϕ' : ℝ → ℝ} (hϕ : ∀ z : ℝ, HasDerivAt ϕ (ϕ' z) z)
    (P : SimpleRnnParams d_x d_h d_y) (x : ℕ → Fin d_x → ℝ) {t k : ℕ} (htk : t ≤ k) :
    HasFDerivAt (fun h ↦ rnnEvolvedHidden ϕ P x t h k)
      (matrixMulVecCLM (rnnJacobianProd ϕ' P.W_hh (rnnPreAct ϕ P x) t k))
      (rnnHiddenState ϕ P x t) := by
  induction k with
  | zero =>
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htk
    rw [rnnJacobianProd_self, matrixMulVecCLM_one]; exact hasFDerivAt_id _
  | succ m ih =>
    rcases eq_or_lt_of_le htk with rfl | hlt
    · rw [rnnJacobianProd_self, matrixMulVecCLM_one]
      have hfun : (fun h ↦ rnnEvolvedHidden ϕ P x (m + 1) h (m + 1)) = id := by
        funext h; exact rnnEvolvedHidden_self ϕ P x (m + 1) h
      rw [hfun]; exact hasFDerivAt_id _
    · have htm : t ≤ m := Nat.lt_succ_iff.mp hlt
      have hfun : (fun h ↦ rnnEvolvedHidden ϕ P x t h (m + 1)) =
          (rnnStep ϕ P (x (m + 1))) ∘ (fun h ↦ rnnEvolvedHidden ϕ P x t h m) := by
        funext h; exact rnnEvolvedHidden_succ_of_ge ϕ P x htm h
      rw [hfun, rnnJacobianProd_succ_of_ge ϕ' P.W_hh _ htm, ← matrixMulVecCLM_mul]
      have hpre_eq :
          rnnStepPreAct P (x (m + 1)) (rnnEvolvedHidden ϕ P x t (rnnHiddenState ϕ P x t) m) =
            rnnPreAct ϕ P x (m + 1) := by
        rw [rnnEvolvedHidden_rnnHiddenState ϕ P x htm, rnnPreAct_succ]
      have hstep := hasFDerivAt_rnnStep hϕ P (x (m + 1))
        (rnnEvolvedHidden ϕ P x t (rnnHiddenState ϕ P x t) m)
      rw [hpre_eq] at hstep
      exact hstep.comp (rnnHiddenState ϕ P x t) (ih htm)

/-- Future-loss sum `∑_{k = t}^T L_k(h_k(h_t))` of a simple RNN as a function of the hidden state
`h` at step `t`. -/
def rnnFutureLoss (ϕ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (L_step : ℕ → (Fin d_h → ℝ) → ℝ) (t T : ℕ) (h : Fin d_h → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc t T, L_step k (rnnEvolvedHidden ϕ P x t h k)

/-- Definitional equation for `rnnFutureLoss`. -/
theorem rnnFutureLoss_def (ϕ : ℝ → ℝ) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) (L_step : ℕ → (Fin d_h → ℝ) → ℝ) (t T : ℕ) (h : Fin d_h → ℝ) :
    rnnFutureLoss ϕ P x L_step t T h =
      ∑ k ∈ Finset.Icc t T, L_step k (rnnEvolvedHidden ϕ P x t h k) := by rfl

/-- BPTT total-loss chain rule: if each per-step loss `L_k` has Fréchet derivative `dL k` at `h_k`,
then `rnnFutureLoss` has Fréchet derivative `∑_{k = t}^T dL_k ∘ (∂h_k / ∂h_t)` at `h_t`. -/
theorem hasFDerivAt_rnnFutureLoss {ϕ ϕ' : ℝ → ℝ}
    (hϕ : ∀ z : ℝ, HasDerivAt ϕ (ϕ' z) z) (P : SimpleRnnParams d_x d_h d_y)
    (x : ℕ → Fin d_x → ℝ) {L_step : ℕ → (Fin d_h → ℝ) → ℝ}
    {dL : ℕ → (Fin d_h → ℝ) →L[ℝ] ℝ} {t T : ℕ}
    (hL : ∀ k ∈ Finset.Icc t T, HasFDerivAt (L_step k) (dL k) (rnnHiddenState ϕ P x k)) :
    HasFDerivAt (rnnFutureLoss ϕ P x L_step t T)
      (∑ k ∈ Finset.Icc t T,
        (dL k).comp (matrixMulVecCLM (rnnJacobianProd ϕ' P.W_hh (rnnPreAct ϕ P x) t k)))
      (rnnHiddenState ϕ P x t) := by
  have hterm : ∀ k ∈ Finset.Icc t T,
      HasFDerivAt (fun h ↦ L_step k (rnnEvolvedHidden ϕ P x t h k))
        ((dL k).comp (matrixMulVecCLM (rnnJacobianProd ϕ' P.W_hh (rnnPreAct ϕ P x) t k)))
        (rnnHiddenState ϕ P x t) := by
    intro k hk
    have htk : t ≤ k := (Finset.mem_Icc.mp hk).1
    have hLk := hL k hk
    rw [← rnnEvolvedHidden_rnnHiddenState ϕ P x htk] at hLk
    exact hLk.comp (rnnHiddenState ϕ P x t) (hasFDerivAt_rnnEvolvedHidden hϕ P x htk)
  convert HasFDerivAt.sum hterm using 1
  funext h; simp [rnnFutureLoss_def]

section SpectralBounds

open scoped Matrix.Norms.L2Operator

/-- Spectral (`ℓ²`-operator) norm bound for a single RNN Jacobian step: if `|ϕ'(a r)| ≤ γ` for all
coordinates `r` (with `0 ≤ γ`), then `‖diag(ϕ'(a)) * W_{hh}‖ ≤ γ * ‖W_{hh}‖`. -/
theorem rnnStepJacobian_opNorm_le {ϕ' : ℝ → ℝ}
    (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ) (a : Fin d_h → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hbd : ∀ r : Fin d_h, |ϕ' (a r)| ≤ γ) :
    ‖rnnStepJacobian ϕ' W_hh a‖ ≤ γ * ‖W_hh‖ := by
  rw [rnnStepJacobian_def]
  have hdiag : ‖(Matrix.diagonal (fun r ↦ ϕ' (a r)) : Matrix (Fin d_h) (Fin d_h) ℝ)‖ ≤ γ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hγ).mpr fun r ↦ by simpa [Real.norm_eq_abs] using hbd r
  exact (Matrix.l2_opNorm_mul _ W_hh).trans (mul_le_mul_of_nonneg_right hdiag (norm_nonneg W_hh))

/-- Vanishing and exploding gradient mechanism for BPTT Jacobian products:
(1) Under `|ϕ'(a_j r)| ≤ γ` (`0 ≤ γ`) and `γ * ‖W_{hh}‖ ≤ M` (`0 ≤ M`), the spectral norm obeys
`‖rnnJacobianProd ϕ' W_{hh} a t k‖ ≤ M ^ (k - t)` for all `t ≤ k`.
(2) When `M < 1`, `‖rnnJacobianProd ϕ' W_{hh} a t k‖ → 0` exponentially as `k → ∞`.
(3) Conversely, for any `M' > 1` and `d_h > 0`, the linear recurrent dynamics (`ϕ' = 1`,
`W_{hh} = M' • 1`) satisfies `‖rnnJacobianProd (fun _ ↦ 1) (M' • 1) a t k‖ = M' ^ (k - t) → +∞`. -/
theorem rnn_jacobianProd_norm_bound {ϕ' : ℝ → ℝ}
    (W_hh : Matrix (Fin d_h) (Fin d_h) ℝ) (a : ℕ → Fin d_h → ℝ)
    (t : ℕ) {γ M : ℝ} (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hbd : ∀ j : ℕ, t < j → ∀ r : Fin d_h, |ϕ' (a j r)| ≤ γ) (hprod_le : γ * ‖W_hh‖ ≤ M) :
    (∀ k : ℕ, t ≤ k → ‖rnnJacobianProd ϕ' W_hh a t k‖ ≤ M ^ (k - t)) ∧
      (M < 1 → Filter.Tendsto (fun k : ℕ ↦ ‖rnnJacobianProd ϕ' W_hh a t k‖)
        Filter.atTop (nhds 0)) ∧
      (∀ {M' : ℝ}, 1 < M' → 0 < d_h →
        (∀ k : ℕ, t ≤ k →
          ‖rnnJacobianProd (fun _ ↦ (1 : ℝ)) (M' • (1 : Matrix (Fin d_h) (Fin d_h) ℝ)) a t k‖ =
            M' ^ (k - t)) ∧
        Filter.Tendsto
          (fun k : ℕ ↦
            ‖rnnJacobianProd (fun _ ↦ (1 : ℝ)) (M' • (1 : Matrix (Fin d_h) (Fin d_h) ℝ)) a t k‖)
          Filter.atTop Filter.atTop) := by
  have hone_le : ‖(1 : Matrix (Fin d_h) (Fin d_h) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by norm_num
  have hstep_bound : ∀ k : ℕ, t ≤ k → ‖rnnJacobianProd ϕ' W_hh a t k‖ ≤ M ^ (k - t) := by
    intro k htk
    induction k with
    | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htk; simpa using hone_le
    | succ m ih =>
      rcases eq_or_lt_of_le htk with rfl | hlt
      · simpa using hone_le
      · have htm : t ≤ m := Nat.lt_succ_iff.mp hlt
        have hsub : m + 1 - t = (m - t) + 1 := by omega
        rw [rnnJacobianProd_succ_of_ge ϕ' W_hh a htm, hsub, pow_succ']
        have hJ : ‖rnnStepJacobian ϕ' W_hh (a (m + 1))‖ ≤ M :=
          (rnnStepJacobian_opNorm_le W_hh (a (m + 1)) hγ
            (hbd (m + 1) (Nat.lt_succ_of_le htm))).trans hprod_le
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hJ (ih htm) (norm_nonneg _) hM)
  refine ⟨hstep_bound, fun hM1 ↦ ?_, fun {M'} hM' hd_h ↦ ?_⟩
  · have hpow0 : Filter.Tendsto (fun k : ℕ ↦ M ^ (k - t)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hM hM1).comp (Filter.tendsto_sub_atTop_nat t)
    refine squeeze_zero' (Filter.Eventually.of_forall fun k ↦ norm_nonneg _) ?_ hpow0
    filter_upwards [Filter.eventually_ge_atTop t] with k htk
    exact hstep_bound k htk
  · have hone_eq : ‖(1 : Matrix (Fin d_h) (Fin d_h) ℝ)‖ = 1 := by
      refine le_antisymm hone_le ?_
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      simpa using norm_le_pi_norm (fun _ : Fin d_h ↦ (1 : ℝ)) ⟨0, hd_h⟩
    have hprod_eq : ∀ k : ℕ, t ≤ k →
        rnnJacobianProd (fun _ ↦ (1 : ℝ)) (M' • (1 : Matrix (Fin d_h) (Fin d_h) ℝ)) a t k =
          (M' ^ (k - t)) • (1 : Matrix (Fin d_h) (Fin d_h) ℝ) := by
      intro k htk
      induction k with
      | zero => obtain rfl : t = 0 := Nat.eq_zero_of_le_zero htk; simp
      | succ m ih =>
        rcases eq_or_lt_of_le htk with rfl | hlt
        · simp
        · have htm : t ≤ m := Nat.lt_succ_iff.mp hlt
          have hsub : m + 1 - t = (m - t) + 1 := by omega
          rw [rnnJacobianProd_succ_of_ge _ _ a htm, ih htm, hsub, pow_succ']
          ext r s
          simp only [rnnStepJacobian_def, Matrix.diagonal_one, one_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          ring
    have hnorm_eq : ∀ k : ℕ, t ≤ k →
        ‖rnnJacobianProd (fun _ ↦ (1 : ℝ)) (M' • (1 : Matrix (Fin d_h) (Fin d_h) ℝ)) a t k‖ =
          M' ^ (k - t) := by
      intro k htk
      have hpos : 0 ≤ M' ^ (k - t) := pow_nonneg (by linarith) _
      rw [hprod_eq k htk, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, hone_eq, mul_one]
    refine ⟨hnorm_eq, ?_⟩
    have hpow_top : Filter.Tendsto (fun k : ℕ ↦ M' ^ (k - t)) Filter.atTop Filter.atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hM').comp (Filter.tendsto_sub_atTop_nat t)
    refine hpow_top.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop t] with k htk
    exact (hnorm_eq k htk).symm

end SpectralBounds

end SimpleRNN

/-! ### Long Short-Term Memory (LSTM) and Gated Recurrent Unit (GRU) -/

section GatedRNN

variable {d_x d_h : ℕ}

/-- Learnable parameters of an LSTM cell with input dimension `d_x` and hidden dimension `d_h`. -/
structure LstmParams (d_x d_h : ℕ) where
  /-- Input weight matrix `W_f` of the forget gate. -/
  W_f : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Recurrent weight matrix `U_f` of the forget gate. -/
  U_f : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Bias vector `b_f` of the forget gate. -/
  b_f : Fin d_h → ℝ
  /-- Input weight matrix `W_i` of the input gate. -/
  W_i : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Recurrent weight matrix `U_i` of the input gate. -/
  U_i : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Bias vector `b_i` of the input gate. -/
  b_i : Fin d_h → ℝ
  /-- Input weight matrix `W_c` of the candidate cell state. -/
  W_c : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Recurrent weight matrix `U_c` of the candidate cell state. -/
  U_c : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Bias vector `b_c` of the candidate cell state. -/
  b_c : Fin d_h → ℝ
  /-- Input weight matrix `W_o` of the output gate. -/
  W_o : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Recurrent weight matrix `U_o` of the output gate. -/
  U_o : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Bias vector `b_o` of the output gate. -/
  b_o : Fin d_h → ℝ

/-- Paired hidden state `h` and cell state `c` of an LSTM unit in `ℝ^{d_h}`. -/
structure LstmState (d_h : ℕ) where
  /-- Hidden state vector `h_t ∈ ℝ^{d_h}`. -/
  h : Fin d_h → ℝ
  /-- Memory cell state vector `c_t ∈ ℝ^{d_h}`. -/
  c : Fin d_h → ℝ

/-- Forget gate `f_t = σ(W_f x_t + U_f h_{t-1} + b_f)` of an LSTM cell. -/
noncomputable def lstmForgetGate (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ Real.sigmoid ((P.W_f.mulVec x_t + P.U_f.mulVec h_prev + P.b_f) r)

/-- Coordinatewise evaluation of `lstmForgetGate`. -/
@[simp]
theorem lstmForgetGate_apply (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    lstmForgetGate P x_t h_prev r =
      Real.sigmoid ((P.W_f.mulVec x_t) r + (P.U_f.mulVec h_prev) r + P.b_f r) := by rfl

/-- Input gate `i_t = σ(W_i x_t + U_i h_{t-1} + b_i)` of an LSTM cell. -/
noncomputable def lstmInputGate (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ Real.sigmoid ((P.W_i.mulVec x_t + P.U_i.mulVec h_prev + P.b_i) r)

/-- Coordinatewise evaluation of `lstmInputGate`. -/
@[simp]
theorem lstmInputGate_apply (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    lstmInputGate P x_t h_prev r =
      Real.sigmoid ((P.W_i.mulVec x_t) r + (P.U_i.mulVec h_prev) r + P.b_i r) := by rfl

/-- Candidate cell state `c̃_t = tanh(W_c x_t + U_c h_{t-1} + b_c)` of an LSTM cell. -/
noncomputable def lstmCandidateCell (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ Real.tanh ((P.W_c.mulVec x_t + P.U_c.mulVec h_prev + P.b_c) r)

/-- Coordinatewise evaluation of `lstmCandidateCell`. -/
@[simp]
theorem lstmCandidateCell_apply (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    lstmCandidateCell P x_t h_prev r =
      Real.tanh ((P.W_c.mulVec x_t) r + (P.U_c.mulVec h_prev) r + P.b_c r) := by rfl

/-- Output gate `o_t = σ(W_o x_t + U_o h_{t-1} + b_o)` of an LSTM cell. -/
noncomputable def lstmOutputGate (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ Real.sigmoid ((P.W_o.mulVec x_t + P.U_o.mulVec h_prev + P.b_o) r)

/-- Coordinatewise evaluation of `lstmOutputGate`. -/
@[simp]
theorem lstmOutputGate_apply (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    lstmOutputGate P x_t h_prev r =
      Real.sigmoid ((P.W_o.mulVec x_t) r + (P.U_o.mulVec h_prev) r + P.b_o r) := by rfl

/-- Single-step LSTM transition updating `(h_{t-1}, c_{t-1}) ↦ (h_t, c_t)` via
`c_t = f_t ⊙ c_{t-1} + i_t ⊙ c̃_t` and `h_t = o_t ⊙ tanh(c_t)`. -/
noncomputable def lstmStep (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (st : LstmState d_h) : LstmState d_h :=
  let c_new : Fin d_h → ℝ :=
    lstmForgetGate P x_t st.h * st.c + lstmInputGate P x_t st.h * lstmCandidateCell P x_t st.h
  { h := lstmOutputGate P x_t st.h * fun r ↦ Real.tanh (c_new r), c := c_new }

/-- Cell-state update equation of `lstmStep`. -/
@[simp]
theorem lstmStep_c_apply (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (st : LstmState d_h) (r : Fin d_h) :
    (lstmStep P x_t st).c r =
      lstmForgetGate P x_t st.h r * st.c r +
        lstmInputGate P x_t st.h r * lstmCandidateCell P x_t st.h r := by rfl

/-- Matrix Hadamard-product representation of the LSTM cell-state update on column vectors. -/
theorem lstmStep_c_eq_hadamard (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (st : LstmState d_h) :
    Matrix.replicateCol (Fin 1) (lstmStep P x_t st).c =
      Matrix.hadamard (Matrix.replicateCol (Fin 1) (lstmForgetGate P x_t st.h))
        (Matrix.replicateCol (Fin 1) st.c) +
      Matrix.hadamard (Matrix.replicateCol (Fin 1) (lstmInputGate P x_t st.h))
        (Matrix.replicateCol (Fin 1) (lstmCandidateCell P x_t st.h)) := by
  ext r j; simp [Matrix.hadamard]

/-- Hidden-state update equation of `lstmStep`. -/
@[simp]
theorem lstmStep_h_apply (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (st : LstmState d_h) (r : Fin d_h) :
    (lstmStep P x_t st).h r =
      lstmOutputGate P x_t st.h r * Real.tanh ((lstmStep P x_t st).c r) := by rfl

/-- Every coordinate of the LSTM forget gate `f_t` lies strictly in `(0, 1)`. -/
theorem lstm_forget_gate_mem_Ioo (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    lstmForgetGate P x_t h_prev r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [lstmForgetGate_apply]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Every coordinate of the LSTM input gate `i_t` lies strictly in `(0, 1)`. -/
theorem lstm_input_gate_mem_Ioo (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    lstmInputGate P x_t h_prev r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [lstmInputGate_apply]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Every coordinate of the LSTM output gate `o_t` lies strictly in `(0, 1)`. -/
theorem lstm_output_gate_mem_Ioo (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    lstmOutputGate P x_t h_prev r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [lstmOutputGate_apply]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Every coordinate of the updated LSTM hidden state `h_t` satisfies `|h_t r| < 1`. -/
theorem lstm_hidden_abs_lt_one (P : LstmParams d_x d_h)
    (x_t : Fin d_x → ℝ) (st : LstmState d_h) (r : Fin d_h) :
    |(lstmStep P x_t st).h r| < 1 := by
  rw [lstmStep_h_apply, abs_mul]
  have ⟨ho_pos, ho_lt⟩ := lstm_output_gate_mem_Ioo P x_t st.h r
  have htanh : |Real.tanh ((lstmStep P x_t st).c r)| < 1 := Real.abs_tanh_lt_one _
  rw [abs_of_pos ho_pos]
  calc lstmOutputGate P x_t st.h r * |Real.tanh ((lstmStep P x_t st).c r)|
      ≤ 1 * |Real.tanh ((lstmStep P x_t st).c r)| :=
        mul_le_mul_of_nonneg_right ho_lt.le (abs_nonneg _)
    _ < 1 := by linarith

/-- Learnable parameters of a Gated Recurrent Unit (GRU) with input dimension `d_x` and hidden
dimension `d_h`. -/
structure GruParams (d_x d_h : ℕ) where
  /-- Input weight matrix `W_z` of the update gate. -/
  W_z : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Recurrent weight matrix `U_z` of the update gate. -/
  U_z : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Bias vector `b_z` of the update gate. -/
  b_z : Fin d_h → ℝ
  /-- Input weight matrix `W_r` of the reset gate. -/
  W_r : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Recurrent weight matrix `U_r` of the reset gate. -/
  U_r : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Bias vector `b_r` of the reset gate. -/
  b_r : Fin d_h → ℝ
  /-- Input weight matrix `W_h` of the candidate activation. -/
  W_h : Matrix (Fin d_h) (Fin d_x) ℝ
  /-- Recurrent weight matrix `U_h` of the candidate activation. -/
  U_h : Matrix (Fin d_h) (Fin d_h) ℝ
  /-- Bias vector `b_h` of the candidate activation. -/
  b_h : Fin d_h → ℝ

/-- Update gate `z_t = σ(W_z x_t + U_z h_{t-1} + b_z)` of a GRU cell. -/
noncomputable def gruUpdateGate (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ Real.sigmoid ((P.W_z.mulVec x_t + P.U_z.mulVec h_prev + P.b_z) r)

/-- Coordinatewise evaluation of `gruUpdateGate`. -/
@[simp]
theorem gruUpdateGate_apply (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    gruUpdateGate P x_t h_prev r =
      Real.sigmoid ((P.W_z.mulVec x_t) r + (P.U_z.mulVec h_prev) r + P.b_z r) := by rfl

/-- Reset gate `r_t = σ(W_r x_t + U_r h_{t-1} + b_r)` of a GRU cell. -/
noncomputable def gruResetGate (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ Real.sigmoid ((P.W_r.mulVec x_t + P.U_r.mulVec h_prev + P.b_r) r)

/-- Coordinatewise evaluation of `gruResetGate`. -/
@[simp]
theorem gruResetGate_apply (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    gruResetGate P x_t h_prev r =
      Real.sigmoid ((P.W_r.mulVec x_t) r + (P.U_r.mulVec h_prev) r + P.b_r r) := by rfl

/-- Candidate activation `h̃_t = tanh(W_h x_t + U_h (r_t ⊙ h_{t-1}) + b_h)` of a GRU cell. -/
noncomputable def gruCandidateHidden (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  fun r ↦ Real.tanh
    ((P.W_h.mulVec x_t + P.U_h.mulVec (gruResetGate P x_t h_prev * h_prev) + P.b_h) r)

/-- Coordinatewise evaluation of `gruCandidateHidden`. -/
@[simp]
theorem gruCandidateHidden_apply (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    gruCandidateHidden P x_t h_prev r = Real.tanh
      ((P.W_h.mulVec x_t) r +
        (P.U_h.mulVec (gruResetGate P x_t h_prev * h_prev)) r + P.b_h r) := by rfl

/-- Single-step GRU state update `h_t = (1 - z_t) ⊙ h_{t-1} + z_t ⊙ h̃_t`. -/
noncomputable def gruStep (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) : Fin d_h → ℝ :=
  (1 - gruUpdateGate P x_t h_prev) * h_prev +
    gruUpdateGate P x_t h_prev * gruCandidateHidden P x_t h_prev

/-- Unapplied definitional equation for `gruStep`. -/
theorem gruStep_def (P : GruParams d_x d_h) (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) :
    gruStep P x_t h_prev = (1 - gruUpdateGate P x_t h_prev) * h_prev +
      gruUpdateGate P x_t h_prev * gruCandidateHidden P x_t h_prev := by rfl

/-- Coordinatewise evaluation of `gruStep`. -/
@[simp]
theorem gruStep_apply (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    gruStep P x_t h_prev r =
      (1 - gruUpdateGate P x_t h_prev r) * h_prev r +
        gruUpdateGate P x_t h_prev r * gruCandidateHidden P x_t h_prev r := by rfl

/-- Every coordinate of the GRU update gate `z_t` lies strictly in `(0, 1)`. -/
theorem gru_update_gate_mem_Ioo (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    gruUpdateGate P x_t h_prev r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [gruUpdateGate_apply]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Every coordinate of the GRU reset gate `r_t` lies strictly in `(0, 1)`. -/
theorem gru_reset_gate_mem_Ioo (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    gruResetGate P x_t h_prev r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [gruResetGate_apply]; exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

/-- Convex-combination structure of the GRU update: each coordinate `h_t r` is a strict convex
combination `(1 - z_t r) * h_{t-1} r + z_t r * h̃_t r` with weights in `(0, 1)` summing to `1`,
and preserves `[-1, 1]` into `(-1, 1)`. -/
theorem gruStep_convex_comb (P : GruParams d_x d_h)
    (x_t : Fin d_x → ℝ) (h_prev : Fin d_h → ℝ) (r : Fin d_h) :
    gruStep P x_t h_prev r =
      (1 - gruUpdateGate P x_t h_prev r) * h_prev r +
        gruUpdateGate P x_t h_prev r * gruCandidateHidden P x_t h_prev r ∧
      0 < 1 - gruUpdateGate P x_t h_prev r ∧
      0 < gruUpdateGate P x_t h_prev r ∧
      (1 - gruUpdateGate P x_t h_prev r) + gruUpdateGate P x_t h_prev r = 1 ∧
      (|h_prev r| ≤ 1 → |gruStep P x_t h_prev r| < 1) := by
  have ⟨hz_pos, hz_lt⟩ := gru_update_gate_mem_Ioo P x_t h_prev r
  have h1z : 0 < 1 - gruUpdateGate P x_t h_prev r := sub_pos.mpr hz_lt
  refine ⟨by rw [gruStep_apply], h1z, hz_pos, sub_add_cancel 1 _, fun hh ↦ ?_⟩
  have hcand : |gruCandidateHidden P x_t h_prev r| < 1 := by
    rw [gruCandidateHidden_apply]; exact Real.abs_tanh_lt_one _
  rw [gruStep_apply]
  calc |(1 - gruUpdateGate P x_t h_prev r) * h_prev r +
          gruUpdateGate P x_t h_prev r * gruCandidateHidden P x_t h_prev r|
      ≤ |(1 - gruUpdateGate P x_t h_prev r) * h_prev r| +
          |gruUpdateGate P x_t h_prev r * gruCandidateHidden P x_t h_prev r| := abs_add_le _ _
    _ = (1 - gruUpdateGate P x_t h_prev r) * |h_prev r| +
          gruUpdateGate P x_t h_prev r * |gruCandidateHidden P x_t h_prev r| := by
        rw [abs_mul, abs_mul, abs_of_pos h1z, abs_of_pos hz_pos]
    _ < (1 - gruUpdateGate P x_t h_prev r) * 1 + gruUpdateGate P x_t h_prev r * 1 := by
        have hle1 := mul_le_mul_of_nonneg_left hh h1z.le
        have hlt2 := mul_lt_mul_of_pos_left hcand hz_pos
        linarith
    _ = 1 := by ring

end GatedRNN

/-! ### Scaled Dot-Product Attention and Single-Head Transformer -/

section AttentionAndTransformer

variable {n d d_k d_v d_ff : ℕ}

/-- Scaled dot-product attention score matrix `a_{ij} = (Q Kᵀ)_{ij} / √d_k` for query and key
matrices `Q, K ∈ M_{n × d_k}(ℝ)`. -/
noncomputable def attentionScoreMatrix (Q K : Matrix (Fin n) (Fin d_k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (Q * Kᵀ) i j / Real.sqrt d_k

/-- Unapplied definitional equation for `attentionScoreMatrix`. -/
theorem attentionScoreMatrix_def (Q K : Matrix (Fin n) (Fin d_k) ℝ) :
    attentionScoreMatrix Q K = Matrix.of (fun i j ↦ (Q * Kᵀ) i j / Real.sqrt d_k) := by rfl

/-- Entrywise evaluation of `attentionScoreMatrix`. -/
@[simp]
theorem attentionScoreMatrix_apply (Q K : Matrix (Fin n) (Fin d_k) ℝ) (i j : Fin n) :
    attentionScoreMatrix Q K i j = (Q * Kᵀ) i j / Real.sqrt d_k := by rfl

/-- Each attention score `a_{ij}` equals the scaled Euclidean inner product
`⟪Q_i, K_j⟫_ℝ / √d_k` of the `i`-th query row and `j`-th key row. -/
theorem attentionScoreMatrix_eq_inner (Q K : Matrix (Fin n) (Fin d_k) ℝ) (i j : Fin n) :
    attentionScoreMatrix Q K i j =
      ⟪WithLp.toLp 2 (Q i), WithLp.toLp 2 (K j)⟫_ℝ / Real.sqrt d_k := by
  rw [attentionScoreMatrix_apply, PiLp.inner_apply]; congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- Rowwise softmax attention weight matrix `A_{ij} = softmax(a_{i1}, …, a_{in})_j`. -/
noncomputable def attentionWeights (Q K : Matrix (Fin n) (Fin d_k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Finset.univ.softmax (attentionScoreMatrix Q K i) j

/-- Unapplied definitional equation for `attentionWeights`. -/
theorem attentionWeights_def (Q K : Matrix (Fin n) (Fin d_k) ℝ) :
    attentionWeights Q K =
      Matrix.of (fun i j ↦ Finset.univ.softmax (attentionScoreMatrix Q K i) j) := by rfl

/-- Entrywise evaluation of `attentionWeights`. -/
@[simp]
theorem attentionWeights_apply (Q K : Matrix (Fin n) (Fin d_k) ℝ) (i j : Fin n) :
    attentionWeights Q K i j = Finset.univ.softmax (attentionScoreMatrix Q K i) j := by rfl

/-- Scaled dot-product attention output `Z = A V = softmax(Q Kᵀ / √d_k) V ∈ M_{n × d_v}(ℝ)`. -/
noncomputable def scaledDotProductAttention
    (Q K : Matrix (Fin n) (Fin d_k) ℝ) (V : Matrix (Fin n) (Fin d_v) ℝ) :
    Matrix (Fin n) (Fin d_v) ℝ :=
  attentionWeights Q K * V

/-- Unapplied definitional equation for `scaledDotProductAttention`. -/
theorem scaledDotProductAttention_def
    (Q K : Matrix (Fin n) (Fin d_k) ℝ) (V : Matrix (Fin n) (Fin d_v) ℝ) :
    scaledDotProductAttention Q K V = attentionWeights Q K * V := by rfl

/-- Entrywise evaluation of `scaledDotProductAttention`. -/
@[simp]
theorem scaledDotProductAttention_apply
    (Q K : Matrix (Fin n) (Fin d_k) ℝ) (V : Matrix (Fin n) (Fin d_v) ℝ) (i : Fin n) (r : Fin d_v) :
    scaledDotProductAttention Q K V i r = ∑ j : Fin n, attentionWeights Q K i j * V j r := by rfl

/-- Every attention weight `attentionWeights Q K i j` is strictly positive when `0 < n`. -/
theorem attentionWeights_pos (hn : 0 < n) (Q K : Matrix (Fin n) (Fin d_k) ℝ) (i j : Fin n) :
    0 < attentionWeights Q K i j := by
  rw [attentionWeights_apply]
  exact Finset.softmax_pos ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (attentionScoreMatrix Q K i) j

/-- Each row of `attentionWeights Q K` sums to `1` when `0 < n`. -/
theorem sum_attentionWeights_row_eq_one (hn : 0 < n) (Q K : Matrix (Fin n) (Fin d_k) ℝ)
    (i : Fin n) : ∑ j : Fin n, attentionWeights Q K i j = 1 := by
  simp only [attentionWeights_apply]
  exact Finset.sum_softmax ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (attentionScoreMatrix Q K i)

/-- Every contextual output row `z_i = scaledDotProductAttention Q K V i` equals the weighted sum
`∑ j, attentionWeights Q K i j • V j` of the value rows, and lies in `convexHull ℝ (Set.range V)`
whenever `0 < n`. -/
theorem scaledDotProductAttention_row_eq_convex_comb (hn : 0 < n)
    (Q K : Matrix (Fin n) (Fin d_k) ℝ) (V : Matrix (Fin n) (Fin d_v) ℝ) (i : Fin n) :
    scaledDotProductAttention Q K V i = (∑ j : Fin n, attentionWeights Q K i j • V j) ∧
      scaledDotProductAttention Q K V i ∈ convexHull ℝ (Set.range V) := by
  have hrow : scaledDotProductAttention Q K V i = ∑ j : Fin n, attentionWeights Q K i j • V j := by
    ext r; simp [scaledDotProductAttention_apply]
  refine ⟨hrow, ?_⟩
  rw [hrow]
  exact (convex_convexHull ℝ (Set.range V)).sum_mem
    (fun j _ ↦ (attentionWeights_pos hn Q K i j).le)
    (sum_attentionWeights_row_eq_one hn Q K i)
    (fun j _ ↦ subset_convexHull ℝ (Set.range V) ⟨j, rfl⟩)

/-- Position-wise feed-forward network `FFN(z) = ReLU(z W_1 + b_1) W_2 + b_2` applied to a row
vector `z ∈ ℝ^{d_v}`. -/
def feedForwardRow (W_1 : Matrix (Fin d_v) (Fin d_ff) ℝ) (b_1 : Fin d_ff → ℝ)
    (W_2 : Matrix (Fin d_ff) (Fin d) ℝ) (b_2 : Fin d → ℝ) (z : Fin d_v → ℝ) : Fin d → ℝ :=
  Matrix.vecMul (fun k ↦ Real.relu ((Matrix.vecMul z W_1 + b_1) k)) W_2 + b_2

/-- Unapplied definitional equation for `feedForwardRow`. -/
theorem feedForwardRow_def (W_1 : Matrix (Fin d_v) (Fin d_ff) ℝ) (b_1 : Fin d_ff → ℝ)
    (W_2 : Matrix (Fin d_ff) (Fin d) ℝ) (b_2 : Fin d → ℝ) (z : Fin d_v → ℝ) :
    feedForwardRow W_1 b_1 W_2 b_2 z =
      Matrix.vecMul (fun k ↦ Real.relu ((Matrix.vecMul z W_1 + b_1) k)) W_2 + b_2 := by rfl

/-- Coordinatewise evaluation of `feedForwardRow`. -/
@[simp]
theorem feedForwardRow_apply (W_1 : Matrix (Fin d_v) (Fin d_ff) ℝ) (b_1 : Fin d_ff → ℝ)
    (W_2 : Matrix (Fin d_ff) (Fin d) ℝ) (b_2 : Fin d → ℝ) (z : Fin d_v → ℝ) (r : Fin d) :
    feedForwardRow W_1 b_1 W_2 b_2 z r =
      (Matrix.vecMul (fun k ↦ Real.relu ((Matrix.vecMul z W_1) k + b_1 k)) W_2) r + b_2 r := by rfl

/-- Rowwise layer normalization across the embedding dimension `Fin d` with stability constant
`ε`, per-feature scale `γ`, and per-feature shift `β`. -/
noncomputable def layerNormRow (ε : ℝ) (γ β r : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ γ j * ((r j - featureMean r) / Real.sqrt (featureVariance r + ε)) + β j

/-- Coordinatewise evaluation of `layerNormRow`. -/
@[simp]
theorem layerNormRow_apply (ε : ℝ) (γ β r : Fin d → ℝ) (j : Fin d) :
    layerNormRow ε γ β r j =
      γ j * ((r j - featureMean r) / Real.sqrt (featureVariance r + ε)) + β j := by rfl

/-- With unit gain `γ = 1` and zero shift `β = 0`, `layerNormRow` has zero feature mean on every
nonempty embedding vector (`0 < d`). -/
theorem featureMean_layerNormRow_unit (hd : 0 < d) (ε : ℝ) (r : Fin d → ℝ) :
    featureMean (layerNormRow ε 1 0 r) = 0 := by
  have heq : layerNormRow ε 1 0 r = batchNormNormalized r ε := by ext j; simp
  rw [heq]; exact featureMean_batchNormNormalized hd r ε

/-- Learnable parameters `(W^Q, W^K, W^V, W_1, b_1, W_2, b_2, γ, β)` of a single-head Transformer
block with embedding dimension `d`, key/query dimension `d_k`, value dimension `d_v`, and
feed-forward hidden dimension `d_ff`. -/
structure SingleHeadTransformerParams (d d_k d_v d_ff : ℕ) where
  /-- Query projection matrix `W^Q ∈ M_{d × d_k}(ℝ)`. -/
  W_Q : Matrix (Fin d) (Fin d_k) ℝ
  /-- Key projection matrix `W^K ∈ M_{d × d_k}(ℝ)`. -/
  W_K : Matrix (Fin d) (Fin d_k) ℝ
  /-- Value projection matrix `W^V ∈ M_{d × d_v}(ℝ)`. -/
  W_V : Matrix (Fin d) (Fin d_v) ℝ
  /-- First feed-forward weight matrix `W_1 ∈ M_{d_v × d_ff}(ℝ)`. -/
  W_1 : Matrix (Fin d_v) (Fin d_ff) ℝ
  /-- First feed-forward bias `b_1 ∈ ℝ^{d_ff}`. -/
  b_1 : Fin d_ff → ℝ
  /-- Second feed-forward weight matrix `W_2 ∈ M_{d_ff × d}(ℝ)`. -/
  W_2 : Matrix (Fin d_ff) (Fin d) ℝ
  /-- Second feed-forward bias `b_2 ∈ ℝ^d`. -/
  b_2 : Fin d → ℝ
  /-- Layer-normalization gain vector `γ ∈ ℝ^d`. -/
  γ : Fin d → ℝ
  /-- Layer-normalization shift vector `β ∈ ℝ^d`. -/
  β : Fin d → ℝ

/-- Single-head Transformer block `LayerNorm(X + FFN(Attention(X W^Q, X W^K, X W^V)))` acting on
a sequence embedding matrix `X ∈ M_{n × d}(ℝ)`. -/
noncomputable def transformerBlock (P : SingleHeadTransformerParams d d_k d_v d_ff) (ε : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  let Z := scaledDotProductAttention (X * P.W_Q) (X * P.W_K) (X * P.W_V)
  let res : Matrix (Fin n) (Fin d) ℝ :=
    X + Matrix.of fun i ↦ feedForwardRow P.W_1 P.b_1 P.W_2 P.b_2 (Z i)
  Matrix.of fun i ↦ layerNormRow ε P.γ P.β (res i)

/-- Unapplied definitional equation for `transformerBlock`. -/
theorem transformerBlock_def (P : SingleHeadTransformerParams d d_k d_v d_ff) (ε : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) :
    transformerBlock P ε X =
      let Z := scaledDotProductAttention (X * P.W_Q) (X * P.W_K) (X * P.W_V)
      let res : Matrix (Fin n) (Fin d) ℝ :=
        X + Matrix.of fun i ↦ feedForwardRow P.W_1 P.b_1 P.W_2 P.b_2 (Z i)
      Matrix.of fun i ↦ layerNormRow ε P.γ P.β (res i) := by rfl

/-- Rowwise evaluation of `transformerBlock`. -/
@[simp]
theorem transformerBlock_row_apply (P : SingleHeadTransformerParams d d_k d_v d_ff) (ε : ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) :
    transformerBlock P ε X i =
      layerNormRow ε P.γ P.β
        (X i + feedForwardRow P.W_1 P.b_1 P.W_2 P.b_2
          (scaledDotProductAttention (X * P.W_Q) (X * P.W_K) (X * P.W_V) i)) := by rfl

/-! ### Concrete Non-Vacuity Witness (`n = 2, d = 2, d_k = 2, d_v = 2`) -/

/-- Concrete single-head Transformer parameter bundle on `d = 2, d_k = 2, d_v = 2, d_ff = 2` with
identity projections and unit layer-normalization gain. -/
def twoByTwoTransformerParams : SingleHeadTransformerParams 2 2 2 2 where
  W_Q := 1
  W_K := 1
  W_V := 1
  W_1 := 1
  b_1 := 0
  W_2 := 1
  b_2 := 0
  γ := 1
  β := 0

/-- Intended-domain witness on `n = 2, d = 2, d_k = 2, d_v = 2` with distinct token embeddings
`X = !![1, 0; 0, 1]`:
(1) all attention weights lie in `(0, 1)` and sum rowwise to `1`, with diagonal self-attention
strictly dominating off-diagonal cross-attention
(`attentionWeights Q K 0 1 < attentionWeights Q K 0 0`);
(2) each contextual attention row lies in `convexHull ℝ (Set.range V)`; and
(3) the full `transformerBlock` output has zero mean along every token row and non-degenerate
distinct coordinates (`transformerBlock P (1 / 10) X 0 1 < transformerBlock P (1 / 10) X 0 0`). -/
theorem transformer_nonvacuity_two_by_two :
    let P := twoByTwoTransformerParams
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let Q := X * P.W_Q
    let K := X * P.W_K
    let V := X * P.W_V
    (∀ i j : Fin 2, 0 < attentionWeights Q K i j) ∧
      (∀ i : Fin 2, ∑ j : Fin 2, attentionWeights Q K i j = 1) ∧
      attentionWeights Q K 0 1 < attentionWeights Q K 0 0 ∧
      (∀ i : Fin 2, scaledDotProductAttention Q K V i ∈ convexHull ℝ (Set.range V)) ∧
      (∀ i : Fin 2, featureMean (transformerBlock P (1 / 10) X i) = 0) ∧
      transformerBlock P (1 / 10) X 0 1 < transformerBlock P (1 / 10) X 0 0 := by
  intro P X Q K V
  have hn : 0 < 2 := by decide
  have hQ : Q = X := Matrix.mul_one X
  have hK : K = X := Matrix.mul_one X
  have hV : V = X := Matrix.mul_one X
  have hscore00 : attentionScoreMatrix Q K 0 0 = 1 / Real.sqrt 2 := by
    simp [hQ, hK, X, attentionScoreMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hscore01 : attentionScoreMatrix Q K 0 1 = 0 := by
    simp [hQ, hK, X, attentionScoreMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hscore_lt : attentionScoreMatrix Q K 0 1 < attentionScoreMatrix Q K 0 0 := by
    rw [hscore01, hscore00]; positivity
  have hwt_lt : attentionWeights Q K 0 1 < attentionWeights Q K 0 0 := by
    have hsum_pos : 0 < ∑ j : Fin 2, Real.exp (attentionScoreMatrix Q K 0 j) :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨0, Finset.mem_univ 0⟩
    rw [attentionWeights_apply, attentionWeights_apply, Finset.softmax_apply, Finset.softmax_apply]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hscore_lt) hsum_pos
  have hmean : ∀ i : Fin 2, featureMean (transformerBlock P (1 / 10) X i) = 0 := by
    intro i; rw [transformerBlock_row_apply]; exact featureMean_layerNormRow_unit hn (1 / 10) _
  have hZ0 : scaledDotProductAttention Q K V 0 = attentionWeights Q K 0 := by
    ext j; fin_cases j <;> simp [hV, X, scaledDotProductAttention_apply, Fin.sum_univ_two]
  have hffn : feedForwardRow P.W_1 P.b_1 P.W_2 P.b_2 (scaledDotProductAttention Q K V 0) =
      attentionWeights Q K 0 := by
    ext j; rw [hZ0, feedForwardRow_apply]
    have hw_nonneg : ∀ k : Fin 2, 0 ≤ attentionWeights Q K 0 k :=
      fun k ↦ (attentionWeights_pos hn Q K 0 k).le
    have hvec1 : Matrix.vecMul (attentionWeights Q K 0) P.W_1 = attentionWeights Q K 0 :=
      Matrix.vecMul_one _
    have hrelu : (fun k : Fin 2 ↦ Real.relu ((Matrix.vecMul (attentionWeights Q K 0) P.W_1) k +
        P.b_1 k)) = attentionWeights Q K 0 := by
      ext k
      have hb1 : P.b_1 k = 0 := rfl
      rw [hvec1, hb1, add_zero, Real.relu_of_nonneg (hw_nonneg k)]
    have hb2 : P.b_2 j = 0 := rfl
    have hW2 : P.W_2 = 1 := rfl
    rw [hrelu, hW2, Matrix.vecMul_one, hb2, add_zero]
  have hout_lt : transformerBlock P (1 / 10) X 0 1 < transformerBlock P (1 / 10) X 0 0 := by
    let r : Fin 2 → ℝ :=
      X 0 + feedForwardRow P.W_1 P.b_1 P.W_2 P.b_2 (scaledDotProductAttention Q K V 0)
    have hr1_lt_hr0 : r 1 < r 0 := by
      have hr0 : r 0 = 1 + attentionWeights Q K 0 0 := by
        change X 0 0 + (feedForwardRow P.W_1 P.b_1 P.W_2 P.b_2 _) 0 = _
        rw [hffn]; simp [X]
      have hr1 : r 1 = attentionWeights Q K 0 1 := by
        change X 0 1 + (feedForwardRow P.W_1 P.b_1 P.W_2 P.b_2 _) 1 = _
        rw [hffn]; simp [X]
      linarith
    have hden_pos : 0 < Real.sqrt (featureVariance r + 1 / 10) := by
      apply Real.sqrt_pos.mpr
      have hv : 0 ≤ featureVariance r := featureVariance_nonneg r
      linarith
    have hblk0 : transformerBlock P (1 / 10) X 0 0 = layerNormRow (1 / 10) P.γ P.β r 0 := by
      rw [transformerBlock_row_apply]
    have hblk1 : transformerBlock P (1 / 10) X 0 1 = layerNormRow (1 / 10) P.γ P.β r 1 := by
      rw [transformerBlock_row_apply]
    rw [hblk0, hblk1, layerNormRow_apply, layerNormRow_apply]
    have hγ0 : P.γ 0 = 1 := rfl
    have hγ1 : P.γ 1 = 1 := rfl
    have hβ0 : P.β 0 = 0 := rfl
    have hβ1 : P.β 1 = 0 := rfl
    rw [hγ0, hγ1, hβ0, hβ1, one_mul, one_mul, add_zero, add_zero]
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  exact ⟨attentionWeights_pos hn Q K, sum_attentionWeights_row_eq_one hn Q K, hwt_lt,
    fun i ↦ (scaledDotProductAttention_row_eq_convex_comb hn Q K V i).2, hmean, hout_lt⟩

end AttentionAndTransformer

end Papers.arxiv_2510_18862
