module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Menezes, Barbara Su, Xinze Feng,
   Yehya Farhat, Hamza Shili, Anastasios Kyrillidis, "TwIST: Rigging the Lottery in Transformers
   with Independent Subnetwork Training", arXiv:2511.03983 (v1),
   https://arxiv.org/abs/2511.03983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Transformer.Architecture
public import PaperLib.NumericalAnalysis.Transformer.Diffusion
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions and Initialization Predicates for TwIST (`arXiv:2511.03983v1`)

This module defines the Pre-LayerNorm Transformer layer, structured subnetwork extraction for
feed-forward and multi-head attention layers, output norm scaling, and probabilistic initialization
predicates used across the formalization of `arXiv:2511.03983v1`.

## Main declarations

- `Papers.«arxiv-2511.03983».PreLNTransformerLayer`: Pre-LN Transformer layer (`sec:notation`).
- `Papers.«arxiv-2511.03983».ffnSubnet`, `Papers.«arxiv-2511.03983».mhaSubnet`: structured
  subnetwork projections onto index embeddings `Fin d' ↪ Fin d`.
- `Papers.«arxiv-2511.03983».scaleSubnetOutput`, `Papers.«arxiv-2511.03983».scaleVecOutput`:
  activation scaling by `√(N_full / N_sub)`.
- `Papers.«arxiv-2511.03983».IsGaussianEntries`, `Papers.«arxiv-2511.03983».IsFFNHeInit`,
  `Papers.«arxiv-2511.03983».IsMHAHeInit`, `Papers.«arxiv-2511.03983».IsIIDZeroMeanUnitVar`:
  He initialization and input distribution predicates.

## Source correspondence

- `submission.tex` (`sec:notation`, `sec:subnet_generator`,
  `sec:twist_variants`), `arXiv:2511.03983v1`.

## Formalization notes

- None in this definitions module (see `Papers/arxiv-2511.03983/README.md` for downstream
  refutations of `thm:ffn_scale_factor`, `lma:attn_variance`, and `thm:attn_scale_factor`).
-/

public section

namespace Papers.arxiv_2511_03983

open MeasureTheory ProbabilityTheory NeuralNetwork

/-! ### Pre-LN Transformer Layer (`sec:notation`) -/

/-- A Pre-LayerNorm Transformer layer with multi-head self-attention, feed-forward network, and
two layer-normalization affine modules matching Section A.2 of `arXiv:2511.03983v1`. -/
@[ext]
structure PreLNTransformerLayer (h d_model d_head d_inner : ℕ) where
  /-- Layer normalization preceding multi-head self-attention. -/
  normAttn : LayerNormAffine d_model
  /-- Multi-head self-attention sublayer. -/
  selfAttn : MultiHeadAttention h d_model d_head d_head
  /-- Layer normalization preceding the feed-forward sublayer. -/
  normFfn : LayerNormAffine d_model
  /-- Positionwise two-layer feed-forward sublayer. -/
  ffn : FeedForwardSublayer d_model d_inner

namespace PreLNTransformerLayer

section

variable {h d_model d_head d_inner : ℕ} (L : PreLNTransformerLayer h d_model d_head d_inner)

/-- Self-attention residual block `X + selfAttn(LN_attn(X))` (`sec:notation`, steps 1–3). -/
noncomputable def attnResidual (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  preLNResidualSeq L.normAttn eps
    (fun Z ↦ L.selfAttn.eval (fullMask m m) Z Z) X

lemma attnResidual_eq_preLNResidualSeq (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    L.attnResidual eps X =
      preLNResidualSeq L.normAttn eps (fun Z ↦ L.selfAttn.eval (fullMask m m) Z Z) X := by
  rfl

lemma attnResidual_def (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    L.attnResidual eps X =
      fun i ↦ X i + L.selfAttn.eval (fullMask m m)
        (fun r ↦ L.normAttn.eval eps (X r)) (fun r ↦ L.normAttn.eval eps (X r)) i := by
  rfl

@[simp, grind =]
lemma attnResidual_apply (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) (i : Fin m) :
    L.attnResidual eps X i =
      X i + L.selfAttn.eval (fullMask m m)
        (fun r ↦ L.normAttn.eval eps (X r)) (fun r ↦ L.normAttn.eval eps (X r)) i := by
  rfl

/-- Full Pre-LN Transformer layer evaluation `Y_attn + ffn(LN_ffn(Y_attn))` (`sec:notation`,
steps 4–6). -/
noncomputable def eval (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    Fin m → Fin d_model → ℝ :=
  preLNResidualSeq L.normFfn eps (L.ffn.evalSeq act) (L.attnResidual eps X)

lemma eval_eq_preLNResidualSeq (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    L.eval act eps X =
      preLNResidualSeq L.normFfn eps (L.ffn.evalSeq act) (L.attnResidual eps X) := by
  rfl

lemma eval_def (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) :
    L.eval act eps X =
      fun i ↦ L.attnResidual eps X i +
        L.ffn.eval act (L.normFfn.eval eps (L.attnResidual eps X i)) := by
  rfl

@[simp, grind =]
lemma eval_apply (act : ℝ → ℝ) (eps : ℝ) {m : ℕ} (X : Fin m → Fin d_model → ℝ) (i : Fin m) :
    L.eval act eps X i =
      L.attnResidual eps X i +
        L.ffn.eval act (L.normFfn.eval eps (L.attnResidual eps X i)) := by
  rfl

end

end PreLNTransformerLayer

/-! ### Structured Subnetwork Extraction and Activation Scaling -/

section Subnets

/-- Extract a feed-forward subnetwork of inner dimension `d_inner'` from `F` by selecting the
hidden neurons indexed by an embedding `ι : Fin d_inner' ↪ Fin d_inner`. -/
def ffnSubnet {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner) :
    FeedForwardSublayer d_model d_inner' where
  fc1 :=
    { weight := Matrix.of fun j i ↦ F.fc1.weight (ι j) i
      bias := fun j ↦ F.fc1.bias (ι j) }
  fc2 :=
    { weight := Matrix.of fun i j ↦ F.fc2.weight i (ι j)
      bias := F.fc2.bias }

lemma ffnSubnet_def {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner) :
    ffnSubnet F ι =
      { fc1 :=
          { weight := Matrix.of fun j i ↦ F.fc1.weight (ι j) i
            bias := fun j ↦ F.fc1.bias (ι j) }
        fc2 :=
          { weight := Matrix.of fun i j ↦ F.fc2.weight i (ι j)
            bias := F.fc2.bias } } := by
  rfl

@[simp, grind =]
lemma ffnSubnet_fc1_weight {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (j : Fin d_inner') (i : Fin d_model) :
    (ffnSubnet F ι).fc1.weight j i = F.fc1.weight (ι j) i := by
  rfl

@[simp, grind =]
lemma ffnSubnet_fc1_bias {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (j : Fin d_inner') :
    (ffnSubnet F ι).fc1.bias j = F.fc1.bias (ι j) := by
  rfl

@[simp, grind =]
lemma ffnSubnet_fc2_weight {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner)
    (i : Fin d_model) (j : Fin d_inner') :
    (ffnSubnet F ι).fc2.weight i j = F.fc2.weight i (ι j) := by
  rfl

@[simp, grind =]
lemma ffnSubnet_fc2_bias {d_model d_inner d_inner' : ℕ}
    (F : FeedForwardSublayer d_model d_inner) (ι : Fin d_inner' ↪ Fin d_inner) :
    (ffnSubnet F ι).fc2.bias = F.fc2.bias := by
  rfl

/-- Extract a multi-head attention subnetwork with `H'` heads from `M` by selecting the heads
indexed by an embedding `ι : Fin H' ↪ Fin H` and the corresponding input columns of `M.wo`. -/
def mhaSubnet {H H' d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H) :
    MultiHeadAttention H' d_model d_k d_v where
  heads h' := M.heads (ι h')
  wo :=
    { weight := Matrix.of fun i r ↦
        let p := finProdFinEquiv.symm r
        M.wo.weight i (finProdFinEquiv (ι p.1, p.2))
      bias := M.wo.bias }

lemma mhaSubnet_def {H H' d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H) :
    mhaSubnet M ι =
      { heads := fun h' ↦ M.heads (ι h')
        wo :=
          { weight := Matrix.of fun i r ↦
              let p := finProdFinEquiv.symm r
              M.wo.weight i (finProdFinEquiv (ι p.1, p.2))
            bias := M.wo.bias } } := by
  rfl

@[simp, grind =]
lemma mhaSubnet_heads {H H' d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H) (h' : Fin H') :
    (mhaSubnet M ι).heads h' = M.heads (ι h') := by
  rfl

@[simp, grind =]
lemma mhaSubnet_wo_weight {H H' d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H)
    (i : Fin d_model) (r : Fin (H' * d_v)) :
    (mhaSubnet M ι).wo.weight i r =
      M.wo.weight i (finProdFinEquiv
        (ι (finProdFinEquiv.symm r).1, (finProdFinEquiv.symm r).2)) := by
  rfl

@[simp, grind =]
lemma mhaSubnet_wo_bias {H H' d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (ι : Fin H' ↪ Fin H) :
    (mhaSubnet M ι).wo.bias = M.wo.bias := by
  rfl

/-- Scale an output vector by the TwIST activation correction factor `√(N_full / N_sub)`. -/
noncomputable def scaleVecOutput {d : ℕ} (nFull nSub : ℕ) (y : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ Real.sqrt ((nFull : ℝ) / (nSub : ℝ)) * y i

lemma scaleVecOutput_def {d : ℕ} (nFull nSub : ℕ) (y : Fin d → ℝ) :
    scaleVecOutput nFull nSub y = fun i ↦ Real.sqrt ((nFull : ℝ) / (nSub : ℝ)) * y i := by
  rfl

@[simp, grind =]
lemma scaleVecOutput_apply {d : ℕ} (nFull nSub : ℕ) (y : Fin d → ℝ) (i : Fin d) :
    scaleVecOutput nFull nSub y i = Real.sqrt ((nFull : ℝ) / (nSub : ℝ)) * y i := by
  rfl

/-- Scale a sequence output matrix row-wise by `√(N_full / N_sub)`. -/
noncomputable def scaleSubnetOutput {N d : ℕ} (nFull nSub : ℕ) (Y : Fin N → Fin d → ℝ) :
    Fin N → Fin d → ℝ :=
  fun i j ↦ Real.sqrt ((nFull : ℝ) / (nSub : ℝ)) * Y i j

lemma scaleSubnetOutput_def {N d : ℕ} (nFull nSub : ℕ) (Y : Fin N → Fin d → ℝ) :
    scaleSubnetOutput nFull nSub Y =
      fun i j ↦ Real.sqrt ((nFull : ℝ) / (nSub : ℝ)) * Y i j := by
  rfl

@[simp, grind =]
lemma scaleSubnetOutput_apply {N d : ℕ} (nFull nSub : ℕ) (Y : Fin N → Fin d → ℝ)
    (i : Fin N) (j : Fin d) :
    scaleSubnetOutput nFull nSub Y i j = Real.sqrt ((nFull : ℝ) / (nSub : ℝ)) * Y i j := by
  rfl

end Subnets

/-! ### Probabilistic Weight and Input Predicates -/

section Init

/-- A random vector `x : Ω → Fin d → ℝ` with i.i.d., square-integrable components. -/
def IsIIDComponents {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (x : Ω → Fin d → ℝ) : Prop :=
  iIndepFun (fun i ω ↦ x ω i) P ∧
    (∀ i j, IdentDistrib (fun ω ↦ x ω i) (fun ω ↦ x ω j) P P) ∧
    (∀ i, MemLp (fun ω ↦ x ω i) 2 P)

lemma isIIDComponents_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (x : Ω → Fin d → ℝ) :
    IsIIDComponents P x ↔
      iIndepFun (fun i ω ↦ x ω i) P ∧
        (∀ i j, IdentDistrib (fun ω ↦ x ω i) (fun ω ↦ x ω j) P P) ∧
        (∀ i, MemLp (fun ω ↦ x ω i) 2 P) := by
  rfl

/-- A random vector `x : Ω → Fin d → ℝ` with i.i.d., square-integrable, zero-mean,
unit-variance components. -/
def IsIIDZeroMeanUnitVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (x : Ω → Fin d → ℝ) : Prop :=
  IsIIDComponents P x ∧
    (∀ i, ∫ ω, x ω i ∂P = 0) ∧
    (∀ i, variance (fun ω ↦ x ω i) P = 1)

lemma isIIDZeroMeanUnitVar_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (x : Ω → Fin d → ℝ) :
    IsIIDZeroMeanUnitVar P x ↔
      IsIIDComponents P x ∧
        (∀ i, ∫ ω, x ω i ∂P = 0) ∧
        (∀ i, variance (fun ω ↦ x ω i) P = 1) := by
  rfl

lemma IsIIDZeroMeanUnitVar.isIIDComponents {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {x : Ω → Fin d → ℝ} (hx : IsIIDZeroMeanUnitVar P x) : IsIIDComponents P x :=
  hx.1

/-- A random matrix `W : Ω → Fin m → Fin n → ℝ` with i.i.d. `N(0, v)` entries. -/
def IsGaussianEntries {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (W : Ω → Fin m → Fin n → ℝ) (v : NNReal) : Prop :=
  iIndepFun (fun idx : Fin m × Fin n ↦ fun ω ↦ W ω idx.1 idx.2) P ∧
    ∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 v) P

lemma isGaussianEntries_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m n : ℕ}
    (W : Ω → Fin m → Fin n → ℝ) (v : NNReal) :
    IsGaussianEntries P W v ↔
      iIndepFun (fun idx : Fin m × Fin n ↦ fun ω ↦ W ω idx.1 idx.2) P ∧
        ∀ i j, HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 v) P := by
  rfl

/-- Zero-bias predicate for a two-layer feed-forward sublayer (as in Appendix A of
`arXiv:2511.03983v1`). -/
def IsZeroBiasFFN {d_model d_inner : ℕ} (F : FeedForwardSublayer d_model d_inner) : Prop :=
  F.fc1.bias = 0 ∧ F.fc2.bias = 0

lemma isZeroBiasFFN_iff {d_model d_inner : ℕ} (F : FeedForwardSublayer d_model d_inner) :
    IsZeroBiasFFN F ↔ F.fc1.bias = 0 ∧ F.fc2.bias = 0 := by
  rfl

/-- Extract the coordinate weight tables `(W_ffn, C_ffn)` of a `FeedForwardSublayer` as
pure function types equipped with canonical `MeasurableSpace.pi`. -/
def ffnWeightPair {d_model d_inner : ℕ} (F : FeedForwardSublayer d_model d_inner) :
    (Fin d_inner → Fin d_model → ℝ) × (Fin d_model → Fin d_inner → ℝ) :=
  (fun j i ↦ F.fc1.weight j i, fun k j ↦ F.fc2.weight k j)

lemma ffnWeightPair_def {d_model d_inner : ℕ} (F : FeedForwardSublayer d_model d_inner) :
    ffnWeightPair F = (fun j i ↦ F.fc1.weight j i, fun k j ↦ F.fc2.weight k j) := by
  rfl

/-- He initialization for a random feed-forward sublayer `F`:
zero biases, `W_ffn ~ N(0, 2 / d_model)` i.i.d., `C_ffn ~ N(0, 1 / d_inner)` i.i.d., and
`W_ffn ⟂ᵢ C_ffn`. -/
def IsFFNHeInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_model d_inner : ℕ} (F : Ω → FeedForwardSublayer d_model d_inner) : Prop :=
  (∀ ω, IsZeroBiasFFN (F ω)) ∧
    IsGaussianEntries P (fun ω j i ↦ (F ω).fc1.weight j i)
      ⟨2 / (d_model : ℝ), by positivity⟩ ∧
    IsGaussianEntries P (fun ω k j ↦ (F ω).fc2.weight k j)
      ⟨1 / (d_inner : ℝ), by positivity⟩ ∧
    IndepFun (fun ω ↦ (ffnWeightPair (F ω)).1) (fun ω ↦ (ffnWeightPair (F ω)).2) P

lemma isFFNHeInit_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d_model d_inner : ℕ} (F : Ω → FeedForwardSublayer d_model d_inner) :
    IsFFNHeInit P F ↔
      (∀ ω, IsZeroBiasFFN (F ω)) ∧
        IsGaussianEntries P (fun ω j i ↦ (F ω).fc1.weight j i)
          ⟨2 / (d_model : ℝ), by positivity⟩ ∧
        IsGaussianEntries P (fun ω k j ↦ (F ω).fc2.weight k j)
          ⟨1 / (d_inner : ℝ), by positivity⟩ ∧
        IndepFun (fun ω ↦ (ffnWeightPair (F ω)).1) (fun ω ↦ (ffnWeightPair (F ω)).2) P := by
  rfl

/-- Zero-bias predicate for a multi-head attention layer (`sec:notation`). -/
def IsZeroBiasMHA {H d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) : Prop :=
  M.wo.bias = 0 ∧
    ∀ h, (M.heads h).wq.bias = 0 ∧ (M.heads h).wk.bias = 0 ∧ (M.heads h).wv.bias = 0

lemma isZeroBiasMHA_iff {H d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) :
    IsZeroBiasMHA M ↔
      M.wo.bias = 0 ∧
        ∀ h, (M.heads h).wq.bias = 0 ∧ (M.heads h).wk.bias = 0 ∧ (M.heads h).wv.bias = 0 := by
  rfl

/-- Extract the query/key/value weight triple of head `h` as a pure function tuple
`(W^Q_h, W^K_h, W^V_h)` (in `AffineLayer` row-major orientation `d_k × d_model`). -/
def mhaHeadWeights {H d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (h : Fin H) :
    (Fin d_k → Fin d_model → ℝ) × (Fin d_k → Fin d_model → ℝ) × (Fin d_v → Fin d_model → ℝ) :=
  (fun a b ↦ (M.heads h).wq.weight a b,
   fun a b ↦ (M.heads h).wk.weight a b,
   fun a b ↦ (M.heads h).wv.weight a b)

lemma mhaHeadWeights_def {H d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (h : Fin H) :
    mhaHeadWeights M h =
      (fun a b ↦ (M.heads h).wq.weight a b,
       fun a b ↦ (M.heads h).wk.weight a b,
       fun a b ↦ (M.heads h).wv.weight a b) := by
  rfl

/-- Index the three projection matrices `W^Q_h, W^K_h, W^V_h` of head `h` by `Fin 3`. -/
def mhaHeadProj {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H) (c : Fin 3) :
    Fin d_head → Fin d_model → ℝ :=
  match c with
  | 0 => (mhaHeadWeights M h).1
  | 1 => (mhaHeadWeights M h).2.1
  | 2 => (mhaHeadWeights M h).2.2

@[simp, grind =]
lemma mhaHeadProj_zero {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H) :
    mhaHeadProj M h 0 = (mhaHeadWeights M h).1 := by
  rfl

@[simp, grind =]
lemma mhaHeadProj_one {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H) :
    mhaHeadProj M h 1 = (mhaHeadWeights M h).2.1 := by
  rfl

@[simp, grind =]
lemma mhaHeadProj_two {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H) :
    mhaHeadProj M h 2 = (mhaHeadWeights M h).2.2 := by
  rfl

/-- Extract the output projection matrix `C_attn` of a `MultiHeadAttention` layer as a pure
function type `Fin d_model → Fin (H * d_v) → ℝ`. -/
def mhaWoWeights {H d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) : Fin d_model → Fin (H * d_v) → ℝ :=
  fun i r ↦ M.wo.weight i r

lemma mhaWoWeights_def {H d_model d_k d_v : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) :
    mhaWoWeights M = fun i r ↦ M.wo.weight i r := by
  rfl

/-- He initialization for a random multi-head attention layer `M` (`sec:notation`):
zero biases, i.i.d. heads whose `(W^Q_h, W^K_h, W^V_h)` entries are mutually independent
`N(0, 1 / d_model)`, `C_attn` entries i.i.d. `N(0, 1 / (H * d_head))`, and heads independent of
`C_attn`. -/
def IsMHAHeInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {H d_model d_head : ℕ} (M : Ω → MultiHeadAttention H d_model d_head d_head) : Prop :=
  (∀ ω, IsZeroBiasMHA (M ω)) ∧
    iIndepFun (fun h ω ↦ mhaHeadWeights (M ω) h) P ∧
    (∀ h,
      iIndepFun (fun c ω ↦ mhaHeadProj (M ω) h c) P ∧
      ∀ c, IsGaussianEntries P (fun ω ↦ mhaHeadProj (M ω) h c)
        ⟨1 / (d_model : ℝ), by positivity⟩) ∧
    IsGaussianEntries P (fun ω ↦ mhaWoWeights (M ω))
      ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩ ∧
    IndepFun (fun ω h ↦ mhaHeadWeights (M ω) h) (fun ω ↦ mhaWoWeights (M ω)) P

lemma isMHAHeInit_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {H d_model d_head : ℕ} (M : Ω → MultiHeadAttention H d_model d_head d_head) :
    IsMHAHeInit P M ↔
      (∀ ω, IsZeroBiasMHA (M ω)) ∧
        iIndepFun (fun h ω ↦ mhaHeadWeights (M ω) h) P ∧
        (∀ h,
          iIndepFun (fun c ω ↦ mhaHeadProj (M ω) h c) P ∧
          ∀ c, IsGaussianEntries P (fun ω ↦ mhaHeadProj (M ω) h c)
            ⟨1 / (d_model : ℝ), by positivity⟩) ∧
        IsGaussianEntries P (fun ω ↦ mhaWoWeights (M ω))
          ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩ ∧
        IndepFun (fun ω h ↦ mhaHeadWeights (M ω) h) (fun ω ↦ mhaWoWeights (M ω)) P := by
  rfl

end Init

/-! ### Measurability and Evaluation Bridges -/

section Measurability

/-- Evaluation of a zero-bias `AttentionHead` as a function of its pure weight triple and input
sequence `X`. -/
noncomputable def evalZeroBiasHead {d_model d_k d_v N : ℕ}
    (w : (Fin d_k → Fin d_model → ℝ) × (Fin d_k → Fin d_model → ℝ) × (Fin d_v → Fin d_model → ℝ))
    (X : Fin N → Fin d_model → ℝ) : Fin N → Fin d_v → ℝ :=
  AttentionHead.eval
    { wq := { weight := Matrix.of w.1, bias := 0 }
      wk := { weight := Matrix.of w.2.1, bias := 0 }
      wv := { weight := Matrix.of w.2.2, bias := 0 } }
    (fullMask N N) X X

lemma evalZeroBiasHead_def {d_model d_k d_v N : ℕ}
    (w : (Fin d_k → Fin d_model → ℝ) × (Fin d_k → Fin d_model → ℝ) × (Fin d_v → Fin d_model → ℝ))
    (X : Fin N → Fin d_model → ℝ) :
    evalZeroBiasHead w X =
      AttentionHead.eval
        { wq := { weight := Matrix.of w.1, bias := 0 }
          wk := { weight := Matrix.of w.2.1, bias := 0 }
          wv := { weight := Matrix.of w.2.2, bias := 0 } }
        (fullMask N N) X X := by
  rfl

lemma evalZeroBiasHead_eq_head_eval {H d_model d_k d_v N : ℕ}
    (M : MultiHeadAttention H d_model d_k d_v) (hzero : IsZeroBiasMHA M)
    (X : Fin N → Fin d_model → ℝ) (h : Fin H) :
    evalZeroBiasHead (mhaHeadWeights M h) X = (M.heads h).eval (fullMask N N) X X := by
  have hq : (M.heads h).wq.bias = 0 := (hzero.2 h).1
  have hk : (M.heads h).wk.bias = 0 := (hzero.2 h).2.1
  have hv : (M.heads h).wv.bias = 0 := (hzero.2 h).2.2
  have hhead :
      ({ wq := { weight := Matrix.of (mhaHeadWeights M h).1, bias := 0 }
         wk := { weight := Matrix.of (mhaHeadWeights M h).2.1, bias := 0 }
         wv := { weight := Matrix.of (mhaHeadWeights M h).2.2, bias := 0 } } :
        AttentionHead d_model d_k d_v) = M.heads h := by
    ext <;> simp [mhaHeadWeights, hq, hk, hv]
  rw [evalZeroBiasHead_def, hhead]

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_linRow {d : ℕ} {α : Type*} [TopologicalSpace α]
    {W : α → Fin d → ℝ} {X : α → Fin d → ℝ}
    (hW : ∀ k, Continuous (fun a ↦ W a k)) (hX : ∀ k, Continuous (fun a ↦ X a k)) :
    Continuous (fun a ↦ ∑ k : Fin d, W a k * X a k) :=
  continuous_sum_finset _ fun k _ ↦ (hW k).mul (hX k)

private lemma continuous_attentionScore_comp {d_k : ℕ} {α : Type*} [TopologicalSpace α]
    {q k : α → Fin d_k → ℝ} (hq : Continuous q) (hk : Continuous k) :
    Continuous (fun a ↦ attentionScore d_k (q a) (k a)) := by
  simp only [attentionScore_def]
  refine Continuous.div_const (continuous_sum_finset _ fun m _ ↦ ?_) _
  exact ((continuous_apply m).comp hq).mul ((continuous_apply m).comp hk)

/-- Continuity of `evalZeroBiasHead` in `(w, X)` when `0 < N`. -/
theorem continuous_evalZeroBiasHead {d_model d_k d_v N : ℕ} (hN : 0 < N) :
    Continuous (fun p :
      ((Fin d_k → Fin d_model → ℝ) × (Fin d_k → Fin d_model → ℝ) ×
        (Fin d_v → Fin d_model → ℝ)) × (Fin N → Fin d_model → ℝ) ↦
      evalZeroBiasHead p.1 p.2) := by
  have hwq : Continuous (fun p :
      ((Fin d_k → Fin d_model → ℝ) × (Fin d_k → Fin d_model → ℝ) ×
        (Fin d_v → Fin d_model → ℝ)) × (Fin N → Fin d_model → ℝ) ↦
      fun i ↦ ({ weight := Matrix.of p.1.1, bias := 0 } :
        AffineLayer d_model d_k).eval (p.2 i)) := by
    refine continuous_pi fun i ↦ continuous_pi fun m ↦ ?_
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, add_zero]
    exact continuous_linRow
      (fun k ↦ (continuous_apply k).comp ((continuous_apply m).comp
        (continuous_fst.comp continuous_fst)))
      (fun k ↦ (continuous_apply k).comp ((continuous_apply i).comp continuous_snd))
  have hwk : Continuous (fun p :
      ((Fin d_k → Fin d_model → ℝ) × (Fin d_k → Fin d_model → ℝ) ×
        (Fin d_v → Fin d_model → ℝ)) × (Fin N → Fin d_model → ℝ) ↦
      fun j ↦ ({ weight := Matrix.of p.1.2.1, bias := 0 } :
        AffineLayer d_model d_k).eval (p.2 j)) := by
    refine continuous_pi fun j ↦ continuous_pi fun m ↦ ?_
    simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, add_zero]
    exact continuous_linRow
      (fun k ↦ (continuous_apply k).comp ((continuous_apply m).comp
        (continuous_fst.comp (continuous_snd.comp continuous_fst))))
      (fun k ↦ (continuous_apply k).comp ((continuous_apply j).comp continuous_snd))
  refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
  simp only [evalZeroBiasHead_def, AttentionHead.eval_apply, scaledDotProductAttention_apply,
    fullMask_def]
  refine continuous_sum_finset _ fun j _ ↦ Continuous.mul ?_ ?_
  · rw [funext fun p ↦ attentionWeights_of_mem _ _ _ _ (mem_fullMask i j)]
    simp only [Finset.softmax_apply]
    refine Continuous.div ?_ ?_ fun p ↦ (Finset.sum_exp_pos (Finset.univ_nonempty_iff.mpr
      ⟨0, hN⟩) _).ne'
    · exact Real.continuous_exp.comp (continuous_attentionScore_comp
        ((continuous_apply i).comp hwq) ((continuous_apply j).comp hwk))
    · exact continuous_sum_finset _ fun r _ ↦ Real.continuous_exp.comp
        (continuous_attentionScore_comp
          ((continuous_apply i).comp hwq) ((continuous_apply r).comp hwk))
  · simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.zero_apply, add_zero]
    exact continuous_linRow
      (fun k ↦ (continuous_apply k).comp ((continuous_apply a).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst))))
      (fun k ↦ (continuous_apply k).comp ((continuous_apply j).comp continuous_snd))

/-- Measurability of `evalZeroBiasHead` in `(w, X)` when `0 < N`. -/
theorem measurable_evalZeroBiasHead {d_model d_k d_v N : ℕ} (hN : 0 < N) :
    Measurable (fun p :
      ((Fin d_k → Fin d_model → ℝ) × (Fin d_k → Fin d_model → ℝ) ×
        (Fin d_v → Fin d_model → ℝ)) × (Fin N → Fin d_model → ℝ) ↦
      evalZeroBiasHead p.1 p.2) :=
  (continuous_evalZeroBiasHead hN).measurable

/-- Continuity of `NeuralNetwork.relu`. -/
theorem continuous_relu : Continuous NeuralNetwork.relu := by
  have h : NeuralNetwork.relu = fun x : ℝ ↦ max x 0 := funext NeuralNetwork.relu_def
  rw [h]
  exact continuous_id.max continuous_const

/-- Measurability of `NeuralNetwork.relu`. -/
theorem measurable_relu : Measurable NeuralNetwork.relu := continuous_relu.measurable

end Measurability

end Papers.arxiv_2511_03983
