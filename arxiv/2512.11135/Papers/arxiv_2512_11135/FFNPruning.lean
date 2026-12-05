module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Negar Neda, Austin Ebel,
   Nandan Kumar Jha, Brandon Reagen, "Network and Compiler Optimizations for Efficient Linear
   Algebra Kernels in Private Transformer Inference", arXiv:2512.11135,
   https://arxiv.org/abs/2512.11135. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FFN Activation Pruning, Linear Layer Merging, and FLOP Analysis

Formalizes Sections 2.2.3 and 3.4 (`main.tex:222-224, 271-281, 335-376`, Table 2, Figure 3) of
Garimella, Neda, Ebel, Jha, and Reagen, *Network and Compiler Optimizations for Efficient Linear
Algebra Kernels in Private Transformer Inference* (`arXiv:2512.11135`):

- **Exact linear layer merging (`main.tex:337, 339, 363`)**: after pruning the GeLU activation from
  a feed-forward block `(W₁, W₂)`, merging into `W_ffn = W₁ * W₂` preserves the exact single-token
  map (`ffn_merge_exact`), batched token-sequence map (`ffn_batch_merge_exact`), any downstream
  loss/perplexity functional (`ffn_merge_zero_loss_drift`), and full multi-layer selective merging
  where GeLU is retained on an arbitrary subset of layers (`selective_merge_network_exact`).
- **FLOP reduction (`main.tex:337`)**: for expansion factor `α`, merging reduces FFN FLOPs by
  exactly `2 * α`; for GPT-2 (`d = 768`, `α = 4`, `W₁ ∈ ℝ^{768 × 3072}`, `W₂ ∈ ℝ^{3072 × 768}`),
  this is an exact `8×` reduction (`gpt2_ffn_merge_eightfold_flop_reduction`).
- **FFN vs. self-attention FLOP crossover (`main.tex:375`)**: characterizes the small-context
  regime where FFN FLOPs strictly dominate canonical self-attention FLOPs (`T < 2 * d`).
- **Multiplicative level reduction (`main.tex:274, 361`)**: shows pruning degree-`127` polynomial
  GeLU (`clog₂ 127 = 7`) and merging BSGS linear layers reduces FFN multiplicative depth from `9`
  to `2` to `1`.
-/

public section

namespace Papers.arxiv_2512_11135

open scoped Matrix

/-! ### Section 3.4: Exact Algebraic Merging of Activation-Pruned FFN Layers -/

/-- Feed-forward network block (`main.tex:223, 271-281`) applying up-projection `W₁`, elementwise
activation `σ`, and down-projection `W₂` to a single token vector `x`. -/
@[expose] def ffnEval {dIn dMid dOut : ℕ} {R : Type*} [Semiring R]
    (W₁ : Matrix (Fin dIn) (Fin dMid) R) (W₂ : Matrix (Fin dMid) (Fin dOut) R)
    (σ : R → R) (x : Fin dIn → R) : Fin dOut → R :=
  (fun i ↦ σ ((x ᵥ* W₁) i)) ᵥ* W₂

/-- Batched feed-forward network block acting on a sequence matrix `X ∈ R^{T × dIn}`
(`main.tex:213, 223`). -/
@[expose] def ffnBatchEval {T dIn dMid dOut : ℕ} {R : Type*} [Semiring R]
    (W₁ : Matrix (Fin dIn) (Fin dMid) R) (W₂ : Matrix (Fin dMid) (Fin dOut) R)
    (σ : R → R) (X : Matrix (Fin T) (Fin dIn) R) : Matrix (Fin T) (Fin dOut) R :=
  (X * W₁).map σ * W₂

/-- Merged linear FFN weight matrix `W_ffn = W₁ * W₂` obtained after pruning the intervening
activation (`main.tex:337`). -/
@[expose] def mergedFFNWeight {dIn dMid dOut : ℕ} {R : Type*} [Semiring R]
    (W₁ : Matrix (Fin dIn) (Fin dMid) R) (W₂ : Matrix (Fin dMid) (Fin dOut) R) :
    Matrix (Fin dIn) (Fin dOut) R :=
  W₁ * W₂

/-- Exact single-token merging theorem (`main.tex:337, 339`): removing the activation (`σ = id`)
and merging `(W₁, W₂)` into `W_ffn = W₁ * W₂` computes the exact same function on every token
vector `x`. -/
theorem ffn_merge_exact {dIn dMid dOut : ℕ} {R : Type*} [Semiring R]
    (W₁ : Matrix (Fin dIn) (Fin dMid) R) (W₂ : Matrix (Fin dMid) (Fin dOut) R)
    (x : Fin dIn → R) :
    ffnEval W₁ W₂ id x = x ᵥ* mergedFFNWeight W₁ W₂ := by
  unfold ffnEval mergedFFNWeight
  simp [Matrix.vecMul_vecMul]

/-- Exact batched-sequence merging theorem (`main.tex:337, 339`): merging `(W₁, W₂)` into
`W_ffn = W₁ * W₂` computes the exact same output on any token sequence `X ∈ R^{T × dIn}`. -/
theorem ffn_batch_merge_exact {T dIn dMid dOut : ℕ} {R : Type*} [Semiring R]
    (W₁ : Matrix (Fin dIn) (Fin dMid) R) (W₂ : Matrix (Fin dMid) (Fin dOut) R)
    (X : Matrix (Fin T) (Fin dIn) R) :
    ffnBatchEval W₁ W₂ id X = X * mergedFFNWeight W₁ W₂ := by
  unfold ffnBatchEval mergedFFNWeight
  simp [Matrix.map_id, Matrix.mul_assoc]

/-- Zero functional/perplexity drift under linear FFN merging (`main.tex:339, 363`): for any
downstream readout or loss functional `L`, merging an activation-free FFN incurs identically zero
change in `L`. -/
theorem ffn_merge_zero_loss_drift {dIn dMid dOut : ℕ} {R α : Type*} [Semiring R]
    (W₁ : Matrix (Fin dIn) (Fin dMid) R) (W₂ : Matrix (Fin dMid) (Fin dOut) R)
    (L : (Fin dOut → R) → α) (x : Fin dIn → R) :
    L (ffnEval W₁ W₂ id x) = L (x ᵥ* mergedFFNWeight W₁ W₂) := by
  rw [ffn_merge_exact]

/-- Sequential composition of `L` transformer blocks where each block `ℓ` applies a pre-FFN map
`attn ℓ` followed by either a nonlinear FFN (`keepAct ℓ = true`) or an unmerged linear FFN
(`keepAct ℓ = false`) (`main.tex:363`, Figure 3). -/
@[expose] def runUnmergedBlocks {d dMid : ℕ} {R : Type*} [Semiring R] :
    (L : ℕ) → (Fin L → (Fin d → R) → (Fin d → R)) →
      (Fin L → Matrix (Fin d) (Fin dMid) R) →
      (Fin L → Matrix (Fin dMid) (Fin d) R) →
      (Fin L → Bool) → (R → R) → (Fin d → R) → (Fin d → R)
  | 0, _, _, _, _, _, x => x
  | L + 1, attn, W₁, W₂, keepAct, σ, x =>
    let xPrev := runUnmergedBlocks L (fun i ↦ attn i.castSucc) (fun i ↦ W₁ i.castSucc)
      (fun i ↦ W₂ i.castSucc) (fun i ↦ keepAct i.castSucc) σ x
    let h := attn (Fin.last L) xPrev
    if keepAct (Fin.last L) then ffnEval (W₁ (Fin.last L)) (W₂ (Fin.last L)) σ h
    else ffnEval (W₁ (Fin.last L)) (W₂ (Fin.last L)) id h

/-- Same `L`-block stack with every activation-pruned FFN (`keepAct ℓ = false`) replaced by its
merged weight matrix `W₁ ℓ * W₂ ℓ` (`main.tex:363`, Figure 3). -/
@[expose] def runSelectiveMergedBlocks {d dMid : ℕ} {R : Type*} [Semiring R] :
    (L : ℕ) → (Fin L → (Fin d → R) → (Fin d → R)) →
      (Fin L → Matrix (Fin d) (Fin dMid) R) →
      (Fin L → Matrix (Fin dMid) (Fin d) R) →
      (Fin L → Bool) → (R → R) → (Fin d → R) → (Fin d → R)
  | 0, _, _, _, _, _, x => x
  | L + 1, attn, W₁, W₂, keepAct, σ, x =>
    let xPrev := runSelectiveMergedBlocks L (fun i ↦ attn i.castSucc) (fun i ↦ W₁ i.castSucc)
      (fun i ↦ W₂ i.castSucc) (fun i ↦ keepAct i.castSucc) σ x
    let h := attn (Fin.last L) xPrev
    if keepAct (Fin.last L) then ffnEval (W₁ (Fin.last L)) (W₂ (Fin.last L)) σ h
    else h ᵥ* mergedFFNWeight (W₁ (Fin.last L)) (W₂ (Fin.last L))

/-- Per-layer selective merging theorem (`main.tex:363`, Figure 3): for any choice of which layers
retain GeLU (including keeping GeLU in exactly one layer), merging all remaining activation-pruned
FFN layers preserves the exact output of the full `L`-layer network. -/
theorem selective_merge_network_exact {d dMid : ℕ} {R : Type*} [Semiring R]
    (L : ℕ) (attn : Fin L → (Fin d → R) → (Fin d → R))
    (W₁ : Fin L → Matrix (Fin d) (Fin dMid) R) (W₂ : Fin L → Matrix (Fin dMid) (Fin d) R)
    (keepAct : Fin L → Bool) (σ : R → R) (x : Fin d → R) :
    runUnmergedBlocks L attn W₁ W₂ keepAct σ x =
      runSelectiveMergedBlocks L attn W₁ W₂ keepAct σ x := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [runUnmergedBlocks, runSelectiveMergedBlocks]
    rw [ih (fun i ↦ attn i.castSucc) (fun i ↦ W₁ i.castSucc)
      (fun i ↦ W₂ i.castSucc) (fun i ↦ keepAct i.castSucc)]
    split_ifs
    · rfl
    · exact ffn_merge_exact _ _ _

/-! ### Section 3.4: Exact FLOP Reduction and FFN vs. Self-Attention Crossover -/

/-- Multiply-add FLOP count `2 * T * dIn * dOut` for a linear projection of `T` tokens from
dimension `dIn` to `dOut`. -/
@[expose] def linearLayerFlops (T dIn dOut : ℕ) : ℕ :=
  2 * T * dIn * dOut

/-- Total FLOPs of an unmerged FFN with up-projection `d → α * d` and down-projection `α * d → d`
(`main.tex:223, 337`). -/
@[expose] def unmergedFFNFlops (T d α : ℕ) : ℕ :=
  linearLayerFlops T d (α * d) + linearLayerFlops T (α * d) d

/-- Total FLOPs of the merged single-matrix FFN `d → d` (`main.tex:337`). -/
@[expose] def mergedFFNFlops (T d : ℕ) : ℕ :=
  linearLayerFlops T d d

/-- Merging an FFN with expansion factor `α` reduces FFN FLOPs by an exact factor of `2 * α`
(`main.tex:337`). -/
theorem unmergedFFNFlops_eq_two_mul_alpha_merged (T d α : ℕ) :
    unmergedFFNFlops T d α = (2 * α) * mergedFFNFlops T d := by
  unfold unmergedFFNFlops mergedFFNFlops linearLayerFlops
  ring

/-- GPT-2 FFN merging theorem (`main.tex:223, 337`): merging `W₁ ∈ ℝ^{768 × 3072}` and
`W₂ ∈ ℝ^{3072 × 768}` (`α = 4`) into `W_ffn ∈ ℝ^{768 × 768}` achieves an exact `8×` FLOP
reduction. -/
theorem gpt2_ffn_merge_eightfold_flop_reduction (T : ℕ) :
    unmergedFFNFlops T 768 4 = 8 * mergedFFNFlops T 768 := by
  simpa using unmergedFFNFlops_eq_two_mul_alpha_merged T 768 4

/-- Canonical self-attention FLOPs for a block with context length `T` and hidden dimension `d`:
four `d × d` projections (`W_Q, W_K, W_V, W_O`) plus `Q Kᵀ` and `A V` matrix multiplications
(`main.tex:218, 375`). -/
@[expose] def selfAttnTotalFlops (T d : ℕ) : ℕ :=
  4 * linearLayerFlops T d d + 2 * linearLayerFlops T T d

/-- FFN vs. self-attention dominance criterion (`main.tex:375`): for `T > 0` and `d > 0` with
standard `4×` FFN expansion, FFN FLOPs strictly exceed canonical self-attention FLOPs if and only
if `T < 2 * d`. -/
theorem ffn_dominates_selfAttn_iff {T d : ℕ} (hT : 0 < T) (hd : 0 < d) :
    selfAttnTotalFlops T d < unmergedFFNFlops T d 4 ↔ T < 2 * d := by
  unfold selfAttnTotalFlops unmergedFFNFlops linearLayerFlops
  have hTd : 0 < 4 * T * d := by positivity
  have hrewrite1 : 4 * (2 * T * d * d) + 2 * (2 * T * T * d) =
      (4 * T * d) * (2 * d + T) := by ring
  have hrewrite2 : 2 * T * d * (4 * d) + 2 * T * (4 * d) * d =
      (4 * T * d) * (4 * d) := by ring
  rw [hrewrite1, hrewrite2, Nat.mul_lt_mul_left hTd]
  omega

/-- At GPT-2 hidden dimension `d = 768` and context length `T = 256` (`main.tex:375`), FFN FLOPs
constitute `12 / 19` (`> 63%`) of the combined FFN + self-attention FLOPs. -/
theorem gpt2_ffn_share_at_ctx_256 :
    19 * unmergedFFNFlops 256 768 4 =
      12 * (unmergedFFNFlops 256 768 4 + selfAttnTotalFlops 256 768) := by
  unfold unmergedFFNFlops selfAttnTotalFlops linearLayerFlops
  norm_num

/-! ### Section 3.4: Multiplicative Level Reduction from Activation Pruning and Merging -/

/-- Multiplicative depth of a degree-`D` polynomial activation evaluated via Paterson–Stockmeyer
or binary powering (`⌈log₂ D⌉`, e.g. `⌈log₂ 127⌉ = 7` for Orion's GeLU in Listing 1,
`main.tex:274`). -/
@[expose] def polyActDepth (D : ℕ) : ℕ :=
  Nat.clog 2 D

/-- Multiplicative depth of an FFN block with BSGS linear layers (1 level each) and a degree-`D`
polynomial activation (`main.tex:274, 361`). -/
@[expose] def ffnWithPolyActDepth (D : ℕ) : ℕ :=
  1 + polyActDepth D + 1

/-- Multiplicative depth of an activation-pruned unmerged FFN (two BSGS linear layers, 1 level
each, `main.tex:361`). -/
@[expose] def ffnPrunedUnmergedDepth : ℕ := 2

/-- Multiplicative depth of an activation-pruned merged FFN (one BSGS linear layer,
`main.tex:361`). -/
@[expose] def ffnPrunedMergedDepth : ℕ := 1

/-- Orion's degree-127 GeLU FFN (`Listing 1`, `main.tex:274`) consumes `9` multiplicative levels
(`1 + 7 + 1`), whereas pruning GeLU reduces depth to `2`, and merging reduces depth to `1`
(`main.tex:361`). -/
theorem ffn_pruning_depth_reduction :
    polyActDepth 127 = 7 ∧
      ffnWithPolyActDepth 127 = 9 ∧
      ffnPrunedMergedDepth < ffnPrunedUnmergedDepth ∧
      ffnPrunedUnmergedDepth < ffnWithPolyActDepth 127 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- For every nonlinear polynomial activation of degree `D ≥ 2`, pruning and merging strictly reduce
multiplicative depth at each step (`1 < 2 < 2 + ⌈log₂ D⌉`). -/
theorem ffn_pruning_depth_strict_chain {D : ℕ} (hD : 2 ≤ D) :
    ffnPrunedMergedDepth < ffnPrunedUnmergedDepth ∧
      ffnPrunedUnmergedDepth < ffnWithPolyActDepth D := by
  have hlog : 1 ≤ Nat.clog 2 D := by
    by_contra h
    have h0 : Nat.clog 2 D = 0 := by omega
    have hle : D ≤ 2 ^ Nat.clog 2 D := Nat.le_pow_clog (by omega) D
    rw [h0] at hle
    omega
  unfold ffnPrunedMergedDepth ffnPrunedUnmergedDepth ffnWithPolyActDepth polyActDepth
  omega

end Papers.arxiv_2512_11135
