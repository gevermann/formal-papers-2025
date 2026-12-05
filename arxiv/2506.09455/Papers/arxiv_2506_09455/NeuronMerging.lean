module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhak Yisrael Elboher, Omri Isac, Guy
   Katz, Tobias Ladner, Haoze Wu, "Abstraction-Based Proof Production in Formal Verification of
   Neural Networks", arXiv:2506.09455, https://arxiv.org/abs/2506.09455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09455.Network

import Mathlib.Tactic.Abel

/-!
# CORA Neuron Merging and Abstraction Soundness

This module formalizes Proposition 1 (`prop:neuron-merging`) and Corollary 1
(`lem:abstraction-correctnes-conditions`) from Section 4 of Yizhak Yisrael Elboher, Omri Isac,
Guy Katz, Tobias Ladner, and Haoze Wu, *Abstraction-Based Proof Production in Formal Verification
of Neural Networks* (`arXiv:2506.09455`), together with sharp repairs for two subtle conditions in
the literal statement of Corollary 1, an end-to-end multi-layer over-approximation theorem under
original-network bounds, and sequential IBP-driven CORA merging. (Concrete counterexamples for the
literal Corollary 1 boundary conditions are in `Papers.arxiv_2506_09455.Counterexamples`.)

## Main definitions

* `Papers.arxiv_2506_09455.mergeLayerFirst`, `mergeLayerSecond`, `mergeLayerSecondAccum`:
  adjacent-layer neuron-merging updates (`prop:neuron-merging`) and the Minkowski-sum accumulating
  variant supporting repeated merges of the same layer.
* `Papers.arxiv_2506_09455.AbstractDNN.mergeAt` and `AbstractDNN.mergeAtAccum`: hidden-layer
  neuron merging at any hidden layer `k ∈ {1, …, L - 1}` of an `L`-layer abstract DNN.
* `Papers.arxiv_2506_09455.BoxAbstractDNN.mergeAtIBP` and `BoxAbstractDNN.mergeAtAccumIBP`:
  hyperrectangle IBP neuron merging for CORA abstract networks.
* `Papers.arxiv_2506_09455.coraSequentialIBP`: sequential layer-by-layer IBP-driven CORA
  abstraction across all hidden layers of a monotone-activation DNN.

## Main results

* `Papers.arxiv_2506_09455.prop_neuron_merging` and `prop_neuron_merging_ibp`: Proposition 1
  (`prop:neuron-merging`) for single-layer neuron merging on a concrete DNN.
* `Papers.arxiv_2506_09455.cor_abstraction_correctness_fresh` and
  `cor_abstraction_correctness_accum`: repaired Corollary 1
  (`lem:abstraction-correctnes-conditions`) under (i) fresh next-layer error `{0}` (`k' < k`) and
  abstract hidden bounds `ℋ̂_k(P) ⊆ I`, and (ii) accumulating next-layer error (`k' ≤ k`).
* `Papers.arxiv_2506_09455.sequential_merge_end_to_end_exactBounds`: end-to-end containment
  `f(x) ∈ f̂(x)` still holds under original-network exact bounds `ℋ*_k ⊆ I_k` alone.
* `Papers.arxiv_2506_09455.coraSequentialIBP_subset` and `coraSequentialIBP_overApprox`:
  pointwise monotonicity and end-to-end soundness of sequential IBP CORA abstraction.
-/

public section

namespace Papers.arxiv_2506_09455

open Matrix
open scoped Pointwise

/-! ### Adjacent-layer neuron merging (`prop:neuron-merging`) -/

/-- Update layer `k` when merging neuron bucket `B` (`prop:neuron-merging`): keep rows in `Bᶜ`
for weights, biases, and error bounds. -/
def mergeLayerFirst {n₀ n₁ : ℕ} (l₁ : AbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    AbstractLayer n₀ Bᶜ.card where
  weight := restrictRows Bᶜ l₁.weight
  bias := restrictVec Bᶜ l₁.bias
  errBound := restrictVec Bᶜ '' l₁.errBound
  act := l₁.act

/-- Weight matrix of `mergeLayerFirst`. -/
@[simp]
theorem mergeLayerFirst_weight {n₀ n₁ : ℕ} (l₁ : AbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeLayerFirst l₁ B).weight = restrictRows Bᶜ l₁.weight := by rfl

/-- Bias vector of `mergeLayerFirst`. -/
@[simp]
theorem mergeLayerFirst_bias {n₀ n₁ : ℕ} (l₁ : AbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeLayerFirst l₁ B).bias = restrictVec Bᶜ l₁.bias := by rfl

/-- Error bound of `mergeLayerFirst`. -/
@[simp]
theorem mergeLayerFirst_errBound {n₀ n₁ : ℕ} (l₁ : AbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeLayerFirst l₁ B).errBound = restrictVec Bᶜ '' l₁.errBound := by rfl

/-- Activation of `mergeLayerFirst`. -/
@[simp]
theorem mergeLayerFirst_act {n₀ n₁ : ℕ} (l₁ : AbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeLayerFirst l₁ B).act = l₁.act := by rfl

/-- Literal `prop:neuron-merging` update of layer `k + 1`: keep columns in `Bᶜ` and set
`Î_{k+1} = W_{k+1(·, B)} * I_{k(B)}`. -/
def mergeLayerSecond {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Set (Fin n₁ → ℝ)) : AbstractLayer Bᶜ.card n₂ where
  weight := restrictCols Bᶜ l₂.weight
  bias := l₂.bias
  errBound := (fun v ↦ restrictCols B l₂.weight *ᵥ v) '' (restrictVec B '' I)
  act := l₂.act

/-- Weight matrix of `mergeLayerSecond`. -/
@[simp]
theorem mergeLayerSecond_weight {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecond l₂ B I).weight = restrictCols Bᶜ l₂.weight := by rfl

/-- Bias vector of `mergeLayerSecond`. -/
@[simp]
theorem mergeLayerSecond_bias {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecond l₂ B I).bias = l₂.bias := by rfl

/-- Error bound of `mergeLayerSecond`. -/
@[simp]
theorem mergeLayerSecond_errBound {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecond l₂ B I).errBound =
      (fun v ↦ restrictCols B l₂.weight *ᵥ v) '' (restrictVec B '' I) := by rfl

/-- Activation of `mergeLayerSecond`. -/
@[simp]
theorem mergeLayerSecond_act {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecond l₂ B I).act = l₂.act := by rfl

/-- Accumulating update of layer `k + 1` (repaired for repeated merges of the same layer):
adds `W_{k+1(·, B)} * I_{k(B)}` via Minkowski sum to the existing `l₂.errBound`. -/
def mergeLayerSecondAccum {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Set (Fin n₁ → ℝ)) : AbstractLayer Bᶜ.card n₂ where
  weight := restrictCols Bᶜ l₂.weight
  bias := l₂.bias
  errBound := l₂.errBound + (fun v ↦ restrictCols B l₂.weight *ᵥ v) '' (restrictVec B '' I)
  act := l₂.act

/-- Weight matrix of `mergeLayerSecondAccum`. -/
@[simp]
theorem mergeLayerSecondAccum_weight {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecondAccum l₂ B I).weight = restrictCols Bᶜ l₂.weight := by rfl

/-- Bias vector of `mergeLayerSecondAccum`. -/
@[simp]
theorem mergeLayerSecondAccum_bias {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecondAccum l₂ B I).bias = l₂.bias := by rfl

/-- Error bound of `mergeLayerSecondAccum`. -/
@[simp]
theorem mergeLayerSecondAccum_errBound {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecondAccum l₂ B I).errBound =
      l₂.errBound + (fun v ↦ restrictCols B l₂.weight *ᵥ v) '' (restrictVec B '' I) := by rfl

/-- Activation of `mergeLayerSecondAccum`. -/
@[simp]
theorem mergeLayerSecondAccum_act {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ)) :
    (mergeLayerSecondAccum l₂ B I).act = l₂.act := by rfl

/-- When layer `k + 1` has trivial error bound `{0}` (as in strictly sequential merging `k' < k`),
the accumulating update coincides with the literal `prop:neuron-merging` formula. -/
theorem mergeLayerSecondAccum_eq_of_errBound_zero {n₁ n₂ : ℕ} (l₂ : AbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ)) (h0 : l₂.errBound = {0}) :
    mergeLayerSecondAccum l₂ B I = mergeLayerSecond l₂ B I := by
  ext
  · rfl
  · rfl
  · simp [h0]
  · rfl

/-- Core two-layer over-approximation lemma (accumulating form): if `l₁.evalSet S ⊆ I`, then
merging bucket `B` at the intermediate layer over-approximates the two-layer composition. -/
theorem mergeAdjacentAccum_subset {n₀ n₁ n₂ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ))
    {S : Set (Fin n₀ → ℝ)} (hI : l₁.evalSet S ⊆ I) :
    l₂.evalSet (l₁.evalSet S) ⊆
      (mergeLayerSecondAccum l₂ B I).evalSet ((mergeLayerFirst l₁ B).evalSet S) := by
  intro y hy
  rcases (l₂.mem_evalSet_iff (l₁.evalSet S) y).mp hy with ⟨h₁, hh₁, e₂, he₂, rfl⟩
  rcases (l₁.mem_evalSet_iff S h₁).mp hh₁ with ⟨h₀, hh₀, e₁, he₁, h₁_eq⟩
  have hkept : restrictVec Bᶜ h₁ ∈ (mergeLayerFirst l₁ B).evalSet S := by
    rw [AbstractLayer.mem_evalSet_iff]
    refine ⟨h₀, hh₀, restrictVec Bᶜ e₁, ⟨e₁, he₁, rfl⟩, ?_⟩
    rw [h₁_eq, restrictVec_applyAct, restrictVec_add, restrictVec_add, restrictVec_mulVec]
    rfl
  have hmerged : restrictCols B l₂.weight *ᵥ restrictVec B h₁ ∈
      (fun v ↦ restrictCols B l₂.weight *ᵥ v) '' (restrictVec B '' I) :=
    ⟨restrictVec B h₁, ⟨h₁, hI hh₁, rfl⟩, rfl⟩
  rw [AbstractLayer.mem_evalSet_iff]
  refine ⟨restrictVec Bᶜ h₁, hkept,
    e₂ + restrictCols B l₂.weight *ᵥ restrictVec B h₁,
    Set.add_mem_add he₂ hmerged, ?_⟩
  simp only [mergeLayerSecondAccum_act, mergeLayerSecondAccum_weight, mergeLayerSecondAccum_bias]
  congr 1
  rw [mulVec_split_bucket B l₂.weight h₁]
  abel

/-- Core two-layer over-approximation lemma (literal `prop:neuron-merging` form when
`l₂.errBound = {0}`). -/
theorem mergeAdjacent_subset {n₀ n₁ n₂ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (B : Finset (Fin n₁)) (I : Set (Fin n₁ → ℝ))
    {S : Set (Fin n₀ → ℝ)} (h0 : l₂.errBound = {0}) (hI : l₁.evalSet S ⊆ I) :
    l₂.evalSet (l₁.evalSet S) ⊆
      (mergeLayerSecond l₂ B I).evalSet ((mergeLayerFirst l₁ B).evalSet S) := by
  rw [← mergeLayerSecondAccum_eq_of_errBound_zero l₂ B I h0]
  exact mergeAdjacentAccum_subset l₁ l₂ B I hI

/-! ### Hyperrectangle IBP layer merging (`BoxAbstractLayer`) -/

/-- Update a hyperrectangle-bias layer `k` when merging bucket `B`. -/
def mergeBoxLayerFirst {n₀ n₁ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    BoxAbstractLayer n₀ Bᶜ.card where
  weight := restrictRows Bᶜ l₁.weight
  bias := restrictVec Bᶜ l₁.bias
  errBox := l₁.errBox.restrict Bᶜ
  act := l₁.act

/-- Hyperrectangle IBP update of layer `k + 1` (literal `prop:neuron-merging` with IBP box):
sets `Î_{k+1} = ibpMul W_{k+1(·, B)} I_{k(B)}`. -/
def mergeBoxLayerSecond {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Box n₁) : BoxAbstractLayer Bᶜ.card n₂ where
  weight := restrictCols Bᶜ l₂.weight
  bias := l₂.bias
  errBox := (I.restrict B).ibpMul (restrictCols B l₂.weight)
  act := l₂.act

/-- Accumulating hyperrectangle IBP update of layer `k + 1`: adds `ibpMul W_{k+1(·, B)} I_{k(B)}`
to `l₂.errBox`. -/
def mergeBoxLayerSecondAccum {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂) (B : Finset (Fin n₁))
    (I : Box n₁) : BoxAbstractLayer Bᶜ.card n₂ where
  weight := restrictCols Bᶜ l₂.weight
  bias := l₂.bias
  errBox := l₂.errBox.add ((I.restrict B).ibpMul (restrictCols B l₂.weight))
  act := l₂.act

/-- Weight matrix of `mergeBoxLayerFirst`. -/
@[simp]
theorem mergeBoxLayerFirst_weight {n₀ n₁ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeBoxLayerFirst l₁ B).weight = restrictRows Bᶜ l₁.weight := by rfl

/-- Bias vector of `mergeBoxLayerFirst`. -/
@[simp]
theorem mergeBoxLayerFirst_bias {n₀ n₁ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeBoxLayerFirst l₁ B).bias = restrictVec Bᶜ l₁.bias := by rfl

/-- Error box of `mergeBoxLayerFirst`. -/
@[simp]
theorem mergeBoxLayerFirst_errBox {n₀ n₁ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeBoxLayerFirst l₁ B).errBox = l₁.errBox.restrict Bᶜ := by rfl

/-- Activation of `mergeBoxLayerFirst`. -/
@[simp]
theorem mergeBoxLayerFirst_act {n₀ n₁ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁) (B : Finset (Fin n₁)) :
    (mergeBoxLayerFirst l₁ B).act = l₁.act := by rfl

/-- Weight matrix of `mergeBoxLayerSecond`. -/
@[simp]
theorem mergeBoxLayerSecond_weight {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecond l₂ B I).weight = restrictCols Bᶜ l₂.weight := by rfl

/-- Bias vector of `mergeBoxLayerSecond`. -/
@[simp]
theorem mergeBoxLayerSecond_bias {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecond l₂ B I).bias = l₂.bias := by rfl

/-- Error box of `mergeBoxLayerSecond`. -/
@[simp]
theorem mergeBoxLayerSecond_errBox {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecond l₂ B I).errBox = (I.restrict B).ibpMul (restrictCols B l₂.weight) := by rfl

/-- Activation of `mergeBoxLayerSecond`. -/
@[simp]
theorem mergeBoxLayerSecond_act {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecond l₂ B I).act = l₂.act := by rfl

/-- Weight matrix of `mergeBoxLayerSecondAccum`. -/
@[simp]
theorem mergeBoxLayerSecondAccum_weight {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecondAccum l₂ B I).weight = restrictCols Bᶜ l₂.weight := by rfl

/-- Bias vector of `mergeBoxLayerSecondAccum`. -/
@[simp]
theorem mergeBoxLayerSecondAccum_bias {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecondAccum l₂ B I).bias = l₂.bias := by rfl

/-- Error box of `mergeBoxLayerSecondAccum`. -/
@[simp]
theorem mergeBoxLayerSecondAccum_errBox {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecondAccum l₂ B I).errBox =
      l₂.errBox.add ((I.restrict B).ibpMul (restrictCols B l₂.weight)) := by rfl

/-- Activation of `mergeBoxLayerSecondAccum`. -/
@[simp]
theorem mergeBoxLayerSecondAccum_act {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) :
    (mergeBoxLayerSecondAccum l₂ B I).act = l₂.act := by rfl

/-- `mergeBoxLayerFirst` agrees exactly with `mergeLayerFirst` on underlying `AbstractLayer`s. -/
theorem mergeBoxLayerFirst_toAbstractLayer {n₀ n₁ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (B : Finset (Fin n₁)) :
    (mergeBoxLayerFirst l₁ B).toAbstractLayer = mergeLayerFirst l₁.toAbstractLayer B := by
  ext
  · simp [mergeBoxLayerFirst]
  · simp [mergeBoxLayerFirst]
  · simp [mergeBoxLayerFirst, Box.coe_restrict]
  · simp [mergeBoxLayerFirst]

/-- When `l₂.errBox = Box.zero n₂`, the accumulating IBP box update coincides with the literal
IBP box update. -/
theorem mergeBoxLayerSecondAccum_eq_of_errBox_zero {n₁ n₂ : ℕ} (l₂ : BoxAbstractLayer n₁ n₂)
    (B : Finset (Fin n₁)) (I : Box n₁) (h0 : l₂.errBox = Box.zero n₂) :
    mergeBoxLayerSecondAccum l₂ B I = mergeBoxLayerSecond l₂ B I := by
  ext <;> simp [mergeBoxLayerSecondAccum, mergeBoxLayerSecond, h0]

/-- Two-layer inclusion for accumulating IBP hyperrectangle merging. -/
theorem mergeBoxAdjacentAccum_subset {n₀ n₁ n₂ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (l₂ : BoxAbstractLayer n₁ n₂) (B : Finset (Fin n₁)) (I : Box n₁)
    {S : Set (Fin n₀ → ℝ)} (hI : l₁.toAbstractLayer.evalSet S ⊆ (I : Set (Fin n₁ → ℝ))) :
    l₂.toAbstractLayer.evalSet (l₁.toAbstractLayer.evalSet S) ⊆
      (mergeBoxLayerSecondAccum l₂ B I).toAbstractLayer.evalSet
        ((mergeBoxLayerFirst l₁ B).toAbstractLayer.evalSet S) := by
  rw [mergeBoxLayerFirst_toAbstractLayer]
  refine (mergeAdjacentAccum_subset l₁.toAbstractLayer l₂.toAbstractLayer B (I : Set _) hI).trans ?_
  refine AbstractLayer.evalSet_mono_errBound
    (by simp [mergeBoxLayerSecondAccum])
    (by simp [mergeBoxLayerSecondAccum])
    (by simp [mergeBoxLayerSecondAccum]) ?_ _
  simp only [mergeLayerSecondAccum_errBound, BoxAbstractLayer.toAbstractLayer_errBound,
    BoxAbstractLayer.toAbstractLayer_weight, mergeBoxLayerSecondAccum]
  rw [Box.coe_add, ← Box.coe_restrict B I]
  exact Set.add_subset_add_left (Box.image_mulVec_subset_ibpMul (restrictCols B l₂.weight) _)

/-- Two-layer inclusion for literal IBP hyperrectangle merging when `l₂.errBox = Box.zero n₂`. -/
theorem mergeBoxAdjacent_subset {n₀ n₁ n₂ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (l₂ : BoxAbstractLayer n₁ n₂) (B : Finset (Fin n₁)) (I : Box n₁)
    {S : Set (Fin n₀ → ℝ)} (h0 : l₂.errBox = Box.zero n₂)
    (hI : l₁.toAbstractLayer.evalSet S ⊆ (I : Set (Fin n₁ → ℝ))) :
    l₂.toAbstractLayer.evalSet (l₁.toAbstractLayer.evalSet S) ⊆
      (mergeBoxLayerSecond l₂ B I).toAbstractLayer.evalSet
        ((mergeBoxLayerFirst l₁ B).toAbstractLayer.evalSet S) := by
  rw [← mergeBoxLayerSecondAccum_eq_of_errBox_zero l₂ B I h0]
  exact mergeBoxAdjacentAccum_subset l₁ l₂ B I hI

/-! ### Multi-layer hidden-layer merging (`AbstractDNN.mergeAt` / `mergeAtAccum`) -/

namespace AbstractDNN

/-- Read the bias-error set `Î_{j+1}` of layer `j + 1` (`0 ≤ j < L`) of an abstract DNN. -/
def layerErrBoundAt : {L nIn nOut : ℕ} → (g : AbstractDNN (L + 1) nIn nOut) → (j : Fin (L + 1)) →
    Set (Fin (g.width j.succ) → ℝ)
  | 0, _, _, .cons l .nil, ⟨0, _⟩ => l.errBound
  | _ + 1, _, _, .cons l (.cons _ _), ⟨0, _⟩ => l.errBound
  | _ + 1, _, _, .cons _ (.cons l' rest), ⟨j + 1, hj⟩ =>
      (AbstractDNN.cons l' rest).layerErrBoundAt ⟨j, by omega⟩

/-- Error bound of a 1-layer `AbstractDNN` at index `0`. -/
@[simp]
theorem layerErrBoundAt_cons_nil_zero {n₀ n₁ : ℕ} (l : AbstractLayer n₀ n₁) :
    (AbstractDNN.cons l .nil).layerErrBoundAt 0 = l.errBound := by rfl

/-- Error bound of a multi-layer `AbstractDNN` at index `0`. -/
@[simp]
theorem layerErrBoundAt_cons_cons_zero {L n₀ n₁ n₂ n₃ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (rest : AbstractDNN L n₂ n₃) :
    (AbstractDNN.cons l₁ (.cons l₂ rest)).layerErrBoundAt 0 = l₁.errBound := by rfl

/-- Error bound of a multi-layer `AbstractDNN` at index `j.succ`. -/
@[simp]
theorem layerErrBoundAt_cons_cons_succ {L n₀ n₁ n₂ n₃ : ℕ} (l₁ : AbstractLayer n₀ n₁)
    (l₂ : AbstractLayer n₁ n₂) (rest : AbstractDNN L n₂ n₃) (j : Fin (L + 1)) :
    (AbstractDNN.cons l₁ (.cons l₂ rest)).layerErrBoundAt j.succ =
      (AbstractDNN.cons l₂ rest).layerErrBoundAt j := by rfl

/-- Every layer of the trivial abstraction `f.toAbstract` has bias error `{0}`. -/
theorem toAbstract_layerErrBoundAt {L nIn nOut : ℕ} (f : DNN (L + 1) nIn nOut)
    (j : Fin (L + 1)) :
    f.toAbstract.layerErrBoundAt j = {0} := by
  induction L generalizing nIn nOut with
  | zero =>
    cases f with
    | cons l rest =>
      cases rest
      rcases j with ⟨j, hj⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact l.toAbstract_errBound
  | succ L ih =>
    cases f with
    | cons l rest =>
      cases rest with
      | cons l' rest' =>
        rcases j with ⟨j, hj⟩
        cases j with
        | zero => exact l.toAbstract_errBound
        | succ j => exact ih (.cons l' rest') ⟨j, by omega⟩

/-- Apply literal `prop:neuron-merging` at hidden layer `k : Fin (L + 1)` (representing 1-based
hidden layer `k + 1 ∈ {1, …, L + 1}` of an `(L + 2)`-layer abstract DNN). Exposed so downstream
layer widths reduce definitionally when `k` is concrete. -/
@[expose]
def mergeAt : {L nIn nOut : ℕ} → (g : AbstractDNN (L + 2) nIn nOut) → (k : Fin (L + 1)) →
    Finset (Fin (g.width k.castSucc.succ)) → Set (Fin (g.width k.castSucc.succ) → ℝ) →
    AbstractDNN (L + 2) nIn nOut
  | 0, _, _, .cons l₁ (.cons l₂ .nil), ⟨0, _⟩, B, I =>
      .cons (mergeLayerFirst l₁ B) (.cons (mergeLayerSecond l₂ B I) .nil)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨0, _⟩, B, I =>
      .cons (mergeLayerFirst l₁ B) (.cons (mergeLayerSecond l₂ B I) rest)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨k + 1, hk⟩, B, I =>
      .cons l₁ (mergeAt (.cons l₂ rest) ⟨k, by omega⟩ B I)

/-- Apply accumulating neuron merging at hidden layer `k : Fin (L + 1)` of an `(L + 2)`-layer
abstract DNN. -/
@[expose]
def mergeAtAccum : {L nIn nOut : ℕ} → (g : AbstractDNN (L + 2) nIn nOut) → (k : Fin (L + 1)) →
    Finset (Fin (g.width k.castSucc.succ)) → Set (Fin (g.width k.castSucc.succ) → ℝ) →
    AbstractDNN (L + 2) nIn nOut
  | 0, _, _, .cons l₁ (.cons l₂ .nil), ⟨0, _⟩, B, I =>
      .cons (mergeLayerFirst l₁ B) (.cons (mergeLayerSecondAccum l₂ B I) .nil)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨0, _⟩, B, I =>
      .cons (mergeLayerFirst l₁ B) (.cons (mergeLayerSecondAccum l₂ B I) rest)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨k + 1, hk⟩, B, I =>
      .cons l₁ (mergeAtAccum (.cons l₂ rest) ⟨k, by omega⟩ B I)

/-- When layer `k + 2` (i.e. `k.succ`) has trivial error `{0}`, `mergeAtAccum` equals `mergeAt`. -/
theorem mergeAtAccum_eq_mergeAt :
    ∀ {L nIn nOut : ℕ} (g : AbstractDNN (L + 2) nIn nOut)
      (k : Fin (L + 1)) (B : Finset (Fin (g.width k.castSucc.succ)))
      (I : Set (Fin (g.width k.castSucc.succ) → ℝ)),
      g.layerErrBoundAt k.succ = {0} →
      g.mergeAtAccum k B I = g.mergeAt k B I
  | 0, _, _, .cons _ (.cons l₂ .nil), ⟨0, _⟩, B, I, h0 => by
      simp only [mergeAtAccum, mergeAt]
      rw [mergeLayerSecondAccum_eq_of_errBound_zero l₂ B I h0]
  | _ + 1, _, _, .cons _ (.cons l₂ (.cons _ _)), ⟨0, _⟩, B, I, h0 => by
      simp only [mergeAtAccum, mergeAt]
      rw [mergeLayerSecondAccum_eq_of_errBound_zero l₂ B I h0]
  | _ + 1, _, _, .cons _ (.cons l₂ rest₂), ⟨k + 1, hk⟩, B, I, h0 => by
      simp only [mergeAtAccum, mergeAt]
      congr 1
      exact mergeAtAccum_eq_mergeAt (.cons l₂ rest₂) ⟨k, by omega⟩ B I h0

/-- Set-level over-approximation of `mergeAtAccum` on any input set `S`: if `ℋ̂_{k+1}(S) ⊆ I`,
then `g.evalSet S ⊆ (g.mergeAtAccum k B I).evalSet S`. -/
theorem evalSet_subset_mergeAtAccum :
    ∀ {L nIn nOut : ℕ} (g : AbstractDNN (L + 2) nIn nOut)
      (k : Fin (L + 1)) (B : Finset (Fin (g.width k.castSucc.succ)))
      (I : Set (Fin (g.width k.castSucc.succ) → ℝ)) {S : Set (Fin nIn → ℝ)},
      g.evalHiddenSet S k.castSucc.succ ⊆ I →
      g.evalSet S ⊆ (g.mergeAtAccum k B I).evalSet S
  | 0, _, _, .cons l₁ (.cons l₂ .nil), ⟨0, _⟩, B, I, _, hI => by
      rw [evalHiddenSet_cons_firstHidden] at hI
      simp only [mergeAtAccum, evalSet_cons, evalSet_nil]
      exact mergeAdjacentAccum_subset l₁ l₂ B I hI
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest₂), ⟨0, _⟩, B, I, _, hI => by
      rw [evalHiddenSet_cons_firstHidden] at hI
      simp only [mergeAtAccum, evalSet_cons]
      exact rest₂.evalSet_mono (mergeAdjacentAccum_subset l₁ l₂ B I hI)
  | _ + 1, _, _, .cons _ (.cons l₂ rest₂), ⟨k + 1, hk⟩, B, I, _, hI => by
      rw [evalHiddenSet_cons_shiftHidden] at hI
      simp only [mergeAtAccum, evalSet_cons]
      have hrec := evalSet_subset_mergeAtAccum (.cons l₂ rest₂) ⟨k, by omega⟩ B I hI
      simpa only [evalSet_cons] using hrec

end AbstractDNN

/-! ### Proposition 1 (`prop:neuron-merging`) and Repaired Corollary 1
(`lem:abstraction-correctnes-conditions`) -/

/-- **Proposition 1** (Neuron Merging, `prop:neuron-merging`, `main.tex:419–436`):
merging a bucket `B` in hidden layer `k ∈ [L - 1]` of a concrete DNN `f` using valid output
bounds `I ⊇ ℋ*_k` produces an abstract network `f̂` satisfying `f(x) ∈ f̂(x)` for all `x ∈ P`
and transferring `unsat` from `f̂` to `f`. -/
theorem prop_neuron_merging {L nIn nOut : ℕ} (f : DNN (L + 2) nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) (k : Fin (L + 1))
    (B : Finset (Fin (f.toAbstract.width k.castSucc.succ)))
    (I : Set (Fin (f.toAbstract.width k.castSucc.succ) → ℝ))
    (hI : f.toAbstract.evalHiddenSet P k.castSucc.succ ⊆ I) :
    let g := f.toAbstract.mergeAt k B I
    (∀ x ∈ P, f.eval x ∈ g.eval x) ∧
    (∀ x ∈ P, f.toAbstract.eval x ⊆ g.eval x) ∧
    AbstractDNN.OverApprox f g P Q := by
  intro g
  have hsub : ∀ x ∈ P, f.toAbstract.eval x ⊆ g.eval x := by
    intro x hx
    rw [AbstractDNN.eval_eq_evalSet, AbstractDNN.eval_eq_evalSet]
    have hxI : f.toAbstract.evalHiddenSet {x} k.castSucc.succ ⊆ I :=
      (f.toAbstract.evalHiddenSet_mono (Set.singleton_subset_iff.mpr hx) _).trans hI
    have h0 : f.toAbstract.layerErrBoundAt k.succ = {0} :=
      AbstractDNN.toAbstract_layerErrBoundAt f k.succ
    have hacc := f.toAbstract.evalSet_subset_mergeAtAccum k B I hxI
    rw [f.toAbstract.mergeAtAccum_eq_mergeAt k B I h0] at hacc
    exact hacc
  have hmem : ∀ x ∈ P, f.eval x ∈ g.eval x := fun x hx ↦ hsub x hx (f.eval_mem_toAbstract x)
  exact ⟨hmem, hsub, AbstractDNN.overApprox_of_mem hmem⟩

/-- **Repaired Corollary 1 (Sequential / Fresh-Layer Form)**
(`lem:abstraction-correctnes-conditions`, `main.tex:462–476`):
given an abstract DNN `g` whose next layer `k + 1` still has trivial error `{0}` (as holds when
Proposition 1 has only been applied to strictly earlier layers `k' < k`) and a bound `I`
containing the *abstract* layer-`k` reachable set `ℋ̂_k(P)`, merging layer `k` via literal
Proposition 1 (`mergeAt`) yields `∀ x ∈ P, g(x) ⊆ g'(x)` and `unsat(g') → unsat(g)`. -/
theorem cor_abstraction_correctness_fresh {L nIn nOut : ℕ} (g : AbstractDNN (L + 2) nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) (k : Fin (L + 1))
    (B : Finset (Fin (g.width k.castSucc.succ)))
    (I : Set (Fin (g.width k.castSucc.succ) → ℝ))
    (h0 : g.layerErrBoundAt k.succ = {0})
    (hI : g.evalHiddenSet P k.castSucc.succ ⊆ I) :
    let g' := g.mergeAt k B I
    (∀ x ∈ P, g.eval x ⊆ g'.eval x) ∧ (g'.Unsat P Q → g.Unsat P Q) := by
  intro g'
  have hsub : ∀ x ∈ P, g.eval x ⊆ g'.eval x := by
    intro x hx
    rw [AbstractDNN.eval_eq_evalSet, AbstractDNN.eval_eq_evalSet]
    have hxI : g.evalHiddenSet {x} k.castSucc.succ ⊆ I :=
      (g.evalHiddenSet_mono (Set.singleton_subset_iff.mpr hx) _).trans hI
    have hacc := g.evalSet_subset_mergeAtAccum k B I hxI
    rw [g.mergeAtAccum_eq_mergeAt k B I h0] at hacc
    exact hacc
  exact ⟨hsub, AbstractDNN.unsat_of_subset hsub⟩

/-- **Repaired Corollary 1 (General Accumulating Form)**:
using Minkowski-sum accumulation (`mergeAtAccum`), merging layer `k` preserves `g(x) ⊆ g'(x)` and
transfers `unsat` even when layer `k` was already merged previously (`k' ≤ k`), requiring only
that `I` bounds the current abstract layer-`k` reachable set `ℋ̂_k(P)`. -/
theorem cor_abstraction_correctness_accum {L nIn nOut : ℕ} (g : AbstractDNN (L + 2) nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ)) (k : Fin (L + 1))
    (B : Finset (Fin (g.width k.castSucc.succ)))
    (I : Set (Fin (g.width k.castSucc.succ) → ℝ))
    (hI : g.evalHiddenSet P k.castSucc.succ ⊆ I) :
    let g' := g.mergeAtAccum k B I
    (∀ x ∈ P, g.eval x ⊆ g'.eval x) ∧ (g'.Unsat P Q → g.Unsat P Q) := by
  intro g'
  have hsub : ∀ x ∈ P, g.eval x ⊆ g'.eval x := by
    intro x hx
    rw [AbstractDNN.eval_eq_evalSet, AbstractDNN.eval_eq_evalSet]
    have hxI : g.evalHiddenSet {x} k.castSucc.succ ⊆ I :=
      (g.evalHiddenSet_mono (Set.singleton_subset_iff.mpr hx) _).trans hI
    exact g.evalSet_subset_mergeAtAccum k B I hxI
  exact ⟨hsub, AbstractDNN.unsat_of_subset hsub⟩

/-! ### Hyperrectangle IBP multi-layer merging (`BoxAbstractDNN.mergeAtIBP`) -/

namespace BoxAbstractDNN

/-- Read the bias-error box of layer `j + 1` of a `BoxAbstractDNN`. -/
def layerErrBoxAt : {L nIn nOut : ℕ} → (g : BoxAbstractDNN (L + 1) nIn nOut) → (j : Fin (L + 1)) →
    Box (g.width j.succ)
  | 0, _, _, .cons l .nil, ⟨0, _⟩ => l.errBox
  | _ + 1, _, _, .cons l (.cons _ _), ⟨0, _⟩ => l.errBox
  | _ + 1, _, _, .cons _ (.cons l' rest), ⟨j + 1, hj⟩ =>
      (BoxAbstractDNN.cons l' rest).layerErrBoxAt ⟨j, by omega⟩

/-- Error box of a 1-layer `BoxAbstractDNN` at index `0`. -/
@[simp]
theorem layerErrBoxAt_cons_nil_zero {n₀ n₁ : ℕ} (l : BoxAbstractLayer n₀ n₁) :
    (BoxAbstractDNN.cons l .nil).layerErrBoxAt 0 = l.errBox := by rfl

/-- Error box of a multi-layer `BoxAbstractDNN` at index `0`. -/
@[simp]
theorem layerErrBoxAt_cons_cons_zero {L n₀ n₁ n₂ n₃ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (l₂ : BoxAbstractLayer n₁ n₂) (rest : BoxAbstractDNN L n₂ n₃) :
    (BoxAbstractDNN.cons l₁ (.cons l₂ rest)).layerErrBoxAt 0 = l₁.errBox := by rfl

/-- Error box of a multi-layer `BoxAbstractDNN` at index `j.succ`. -/
@[simp]
theorem layerErrBoxAt_cons_cons_succ {L n₀ n₁ n₂ n₃ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (l₂ : BoxAbstractLayer n₁ n₂) (rest : BoxAbstractDNN L n₂ n₃) (j : Fin (L + 1)) :
    (BoxAbstractDNN.cons l₁ (.cons l₂ rest)).layerErrBoxAt j.succ =
      (BoxAbstractDNN.cons l₂ rest).layerErrBoxAt j := by rfl

/-- Literal IBP neuron merging at hidden layer `k` of a `BoxAbstractDNN`. -/
@[expose]
def mergeAtIBP : {L nIn nOut : ℕ} → (g : BoxAbstractDNN (L + 2) nIn nOut) → (k : Fin (L + 1)) →
    Finset (Fin (g.width k.castSucc.succ)) → Box (g.width k.castSucc.succ) →
    BoxAbstractDNN (L + 2) nIn nOut
  | 0, _, _, .cons l₁ (.cons l₂ .nil), ⟨0, _⟩, B, I =>
      .cons (mergeBoxLayerFirst l₁ B) (.cons (mergeBoxLayerSecond l₂ B I) .nil)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨0, _⟩, B, I =>
      .cons (mergeBoxLayerFirst l₁ B) (.cons (mergeBoxLayerSecond l₂ B I) rest)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨k + 1, hk⟩, B, I =>
      .cons l₁ (mergeAtIBP (.cons l₂ rest) ⟨k, by omega⟩ B I)

/-- Accumulating IBP neuron merging at hidden layer `k` of a `BoxAbstractDNN`. -/
@[expose]
def mergeAtAccumIBP : {L nIn nOut : ℕ} → (g : BoxAbstractDNN (L + 2) nIn nOut) →
    (k : Fin (L + 1)) → Finset (Fin (g.width k.castSucc.succ)) → Box (g.width k.castSucc.succ) →
    BoxAbstractDNN (L + 2) nIn nOut
  | 0, _, _, .cons l₁ (.cons l₂ .nil), ⟨0, _⟩, B, I =>
      .cons (mergeBoxLayerFirst l₁ B) (.cons (mergeBoxLayerSecondAccum l₂ B I) .nil)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨0, _⟩, B, I =>
      .cons (mergeBoxLayerFirst l₁ B) (.cons (mergeBoxLayerSecondAccum l₂ B I) rest)
  | _ + 1, _, _, .cons l₁ (.cons l₂ rest), ⟨k + 1, hk⟩, B, I =>
      .cons l₁ (mergeAtAccumIBP (.cons l₂ rest) ⟨k, by omega⟩ B I)

/-- Monotonicity of activations is preserved by `mergeAtIBP`. -/
theorem allMonotone_mergeAtIBP :
    ∀ {L nIn nOut : ℕ} (g : BoxAbstractDNN (L + 2) nIn nOut),
      g.AllMonotone → (k : Fin (L + 1)) → (B : Finset (Fin (g.width k.castSucc.succ))) →
      (I : Box (g.width k.castSucc.succ)) →
      (g.mergeAtIBP k B I).AllMonotone
  | 0, _, _, .cons _ (.cons _ .nil), hact, ⟨0, _⟩, _, _ => hact
  | _ + 1, _, _, .cons _ (.cons _ _), hact, ⟨0, _⟩, _, _ => hact
  | _ + 1, _, _, .cons _ (.cons l₂ rest₂), hact, ⟨k + 1, hk⟩, B, I =>
      ⟨hact.1, allMonotone_mergeAtIBP (.cons l₂ rest₂) hact.2 ⟨k, by omega⟩ B I⟩

/-- When layer `k + 2` has zero error box, `mergeAtAccumIBP` equals `mergeAtIBP`. -/
theorem mergeAtAccumIBP_eq_mergeAtIBP :
    ∀ {L nIn nOut : ℕ} (g : BoxAbstractDNN (L + 2) nIn nOut)
      (k : Fin (L + 1)) (B : Finset (Fin (g.width k.castSucc.succ)))
      (I : Box (g.width k.castSucc.succ)),
      g.layerErrBoxAt k.succ = Box.zero _ →
      g.mergeAtAccumIBP k B I = g.mergeAtIBP k B I
  | 0, _, _, .cons _ (.cons l₂ .nil), ⟨0, _⟩, B, I, h0 => by
      simp only [mergeAtAccumIBP, mergeAtIBP]
      rw [mergeBoxLayerSecondAccum_eq_of_errBox_zero l₂ B I h0]
  | _ + 1, _, _, .cons _ (.cons l₂ (.cons _ _)), ⟨0, _⟩, B, I, h0 => by
      simp only [mergeAtAccumIBP, mergeAtIBP]
      rw [mergeBoxLayerSecondAccum_eq_of_errBox_zero l₂ B I h0]
  | _ + 1, _, _, .cons _ (.cons l₂ rest₂), ⟨k + 1, hk⟩, B, I, h0 => by
      simp only [mergeAtAccumIBP, mergeAtIBP]
      congr 1
      exact mergeAtAccumIBP_eq_mergeAtIBP (.cons l₂ rest₂) ⟨k, by omega⟩ B I h0

/-- Set-level over-approximation of `mergeAtAccumIBP`. -/
theorem evalSet_subset_mergeAtAccumIBP :
    ∀ {L nIn nOut : ℕ} (g : BoxAbstractDNN (L + 2) nIn nOut)
      (k : Fin (L + 1)) (B : Finset (Fin (g.width k.castSucc.succ)))
      (I : Box (g.width k.castSucc.succ)) {S : Set (Fin nIn → ℝ)},
      (∀ v ∈ g.toAbstractDNN.evalHiddenSet S k.castSucc.succ,
        (fun j ↦ v (Fin.cast (g.toAbstractDNN_width k.castSucc.succ).symm j)) ∈ I) →
      g.toAbstractDNN.evalSet S ⊆ (g.mergeAtAccumIBP k B I).toAbstractDNN.evalSet S
  | 0, _, _, @BoxAbstractDNN.cons _ _ n₁ _ l₁ (.cons l₂ .nil), ⟨0, hk⟩, B, I, S, hI => by
      let I' : Box n₁ := I
      have hI' : l₁.toAbstractLayer.evalSet S ⊆ (I' : Set (Fin n₁ → ℝ)) := by
        intro v hv
        have hv' : v ∈ (BoxAbstractDNN.cons l₁ (.cons l₂ .nil)).toAbstractDNN.evalHiddenSet S
            (⟨0, hk⟩ : Fin 1).castSucc.succ := by
          change v ∈ (AbstractDNN.cons l₁.toAbstractLayer
            (.cons l₂.toAbstractLayer .nil)).evalHiddenSet S (⟨0, hk⟩ : Fin 1).castSucc.succ
          rw [AbstractDNN.evalHiddenSet_cons_firstHidden]
          exact hv
        exact hI v hv'
      simp only [mergeAtAccumIBP, toAbstractDNN_cons, toAbstractDNN_nil,
        AbstractDNN.evalSet_cons, AbstractDNN.evalSet_nil]
      exact mergeBoxAdjacentAccum_subset l₁ l₂ B I' hI'
  | L + 1, _, _, @BoxAbstractDNN.cons _ _ n₁ _ l₁ (.cons l₂ rest₂), ⟨0, hk⟩, B, I, S, hI => by
      let I' : Box n₁ := I
      have hI' : l₁.toAbstractLayer.evalSet S ⊆ (I' : Set (Fin n₁ → ℝ)) := by
        intro v hv
        have hv' : v ∈ (BoxAbstractDNN.cons l₁ (.cons l₂ rest₂)).toAbstractDNN.evalHiddenSet S
            (⟨0, hk⟩ : Fin (L + 2)).castSucc.succ := by
          change v ∈ (AbstractDNN.cons l₁.toAbstractLayer
            (.cons l₂.toAbstractLayer rest₂.toAbstractDNN)).evalHiddenSet S
            (⟨0, hk⟩ : Fin (L + 2)).castSucc.succ
          rw [AbstractDNN.evalHiddenSet_cons_firstHidden]
          exact hv
        exact hI v hv'
      simp only [mergeAtAccumIBP, toAbstractDNN_cons, AbstractDNN.evalSet_cons]
      exact rest₂.toAbstractDNN.evalSet_mono (mergeBoxAdjacentAccum_subset l₁ l₂ B I' hI')
  | L + 1, _, _, .cons l₁ (.cons l₂ rest₂), ⟨k + 1, hk⟩, B, I, S, hI => by
      let k' : Fin (L + 1) := ⟨k, by omega⟩
      have hI' : ∀ (v : Fin ((BoxAbstractDNN.cons l₂ rest₂).toAbstractDNN.width
            k'.castSucc.succ) → ℝ),
          v ∈ (BoxAbstractDNN.cons l₂ rest₂).toAbstractDNN.evalHiddenSet
            (l₁.toAbstractLayer.evalSet S) k'.castSucc.succ →
          (fun j ↦ v (Fin.cast ((BoxAbstractDNN.cons l₂ rest₂).toAbstractDNN_width
            k'.castSucc.succ).symm j)) ∈ I := by
        intro v hv
        have hv' : v ∈ (BoxAbstractDNN.cons l₁ (.cons l₂ rest₂)).toAbstractDNN.evalHiddenSet S
            (⟨k + 1, hk⟩ : Fin (L + 2)).castSucc.succ := by
          change v ∈ (AbstractDNN.cons l₁.toAbstractLayer
            (.cons l₂.toAbstractLayer rest₂.toAbstractDNN)).evalHiddenSet S
            (⟨k + 1, hk⟩ : Fin (L + 2)).castSucc.succ
          rw [AbstractDNN.evalHiddenSet_cons_shiftHidden]
          exact hv
        exact hI v hv'
      simp only [mergeAtAccumIBP, toAbstractDNN_cons, AbstractDNN.evalSet_cons]
      have hrec := evalSet_subset_mergeAtAccumIBP (.cons l₂ rest₂) k' B I hI'
      simpa only [toAbstractDNN_cons, AbstractDNN.evalSet_cons] using hrec

/-- Automatic IBP-driven single-step CORA merge at hidden layer `k`: computes `I` via
`g.ibpHiddenBox hact P k.castSucc.succ` and merges bucket `B` with unconditional soundness. -/
theorem mergeAtIBP_of_ibpHiddenBox_subset {L nIn nOut : ℕ} (g : BoxAbstractDNN (L + 2) nIn nOut)
    (hact : g.AllMonotone) (P : Box nIn) (k : Fin (L + 1))
    (B : Finset (Fin (g.width k.castSucc.succ))) (h0 : g.layerErrBoxAt k.succ = Box.zero _) :
    let I := g.ibpHiddenBox hact P k.castSucc.succ
    ∀ x ∈ P, g.toAbstractDNN.eval x ⊆ (g.mergeAtIBP k B I).toAbstractDNN.eval x := by
  intro I x hx
  rw [AbstractDNN.eval_eq_evalSet, AbstractDNN.eval_eq_evalSet]
  have hI : ∀ v ∈ g.toAbstractDNN.evalHiddenSet {x} k.castSucc.succ,
      (fun j ↦ v (Fin.cast (g.toAbstractDNN_width k.castSucc.succ).symm j)) ∈ I := by
    intro v hv
    have hvP : v ∈ g.toAbstractDNN.evalHiddenSet (P : Set _) k.castSucc.succ :=
      g.toAbstractDNN.evalHiddenSet_mono (Set.singleton_subset_iff.mpr hx) _ hv
    exact g.evalHiddenSet_subset_ibpHiddenBox hact P k.castSucc.succ v hvP
  have hacc := g.evalSet_subset_mergeAtAccumIBP k B I hI
  rw [g.mergeAtAccumIBP_eq_mergeAtIBP k B I h0] at hacc
  exact hacc

end BoxAbstractDNN

/-- Every layer of `f.toBoxAbstract` has zero error box. -/
theorem toBoxAbstract_layerErrBoxAt {L nIn nOut : ℕ} (f : DNN (L + 1) nIn nOut)
    (j : Fin (L + 1)) :
    f.toBoxAbstract.layerErrBoxAt j = Box.zero _ := by
  induction L generalizing nIn nOut with
  | zero =>
    cases f with
    | cons l rest =>
      cases rest
      rcases j with ⟨j, hj⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact l.toBoxAbstract_errBox
  | succ L ih =>
    cases f with
    | cons l rest =>
      cases rest with
      | cons l' rest' =>
        rcases j with ⟨j, hj⟩
        cases j with
        | zero => exact l.toBoxAbstract_errBox
        | succ j => exact ih (.cons l' rest') ⟨j, by omega⟩

/-- Proposition 1 (hyperrectangle IBP form): single-layer CORA IBP merging on a concrete DNN `f`
over-approximates `f` on `P` and transfers `unsat`. -/
theorem prop_neuron_merging_ibp {L nIn nOut : ℕ} (f : DNN (L + 2) nIn nOut)
    (hact : f.AllMonotone) (P : Box nIn) (Q : Set (Fin nOut → ℝ)) (k : Fin (L + 1))
    (B : Finset (Fin (f.toBoxAbstract.width k.castSucc.succ))) :
    let g₀ := f.toBoxAbstract
    let I := g₀.ibpHiddenBox (f.allMonotone_toBoxAbstract hact) P k.castSucc.succ
    let g := g₀.mergeAtIBP k B I
    (∀ x ∈ P, f.eval x ∈ g.toAbstractDNN.eval x) ∧
    AbstractDNN.OverApprox f g.toAbstractDNN (P : Set (Fin nIn → ℝ)) Q := by
  intro g₀ I g
  have h0 : g₀.layerErrBoxAt k.succ = Box.zero _ := toBoxAbstract_layerErrBoxAt f k.succ
  have hsub := g₀.mergeAtIBP_of_ibpHiddenBox_subset (f.allMonotone_toBoxAbstract hact) P k B h0
  have hmem : ∀ x ∈ (P : Set (Fin nIn → ℝ)), f.eval x ∈ g.toAbstractDNN.eval x := by
    intro x hx
    have h0mem : f.eval x ∈ g₀.toAbstractDNN.eval x := by
      rw [f.toBoxAbstract_toAbstractDNN]
      exact f.eval_mem_toAbstract x
    exact hsub x hx h0mem
  exact ⟨hmem, AbstractDNN.overApprox_of_mem hmem⟩

/-! ### End-to-end multi-layer merging under original-network exact bounds -/

/-- A specification of merge buckets and hidden-layer bounds across all hidden layers of a DNN. -/
inductive HiddenMergePlan : {L nIn nOut : ℕ} → DNN L nIn nOut → Type
  | nil {n : ℕ} : HiddenMergePlan (DNN.nil (n := n))
  | single {n₀ n₁ : ℕ} (l : Layer n₀ n₁) : HiddenMergePlan (DNN.cons l DNN.nil)
  | cons {L n₀ n₁ n₂ : ℕ} (l : Layer n₀ n₁) (rest : DNN (L + 1) n₁ n₂)
      (bucket : Finset (Fin n₁)) (bound : Set (Fin n₁ → ℝ))
      (tailPlan : HiddenMergePlan rest) :
      HiddenMergePlan (DNN.cons l rest)

/-- Build the final abstract DNN obtained by applying all hidden-layer merges of a
`HiddenMergePlan` sequentially from layer `1` through layer `L - 1`. -/
def applyMergePlan : {L nIn nOut : ℕ} → {f : DNN L nIn nOut} → HiddenMergePlan f →
    AbstractDNN L nIn nOut
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .single l => .cons l.toAbstract .nil
  | _, _, _, _, .cons l _ B I tailPlan =>
      match applyMergePlan tailPlan with
      | .cons l₂ restAbs =>
          .cons (mergeLayerFirst l.toAbstract B)
            (.cons (mergeLayerSecondAccum l₂ B I) restAbs)

/-- Validity predicate stating that every layer bound `I_k` in a `HiddenMergePlan` over-approximates
the *original* concrete network's exact hidden set `ℋ*_k` (`prop:neuron-merging`). -/
@[expose]
def HiddenMergePlan.ValidExact : {L nIn nOut : ℕ} → {f : DNN L nIn nOut} →
    HiddenMergePlan f → Set (Fin nIn → ℝ) → Prop
  | _, _, _, _, .nil, _ => True
  | _, _, _, _, .single _, _ => True
  | _, _, _, _, .cons l _ _ I tailPlan, P =>
      l.evalSet P ⊆ I ∧ tailPlan.ValidExact (l.evalSet P)

/-- **End-to-End Multi-Layer Soundness Under Original Exact Bounds**:
even when each `I_k` only over-approximates the *original* network's exact hidden set `ℋ*_k`
(and not the inflated intermediate abstract sets `ℋ̂_k`), sequential merging across all hidden
layers still guarantees `∀ x ∈ P, f(x) ∈ f̂(x)` and `unsat(f̂) → unsat(f)`. -/
theorem sequential_merge_end_to_end_exactBounds {L nIn nOut : ℕ} {f : DNN L nIn nOut}
    (plan : HiddenMergePlan f) (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (hvalid : plan.ValidExact P) :
    (∀ x ∈ P, f.eval x ∈ (applyMergePlan plan).eval x) ∧
    AbstractDNN.OverApprox f (applyMergePlan plan) P Q := by
  have hmem : ∀ x ∈ P, f.eval x ∈ (applyMergePlan plan).eval x := by
    clear Q
    induction plan with
    | nil =>
      intro x _
      simp [applyMergePlan]
    | single l =>
      intro x _
      simp [applyMergePlan]
    | @cons L' n₀ n₁ n₂ l rest B I tailPlan ih =>
      intro x hx
      have h1 : l.eval x ∈ l.evalSet P := by
        rw [l.evalSet_eq_image]
        exact ⟨x, hx, rfl⟩
      have htail : rest.eval (l.eval x) ∈ (applyMergePlan tailPlan).eval (l.eval x) :=
        ih (l.evalSet P) hvalid.2 (l.eval x) h1
      simp only [applyMergePlan]
      cases hEq : applyMergePlan tailPlan with
      | cons l₂ restAbs =>
        rw [hEq] at htail
        simp only [AbstractDNN.eval_eq_evalSet, AbstractDNN.evalSet_cons, DNN.eval_cons] at htail ⊢
        have hl₁ : l.toAbstract.evalSet {x} = {l.eval x} := l.toAbstract_evalSet_singleton x
        have hI_x : l.toAbstract.evalSet {x} ⊆ I := by
          rw [hl₁, Set.singleton_subset_iff]
          exact hvalid.1 h1
        have h2 : l₂.evalSet (l.toAbstract.evalSet {x}) ⊆
            (mergeLayerSecondAccum l₂ B I).evalSet ((mergeLayerFirst l.toAbstract B).evalSet {x}) :=
          mergeAdjacentAccum_subset l.toAbstract l₂ B I hI_x
        rw [hl₁] at h2
        exact restAbs.evalSet_mono h2 htail
  exact ⟨hmem, AbstractDNN.overApprox_of_mem hmem⟩

/-! ### Automated sequential IBP-driven CORA abstraction -/

/-- A list of merge buckets for every hidden layer of a `BoxAbstractDNN` (or `DNN`), supporting
sequential left-to-right CORA IBP merging. -/
inductive SequentialBuckets : {L nIn nOut : ℕ} → BoxAbstractDNN L nIn nOut → Type
  | nil {n : ℕ} : SequentialBuckets (BoxAbstractDNN.nil (n := n))
  | single {n₀ n₁ : ℕ} (l : BoxAbstractLayer n₀ n₁) :
      SequentialBuckets (BoxAbstractDNN.cons l BoxAbstractDNN.nil)
  | cons {L n₀ n₁ n₂ : ℕ} (l : BoxAbstractLayer n₀ n₁) (rest : BoxAbstractDNN (L + 1) n₁ n₂)
      (bucket : Finset (Fin n₁)) (tail : SequentialBuckets rest) :
      SequentialBuckets (BoxAbstractDNN.cons l rest)

/-- Run sequential IBP-driven CORA merging from layer `1` through layer `L - 1`, returning the
final `BoxAbstractDNN`. -/
def coraSequentialIBP {L nIn nOut : ℕ} {g : BoxAbstractDNN L nIn nOut}
    (hact : g.AllMonotone) (P : Box nIn) : SequentialBuckets g → BoxAbstractDNN L nIn nOut
  | .nil => .nil
  | .single l => .cons l .nil
  | .cons l₁ _ B (.single l₂) =>
      let I₁ := l₁.ibpStep hact.1 P
      .cons (mergeBoxLayerFirst l₁ B) (.cons (mergeBoxLayerSecondAccum l₂ B I₁) .nil)
  | .cons l₁ _ B (.cons l₂ rest₂ B₂ tail₂) =>
      let I₁ := l₁.ibpStep hact.1 P
      let l₂' := mergeBoxLayerSecondAccum l₂ B I₁
      .cons (mergeBoxLayerFirst l₁ B)
        (coraSequentialIBP (g := .cons l₂' rest₂) hact.2 (I₁.restrict Bᶜ)
          (.cons l₂' rest₂ B₂ tail₂))
termination_by L

/-- Equation lemma for `coraSequentialIBP` on a 2-layer network. -/
@[simp]
theorem coraSequentialIBP_cons_single {n₀ n₁ n₂ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (l₂ : BoxAbstractLayer n₁ n₂)
    (hact : (BoxAbstractDNN.cons l₁ (.cons l₂ .nil)).AllMonotone) (P : Box n₀)
    (B : Finset (Fin n₁)) :
    coraSequentialIBP hact P (.cons l₁ (.cons l₂ .nil) B (.single l₂)) =
      .cons (mergeBoxLayerFirst l₁ B)
        (.cons (mergeBoxLayerSecondAccum l₂ B (l₁.ibpStep hact.1 P)) .nil) := by
  rw [coraSequentialIBP]

/-- Equation lemma for `coraSequentialIBP` on a network with `≥ 3` layers. -/
@[simp]
theorem coraSequentialIBP_cons_cons {L n₀ n₁ n₂ n₃ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (l₂ : BoxAbstractLayer n₁ n₂) (rest₂ : BoxAbstractDNN (L + 1) n₂ n₃)
    (hact : (BoxAbstractDNN.cons l₁ (.cons l₂ rest₂)).AllMonotone) (P : Box n₀)
    (B : Finset (Fin n₁)) (B₂ : Finset (Fin n₂)) (tail₂ : SequentialBuckets rest₂) :
    coraSequentialIBP hact P (.cons l₁ (.cons l₂ rest₂) B (.cons l₂ rest₂ B₂ tail₂)) =
      let I₁ := l₁.ibpStep hact.1 P
      let l₂' := mergeBoxLayerSecondAccum l₂ B I₁
      .cons (mergeBoxLayerFirst l₁ B)
        (coraSequentialIBP (g := .cons l₂' rest₂)
          ⟨(mergeBoxLayerSecondAccum_act l₂ B I₁).symm ▸ hact.2.1, hact.2.2⟩
          (I₁.restrict Bᶜ) (.cons l₂' rest₂ B₂ tail₂)) := by
  rw [coraSequentialIBP]

/-- Helper: layer-1 output of `mergeBoxLayerFirst` stays inside `I₁.restrict Bᶜ`. -/
private theorem mergeBoxLayerFirst_evalSet_subset {n₀ n₁ : ℕ} (l₁ : BoxAbstractLayer n₀ n₁)
    (hl₁ : Monotone l₁.act) (P : Box n₀) (B : Finset (Fin n₁)) :
    (mergeBoxLayerFirst l₁ B).toAbstractLayer.evalSet (P : Set (Fin n₀ → ℝ)) ⊆
      ((l₁.ibpStep hl₁ P).restrict Bᶜ : Set (Fin Bᶜ.card → ℝ)) := by
  intro y hy
  rw [mergeBoxLayerFirst_toAbstractLayer, AbstractLayer.mem_evalSet_iff] at hy
  rcases hy with ⟨h₀, hh₀, e', ⟨e₁, he₁, rfl⟩, rfl⟩
  have hmem : applyAct l₁.act (l₁.weight *ᵥ h₀ + l₁.bias + e₁) ∈
      l₁.toAbstractLayer.evalSet (P : Set _) := by
    rw [AbstractLayer.mem_evalSet_iff]
    exact ⟨h₀, hh₀, e₁, he₁, by simp⟩
  have hbox : applyAct l₁.act (l₁.weight *ᵥ h₀ + l₁.bias + e₁) ∈ l₁.ibpStep hl₁ P :=
    l₁.evalSet_subset_ibpStep hl₁ P hmem
  have hres : restrictVec Bᶜ (applyAct l₁.act (l₁.weight *ᵥ h₀ + l₁.bias + e₁)) ∈
      ((l₁.ibpStep hl₁ P).restrict Bᶜ : Set (Fin Bᶜ.card → ℝ)) := by
    rw [Box.coe_restrict]
    exact ⟨_, hbox, rfl⟩
  have heq : applyAct (mergeLayerFirst l₁.toAbstractLayer B).act
      ((mergeLayerFirst l₁.toAbstractLayer B).weight *ᵥ h₀ +
        (mergeLayerFirst l₁.toAbstractLayer B).bias + restrictVec Bᶜ e₁) =
      restrictVec Bᶜ (applyAct l₁.act (l₁.weight *ᵥ h₀ + l₁.bias + e₁)) := by
    simp only [mergeLayerFirst_act, mergeLayerFirst_weight, mergeLayerFirst_bias,
      BoxAbstractLayer.toAbstractLayer_act, BoxAbstractLayer.toAbstractLayer_weight,
      BoxAbstractLayer.toAbstractLayer_bias]
    rw [restrictVec_applyAct, restrictVec_add, restrictVec_add, restrictVec_mulVec]
  rw [heq]
  exact hres

/-- Soundness of automated sequential IBP CORA abstraction: for every input `x ∈ P`,
`g.toAbstractDNN.eval x ⊆ (coraSequentialIBP hact P buckets).toAbstractDNN.eval x`. -/
theorem coraSequentialIBP_subset {L nIn nOut : ℕ} {g : BoxAbstractDNN L nIn nOut}
    (hact : g.AllMonotone) (P : Box nIn) (buckets : SequentialBuckets g) :
    ∀ x ∈ P, g.toAbstractDNN.eval x ⊆ (coraSequentialIBP hact P buckets).toAbstractDNN.eval x := by
  induction L generalizing nIn nOut with
  | zero =>
    cases buckets
    intro x _
    simp only [coraSequentialIBP]
    exact Set.Subset.rfl
  | succ L ih =>
    cases buckets with
    | single l =>
      intro x _
      simp only [coraSequentialIBP]
      exact Set.Subset.rfl
    | @cons L' n₀ n₁ n₂ l₁ rest B tail =>
      intro x hx
      cases tail with
      | single l₂ =>
        simp only [coraSequentialIBP, BoxAbstractDNN.toAbstractDNN_cons,
          BoxAbstractDNN.toAbstractDNN_nil, AbstractDNN.eval_eq_evalSet,
          AbstractDNN.evalSet_cons, AbstractDNN.evalSet_nil]
        have hI₁ : l₁.toAbstractLayer.evalSet {x} ⊆ (l₁.ibpStep hact.1 P : Set _) :=
          (l₁.toAbstractLayer.evalSet_mono (Set.singleton_subset_iff.mpr hx)).trans
            (l₁.evalSet_subset_ibpStep hact.1 P)
        exact mergeBoxAdjacentAccum_subset l₁ l₂ B (l₁.ibpStep hact.1 P) hI₁
      | @cons L'' _ n₂' _ l₂ rest₂ B₂ tail₂ =>
        simp only [coraSequentialIBP, BoxAbstractDNN.toAbstractDNN_cons,
          AbstractDNN.eval_eq_evalSet, AbstractDNN.evalSet_cons]
        have hI₁ : l₁.toAbstractLayer.evalSet {x} ⊆ (l₁.ibpStep hact.1 P : Set _) :=
          (l₁.toAbstractLayer.evalSet_mono (Set.singleton_subset_iff.mpr hx)).trans
            (l₁.evalSet_subset_ibpStep hact.1 P)
        have hstep1 : l₂.toAbstractLayer.evalSet (l₁.toAbstractLayer.evalSet {x}) ⊆
            (mergeBoxLayerSecondAccum l₂ B (l₁.ibpStep hact.1 P)).toAbstractLayer.evalSet
              ((mergeBoxLayerFirst l₁ B).toAbstractLayer.evalSet {x}) :=
          mergeBoxAdjacentAccum_subset l₁ l₂ B (l₁.ibpStep hact.1 P) hI₁
        let l₂' := mergeBoxLayerSecondAccum l₂ B (l₁.ibpStep hact.1 P)
        let gTail := BoxAbstractDNN.cons l₂' rest₂
        have hmid : rest₂.toAbstractDNN.evalSet
              (l₂.toAbstractLayer.evalSet (l₁.toAbstractLayer.evalSet {x})) ⊆
            gTail.toAbstractDNN.evalSet
              ((mergeBoxLayerFirst l₁ B).toAbstractLayer.evalSet {x}) := by
          simp only [gTail, BoxAbstractDNN.toAbstractDNN_cons, AbstractDNN.evalSet_cons]
          exact rest₂.toAbstractDNN.evalSet_mono hstep1
        refine hmid.trans ?_
        let tailBuckets : SequentialBuckets gTail := .cons l₂' rest₂ B₂ tail₂
        have hrec := ih (g := gTail) hact.2 ((l₁.ibpStep hact.1 P).restrict Bᶜ) tailBuckets
        have hS : (mergeBoxLayerFirst l₁ B).toAbstractLayer.evalSet {x} ⊆
            ((l₁.ibpStep hact.1 P).restrict Bᶜ : Set _) :=
          ((mergeBoxLayerFirst l₁ B).toAbstractLayer.evalSet_mono
            (Set.singleton_subset_iff.mpr hx)).trans
            (mergeBoxLayerFirst_evalSet_subset l₁ hact.1 P B)
        rw [AbstractDNN.evalSet_eq_biUnion, AbstractDNN.evalSet_eq_biUnion]
        intro y hy
        rcases Set.mem_iUnion₂.mp hy with ⟨z, hz, hyz⟩
        exact Set.mem_iUnion₂.mpr ⟨z, hz, hrec z (hS hz) hyz⟩

/-- End-to-end over-approximation of `coraSequentialIBP` starting from a concrete DNN `f`. -/
theorem coraSequentialIBP_overApprox {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (hact : f.AllMonotone) (P : Box nIn) (Q : Set (Fin nOut → ℝ))
    (buckets : SequentialBuckets f.toBoxAbstract) :
    let g := coraSequentialIBP (f.allMonotone_toBoxAbstract hact) P buckets
    (∀ x ∈ P, f.eval x ∈ g.toAbstractDNN.eval x) ∧
    AbstractDNN.OverApprox f g.toAbstractDNN (P : Set (Fin nIn → ℝ)) Q := by
  intro g
  have hsub := coraSequentialIBP_subset (f.allMonotone_toBoxAbstract hact) P buckets
  have hmem : ∀ x ∈ (P : Set (Fin nIn → ℝ)), f.eval x ∈ g.toAbstractDNN.eval x := by
    intro x hx
    have h0 : f.eval x ∈ f.toBoxAbstract.toAbstractDNN.eval x := by
      rw [f.toBoxAbstract_toAbstractDNN]
      exact f.eval_mem_toAbstract x
    exact hsub x hx h0
  exact ⟨hmem, AbstractDNN.overApprox_of_mem hmem⟩

end Papers.arxiv_2506_09455
