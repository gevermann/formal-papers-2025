module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Davarnia, Mohammadreza Kiaghadi, "A
   Graphical Global Optimization Framework for Parameter Estimation of Statistical Models with
   Nonconvex Regularization Functions", arXiv:2505.03899, https://arxiv.org/abs/2505.03899v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03899.AlgorithmDD

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Relaxed Decision Diagrams: Node Merging, Figure 1 Witness, and Width Control

This module formalizes the node-merging relaxation (`StateBoundDD.mergeNodes`), the
three-dimensional $\ell_1$-norm instance of Figure 1 (`figAlg1DD`), and the off-by-one
width-control counterexample for Remark 1 (`algDD_layerWidth_succ_not_le_of_next_card_one`) from
Danial Davarnia and Mohammadreza Kiaghadi, *A Graphical Global Optimization Framework for Parameter
Estimation of Statistical Models with Nonconvex Regularization Functions* (`arXiv:2505.03899v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_03899.MergedNode`, `Papers.arxiv_2505_03899.mergedProj`,
  `Papers.arxiv_2505_03899.mergeNodesDD`, `Papers.arxiv_2505_03899.StateBoundDD.mergeNodes`:
  node-merging relaxation on an internal layer preserving all encoded paths and convex-hull
  inclusion while strictly reducing width whenever at least two nodes are merged.
* `Papers.arxiv_2505_03899.figAlg1Lower`, `Papers.arxiv_2505_03899.figAlg1Upper`,
  `Papers.arxiv_2505_03899.figAlg1SubLower`, `Papers.arxiv_2505_03899.figAlg1SubUpper`,
  `Papers.arxiv_2505_03899.figAlg1DD`, `Papers.arxiv_2505_03899.figAlg1_layerWidths`,
  `Papers.arxiv_2505_03899.figAlg1_width`,
  `Papers.arxiv_2505_03899.figAlg1_feasibleSet_subset_convexHull`,
  `Papers.arxiv_2505_03899.figAlg1_solSet_mem_witness`,
  `Papers.arxiv_2505_03899.figAlg1_not_mem_convexHull`: concrete width-6 three-layer witness
  for $\{ x \in [-7, 8]^3 \mid \|x\|_1 \le 4 \}$.
* `Papers.arxiv_2505_03899.algDD_layerWidth_succ_not_le_of_next_card_one`: compiling
  counterexample to the off-by-one $|L_{k+1}| = 1$ index in Remark 1.

## Source correspondence

Corresponds to `sample_paper.tex` (`arXiv:2505.03899v1`),
Section 4.1:
* Remark 1: `StateBoundDD.mergeNodes`,
  `StateBoundDD.mergeNodes_state_merged`, `StateBoundDD.mergeNodes_layerWidth_add`,
  `StateBoundDD.mergeNodes_layerWidth_lt`, `StateBoundDD.mergeNodes_solSet_subset`,
  `algDD_layerWidth_succ_not_le_of_next_card_one`.
* Figure 1: `figAlg1DD`, `figAlg1_feasibleSet_eq_lpNorm`, `figAlg1_cover`,
  `figAlg1_feasibleSet_subset_convexHull`, `figAlg1_stateSet_one`, `figAlg1_stateSet_two`,
  `figAlg1_layerWidths`, `figAlg1_width`, `figAlg1_solSet_mem_witness`, `figAlg1_solSet_nonempty`,
  `figAlg1_not_mem_convexHull`.

## Formalization Notes

In `arXiv:2505.03899v1`, Section 4.1, Remark 1, when node layer $k$
($\mathcal{U}_k$) reaches width $W$, the printed text writes $|L_{k+1}| = 1$ to control the width
of layer $k + 1$ ($\mathcal{U}_{k+1}$). Under Algorithm 1, transitions out of $\mathcal{U}_k$ use
$L_k$ rather than $L_{k+1}$: `algDD_layerWidth_succ_le_of_le` proves the sharp bound under
$|L_k| = 1$, while `algDD_layerWidth_succ_not_le_of_next_card_one` refutes the literal
$|L_{k+1}| = 1$ statement.
-/

@[expose] public section

namespace Papers.arxiv_2505_03899

/-! ### 1. Node-merging relaxations for width control -/

section NodeMerging

/-- Node carrier type after merging a subset `S` of nodes in an internal layer into a single
representative node `none`. -/
abbrev MergedNode {n : ℕ} (dd : DecisionDiagram n) (S : Finset dd.Node) : Type :=
  Option { u : dd.Node // u ∉ S }

/-- Projection sending every node `u ∈ S` to the merged representative `none` and every other
node `u ∉ S` to `some ⟨u, hu⟩`. -/
def mergedProj {n : ℕ} (dd : DecisionDiagram n) (S : Finset dd.Node) (u : dd.Node) :
    MergedNode dd S :=
  if hu : u ∈ S then none else some ⟨u, hu⟩

@[simp, grind =]
lemma mergedProj_of_mem {n : ℕ} {dd : DecisionDiagram n} {S : Finset dd.Node} {u : dd.Node}
    (hu : u ∈ S) : mergedProj dd S u = none := by
  rw [mergedProj]; split_ifs; rfl

@[simp, grind =]
lemma mergedProj_of_notMem {n : ℕ} {dd : DecisionDiagram n} {S : Finset dd.Node} {u : dd.Node}
    (hu : u ∉ S) : mergedProj dd S u = some ⟨u, hu⟩ := by
  rw [mergedProj]; split_ifs; rfl

/-- Layer assignment on `MergedNode dd S` placing the merged representative `none` in layer
`k0.castSucc`. -/
def mergedNodeLayer {n : ℕ} (dd : DecisionDiagram n) (S : Finset dd.Node) (k0 : Fin n) :
    MergedNode dd S → Fin (n + 1)
  | none => k0.castSucc
  | some u => dd.nodeLayer u.1

/-- Underlying `DecisionDiagram` obtained by merging all nodes in `S` (lying in internal layer
`k0.castSucc`) into `none`. -/
def mergeNodesDD {n : ℕ} (dd : DecisionDiagram n) (k0 : Fin n) (hk0 : 0 < k0.1)
    (S : Finset dd.Node) (hSlay : ∀ v ∈ S, dd.nodeLayer v = k0.castSucc) : DecisionDiagram n :=
  let hroot_not : dd.root ∉ S := fun h ↦ by
    have hl := congrArg Fin.val (hSlay dd.root h)
    simp only [DecisionDiagram.root_layer, Fin.val_zero, Fin.val_castSucc] at hl; omega
  let hterm_not : dd.terminal ∉ S := fun h ↦ by
    have hl := congrArg Fin.val (hSlay dd.terminal h)
    simp only [DecisionDiagram.terminal_layer, Fin.val_last, Fin.val_castSucc] at hl
    have := k0.isLt; omega
  let hlay_proj : ∀ u : dd.Node,
      mergedNodeLayer dd S k0 (mergedProj dd S u) = dd.nodeLayer u := fun u ↦ by
    by_cases hu : u ∈ S <;> simp [hu, mergedNodeLayer, hSlay]
  { Node := MergedNode dd S
    Arc := dd.Arc
    nodeLayer := mergedNodeLayer dd S k0
    arcLayer := dd.arcLayer
    tail := fun a ↦ mergedProj dd S (dd.tail a)
    head := fun a ↦ mergedProj dd S (dd.head a)
    label := dd.label
    root := some ⟨dd.root, hroot_not⟩
    terminal := some ⟨dd.terminal, hterm_not⟩
    root_layer := dd.root_layer
    terminal_layer := dd.terminal_layer
    tail_layer := fun a ↦ by rw [hlay_proj, dd.tail_layer]
    head_layer := fun a ↦ by rw [hlay_proj, dd.head_layer] }

private lemma mem_mergeNodesDD_nodeLayerSet {n : ℕ} {dd : DecisionDiagram n} {k0 : Fin n}
    {hk0 : 0 < k0.1} {S : Finset dd.Node}
    {hSlay : ∀ v ∈ S, dd.nodeLayer v = k0.castSucc} {i : Fin (n + 1)}
    (u : (mergeNodesDD dd k0 hk0 S hSlay).Node) :
    u ∈ (mergeNodesDD dd k0 hk0 S hSlay).nodeLayerSet i ↔
      mergedNodeLayer dd S k0 u = i := by
  rw [DecisionDiagram.mem_nodeLayerSet_iff]; rfl

private def unmergeNode {n : ℕ} (dd : DecisionDiagram n) (S : Finset dd.Node) :
    MergedNode dd S → dd.Node
  | none => dd.root
  | some v => v.1

namespace StateBoundDD

/-- Merge a nonempty subset `S` of nodes in internal layer `k0.castSucc` (`0 < k0.1`) of a
`StateBoundDD` into a single node `none` whose state value is $\min_{v \in S} s(v)$. -/
noncomputable def mergeNodes {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (k0 : Fin n) (hk0 : 0 < k0.1) (S : Finset rd.dd.Node) (hS : S.Nonempty)
    (hSlay : ∀ v ∈ S, rd.dd.nodeLayer v = k0.castSucc) :
    StateBoundDD n η β L lSub uSub :=
  let hterm_not : rd.dd.terminal ∉ S := fun h ↦ by
    have hl := congrArg Fin.val (hSlay rd.dd.terminal h)
    simp only [DecisionDiagram.terminal_layer, Fin.val_last, Fin.val_castSucc] at hl
    have := k0.isLt; omega
  let hlay_proj : ∀ u : rd.dd.Node,
      mergedNodeLayer rd.dd S k0 (mergedProj rd.dd S u) = rd.dd.nodeLayer u := fun u ↦ by
    by_cases hu : u ∈ S <;> simp [hu, mergedNodeLayer, hSlay]
  let state' : MergedNode rd.dd S → ℝ
    | none => S.inf' hS rd.state
    | some u => rd.state u.1
  have hstate_proj : ∀ u : rd.dd.Node, state' (mergedProj rd.dd S u) ≤ rd.state u := fun u ↦ by
    by_cases hu : u ∈ S <;> simp [hu, state', Finset.inf'_le rd.state]
  { dd := mergeNodesDD rd.dd k0 hk0 S hSlay
    state := state'
    state_root := rd.state_root
    step_arcs := fun k hk u hlay j ↦ by
      cases u with
      | none =>
          obtain ⟨umin, humin_mem, humin_eq⟩ := Finset.exists_mem_eq_inf' hS rd.state
          have hlay_umin : rd.dd.nodeLayer umin = k.castSucc :=
            (hSlay umin humin_mem).trans hlay
          obtain ⟨v, aL, aU, hvl, hvs, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            rd.step_arcs k hk umin hlay_umin j
          refine ⟨mergedProj rd.dd S v, aL, aU,
            by dsimp [mergeNodesDD]; rw [hlay_proj, hvl],
            by calc state' (mergedProj rd.dd S v) ≤ rd.state v := hstate_proj v
                _ ≤ state' none + stateStep (η k) (lSub k j) (uSub k j) := by
                  simpa [state', humin_eq] using hvs,
            h1, h2,
            by dsimp [mergeNodesDD]; rw [h3, mergedProj_of_mem humin_mem],
            by dsimp [mergeNodesDD]; rw [h4, mergedProj_of_mem humin_mem],
            by dsimp [mergeNodesDD]; rw [h5], by dsimp [mergeNodesDD]; rw [h6], h7, h8⟩
      | some u =>
          obtain ⟨v, aL, aU, hvl, hvs, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            rd.step_arcs k hk u.1 hlay j
          refine ⟨mergedProj rd.dd S v, aL, aU,
            by dsimp [mergeNodesDD]; rw [hlay_proj, hvl], (hstate_proj v).trans hvs,
            h1, h2,
            by dsimp [mergeNodesDD]; rw [h3, mergedProj_of_notMem u.2],
            by dsimp [mergeNodesDD]; rw [h4, mergedProj_of_notMem u.2],
            by dsimp [mergeNodesDD]; rw [h5], by dsimp [mergeNodesDD]; rw [h6], h7, h8⟩
    term_arcs := fun hn u hlay j hβ ↦ by
      cases u with
      | none =>
          obtain ⟨umin, humin_mem, humin_eq⟩ := Finset.exists_mem_eq_inf' hS rd.state
          have hlay_umin : rd.dd.nodeLayer umin =
              (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n).castSucc :=
            (hSlay umin humin_mem).trans hlay
          have hβ' : rd.state umin + stateStep (η ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
              (lSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j)
              (uSub ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ j) ≤ β := by
            simpa [state', humin_eq] using hβ
          obtain ⟨aL, aU, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            rd.term_arcs hn umin hlay_umin j hβ'
          refine ⟨aL, aU, h1, h2,
            by dsimp [mergeNodesDD]; rw [h3, mergedProj_of_mem humin_mem],
            by dsimp [mergeNodesDD]; rw [h4, mergedProj_of_mem humin_mem],
            by dsimp [mergeNodesDD]; rw [h5, mergedProj_of_notMem hterm_not],
            by dsimp [mergeNodesDD]; rw [h6, mergedProj_of_notMem hterm_not], h7, h8⟩
      | some u =>
          obtain ⟨aL, aU, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
            rd.term_arcs hn u.1 hlay j hβ
          refine ⟨aL, aU, h1, h2,
            by dsimp [mergeNodesDD]; rw [h3, mergedProj_of_notMem u.2],
            by dsimp [mergeNodesDD]; rw [h4, mergedProj_of_notMem u.2],
            by dsimp [mergeNodesDD]; rw [h5, mergedProj_of_notMem hterm_not],
            by dsimp [mergeNodesDD]; rw [h6, mergedProj_of_notMem hterm_not], h7, h8⟩ }

/-- The merged representative node of `S` carries state value $\min_{v \in S} s(v)$. -/
theorem mergeNodes_state_merged {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (k0 : Fin n) (hk0 : 0 < k0.1) (S : Finset rd.dd.Node) (hS : S.Nonempty)
    (hSlay : ∀ v ∈ S, rd.dd.nodeLayer v = k0.castSucc) :
    ∀ v ∈ S, (rd.mergeNodes k0 hk0 S hS hSlay).state (mergedProj rd.dd S v) =
      S.inf' hS rd.state := fun _ hv ↦ by
  rw [mergedProj_of_mem hv]; rfl

/-- Merging nodes in layer `k0.castSucc` leaves the width of every other layer `i ≠ k0.castSucc`
unchanged. -/
theorem mergeNodes_layerWidth_eq_of_ne {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (k0 : Fin n) (hk0 : 0 < k0.1) (S : Finset rd.dd.Node) (hS : S.Nonempty)
    (hSlay : ∀ v ∈ S, rd.dd.nodeLayer v = k0.castSucc)
    {i : Fin (n + 1)} (hi : i ≠ k0.castSucc) :
    (rd.mergeNodes k0 hk0 S hS hSlay).dd.layerWidth i = rd.dd.layerWidth i := by
  rw [DecisionDiagram.layerWidth_def, DecisionDiagram.layerWidth_def]
  change ((mergeNodesDD rd.dd k0 hk0 S hSlay).nodeLayerSet i).card = (rd.dd.nodeLayerSet i).card
  refine Finset.card_bij (fun u _ ↦ unmergeNode rd.dd S u)
    (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_mergeNodesDD_nodeLayerSet] at hu
    cases h : (u : MergedNode rd.dd S) with
    | none => simp [mergedNodeLayer, h] at hu; exact False.elim (hi hu.symm)
    | some v =>
        simp only [unmergeNode, h, mergedNodeLayer] at hu ⊢
        rw [DecisionDiagram.mem_nodeLayerSet_iff]; exact hu
  · rw [mem_mergeNodesDD_nodeLayerSet] at hu₁ hu₂
    cases h₁ : (u₁ : MergedNode rd.dd S) with
    | none => simp [mergedNodeLayer, h₁] at hu₁; exact False.elim (hi hu₁.symm)
    | some v₁ =>
        cases h₂ : (u₂ : MergedNode rd.dd S) with
        | none => simp [mergedNodeLayer, h₂] at hu₂; exact False.elim (hi hu₂.symm)
        | some v₂ =>
            simp only [unmergeNode, h₁, h₂] at h
            have hv12 : v₁ = v₂ := Subtype.ext h; subst hv12; rfl
  · have hv_not : v ∉ S := fun hmem ↦
      hi (((DecisionDiagram.mem_nodeLayerSet_iff _).mp hv).symm.trans (hSlay v hmem))
    let u : (mergeNodesDD rd.dd k0 hk0 S hSlay).Node := (some ⟨v, hv_not⟩ : MergedNode rd.dd S)
    refine ⟨u, ?_, rfl⟩
    rw [mem_mergeNodesDD_nodeLayerSet]; exact (DecisionDiagram.mem_nodeLayerSet_iff _).mp hv

/-- Exact node-count identity in the merged layer `k0.castSucc`:
`width_merged + S.card = width_orig + 1`. -/
theorem mergeNodes_layerWidth_add {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (k0 : Fin n) (hk0 : 0 < k0.1) (S : Finset rd.dd.Node) (hS : S.Nonempty)
    (hSlay : ∀ v ∈ S, rd.dd.nodeLayer v = k0.castSucc) :
    (rd.mergeNodes k0 hk0 S hS hSlay).dd.layerWidth k0.castSucc + S.card =
      rd.dd.layerWidth k0.castSucc + 1 := by
  rw [DecisionDiagram.layerWidth_def, DecisionDiagram.layerWidth_def]
  let dd' := mergeNodesDD rd.dd k0 hk0 S hSlay
  change (dd'.nodeLayerSet k0.castSucc).card + S.card = (rd.dd.nodeLayerSet k0.castSucc).card + 1
  let noneNode : dd'.Node := (none : MergedNode rd.dd S)
  have herase_card : (dd'.nodeLayerSet k0.castSucc).card =
      ((dd'.nodeLayerSet k0.castSucc).erase noneNode).card + 1 :=
    (Finset.card_erase_add_one ((mem_mergeNodesDD_nodeLayerSet noneNode).mpr rfl)).symm
  have hSsub : S ⊆ rd.dd.nodeLayerSet k0.castSucc := fun v hv ↦
    (DecisionDiagram.mem_nodeLayerSet_iff _).mpr (hSlay v hv)
  have hsdiff_card : ((dd'.nodeLayerSet k0.castSucc).erase noneNode).card =
      (rd.dd.nodeLayerSet k0.castSucc \ S).card := by
    refine Finset.card_bij (fun u _ ↦ unmergeNode rd.dd S u)
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun v hv ↦ ?_)
    · have hmem := (Finset.mem_erase.mp hu).2; have hne := (Finset.mem_erase.mp hu).1
      rw [mem_mergeNodesDD_nodeLayerSet] at hmem
      cases h : (u : MergedNode rd.dd S) with
      | none => exact False.elim (hne h)
      | some v =>
          simp only [unmergeNode, h, mergedNodeLayer] at hmem ⊢
          rw [Finset.mem_sdiff, DecisionDiagram.mem_nodeLayerSet_iff]; exact ⟨hmem, v.2⟩
    · have hne₁ := (Finset.mem_erase.mp hu₁).1; have hne₂ := (Finset.mem_erase.mp hu₂).1
      cases h₁ : (u₁ : MergedNode rd.dd S) with
      | none => exact False.elim (hne₁ h₁)
      | some v₁ =>
          cases h₂ : (u₂ : MergedNode rd.dd S) with
          | none => exact False.elim (hne₂ h₂)
          | some v₂ =>
              simp only [unmergeNode, h₁, h₂] at h
              have hv12 : v₁ = v₂ := Subtype.ext h; subst hv12; rfl
    · rw [Finset.mem_sdiff, DecisionDiagram.mem_nodeLayerSet_iff] at hv
      let u : dd'.Node := (some ⟨v, hv.2⟩ : MergedNode rd.dd S)
      exact ⟨u, Finset.mem_erase.mpr ⟨Option.some_ne_none _,
        (mem_mergeNodesDD_nodeLayerSet u).mpr hv.1⟩, rfl⟩
  have hsdiff_add := Finset.card_sdiff_add_card_eq_card hSsub
  omega

/-- Merging a nonempty subset `S` of nodes never increases the width of layer `k0.castSucc`. -/
theorem mergeNodes_layerWidth_le {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (k0 : Fin n) (hk0 : 0 < k0.1) (S : Finset rd.dd.Node) (hS : S.Nonempty)
    (hSlay : ∀ v ∈ S, rd.dd.nodeLayer v = k0.castSucc) :
    (rd.mergeNodes k0 hk0 S hS hSlay).dd.layerWidth k0.castSucc ≤ rd.dd.layerWidth k0.castSucc := by
  have hadd := rd.mergeNodes_layerWidth_add k0 hk0 S hS hSlay
  have hcard : 1 ≤ S.card := Finset.card_pos.mpr hS; omega

/-- Merging at least two nodes (`1 < S.card`) strictly reduces the width of layer `k0.castSucc`. -/
theorem mergeNodes_layerWidth_lt {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (k0 : Fin n) (hk0 : 0 < k0.1) (S : Finset rd.dd.Node) (hS : S.Nonempty)
    (hSlay : ∀ v ∈ S, rd.dd.nodeLayer v = k0.castSucc) (hgt : 1 < S.card) :
    (rd.mergeNodes k0 hk0 S hS hSlay).dd.layerWidth k0.castSucc < rd.dd.layerWidth k0.castSucc := by
  have hadd := rd.mergeNodes_layerWidth_add k0 hk0 S hS hSlay; omega

/-- Every root-to-terminal path solution of `rd.dd` is preserved by `mergeNodes`. -/
theorem mergeNodes_solSet_subset {n : ℕ} {η : Fin n → ℝ → ℝ} {β : ℝ} {L : Fin n → Type}
    {lSub uSub : ∀ i, L i → ℝ} (rd : StateBoundDD n η β L lSub uSub)
    (k0 : Fin n) (hk0 : 0 < k0.1) (S : Finset rd.dd.Node) (hS : S.Nonempty)
    (hSlay : ∀ v ∈ S, rd.dd.nodeLayer v = k0.castSucc) (hn : 0 < n) :
    rd.dd.solSet hn ⊆ (rd.mergeNodes k0 hk0 S hS hSlay).dd.solSet hn := by
  rintro x ⟨p, rfl⟩
  let dd' := mergeNodesDD rd.dd k0 hk0 S hSlay
  have hroot_not : rd.dd.root ∉ S := fun h ↦ by
    have hl := congrArg Fin.val (hSlay rd.dd.root h)
    simp only [DecisionDiagram.root_layer, Fin.val_zero, Fin.val_castSucc] at hl; omega
  have hterm_not : rd.dd.terminal ∉ S := fun h ↦ by
    have hl := congrArg Fin.val (hSlay rd.dd.terminal h)
    simp only [DecisionDiagram.terminal_layer, Fin.val_last, Fin.val_castSucc] at hl
    have := k0.isLt; omega
  let q : RTPath dd' hn :=
    { arc := fun k ↦ p.arc k
      arcLayer_eq := p.arcLayer_eq
      tail_zero := by dsimp [dd', mergeNodesDD]; rw [p.tail_zero, mergedProj_of_notMem hroot_not]
      head_eq_tail := fun k ↦ by dsimp [dd', mergeNodesDD]; rw [p.head_eq_tail k]
      head_last := by dsimp [dd', mergeNodesDD]; rw [p.head_last, mergedProj_of_notMem hterm_not] }
  exact ⟨q, rfl⟩

end StateBoundDD

end NodeMerging

/-! ### 2. Concrete three-dimensional $\ell_1$-norm witness -/

section Figure1Witness

private lemma three_pos : 0 < 3 := by decide

/-- Lower variable bounds `l = (-7, -7, -7)` for the three-dimensional $\ell_1$-norm instance. -/
def figAlg1Lower : Fin 3 → ℝ := fun _ ↦ -7

/-- Upper variable bounds `u = (8, 8, 8)` for the three-dimensional $\ell_1$-norm instance. -/
def figAlg1Upper : Fin 3 → ℝ := fun _ ↦ 8

/-- Sub-interval lower endpoints `[-7, -2, 3]` for each coordinate. -/
def figAlg1SubLower : ∀ _ : Fin 3, Fin 3 → ℝ := fun _ j ↦
  match j with | 0 => -7 | 1 => -2 | 2 => 3

/-- Sub-interval upper endpoints `[-2, 3, 8]` for each coordinate. -/
def figAlg1SubUpper : ∀ _ : Fin 3, Fin 3 → ℝ := fun _ j ↦
  match j with | 0 => -2 | 1 => 3 | 2 => 8

/-- Decision diagram constructed for `{x ∈ [-7, 8]^3 | ‖x‖₁ ≤ 4}` under the uniform
three-interval partition `[-7, -2] ∪ [-2, 3] ∪ [3, 8]`. -/
noncomputable def figAlg1DD : DecisionDiagram 3 :=
  algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3) figAlg1SubLower figAlg1SubUpper

/-- The $\ell_1$ feasible region on `[-7, 8]^3` with budget `4` coincides with `feasibleSet`. -/
theorem figAlg1_feasibleSet_eq_lpNorm :
    { x ∈ boxSet figAlg1Lower figAlg1Upper | lpNorm 1 x ≤ 4 } =
      feasibleSet figAlg1Lower figAlg1Upper (fun _ ↦ lpScaleComponent 1) 4 := by
  simpa using lpNorm_feasibleSet_eq figAlg1Lower figAlg1Upper one_pos (by norm_num : (0 : ℝ) ≤ 4)

/-- The three sub-intervals `[-7, -2]`, `[-2, 3]`, `[3, 8]` cover `[-7, 8]` in every
coordinate. -/
theorem figAlg1_cover (i : Fin 3) :
    Set.Icc (figAlg1Lower i) (figAlg1Upper i) ⊆
      ⋃ j : Fin 3, Set.Icc (figAlg1SubLower i j) (figAlg1SubUpper i j) := by
  intro x hx
  rw [Set.mem_iUnion]
  rcases le_or_gt x (-2) with h1 | h1
  · exact ⟨0, hx.1, h1⟩
  · rcases le_or_gt x 3 with h2 | h2
    · exact ⟨1, h1.le, h2⟩
    · exact ⟨2, h2.le, hx.2⟩

/-- Convex-hull inclusion for the concrete $\ell_1$-norm instance. -/
theorem figAlg1_feasibleSet_subset_convexHull :
    convexHull ℝ (feasibleSet figAlg1Lower figAlg1Upper (fun _ ↦ lpScaleComponent 1) 4) ⊆
      convexHull ℝ (figAlg1DD.solSet three_pos) :=
  prop_convexHull three_pos (fun _ ↦ isUnivariateScale_lpScaleComponent one_pos)
    figAlg1Lower figAlg1Upper 4 (fun _ ↦ Fin 3) figAlg1SubLower figAlg1SubUpper figAlg1_cover

private lemma figAlg1_stateStep_eq (i j : Fin 3) :
    stateStep (lpScaleComponent 1) (figAlg1SubLower i j) (figAlg1SubUpper i j) =
      match j with | 0 => 2 | 1 => 0 | 2 => 3 := by
  fin_cases j
  · simp [stateStep_def, figAlg1SubLower, figAlg1SubUpper, lpScaleComponent_def]
  · simp [stateStep_def, figAlg1SubLower, figAlg1SubUpper, lpScaleComponent_def]; norm_num
  · simp [stateStep_def, figAlg1SubLower, figAlg1SubUpper, lpScaleComponent_def]

/-- Exact state values `{0, 2, 3}` in layer `1` of `figAlg1DD`. -/
theorem figAlg1_stateSet_one :
    algDDStateSet (fun _ ↦ lpScaleComponent 1) (fun _ ↦ Fin 3)
      figAlg1SubLower figAlg1SubUpper 1 = {0, 2, 3} := by
  ext s
  rw [mem_algDDStateSet_succ_iff (by omega : 0 < 3)]
  simp only [algDDStateSet_zero, Finset.mem_singleton, exists_eq_left, zero_add,
    figAlg1_stateStep_eq, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl⟩; fin_cases j <;> simp
  · rintro (rfl | rfl | rfl) <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]

/-- Exact state values `{0, 2, 3, 4, 5, 6}` in layer `2` of `figAlg1DD`. -/
theorem figAlg1_stateSet_two :
    algDDStateSet (fun _ ↦ lpScaleComponent 1) (fun _ ↦ Fin 3)
      figAlg1SubLower figAlg1SubUpper 2 = {0, 2, 3, 4, 5, 6} := by
  ext s
  rw [mem_algDDStateSet_succ_iff (by omega : 1 < 3), figAlg1_stateSet_one]
  simp only [Finset.mem_insert, Finset.mem_singleton, figAlg1_stateStep_eq]
  constructor
  · rintro ⟨t, rfl | rfl | rfl, j, rfl⟩ <;> fin_cases j <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, 1, by norm_num⟩
    · exact ⟨0, Or.inl rfl, 0, by norm_num⟩
    · exact ⟨0, Or.inl rfl, 2, by norm_num⟩
    · exact ⟨2, Or.inr (Or.inl rfl), 0, by norm_num⟩
    · exact ⟨2, Or.inr (Or.inl rfl), 2, by norm_num⟩
    · exact ⟨3, Or.inr (Or.inr rfl), 2, by norm_num⟩

/-- Exact layer widths `1, 3, 6, 1` of `figAlg1DD`. -/
theorem figAlg1_layerWidths :
    figAlg1DD.layerWidth 0 = 1 ∧ figAlg1DD.layerWidth 1 = 3 ∧
      figAlg1DD.layerWidth 2 = 6 ∧ figAlg1DD.layerWidth 3 = 1 := by
  refine ⟨algDD_layerWidth_zero three_pos _ _ _ _ _, ?_, ?_,
    algDD_layerWidth_last three_pos _ _ _ _ _⟩
  · have h1 : (1 : Fin 4) = ⟨0 + 1, by omega⟩ := rfl
    rw [figAlg1DD, h1, algDD_layerWidth_succ_of_lt _ _ _ _ _ (by omega : 0 + 1 < 3),
      figAlg1_stateSet_one]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; norm_num),
      Finset.card_singleton]
  · have h2 : (2 : Fin 4) = ⟨1 + 1, by omega⟩ := rfl
    rw [figAlg1DD, h2, algDD_layerWidth_succ_of_lt _ _ _ _ _ (by omega : 1 + 1 < 3),
      figAlg1_stateSet_two]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_singleton]

/-- Maximum width `figAlg1DD.width = 6`. -/
theorem figAlg1_width : figAlg1DD.width = 6 := by
  apply le_antisymm
  · rw [DecisionDiagram.width_def]
    exact Finset.sup_le fun i _ ↦ by fin_cases i <;> simp [figAlg1_layerWidths]
  · simpa [figAlg1_layerWidths] using DecisionDiagram.layerWidth_le_width figAlg1DD (2 : Fin 4)

/-- Concrete solution `(-2, 3, 3) ∈ Sol(figAlg1DD)`. -/
theorem figAlg1_solSet_mem_witness :
    ![(-2 : ℝ), 3, 3] ∈ figAlg1DD.solSet three_pos := by
  let d := algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3) figAlg1SubLower figAlg1SubUpper
  let a : Fin 3 → figAlg1DD.Arc := fun k ↦
    match k with
    | 0 => AlgDDArc.step 0 (by omega) ⟨0, by simp⟩ 1 false
    | 1 => AlgDDArc.step 1 (by omega)
        ⟨0, by rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, figAlg1_stateSet_one]; simp⟩ 1 true
    | 2 => AlgDDArc.term three_pos
        ⟨0, by rw [show (3 - 1 : ℕ) = 2 from rfl, figAlg1_stateSet_two]; simp⟩ 1 true
        (by rw [figAlg1_stateStep_eq]; norm_num)
  let p : RTPath figAlg1DD three_pos :=
    { arc := a
      arcLayer_eq := fun k ↦ by fin_cases k <;> rfl
      tail_zero := rfl
      head_eq_tail := fun k ↦ by
        fin_cases k
        · change d.head (AlgDDArc.step 0 _ _ 1 false) =
            d.tail (AlgDDArc.step 1 _ _ 1 true)
          rw [algDD_head_step, algDD_tail_step, algDDMkLayerNode_of_pos (by decide)]
          congr 1
          exact Subtype.ext (by simp [figAlg1_stateStep_eq])
        · change d.head (AlgDDArc.step 1 _ _ 1 true) =
            d.tail (AlgDDArc.term three_pos _ 1 true _)
          rw [algDD_head_step, algDD_tail_term, algDDMkLayerNode_of_pos (by decide)]
          congr 1
          exact Subtype.ext (by simp [figAlg1_stateStep_eq])
      head_last := rfl }
  refine ⟨p, ?_⟩
  ext k
  fin_cases k
  · change d.label (AlgDDArc.step 0 _ _ 1 false) = -2
    rw [algDD_label_step]; simp [figAlg1SubLower]
  · change d.label (AlgDDArc.step 1 _ _ 1 true) = 3
    rw [algDD_label_step]; simp [figAlg1SubUpper]
  · change d.label (AlgDDArc.term three_pos _ 1 true _) = 3
    rw [algDD_label_term]; simp [figAlg1SubUpper]

/-- Nonemptiness of `figAlg1DD.solSet`. -/
theorem figAlg1_solSet_nonempty : (figAlg1DD.solSet three_pos).Nonempty :=
  ⟨![(-2 : ℝ), 3, 3], figAlg1_solSet_mem_witness⟩

private def figAlg1Potential :
    AlgDDNode (fun _ : Fin 3 ↦ lpScaleComponent 1) (fun _ ↦ Fin 3)
      figAlg1SubLower figAlg1SubUpper → ℝ
  | .root => 0
  | .inner _ _ s => s.1
  | .terminal => 4

private lemma figAlg1Potential_mkLayerNode (k : Fin 3) {s : ℝ}
    (hs : s ∈ algDDStateSet (fun _ ↦ lpScaleComponent 1) (fun _ ↦ Fin 3)
      figAlg1SubLower figAlg1SubUpper k.1) :
    figAlg1Potential (algDDMkLayerNode k s hs) = s := by
  by_cases hk : 0 < k.1
  · rw [algDDMkLayerNode_of_pos hk]; rfl
  · have h0 : k.1 = 0 := by omega
    rw [algDDMkLayerNode_of_zero h0]
    rw [h0, algDDStateSet_zero, Finset.mem_singleton] at hs
    simp [figAlg1Potential, hs]

private lemma figAlg1_arc_label_bound (a : figAlg1DD.Arc) :
    figAlg1DD.label a ≤
      3 + 2 * (figAlg1Potential (figAlg1DD.head a) - figAlg1Potential (figAlg1DD.tail a)) := by
  have hj : ∀ (k j : Fin 3) (isUpper : Bool),
      (if isUpper then figAlg1SubUpper k j else figAlg1SubLower k j) ≤
        3 + 2 * stateStep (lpScaleComponent 1) (figAlg1SubLower k j) (figAlg1SubUpper k j) := by
    intro k j isUpper
    rw [figAlg1_stateStep_eq]
    fin_cases j <;> cases isUpper <;> simp [figAlg1SubLower, figAlg1SubUpper] <;> norm_num
  cases a with
  | step k hk s j isUpper =>
      change (algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3)
          figAlg1SubLower figAlg1SubUpper).label (.step k hk s j isUpper) ≤
        3 + 2 * (figAlg1Potential ((algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3)
            figAlg1SubLower figAlg1SubUpper).head (.step k hk s j isUpper)) -
          figAlg1Potential ((algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3)
            figAlg1SubLower figAlg1SubUpper).tail (.step k hk s j isUpper)))
      rw [algDD_label_step, algDD_head_step, algDD_tail_step, figAlg1Potential_mkLayerNode]
      simp only [figAlg1Potential]
      linarith [hj k j isUpper]
  | term hn s j isUpper hβ =>
      change (algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3)
          figAlg1SubLower figAlg1SubUpper).label (.term hn s j isUpper hβ) ≤
        3 + 2 * (figAlg1Potential ((algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3)
            figAlg1SubLower figAlg1SubUpper).head (.term hn s j isUpper hβ)) -
          figAlg1Potential ((algDD 3 (fun _ ↦ lpScaleComponent 1) 4 (fun _ ↦ Fin 3)
            figAlg1SubLower figAlg1SubUpper).tail (.term hn s j isUpper hβ)))
      rw [algDD_label_term, algDD_head_term, algDD_tail_term, figAlg1Potential_mkLayerNode]
      simp only [figAlg1Potential]
      linarith [hj ⟨3 - 1, Nat.sub_lt hn zero_lt_one⟩ j isUpper]

/-- Non-triviality of the convex-hull relaxation on `[-7, 8]^3`: the box corner `(8, 8, 8)`
belongs to `boxSet figAlg1Lower figAlg1Upper` but lies strictly outside
`convexHull ℝ (figAlg1DD.solSet three_pos)`. -/
theorem figAlg1_not_mem_convexHull :
    ![(8 : ℝ), 8, 8] ∈ boxSet figAlg1Lower figAlg1Upper ∧
      ![(8 : ℝ), 8, 8] ∉ convexHull ℝ (figAlg1DD.solSet three_pos) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [figAlg1Lower, figAlg1Upper] <;> norm_num, fun hmem ↦ ?_⟩
  let H : Set (Fin 3 → ℝ) := { x | ∑ k : Fin 3, x k ≤ 17 }
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change (∑ k : Fin 3, x k) ≤ 17 at hx
    change (∑ k : Fin 3, y k) ≤ 17 at hy
    change (∑ k : Fin 3, (a • x + b • y) k) ≤ 17
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith
  have hsub : figAlg1DD.solSet three_pos ⊆ H := by
    rintro x ⟨p, rfl⟩
    change (∑ k : Fin 3, p.point k) ≤ 17
    have htele : (∑ k : Fin 3,
        (figAlg1Potential (p.node k.succ) - figAlg1Potential (p.node k.castSucc))) = 4 := by
      rw [Fin.sum_univ_three]
      have h0p : figAlg1Potential (p.node 0) = 0 := by rw [p.node_zero]; rfl
      have h3p : figAlg1Potential (p.node 3) = 4 := by
        have h3 : (3 : Fin 4) = Fin.last 3 := rfl
        rw [h3, p.node_last]; rfl
      change (figAlg1Potential (p.node 1) - figAlg1Potential (p.node 0)) +
          (figAlg1Potential (p.node 2) - figAlg1Potential (p.node 1)) +
          (figAlg1Potential (p.node 3) - figAlg1Potential (p.node 2)) = 4
      linarith
    calc ∑ k : Fin 3, p.point k
        = ∑ k : Fin 3, figAlg1DD.label (p.arc k) := Finset.sum_congr rfl fun k _ ↦ p.point_apply k
      _ ≤ ∑ k : Fin 3, (3 + 2 * (figAlg1Potential (figAlg1DD.head (p.arc k)) -
            figAlg1Potential (figAlg1DD.tail (p.arc k)))) :=
            Finset.sum_le_sum fun k _ ↦ figAlg1_arc_label_bound (p.arc k)
      _ = 9 + 2 * ∑ k : Fin 3,
            (figAlg1Potential (p.node k.succ) - figAlg1Potential (p.node k.castSucc)) := by
            simp only [← p.node_succ, ← p.node_castSucc, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            norm_num
      _ = 17 := by rw [htele]; norm_num
  have h17 : (∑ k : Fin 3, (![(8 : ℝ), 8, 8] : Fin 3 → ℝ) k) ≤ 17 :=
    convexHull_min hsub hH_conv hmem
  norm_num [Fin.sum_univ_three] at h17

/-! ### 3. Counterexample for the Remark 1 partition-index offset -/

private def widthCtrlLen : Fin 3 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 1

private def widthCtrlSubL : ∀ i : Fin 3, Fin (widthCtrlLen i) → ℝ
  | 0, j => figAlg1SubLower 0 j
  | 1, j => figAlg1SubLower 1 j
  | 2, _ => -7

private def widthCtrlSubU : ∀ i : Fin 3, Fin (widthCtrlLen i) → ℝ
  | 0, j => figAlg1SubUpper 0 j
  | 1, j => figAlg1SubUpper 1 j
  | 2, _ => 8

/-- Counterexample for the off-by-one partition index in Remark 1: even when layer `1` (the
second 1-indexed node layer) reaches width `W = 3` and the next partition `widthCtrlL 2` has
cardinality `1`, layer `2` (branched via `widthCtrlL 1`) reaches width `6 > 3`. -/
theorem algDD_layerWidth_succ_not_le_of_next_card_one :
    ∃ (L : Fin 3 → Type) (_ : ∀ i, Fintype (L i)) (_ : ∀ i, DecidableEq (L i))
      (lSub uSub : ∀ i, L i → ℝ),
      (∀ i, (⋃ j : L i, Set.Icc (lSub i j) (uSub i j)) =
        Set.Icc (figAlg1Lower i) (figAlg1Upper i)) ∧
      (algDD 3 (fun _ ↦ lpScaleComponent 1) 4 L lSub uSub).layerWidth 1 = 3 ∧
      Fintype.card (L 2) = 1 ∧
      3 < (algDD 3 (fun _ ↦ lpScaleComponent 1) 4 L lSub uSub).layerWidth 2 := by
  have hs1 : algDDStateSet (fun _ ↦ lpScaleComponent 1) (fun i ↦ Fin (widthCtrlLen i))
      widthCtrlSubL widthCtrlSubU 1 = {0, 2, 3} := by
    rw [← figAlg1_stateSet_one]
    ext s
    simp only [mem_algDDStateSet_succ_iff (by omega : 0 < 3), algDDStateSet_zero]
    rfl
  have hs2 : algDDStateSet (fun _ ↦ lpScaleComponent 1) (fun i ↦ Fin (widthCtrlLen i))
      widthCtrlSubL widthCtrlSubU 2 = {0, 2, 3, 4, 5, 6} := by
    have hs1' : algDDStateSet (fun _ ↦ lpScaleComponent 1) (fun i ↦ Fin (widthCtrlLen i))
        widthCtrlSubL widthCtrlSubU 1 = algDDStateSet (fun _ ↦ lpScaleComponent 1)
          (fun _ ↦ Fin 3) figAlg1SubLower figAlg1SubUpper 1 :=
      hs1.trans figAlg1_stateSet_one.symm
    rw [← figAlg1_stateSet_two]
    ext s
    simp only [mem_algDDStateSet_succ_iff (by omega : 1 < 3), hs1']
    rfl
  refine ⟨fun i ↦ Fin (widthCtrlLen i), inferInstance, inferInstance,
    widthCtrlSubL, widthCtrlSubU, ?_, ?_, by decide, ?_⟩
  · intro i
    refine Set.Subset.antisymm (Set.iUnion_subset fun j x hx ↦ ?_) ?_
    · fin_cases i <;> fin_cases j <;>
        simp only [widthCtrlSubL, widthCtrlSubU, figAlg1SubLower, figAlg1SubUpper,
          figAlg1Lower, figAlg1Upper, Set.mem_Icc] at hx ⊢ <;> constructor <;> linarith
    · fin_cases i
      · exact (figAlg1_cover 0).trans (Set.iUnion_mono fun _ ↦ Set.Subset.rfl)
      · exact (figAlg1_cover 1).trans (Set.iUnion_mono fun _ ↦ Set.Subset.rfl)
      · exact fun x hx ↦ Set.mem_iUnion.mpr ⟨(0 : Fin 1), hx⟩
  · have h1 : (1 : Fin 4) = ⟨0 + 1, by omega⟩ := rfl
    rw [h1, algDD_layerWidth_succ_of_lt _ _ _ _ _ (by omega : 0 + 1 < 3), hs1]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; norm_num),
      Finset.card_singleton]
  · have h2 : (2 : Fin 4) = ⟨1 + 1, by omega⟩ := rfl
    rw [h2, algDD_layerWidth_succ_of_lt _ _ _ _ _ (by omega : 1 + 1 < 3), hs2]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num)]
    rw [Finset.card_singleton]
    omega

end Figure1Witness

end Papers.arxiv_2505_03899
