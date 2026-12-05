module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2511_16812.NoDL
public import Papers.arxiv_2511_16812.RootedForest

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming when Dependent Links Form a Forest

Formalizes **Theorem 1** of `arXiv:2511.16812`:

- `solveForestDL`: post-order tree DP (`D_↓`, `D_↑`, `P(B, k)`) over a rooted forest of dependent
  links.
- `solveForestDL_correct`: returns the exact minimum vertical link length `G.minVerticalLength`
  whenever `G.dependentGraph.IsAcyclic`.
- `solveForestDL_time_le`: runs in `O(nm)` time for `1 ≤ m` (unconditionally `O(n + nm)`).
-/

public section

open Cslib.Algorithms.Lean
open SimpleGraph

namespace Papers.arxiv_2511_16812

namespace LinkedBarChart

variable {n : ℕ} (G : LinkedBarChart n)

/-! ### 1. Semantic Subtree Cost and Decomposition -/

/-- Dependent directed edges with both endpoints inside subtree `T_v`. -/
noncomputable def subtreeDepEdges [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v : Fin n) : Finset (Fin n × Fin n) :=
  G.depDirectedEdges.filter fun p => p.1 ∈ rf.subtreeVerts v ∧ p.2 ∈ rf.subtreeVerts v

/-- Total cost of all independent blocks in `T_v` plus all dependent links with both endpoints in
`T_v` under chart stacking `σ`. -/
noncomputable def subtreeCost [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v : Fin n) (σ : G.ChartStacking) : ℝ :=
  (∑ u ∈ rf.subtreeVerts v, G.barIndepCost u (σ u)) +
  (∑ p ∈ G.subtreeDepEdges rf v, G.edgeLengthOrZero σ p)

private noncomputable def childEdgeCost [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v c : Fin n) (hc : rf.parent c = some v)
    (σ : G.ChartStacking) : ℝ :=
  let hdep : G.dependentGraph.Adj v c := rf.adj_of_parent hc
  let hadj : G.graph.Adj v c := G.dependentGraph_le hdep
  if hcv : c < v then
    G.depEdgeLambda c v hcv hadj.symm
      ((σ c).posR (G.rightIdx c v hcv hadj.symm)).val
      ((σ v).posL (G.leftIdx c v hcv hadj.symm)).val
  else
    have hvc : v < c := lt_of_le_of_ne (le_of_not_gt hcv) (G.graph.ne_of_adj hadj)
    G.depEdgeLambda v c hvc hadj
      ((σ v).posR (G.rightIdx v c hvc hadj)).val
      ((σ c).posL (G.leftIdx v c hvc hadj)).val

private lemma subtreeCost_eq_bar_add_children [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v : Fin n) (σ : G.ChartStacking) :
    G.subtreeCost rf v σ =
      G.barIndepCost v (σ v) +
      ∑ c ∈ (rf.children v).attach.toFinset,
        (G.childEdgeCost rf v c.1 ((rf.mem_children_iff v c.1).1 c.2) σ +
          G.subtreeCost rf c.1 σ) := by
  unfold subtreeCost
  have hverts : rf.subtreeVerts v =
      insert v ((rf.children v).toFinset.biUnion rf.subtreeVerts) := rf.subtreeVerts_eq v
  have hv_not_bi : v ∉ (rf.children v).toFinset.biUnion rf.subtreeVerts := by
    rw [Finset.mem_biUnion]
    rintro ⟨c, hc, hvc⟩
    exact rf.self_not_mem_child_subtreeVerts (List.mem_toFinset.1 hc) hvc
  have hdisj_ch : ((rf.children v).toFinset : Set (Fin n)).PairwiseDisjoint rf.subtreeVerts := by
    intro c₁ hc₁ c₂ hc₂ hne
    exact rf.disjoint_subtreeVerts_children (List.mem_toFinset.1 hc₁) (List.mem_toFinset.1 hc₂) hne
  have hsum_indep :
      ∑ u ∈ rf.subtreeVerts v, G.barIndepCost u (σ u) =
      G.barIndepCost v (σ v) +
      ∑ c ∈ (rf.children v).toFinset, ∑ u ∈ rf.subtreeVerts c, G.barIndepCost u (σ u) := by
    rw [hverts, Finset.sum_insert hv_not_bi, Finset.sum_biUnion hdisj_ch]
  let incEdges := G.subtreeDepEdges rf v |>.filter fun p => p.1 = v ∨ p.2 = v
  let chEdges := (rf.children v).toFinset.biUnion (G.subtreeDepEdges rf)
  have hedge_part : G.subtreeDepEdges rf v = incEdges ∪ chEdges := by
    ext p
    simp only [Finset.mem_union, incEdges, chEdges, Finset.mem_filter, Finset.mem_biUnion,
      List.mem_toFinset]
    constructor
    · intro hp
      by_cases hv : p.1 = v ∨ p.2 = v
      · exact Or.inl ⟨hp, hv⟩
      · right
        push Not at hv
        unfold subtreeDepEdges at hp
        obtain ⟨hpdep, hp1, hp2⟩ := Finset.mem_filter.1 hp
        obtain ⟨c₁, hc₁, hp1c⟩ := (rf.mem_subtreeVerts_iff_eq_or_child.1 hp1).resolve_left hv.1
        obtain ⟨c₂, hc₂, hp2c⟩ := (rf.mem_subtreeVerts_iff_eq_or_child.1 hp2).resolve_left hv.2
        have hc_eq : c₁ = c₂ := by
          by_contra hne
          exact rf.not_adj_between_distinct_children hc₁ hc₂ hne hp1c hp2c
            (G.mem_depDirectedEdges.1 hpdep).2
        subst hc_eq
        exact ⟨c₁, hc₁, Finset.mem_filter.2 ⟨hpdep, hp1c, hp2c⟩⟩
    · rintro (⟨hp, _⟩ | ⟨c, hc, hpc⟩)
      · exact hp
      · unfold subtreeDepEdges at hpc ⊢
        obtain ⟨hpdep, hp1, hp2⟩ := Finset.mem_filter.1 hpc
        have hsub := rf.subtreeVerts_subset_of_parent ((rf.mem_children_iff v c).1 hc)
        exact Finset.mem_filter.2 ⟨hpdep, hsub hp1, hsub hp2⟩
  have hedge_disj : Disjoint incEdges chEdges := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, hv⟩ := Finset.mem_filter.1 hp1
    obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.1 hp2
    have hmem := (Finset.mem_filter.1 hpc).2
    rcases hv with rfl | rfl
    · exact rf.self_not_mem_child_subtreeVerts (List.mem_toFinset.1 hc) hmem.1
    · exact rf.self_not_mem_child_subtreeVerts (List.mem_toFinset.1 hc) hmem.2
  have hch_disj : ((rf.children v).toFinset : Set (Fin n)).PairwiseDisjoint
      (G.subtreeDepEdges rf) := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.1
      (rf.disjoint_subtreeVerts_children (List.mem_toFinset.1 hc₁) (List.mem_toFinset.1 hc₂) hne)
      (Finset.mem_filter.1 hp1).2.1 (Finset.mem_filter.1 hp2).2.1
  have hsum_inc : ∑ p ∈ incEdges, G.edgeLengthOrZero σ p =
      ∑ c ∈ (rf.children v).attach.toFinset,
        G.childEdgeCost rf v c.1 ((rf.mem_children_iff v c.1).1 c.2) σ := by
    symm
    refine Finset.sum_bij (fun c _ => if c.1 < v then (c.1, v) else (v, c.1)) ?_ ?_ ?_ ?_
    · intro c _
      have hcp : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
      have hdep : G.dependentGraph.Adj v c.1 := rf.adj_of_parent hcp
      have hc_sub : c.1 ∈ rf.subtreeVerts v :=
        rf.subtreeVerts_subset_of_parent hcp (rf.self_mem_subtreeVerts c.1)
      split_ifs with hcv
      · exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨G.mem_depDirectedEdges.2 ⟨hcv, hdep.symm⟩, hc_sub, rf.self_mem_subtreeVerts v⟩,
          Or.inr rfl⟩
      · have hvc : v < c.1 :=
          lt_of_le_of_ne (le_of_not_gt hcv) (G.dependentGraph.ne_of_adj hdep)
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
          ⟨G.mem_depDirectedEdges.2 ⟨hvc, hdep⟩, rf.self_mem_subtreeVerts v, hc_sub⟩,
          Or.inl rfl⟩
    · intro c₁ _ c₂ _ heq
      have hne1 : c₁.1 ≠ v := (G.dependentGraph.ne_of_adj
        (rf.adj_of_parent ((rf.mem_children_iff v c₁.1).1 c₁.2))).symm
      have hne2 : c₂.1 ≠ v := (G.dependentGraph.ne_of_adj
        (rf.adj_of_parent ((rf.mem_children_iff v c₂.1).1 c₂.2))).symm
      split_ifs at heq with h1 h2 h2
      · exact Subtype.ext (Prod.mk.inj heq).1
      · exact (hne1 (Prod.mk.inj heq).1).elim
      · exact (hne2 (Prod.mk.inj heq).1.symm).elim
      · exact Subtype.ext (Prod.mk.inj heq).2
    · intro p hp
      obtain ⟨hsub, hv⟩ := Finset.mem_filter.1 hp
      obtain ⟨hdep_m, hp1, hp2⟩ := Finset.mem_filter.1 hsub
      obtain ⟨hlt, hdep⟩ := G.mem_depDirectedEdges.1 hdep_m
      rcases hv with hp1v | hp2v
      · have hcp : p.2 ∈ rf.children v :=
          rf.mem_children_of_adj_of_mem_subtreeVerts (hp1v ▸ hdep) hp2
        refine ⟨⟨p.2, hcp⟩, List.mem_toFinset.2 (List.mem_attach _ _), ?_⟩
        rw [ite_eq_right (lt_asymm (hp1v ▸ hlt))]
        exact Prod.ext hp1v.symm rfl
      · have hcp : p.1 ∈ rf.children v :=
          rf.mem_children_of_adj_of_mem_subtreeVerts (hp2v ▸ hdep.symm) hp1
        refine ⟨⟨p.1, hcp⟩, List.mem_toFinset.2 (List.mem_attach _ _), ?_⟩
        rw [ite_eq_left (hp2v ▸ hlt)]
        exact Prod.ext rfl hp2v.symm
    · intro c _
      have hcp : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
      have hdep : G.dependentGraph.Adj v c.1 := rf.adj_of_parent hcp
      have hadj : G.graph.Adj v c.1 := G.dependentGraph_le hdep
      unfold childEdgeCost
      split_ifs with hcv
      · exact (G.edgeLengthOrZero_eq_depEdgeLambda σ hcv hadj.symm).symm
      · have hvc : v < c.1 := lt_of_le_of_ne (le_of_not_gt hcv) (G.graph.ne_of_adj hadj)
        exact (G.edgeLengthOrZero_eq_depEdgeLambda σ hvc hadj).symm
  have hattach_sum : ∀ f : Fin n → ℝ,
      ∑ c ∈ (rf.children v).toFinset, f c =
      ∑ c ∈ (rf.children v).attach.toFinset, f c.1 := by
    intro f
    refine Finset.sum_bij (fun c hc => ⟨c, List.mem_toFinset.1 hc⟩)
      (fun _ _ => List.mem_toFinset.2 (List.mem_attach _ _))
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun c _ => ⟨c.1, List.mem_toFinset.2 c.2, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_indep, hedge_part, Finset.sum_union hedge_disj, Finset.sum_biUnion hch_disj,
    hsum_inc, hattach_sum (fun c => ∑ u ∈ rf.subtreeVerts c, G.barIndepCost u (σ u)),
    hattach_sum (fun c => ∑ p ∈ G.subtreeDepEdges rf c, G.edgeLengthOrZero σ p)]
  simp only [Finset.sum_add_distrib]
  ring

private def parentBlockPos [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v par : Fin n) (hp : rf.parent v = some par)
    (s : BarStacking (G.leftNeighbors v).length (G.rightNeighbors v).length) : ℕ :=
  let hdep : G.dependentGraph.Adj par v := rf.adj_of_parent hp
  let hadj : G.graph.Adj par v := G.dependentGraph_le hdep
  if hlt : par < v then
    (s.posL (G.leftIdx par v hlt hadj)).val
  else
    have hgt : v < par := lt_of_le_of_ne (le_of_not_gt hlt) (G.graph.ne_of_adj hadj).symm
    (s.posR (G.rightIdx v par hgt hadj.symm)).val

private def parentPosBound [DecidableRel G.graph.Adj] (v par : Fin n) : ℕ :=
  if par < v then (G.rightNeighbors v).length else (G.leftNeighbors v).length

private lemma exists_stacking_parentBlockPos [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v par : Fin n) (hp : rf.parent v = some par)
    (k : ℕ) (hk : k ≤ G.parentPosBound v par) :
    ∃ s : BarStacking (G.leftNeighbors v).length (G.rightNeighbors v).length,
      G.parentBlockPos rf v par hp s = k := by
  unfold parentBlockPos parentPosBound at *
  split_ifs at hk ⊢ with hlt
  · have hdep := rf.adj_of_parent hp
    have hadj := G.dependentGraph_le hdep
    refine ⟨BarStacking.glueAtLeft (G.leftIdx par v hlt hadj) ⟨k, Nat.lt_succ_of_le hk⟩
      default default, ?_⟩
    dsimp only
    rw [BarStacking.posL_glueAtLeft_self]
  · have hdep := rf.adj_of_parent hp
    have hadj := G.dependentGraph_le hdep
    have hgt : v < par := lt_of_le_of_ne (le_of_not_gt hlt) (G.graph.ne_of_adj hadj).symm
    refine ⟨BarStacking.glueAtRight (G.rightIdx v par hgt hadj.symm) ⟨k, Nat.lt_succ_of_le hk⟩
      default default, ?_⟩
    dsimp only
    rw [BarStacking.posR_glueAtRight_self]

private lemma filter_parentBlockPos_nonempty [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v par : Fin n) (hp : rf.parent v = some par)
    (k : ℕ) (hk : k ≤ G.parentPosBound v par) :
    (Finset.univ.filter fun σ : G.ChartStacking =>
      G.parentBlockPos rf v par hp (σ v) = k).Nonempty := by
  obtain ⟨s, hs⟩ := G.exists_stacking_parentBlockPos rf v par hp k hk
  exact ⟨fun j => if h : j = v then h ▸ s else default,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hs⟩⟩

/-- Semantic optimal subtree cost for bar `v`: unconstrained if `v` is a root, or constrained to
stackings with `parentBlockPos = k` if `v` has parent `par` (matching paper's `P(B, k)`). -/
noncomputable def forestSubtreeOpt [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v : Fin n) (k : ℕ) : ℝ :=
  match hp : rf.parent v with
  | none => Finset.inf' Finset.univ Finset.univ_nonempty (G.subtreeCost rf v)
  | some par =>
    if hk : k ≤ G.parentPosBound v par then
      Finset.inf'
        (Finset.univ.filter fun σ : G.ChartStacking => G.parentBlockPos rf v par hp (σ v) = k)
        (G.filter_parentBlockPos_nonempty rf v par hp k hk)
        (G.subtreeCost rf v)
    else 0

private lemma forestSubtreeOpt_root [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v : Fin n) (k : ℕ) (hnone : rf.parent v = none) :
    G.forestSubtreeOpt rf v k =
      Finset.inf' Finset.univ Finset.univ_nonempty (G.subtreeCost rf v) := by
  unfold forestSubtreeOpt
  split
  · rfl
  · rename_i par heq; rw [hnone] at heq; cases heq

private lemma forestSubtreeOpt_child [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v par : Fin n) (hp : rf.parent v = some par)
    (k : ℕ) (hk : k ≤ G.parentPosBound v par) :
    G.forestSubtreeOpt rf v k =
      Finset.inf'
        (Finset.univ.filter fun σ : G.ChartStacking => G.parentBlockPos rf v par hp (σ v) = k)
        (G.filter_parentBlockPos_nonempty rf v par hp k hk)
        (G.subtreeCost rf v) := by
  unfold forestSubtreeOpt
  split
  · rename_i heq; rw [hp] at heq; cases heq
  · rename_i par' heq
    rw [hp] at heq
    have hpeq : par = par' := Option.some.inj heq
    subst hpeq
    rw [dite_eq_left hk]

/-! ### 2. Post-Order Tree DP Implementation (`solveForestDL`) -/

private noncomputable def evalLeftBlockCost [DecidableRel G.graph.Adj]
    (aug : AugmentedChart G) (parent : Fin n → Option (Fin n)) (P : Fin n → ℕ → ℝ)
    (v : Fin n) (p : Fin (G.leftNeighbors v).length) (k : Fin ((G.rightNeighbors v).length + 1)) :
    TimeM ℕ ℝ :=
  let i := (G.leftNeighbors v)[p.val]
  if parent i = some v then
    have hmem : i ∈ G.leftNeighbors v := List.getElem_mem p.isLt
    have hiv : i < v ∧ G.graph.Adj i v := G.mem_leftNeighbors.1 hmem
    minOverFinSucc (d := (G.leftNeighbors i).length) fun j => do
      let w ← G.lookupDepLambda aug i v hiv.1 hiv.2 j.val k.val
      TimeM.tick 1
      pure (w + P i j.val)
  else
    G.lookupIndepCostL aug v p k.val

private noncomputable def evalRightBlockCost [DecidableRel G.graph.Adj]
    (aug : AugmentedChart G) (parent : Fin n → Option (Fin n)) (P : Fin n → ℕ → ℝ)
    (v : Fin n) (q : Fin (G.rightNeighbors v).length) (k : Fin ((G.leftNeighbors v).length + 1)) :
    TimeM ℕ ℝ :=
  let j := (G.rightNeighbors v)[q.val]
  if parent j = some v then
    have hmem : j ∈ G.rightNeighbors v := List.getElem_mem q.isLt
    have hvj : v < j ∧ G.graph.Adj v j := G.mem_rightNeighbors.1 hmem
    minOverFinSucc (d := (G.rightNeighbors j).length) fun i => do
      let w ← G.lookupDepLambda aug v j hvj.1 hvj.2 k.val i.val
      TimeM.tick 1
      pure (w + P j i.val)
  else
    G.lookupIndepCostR aug v q k.val

private noncomputable def finishForestBar [DecidableRel G.graph.Adj]
    (parent : Fin n → Option (Fin n)) (v : Fin n)
    (cL : Fin (G.leftNeighbors v).length → Fin ((G.rightNeighbors v).length + 1) → ℝ)
    (cR : Fin (G.rightNeighbors v).length → Fin ((G.leftNeighbors v).length + 1) → ℝ)
    (dDown : Fin ((G.leftNeighbors v).length + 1) → Fin ((G.rightNeighbors v).length + 1) → ℝ) :
    TimeM ℕ (ℕ → ℝ) :=
  let a := (G.leftNeighbors v).length
  let b := (G.rightNeighbors v).length
  match parent v with
  | none => pure fun _ => dDown (Fin.last a) (Fin.last b)
  | some par => do
    let dUp ← barMergeDP a b (revCostL a b cL) (revCostR a b cR)
    if hlt : par < v ∧ G.graph.Adj par v then
      let pStar := G.leftIdx par v hlt.1 hlt.2
      let row ← evalTable1D (fun (k : Fin (b + 1)) => do
        TimeM.tick 1
        pure (dDown pStar.castSucc k +
          dUp ⟨a - pStar.val - 1, by omega⟩ ⟨b - k.val, by omega⟩)) (b + 1) le_rfl
      pure fun k => if hk : k ≤ b then row ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    else if hgt : v < par ∧ G.graph.Adj v par then
      let qStar := G.rightIdx v par hgt.1 hgt.2
      let row ← evalTable1D (fun (k : Fin (a + 1)) => do
        TimeM.tick 1
        pure (dDown k qStar.castSucc +
          dUp ⟨a - k.val, by omega⟩ ⟨b - qStar.val - 1, by omega⟩)) (a + 1) le_rfl
      pure fun k => if hk : k ≤ a then row ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    else
      pure fun _ => 0

private noncomputable def processForestBar [DecidableRel G.graph.Adj]
    (aug : AugmentedChart G) (parent : Fin n → Option (Fin n)) (P : Fin n → ℕ → ℝ) (v : Fin n) :
    TimeM ℕ (ℕ → ℝ) := do
  let a := (G.leftNeighbors v).length
  let b := (G.rightNeighbors v).length
  let cL ← evalTable2D (G.evalLeftBlockCost aug parent P v) a le_rfl
  let cR ← evalTable2D (G.evalRightBlockCost aug parent P v) b le_rfl
  let dDown ← barMergeDP a b cL cR
  G.finishForestBar parent v cL cR dDown

private noncomputable def processPostOrder [DecidableRel G.graph.Adj]
    (aug : AugmentedChart G) (parent : Fin n → Option (Fin n)) :
    List (Fin n) → (Fin n → ℕ → ℝ) → TimeM ℕ (Fin n → ℕ → ℝ)
  | [], P => pure P
  | v :: rest, P => do
    let pv ← G.processForestBar aug parent P v
    processPostOrder aug parent rest (fun x => if x = v then pv else P x)

/-- **Theorem 1**: Dynamic programming algorithm minimizing vertical link
length in `O(nm)` time when the dependent-link subgraph is a forest. -/
noncomputable def solveForestDL [DecidableRel G.graph.Adj] : TimeM ℕ ℝ :=
  if n = 0 then
    pure 0
  else do
    let aug ← G.augmentChart
    let depAdj ← buildDepAdjLoop G aug n le_rfl
    let (parent, _, postOrder) ← buildForestData depAdj
    let P ← processPostOrder G aug parent postOrder (fun _ _ => 0)
    sumOverFin (fun r => do
      TimeM.tick 1
      if parent r = none then pure (P r 0) else pure 0) n le_rfl

/-! ### 3. Correctness Proof of `solveForestDL` -/

private lemma subtreeCost_eq_of_eq_on [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (v : Fin n) {σ₁ σ₂ : G.ChartStacking}
    (heq : ∀ u ∈ rf.subtreeVerts v, σ₁ u = σ₂ u) :
    G.subtreeCost rf v σ₁ = G.subtreeCost rf v σ₂ := by
  unfold subtreeCost
  congr 1
  · refine Finset.sum_congr rfl fun u hu => by rw [heq u hu]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hdep, hp1, hp2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hlt, hda⟩ := G.mem_depDirectedEdges.1 hdep
    have hadj := G.dependentGraph_le hda
    rw [G.edgeLengthOrZero_eq_depEdgeLambda σ₁ hlt hadj,
      G.edgeLengthOrZero_eq_depEdgeLambda σ₂ hlt hadj, heq p.1 hp1, heq p.2 hp2]

private lemma indepBlockCostL_eq_zero_of_dep [DecidableRel G.graph.Adj] (v : Fin n)
    (p : Fin (G.leftNeighbors v).length) (k : ℕ)
    (hdep : G.dependentGraph.Adj (G.leftNeighbors v)[p.val] v) :
    G.indepBlockCostL v p k = 0 := by
  rw [G.indepBlockCostL_eq v p k]
  have hij : (G.leftNeighbors v)[p.val] < v ∧ G.graph.Adj (G.leftNeighbors v)[p.val] v :=
    G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)
  exact propIte_neg (G.not_isIndependentLink_of_dependentGraph_adj hij.1 hdep) _ _

private lemma indepBlockCostR_eq_zero_of_dep [DecidableRel G.graph.Adj] (v : Fin n)
    (q : Fin (G.rightNeighbors v).length) (k : ℕ)
    (hdep : G.dependentGraph.Adj v (G.rightNeighbors v)[q.val]) :
    G.indepBlockCostR v q k = 0 := by
  rw [G.indepBlockCostR_eq v q k]
  have hvj : v < (G.rightNeighbors v)[q.val] ∧ G.graph.Adj v (G.rightNeighbors v)[q.val] :=
    G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)
  exact propIte_neg (G.not_isIndependentLink_of_dependentGraph_adj hvj.1 hdep) _ _

private lemma processForestBar_correct [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (rf : RootedForest G.dependentGraph)
    (P : Fin n → ℕ → ℝ) (v : Fin n)
    (hP : ∀ c ∈ rf.children v, ∀ k, k ≤ G.parentPosBound c v →
      P c k = G.forestSubtreeOpt rf c k) :
    (rf.parent v = none → (G.processForestBar aug rf.parent P v).ret 0 =
      G.forestSubtreeOpt rf v 0) ∧
    (∀ par, rf.parent v = some par → ∀ k, k ≤ G.parentPosBound v par →
      (G.processForestBar aug rf.parent P v).ret k = G.forestSubtreeOpt rf v k) := by
  have hlk := G.lookup_correct_and_const_time hc
  let a := (G.leftNeighbors v).length
  let b := (G.rightNeighbors v).length
  let cL : Fin a → Fin (b + 1) → ℝ := fun p k =>
    (G.evalLeftBlockCost aug rf.parent P v p k).ret
  let cR : Fin b → Fin (a + 1) → ℝ := fun q k =>
    (G.evalRightBlockCost aug rf.parent P v q k).ret
  have hcL_child : ∀ (p : Fin a) (k : Fin (b + 1))
      (_hi : rf.parent (G.leftNeighbors v)[p.val] = some v),
      let i := (G.leftNeighbors v)[p.val]
      have hiv : i < v ∧ G.graph.Adj i v := G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)
      cL p k = Finset.inf' Finset.univ Finset.univ_nonempty
        (fun j : Fin ((G.leftNeighbors i).length + 1) =>
          G.depEdgeLambda i v hiv.1 hiv.2 j.val k.val + G.forestSubtreeOpt rf i j.val) := by
    intro p k hi i hiv
    dsimp only [cL, evalLeftBlockCost]
    rw [ite_eq_left hi, minOverFinSucc_ret]
    congr 1
    ext j
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hlam := (hlk.2.1 i v hiv.1 hiv.2 j.val k.val).1
    have hci : i ∈ rf.children v := (rf.mem_children_iff v i).2 hi
    have hbd : j.val ≤ G.parentPosBound i v := by
      unfold parentPosBound
      rw [ite_eq_right (lt_asymm hiv.1)]
      exact Nat.le_of_lt_succ j.isLt
    change (G.lookupDepLambda aug i v hiv.1 hiv.2 j.val k.val).ret + P i j.val = _
    rw [hlam, hP i hci j.val hbd]
  have hcL_other : ∀ (p : Fin a) (k : Fin (b + 1)),
      rf.parent (G.leftNeighbors v)[p.val] ≠ some v →
      cL p k = G.indepBlockCostL v p k.val := by
    intro p k hne
    dsimp only [cL, evalLeftBlockCost]
    rw [ite_eq_right hne]
    exact (hlk.2.2.1 v p k.val).1
  have hcR_child : ∀ (q : Fin b) (k : Fin (a + 1))
      (_hj : rf.parent (G.rightNeighbors v)[q.val] = some v),
      let j := (G.rightNeighbors v)[q.val]
      have hvj : v < j ∧ G.graph.Adj v j := G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)
      cR q k = Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin ((G.rightNeighbors j).length + 1) =>
          G.depEdgeLambda v j hvj.1 hvj.2 k.val i.val + G.forestSubtreeOpt rf j i.val) := by
    intro q k hj j hvj
    dsimp only [cR, evalRightBlockCost]
    rw [ite_eq_left hj, minOverFinSucc_ret]
    congr 1
    ext i
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hlam := (hlk.2.1 v j hvj.1 hvj.2 k.val i.val).1
    have hcj : j ∈ rf.children v := (rf.mem_children_iff v j).2 hj
    have hbd : i.val ≤ G.parentPosBound j v := by
      unfold parentPosBound
      rw [ite_eq_left hvj.1]
      exact Nat.le_of_lt_succ i.isLt
    change (G.lookupDepLambda aug v j hvj.1 hvj.2 k.val i.val).ret + P j i.val = _
    rw [hlam, hP j hcj i.val hbd]
  have hcR_other : ∀ (q : Fin b) (k : Fin (a + 1)),
      rf.parent (G.rightNeighbors v)[q.val] ≠ some v →
      cR q k = G.indepBlockCostR v q k.val := by
    intro q k hne
    dsimp only [cR, evalRightBlockCost]
    rw [ite_eq_right hne]
    exact (hlk.2.2.2 v q k.val).1
  let childL := (Finset.univ : Finset (Fin a)).filter fun p =>
    rf.parent (G.leftNeighbors v)[p.val] = some v
  let nonChildL := (Finset.univ : Finset (Fin a)).filter fun p =>
    rf.parent (G.leftNeighbors v)[p.val] ≠ some v
  let childR := (Finset.univ : Finset (Fin b)).filter fun q =>
    rf.parent (G.rightNeighbors v)[q.val] = some v
  let nonChildR := (Finset.univ : Finset (Fin b)).filter fun q =>
    rf.parent (G.rightNeighbors v)[q.val] ≠ some v
  let chL := (rf.children v).attach.toFinset.filter fun c => c.1 < v
  let chR := (rf.children v).attach.toFinset.filter fun c => ¬ c.1 < v
  have hmerge_decomp : ∀ (s : BarStacking a b),
      barMergeCost cL cR s =
        G.barIndepCost v s +
        (∑ p ∈ childL, cL p (s.posL p)) +
        (∑ q ∈ childR, cR q (s.posR q)) := by
    intro s
    rw [G.barIndepCost_eq v s, barMergeCost_eq]
    have hL_split : ∑ p : Fin a, cL p (s.posL p) =
        (∑ p ∈ childL, cL p (s.posL p)) +
        (∑ p ∈ nonChildL, G.indepBlockCostL v p (s.posL p).val) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin a => rf.parent (G.leftNeighbors v)[p.val] = some v)]
      congr 1
      refine Finset.sum_congr rfl fun p hp => hcL_other p _ (Finset.mem_filter.1 hp).2
    have hR_split : ∑ q : Fin b, cR q (s.posR q) =
        (∑ q ∈ childR, cR q (s.posR q)) +
        (∑ q ∈ nonChildR, G.indepBlockCostR v q (s.posR q).val) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : Fin b => rf.parent (G.rightNeighbors v)[q.val] = some v)]
      congr 1
      refine Finset.sum_congr rfl fun q hq => hcR_other q _ (Finset.mem_filter.1 hq).2
    have hL_indep : ∑ p : Fin a, G.indepBlockCostL v p (s.posL p).val =
        ∑ p ∈ nonChildL, G.indepBlockCostL v p (s.posL p).val := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Fin a => rf.parent (G.leftNeighbors v)[p.val] = some v)]
      have hzero : ∑ p ∈ childL, G.indepBlockCostL v p (s.posL p).val = 0 :=
        Finset.sum_eq_zero fun p hp =>
          G.indepBlockCostL_eq_zero_of_dep v p _ (rf.adj_of_parent (Finset.mem_filter.1 hp).2).symm
      rw [hzero, zero_add]
    have hR_indep : ∑ q : Fin b, G.indepBlockCostR v q (s.posR q).val =
        ∑ q ∈ nonChildR, G.indepBlockCostR v q (s.posR q).val := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun q : Fin b => rf.parent (G.rightNeighbors v)[q.val] = some v)]
      have hzero : ∑ q ∈ childR, G.indepBlockCostR v q (s.posR q).val = 0 :=
        Finset.sum_eq_zero fun q hq =>
          G.indepBlockCostR_eq_zero_of_dep v q _ (rf.adj_of_parent (Finset.mem_filter.1 hq).2)
      rw [hzero, zero_add]
    rw [hL_split, hR_split, hL_indep, hR_indep]
    ring
  have hsum_childL_eq : ∀ (f : { x // x ∈ rf.children v } → ℝ) (g : Fin a → ℝ),
      (∀ (p : Fin a) (hp : p ∈ childL),
        g p = f ⟨(G.leftNeighbors v)[p.val],
          (rf.mem_children_iff v _).2 (Finset.mem_filter.1 hp).2⟩) →
      ∑ p ∈ childL, g p = ∑ c ∈ chL, f c := by
    intro f g hfg
    refine Finset.sum_bij (fun p hp =>
        ⟨(G.leftNeighbors v)[p.val], (rf.mem_children_iff v _).2 (Finset.mem_filter.1 hp).2⟩)
      ?_ ?_ ?_ hfg
    · intro p _
      refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_attach _ _), ?_⟩
      exact (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).1
    · intro p₁ _ p₂ _ heq
      exact (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors v))
        (congrArg Subtype.val heq)
    · intro c hc
      have hcv : c.1 < v := (Finset.mem_filter.1 hc).2
      have hpc : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
      have hadj : G.graph.Adj c.1 v := (G.dependentGraph_le (rf.adj_of_parent hpc)).symm
      refine ⟨G.leftIdx c.1 v hcv hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [G.getElem_leftIdx] using hpc
      · exact Subtype.ext (G.getElem_leftIdx c.1 v hcv hadj)
  have hsum_childR_eq : ∀ (f : { x // x ∈ rf.children v } → ℝ) (g : Fin b → ℝ),
      (∀ (q : Fin b) (hq : q ∈ childR),
        g q = f ⟨(G.rightNeighbors v)[q.val],
          (rf.mem_children_iff v _).2 (Finset.mem_filter.1 hq).2⟩) →
      ∑ q ∈ childR, g q = ∑ c ∈ chR, f c := by
    intro f g hfg
    refine Finset.sum_bij (fun q hq =>
        ⟨(G.rightNeighbors v)[q.val], (rf.mem_children_iff v _).2 (Finset.mem_filter.1 hq).2⟩)
      ?_ ?_ ?_ hfg
    · intro q _
      refine Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_attach _ _), ?_⟩
      exact lt_asymm (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).1
    · intro q₁ _ q₂ _ heq
      exact (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors v))
        (congrArg Subtype.val heq)
    · intro c hc
      have hnot : ¬ c.1 < v := (Finset.mem_filter.1 hc).2
      have hpc : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
      have hadj : G.graph.Adj v c.1 := G.dependentGraph_le (rf.adj_of_parent hpc)
      have hvc : v < c.1 := lt_of_le_of_ne (le_of_not_gt hnot) (G.graph.ne_of_adj hadj)
      refine ⟨G.rightIdx v c.1 hvc hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [G.getElem_rightIdx] using hpc
      · exact Subtype.ext (G.getElem_rightIdx v c.1 hvc hadj)
  let optChild (s : BarStacking a b) (c : { x // x ∈ rf.children v }) : ℝ :=
    let hpc : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
    let hadj : G.graph.Adj v c.1 := G.dependentGraph_le (rf.adj_of_parent hpc)
    if hcv : c.1 < v then
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun j : Fin ((G.leftNeighbors c.1).length + 1) =>
          G.depEdgeLambda c.1 v hcv hadj.symm j.val (s.posL (G.leftIdx c.1 v hcv hadj.symm)).val +
            G.forestSubtreeOpt rf c.1 j.val)
    else
      have hvc : v < c.1 := lt_of_le_of_ne (le_of_not_gt hcv) (G.graph.ne_of_adj hadj)
      Finset.inf' Finset.univ Finset.univ_nonempty
        (fun i : Fin ((G.rightNeighbors c.1).length + 1) =>
          G.depEdgeLambda v c.1 hvc hadj (s.posR (G.rightIdx v c.1 hvc hadj)).val i.val +
            G.forestSubtreeOpt rf c.1 i.val)
  have hmerge_eq_optChildren : ∀ (s : BarStacking a b),
      barMergeCost cL cR s =
        G.barIndepCost v s + ∑ c ∈ (rf.children v).attach.toFinset, optChild s c := by
    intro s
    rw [hmerge_decomp s]
    have hL : ∑ p ∈ childL, cL p (s.posL p) = ∑ c ∈ chL, optChild s c := by
      refine hsum_childL_eq (optChild s) (fun p => cL p (s.posL p)) fun p hp => ?_
      set i := (G.leftNeighbors v)[p.val]
      have hi : rf.parent i = some v := (Finset.mem_filter.1 hp).2
      have hiv : i < v ∧ G.graph.Adj i v := G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)
      rw [hcL_child p (s.posL p) hi]
      dsimp only [optChild]
      rw [dite_eq_left hiv.1, G.leftIdx_getElem v p]
    have hR : ∑ q ∈ childR, cR q (s.posR q) = ∑ c ∈ chR, optChild s c := by
      refine hsum_childR_eq (optChild s) (fun q => cR q (s.posR q)) fun q hq => ?_
      set j := (G.rightNeighbors v)[q.val]
      have hj : rf.parent j = some v := (Finset.mem_filter.1 hq).2
      have hvj : v < j ∧ G.graph.Adj v j := G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)
      rw [hcR_child q (s.posR q) hj]
      dsimp only [optChild]
      rw [dite_eq_right (lt_asymm hvj.1), G.rightIdx_getElem v q]
    have hch_sum : ∑ c ∈ (rf.children v).attach.toFinset, optChild s c =
        (∑ c ∈ chL, optChild s c) + (∑ c ∈ chR, optChild s c) :=
      (Finset.sum_filter_add_sum_filter_not ..).symm
    rw [hL, hR, hch_sum]
    ring
  have hbridge_le : ∀ σ : G.ChartStacking,
      barMergeCost cL cR (σ v) ≤ G.subtreeCost rf v σ := by
    intro σ
    rw [hmerge_eq_optChildren (σ v), G.subtreeCost_eq_bar_add_children rf v σ]
    have hsum_le : ∑ c ∈ (rf.children v).attach.toFinset, optChild (σ v) c ≤
        ∑ c ∈ (rf.children v).attach.toFinset,
          (G.childEdgeCost rf v c.1 ((rf.mem_children_iff v c.1).1 c.2) σ +
            G.subtreeCost rf c.1 σ) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have hpc : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
      have hadj : G.graph.Adj v c.1 := G.dependentGraph_le (rf.adj_of_parent hpc)
      dsimp only [optChild, childEdgeCost]
      split_ifs with hcv
      · let j := (σ c.1).posR (G.rightIdx c.1 v hcv hadj.symm)
        have hpos : G.parentBlockPos rf c.1 v hpc (σ c.1) = j.val := by
          unfold parentBlockPos; rw [dite_eq_right (lt_asymm hcv)]
        have hbd : j.val ≤ G.parentPosBound c.1 v := by
          unfold parentPosBound; rw [ite_eq_right (lt_asymm hcv)]; exact Nat.le_of_lt_succ j.isLt
        have hopt_le : G.forestSubtreeOpt rf c.1 j.val ≤ G.subtreeCost rf c.1 σ := by
          rw [G.forestSubtreeOpt_child rf c.1 v hpc j.val hbd]
          exact Finset.inf'_le (G.subtreeCost rf c.1)
            (Finset.mem_filter.2 ⟨Finset.mem_univ σ, hpos⟩)
        exact (Finset.inf'_le _ (Finset.mem_univ j)).trans (by linarith)
      · have hvc : v < c.1 := lt_of_le_of_ne (le_of_not_gt hcv) (G.graph.ne_of_adj hadj)
        let i := (σ c.1).posL (G.leftIdx v c.1 hvc hadj)
        have hpos : G.parentBlockPos rf c.1 v hpc (σ c.1) = i.val := by
          unfold parentBlockPos; rw [dite_eq_left hvc]
        have hbd : i.val ≤ G.parentPosBound c.1 v := by
          unfold parentPosBound; rw [ite_eq_left hvc]; exact Nat.le_of_lt_succ i.isLt
        have hopt_le : G.forestSubtreeOpt rf c.1 i.val ≤ G.subtreeCost rf c.1 σ := by
          rw [G.forestSubtreeOpt_child rf c.1 v hpc i.val hbd]
          exact Finset.inf'_le (G.subtreeCost rf c.1)
            (Finset.mem_filter.2 ⟨Finset.mem_univ σ, hpos⟩)
        exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (by linarith)
    linarith
  have hbridge_ach : ∀ s : BarStacking a b,
      ∃ σ : G.ChartStacking, σ v = s ∧ G.subtreeCost rf v σ = barMergeCost cL cR s := by
    intro s
    have hchild_ex : ∀ c : { x // x ∈ rf.children v },
        ∃ σc : G.ChartStacking,
          let hpc : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
          let hadj : G.graph.Adj v c.1 := G.dependentGraph_le (rf.adj_of_parent hpc)
          (if hcv : c.1 < v then
            G.depEdgeLambda c.1 v hcv hadj.symm
              ((σc c.1).posR (G.rightIdx c.1 v hcv hadj.symm)).val
              (s.posL (G.leftIdx c.1 v hcv hadj.symm)).val
          else
            have hvc : v < c.1 := lt_of_le_of_ne (le_of_not_gt hcv) (G.graph.ne_of_adj hadj)
            G.depEdgeLambda v c.1 hvc hadj
              (s.posR (G.rightIdx v c.1 hvc hadj)).val
              ((σc c.1).posL (G.leftIdx v c.1 hvc hadj)).val) +
          G.subtreeCost rf c.1 σc = optChild s c := by
      intro c
      have hpc : rf.parent c.1 = some v := (rf.mem_children_iff v c.1).1 c.2
      have hadj : G.graph.Adj v c.1 := G.dependentGraph_le (rf.adj_of_parent hpc)
      dsimp only [optChild]
      split_ifs with hcv
      · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun j : Fin ((G.leftNeighbors c.1).length + 1) =>
            G.depEdgeLambda c.1 v hcv hadj.symm j.val
              (s.posL (G.leftIdx c.1 v hcv hadj.symm)).val + G.forestSubtreeOpt rf c.1 j.val)
        have hbd : j.val ≤ G.parentPosBound c.1 v := by
          unfold parentPosBound; rw [ite_eq_right (lt_asymm hcv)]; exact Nat.le_of_lt_succ j.isLt
        obtain ⟨σc, hσc_mem, hσc_eq⟩ := Finset.exists_mem_eq_inf'
          (G.filter_parentBlockPos_nonempty rf c.1 v hpc j.val hbd) (G.subtreeCost rf c.1)
        have hpos : G.parentBlockPos rf c.1 v hpc (σc c.1) = j.val :=
          (Finset.mem_filter.1 hσc_mem).2
        have hpos' : ((σc c.1).posR (G.rightIdx c.1 v hcv hadj.symm)).val = j.val := by
          unfold parentBlockPos at hpos; rwa [dite_eq_right (lt_asymm hcv)] at hpos
        have hopt_eq : G.forestSubtreeOpt rf c.1 j.val = G.subtreeCost rf c.1 σc := by
          rw [G.forestSubtreeOpt_child rf c.1 v hpc j.val hbd]; exact hσc_eq
        refine ⟨σc, ?_⟩
        rw [hpos', ← hopt_eq, ← hj]
      · have hvc : v < c.1 := lt_of_le_of_ne (le_of_not_gt hcv) (G.graph.ne_of_adj hadj)
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun i : Fin ((G.rightNeighbors c.1).length + 1) =>
            G.depEdgeLambda v c.1 hvc hadj (s.posR (G.rightIdx v c.1 hvc hadj)).val i.val +
              G.forestSubtreeOpt rf c.1 i.val)
        have hbd : i.val ≤ G.parentPosBound c.1 v := by
          unfold parentPosBound; rw [ite_eq_left hvc]; exact Nat.le_of_lt_succ i.isLt
        obtain ⟨σc, hσc_mem, hσc_eq⟩ := Finset.exists_mem_eq_inf'
          (G.filter_parentBlockPos_nonempty rf c.1 v hpc i.val hbd) (G.subtreeCost rf c.1)
        have hpos : G.parentBlockPos rf c.1 v hpc (σc c.1) = i.val :=
          (Finset.mem_filter.1 hσc_mem).2
        have hpos' : ((σc c.1).posL (G.leftIdx v c.1 hvc hadj)).val = i.val := by
          unfold parentBlockPos at hpos; rwa [dite_eq_left hvc] at hpos
        have hopt_eq : G.forestSubtreeOpt rf c.1 i.val = G.subtreeCost rf c.1 σc := by
          rw [G.forestSubtreeOpt_child rf c.1 v hpc i.val hbd]; exact hσc_eq
        refine ⟨σc, ?_⟩
        rw [hpos', ← hopt_eq, ← hi]
    choose σc hσc using hchild_ex
    let _ : ∀ u : Fin n, Decidable (∃ c : { x // x ∈ rf.children v }, u ∈ rf.subtreeVerts c.1) :=
      fun _ => Classical.propDecidable _
    let σ : G.ChartStacking := fun u =>
      if huv : u = v then
        huv ▸ s
      else if hex : ∃ c : { x // x ∈ rf.children v }, u ∈ rf.subtreeVerts c.1 then
        σc (Classical.choose hex) u
      else
        default
    have hσv : σ v = s := by simp [σ]
    have hσ_on : ∀ (c : { x // x ∈ rf.children v }) (u : Fin n),
        u ∈ rf.subtreeVerts c.1 → σ u = σc c u := by
      intro c u hu
      have huv : u ≠ v := fun h => rf.self_not_mem_child_subtreeVerts c.2 (h ▸ hu)
      have hex : ∃ c' : { x // x ∈ rf.children v }, u ∈ rf.subtreeVerts c'.1 := ⟨c, hu⟩
      have hc_eq : Classical.choose hex = c := by
        by_contra hne
        have hdisj := rf.disjoint_subtreeVerts_children (Classical.choose hex).2 c.2
          (fun h => hne (Subtype.ext h))
        exact Finset.disjoint_left.1 hdisj (Classical.choose_spec hex) hu
      simp only [σ, dite_eq_right huv, dite_eq_left hex, hc_eq]
    refine ⟨σ, hσv, ?_⟩
    rw [G.subtreeCost_eq_bar_add_children rf v σ, hσv, hmerge_eq_optChildren s]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsub_eq : G.subtreeCost rf c.1 σ = G.subtreeCost rf c.1 (σc c) :=
      G.subtreeCost_eq_of_eq_on rf c.1 (hσ_on c)
    have hcc : σ c.1 = σc c c.1 := hσ_on c c.1 (rf.self_mem_subtreeVerts c.1)
    rw [hsub_eq]
    unfold childEdgeCost
    rw [hσv, hcc]
    exact hσc c
  have hcL_tbl : (evalTable2D (G.evalLeftBlockCost aug rf.parent P v) a le_rfl).ret = cL := by
    ext p k; exact evalTable2D_ret _ a le_rfl p p.isLt k
  have hcR_tbl : (evalTable2D (G.evalRightBlockCost aug rf.parent P v) b le_rfl).ret = cR := by
    ext q k; exact evalTable2D_ret _ b le_rfl q q.isLt k
  have hproc_ret : (G.processForestBar aug rf.parent P v).ret =
      (G.finishForestBar rf.parent v cL cR (barMergeDP a b cL cR).ret).ret := by
    unfold processForestBar
    simp only [TimeM.ret_bind]
    rw [hcL_tbl, hcR_tbl]
  constructor
  · intro hnone
    rw [hproc_ret]
    unfold finishForestBar
    simp only [hnone, TimeM.ret_pure]
    rw [barMergeDP_ret_last_eq_inf, G.forestSubtreeOpt_root rf v 0 hnone]
    apply le_antisymm
    · refine Finset.le_inf' _ _ fun σ _ =>
        (Finset.inf'_le _ (Finset.mem_univ (σ v))).trans (hbridge_le σ)
    · refine Finset.le_inf' _ _ fun s _ => ?_
      obtain ⟨σ, _, hσ⟩ := hbridge_ach s
      rw [← hσ]
      exact Finset.inf'_le _ (Finset.mem_univ σ)
  · intro par hpar k hk
    have hdep : G.dependentGraph.Adj par v := rf.adj_of_parent hpar
    have hadj : G.graph.Adj par v := G.dependentGraph_le hdep
    have hpar_not_ch : rf.parent par ≠ some v := by
      intro h
      have h1 := rf.idx_lt_of_parent hpar
      have h2 := rf.idx_lt_of_parent h
      omega
    rw [hproc_ret]
    unfold finishForestBar
    simp only [hpar, TimeM.ret_bind]
    rcases lt_or_gt_of_ne (G.graph.ne_of_adj hadj) with hlt | hgt
    · have hcond : par < v ∧ G.graph.Adj par v := ⟨hlt, hadj⟩
      have hkb : k ≤ b := by unfold parentPosBound at hk; rwa [ite_eq_left hlt] at hk
      rw [dite_eq_left hcond]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [dite_eq_left hkb]
      let pStar := G.leftIdx par v hlt hadj
      let kFin : Fin (b + 1) := ⟨k, Nat.lt_succ_of_le hkb⟩
      rw [evalTable1D_ret _ (b + 1) le_rfl kFin kFin.isLt]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hcL_zero : cL pStar kFin = 0 := by
        have hpar_eq : (G.leftNeighbors v)[pStar.val] = par := G.getElem_leftIdx par v hlt hadj
        rw [hcL_other pStar kFin (hpar_eq ▸ hpar_not_ch)]
        exact G.indepBlockCostL_eq_zero_of_dep v pStar kFin.val (hpar_eq ▸ hdep)
      have hpin := inf_filter_posL_eq cL cR pStar kFin
      rw [hcL_zero, zero_add] at hpin
      rw [← hpin, G.forestSubtreeOpt_child rf v par hpar k hk]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun σ hσ => ?_
        have hpos := (Finset.mem_filter.1 hσ).2
        unfold parentBlockPos at hpos
        rw [dite_eq_left hlt] at hpos
        have hpos_fin : (σ v).posL pStar = kFin := Fin.ext hpos
        exact (Finset.inf'_le (barMergeCost cL cR)
          (Finset.mem_filter.2 ⟨Finset.mem_univ (σ v), hpos_fin⟩)).trans (hbridge_le σ)
      · refine Finset.le_inf' _ _ fun s hs => ?_
        have hpos_fin : s.posL pStar = kFin := (Finset.mem_filter.1 hs).2
        obtain ⟨σ, hσv, hσeq⟩ := hbridge_ach s
        rw [← hσeq]
        refine Finset.inf'_le (G.subtreeCost rf v) (Finset.mem_filter.2 ⟨Finset.mem_univ σ, ?_⟩)
        unfold parentBlockPos
        rw [dite_eq_left hlt, hσv]
        exact congrArg Fin.val hpos_fin
    · have hnot : ¬ (par < v ∧ G.graph.Adj par v) := fun h => lt_asymm hgt h.1
      have hcond : v < par ∧ G.graph.Adj v par := ⟨hgt, hadj.symm⟩
      have hka : k ≤ a := by
        unfold parentPosBound at hk; rwa [ite_eq_right (lt_asymm hgt)] at hk
      rw [dite_eq_right hnot, dite_eq_left hcond]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      rw [dite_eq_left hka]
      let qStar := G.rightIdx v par hgt hadj.symm
      let kFin : Fin (a + 1) := ⟨k, Nat.lt_succ_of_le hka⟩
      rw [evalTable1D_ret _ (a + 1) le_rfl kFin kFin.isLt]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hcR_zero : cR qStar kFin = 0 := by
        have hpar_eq : (G.rightNeighbors v)[qStar.val] = par :=
          G.getElem_rightIdx v par hgt hadj.symm
        rw [hcR_other qStar kFin (hpar_eq ▸ hpar_not_ch)]
        exact G.indepBlockCostR_eq_zero_of_dep v qStar kFin.val (hpar_eq ▸ hdep.symm)
      have hpin := inf_filter_posR_eq cL cR qStar kFin
      rw [hcR_zero, zero_add] at hpin
      rw [← hpin, G.forestSubtreeOpt_child rf v par hpar k hk]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun σ hσ => ?_
        have hpos := (Finset.mem_filter.1 hσ).2
        unfold parentBlockPos at hpos
        rw [dite_eq_right (lt_asymm hgt)] at hpos
        have hpos_fin : (σ v).posR qStar = kFin := Fin.ext hpos
        exact (Finset.inf'_le (barMergeCost cL cR)
          (Finset.mem_filter.2 ⟨Finset.mem_univ (σ v), hpos_fin⟩)).trans (hbridge_le σ)
      · refine Finset.le_inf' _ _ fun s hs => ?_
        have hpos_fin : s.posR qStar = kFin := (Finset.mem_filter.1 hs).2
        obtain ⟨σ, hσv, hσeq⟩ := hbridge_ach s
        rw [← hσeq]
        refine Finset.inf'_le (G.subtreeCost rf v) (Finset.mem_filter.2 ⟨Finset.mem_univ σ, ?_⟩)
        unfold parentBlockPos
        rw [dite_eq_right (lt_asymm hgt), hσv]
        exact congrArg Fin.val hpos_fin

private def TableValid [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (done : Finset (Fin n)) (P : Fin n → ℕ → ℝ) : Prop :=
  ∀ u ∈ done,
    (rf.parent u = none → P u 0 = G.forestSubtreeOpt rf u 0) ∧
    (∀ par, rf.parent u = some par → ∀ k, k ≤ G.parentPosBound u par →
      P u k = G.forestSubtreeOpt rf u k)

private lemma processPostOrder_correct [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (rf : RootedForest G.dependentGraph) :
    ∀ (l : List (Fin n)) (done : Finset (Fin n)) (P : Fin n → ℕ → ℝ),
      l.Nodup →
      (∀ x ∈ l, x ∉ done) →
      (∀ v ∈ l, ∀ c ∈ rf.children v, c ∈ done ∨ (c ∈ l ∧ l.idxOf c < l.idxOf v)) →
      G.TableValid rf done P →
      G.TableValid rf (done ∪ l.toFinset) (processPostOrder G aug rf.parent l P).ret := by
  intro l
  induction l with
  | nil =>
    intro done P _ _ _ hval
    simpa [processPostOrder] using hval
  | cons v rest ih =>
    intro done P hnd hdisj hord hval
    obtain ⟨hv_not_rest, hrest_nd⟩ := List.nodup_cons.1 hnd
    have hv_children_done : ∀ c ∈ rf.children v, c ∈ done := by
      intro c hc_ch
      rcases hord v List.mem_cons_self c hc_ch with hd | ⟨_, hidx⟩
      · exact hd
      · rw [List.idxOf_cons_self] at hidx; exact (Nat.not_lt_zero _ hidx).elim
    have hP_ch : ∀ c ∈ rf.children v, ∀ k, k ≤ G.parentPosBound c v →
        P c k = G.forestSubtreeOpt rf c k := fun c hc_ch k hk =>
      (hval c (hv_children_done c hc_ch)).2 v ((rf.mem_children_iff v c).1 hc_ch) k hk
    have hbar := G.processForestBar_correct hc rf P v hP_ch
    simp only [processPostOrder, TimeM.ret_bind]
    have hval' : G.TableValid rf (insert v done)
        (fun x => if x = v then (G.processForestBar aug rf.parent P v).ret else P x) := by
      intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu_done
      · simpa using hbar
      · have huv : u ≠ v := fun h => hdisj v List.mem_cons_self (h ▸ hu_done)
        simpa [huv] using hval u hu_done
    have hdisj' : ∀ x ∈ rest, x ∉ insert v done := by
      intro x hx
      rw [Finset.mem_insert]
      rintro (rfl | hxd)
      · exact hv_not_rest hx
      · exact hdisj x (List.mem_cons_of_mem _ hx) hxd
    have hord' : ∀ w ∈ rest, ∀ c ∈ rf.children w,
        c ∈ insert v done ∨ (c ∈ rest ∧ rest.idxOf c < rest.idxOf w) := by
      intro w hw c hc_ch
      rcases hord w (List.mem_cons_of_mem _ hw) c hc_ch with hd | ⟨hc_mem, hidx⟩
      · exact Or.inl (Finset.mem_insert_of_mem hd)
      · by_cases hcv : c = v
        · subst hcv; exact Or.inl (Finset.mem_insert_self _ _)
        · have hwv : w ≠ v := fun h => hv_not_rest (h ▸ hw)
          have hc_rest : c ∈ rest := (List.mem_cons.1 hc_mem).resolve_left hcv
          rw [List.idxOf_cons_ne _ (Ne.symm hcv), List.idxOf_cons_ne _ (Ne.symm hwv)] at hidx
          exact Or.inr ⟨hc_rest, Nat.lt_of_succ_lt_succ hidx⟩
    have hunion : insert v done ∪ rest.toFinset = done ∪ (v :: rest).toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [← hunion]
    exact ih (insert v done) _ hrest_nd hdisj' hord' hval'

private lemma totalVerticalLength_eq_sum_roots [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) (σ : G.ChartStacking) :
    G.totalVerticalLength σ = ∑ r ∈ rf.roots, G.subtreeCost rf r σ := by
  rw [G.totalVerticalLength_eq_indep_add_dep σ]
  have hdisj_r : (rf.roots : Set (Fin n)).PairwiseDisjoint rf.subtreeVerts :=
    fun r₁ hr₁ r₂ hr₂ hne => rf.disjoint_subtreeVerts_roots hr₁ hr₂ hne
  have hind : ∑ j : Fin n, G.barIndepCost j (σ j) =
      ∑ r ∈ rf.roots, ∑ u ∈ rf.subtreeVerts r, G.barIndepCost u (σ u) := by
    rw [← Finset.sum_biUnion hdisj_r, rf.biUnion_roots_subtreeVerts]
  have hdisj_e : (rf.roots : Set (Fin n)).PairwiseDisjoint (G.subtreeDepEdges rf) := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.1 (rf.disjoint_subtreeVerts_roots hr₁ hr₂ hne)
      (Finset.mem_filter.1 hp1).2.1 (Finset.mem_filter.1 hp2).2.1
  have hbi_e : rf.roots.biUnion (G.subtreeDepEdges rf) = G.depDirectedEdges := by
    ext p
    simp only [Finset.mem_biUnion, subtreeDepEdges, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hp, _, _⟩; exact hp
    · intro hp
      obtain ⟨r, hr, hp1⟩ := rf.exists_root_mem_subtreeVerts p.1
      have hdep := (G.mem_depDirectedEdges.1 hp).2
      have hp2 : p.2 ∈ rf.subtreeVerts r := by
        obtain ⟨r₂, hr₂, hp2⟩ := rf.exists_root_mem_subtreeVerts p.2
        have hreq : r = r₂ := by
          by_contra hne
          rcases rf.parent_of_adj hdep with hpar | hpar
          · have hp2_ne : p.2 ≠ r₂ := by
              intro h; subst h; rw [rf.mem_roots.1 hr₂] at hpar; simp at hpar
            have hp1_in : p.1 ∈ rf.subtreeVerts r₂ :=
              rf.parent_mem_subtreeVerts_of_mem_ne hp2 hp2_ne hpar
            exact Finset.disjoint_left.1 (rf.disjoint_subtreeVerts_roots hr hr₂ hne) hp1 hp1_in
          · have hp1_ne : p.1 ≠ r := by
              intro h; subst h; rw [rf.mem_roots.1 hr] at hpar; simp at hpar
            have hp2_in : p.2 ∈ rf.subtreeVerts r :=
              rf.parent_mem_subtreeVerts_of_mem_ne hp1 hp1_ne hpar
            exact Finset.disjoint_left.1 (rf.disjoint_subtreeVerts_roots hr hr₂ hne) hp2_in hp2
        exact hreq ▸ hp2
      exact ⟨r, hr, hp, hp1, hp2⟩
  have hdep_sum : ∑ p ∈ G.depDirectedEdges, G.edgeLengthOrZero σ p =
      ∑ r ∈ rf.roots, ∑ p ∈ G.subtreeDepEdges rf r, G.edgeLengthOrZero σ p := by
    rw [← hbi_e, Finset.sum_biUnion hdisj_e]
  rw [hind, hdep_sum, ← Finset.sum_add_distrib]
  rfl

private lemma minVerticalLength_eq_sum_roots_opt [DecidableRel G.graph.Adj]
    (rf : RootedForest G.dependentGraph) :
    G.minVerticalLength = ∑ r ∈ rf.roots, G.forestSubtreeOpt rf r 0 := by
  apply le_antisymm
  · have hex' : ∀ r : Fin n, ∃ σr : G.ChartStacking,
        r ∈ rf.roots → G.subtreeCost rf r σr = G.forestSubtreeOpt rf r 0 := by
      intro r
      by_cases hr : r ∈ rf.roots
      · obtain ⟨σr, _, hσr⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (G.subtreeCost rf r)
        exact ⟨σr, fun _ => by
          rw [G.forestSubtreeOpt_root rf r 0 (rf.mem_roots.1 hr)]
          exact hσr.symm⟩
      · exact ⟨default, fun h => (hr h).elim⟩
    choose σr hσr using hex'
    let σ : G.ChartStacking := fun u =>
      σr (Classical.choose (rf.exists_root_mem_subtreeVerts u)) u
    have hσ_on : ∀ r ∈ rf.roots, ∀ u ∈ rf.subtreeVerts r, σ u = σr r u := by
      intro r hr u hu
      have hspec := Classical.choose_spec (rf.exists_root_mem_subtreeVerts u)
      have hreq : Classical.choose (rf.exists_root_mem_subtreeVerts u) = r := by
        by_contra hne
        exact Finset.disjoint_left.1 (rf.disjoint_subtreeVerts_roots hspec.1 hr hne) hspec.2 hu
      simp only [σ, hreq]
    calc
      G.minVerticalLength ≤ G.totalVerticalLength σ := G.minVerticalLength_le σ
      _ = ∑ r ∈ rf.roots, G.subtreeCost rf r σ := G.totalVerticalLength_eq_sum_roots rf σ
      _ = ∑ r ∈ rf.roots, G.subtreeCost rf r (σr r) :=
        Finset.sum_congr rfl fun r hr => G.subtreeCost_eq_of_eq_on rf r (hσ_on r hr)
      _ = ∑ r ∈ rf.roots, G.forestSubtreeOpt rf r 0 :=
        Finset.sum_congr rfl fun r hr => hσr r hr
  · obtain ⟨σ, hσ⟩ := G.exists_minVerticalLength
    rw [← hσ, G.totalVerticalLength_eq_sum_roots rf σ]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [G.forestSubtreeOpt_root rf r 0 (rf.mem_roots.1 hr)]
    exact Finset.inf'_le (G.subtreeCost rf r) (Finset.mem_univ σ)

/-- **Theorem 1 (`\label{thm:forestDL}`, Correctness)**: When the dependent links form a forest,
`solveForestDL` computes the exact minimum total vertical link length `G.minVerticalLength`. -/
theorem solveForestDL_correct [DecidableRel G.graph.Adj]
    (hacyc : G.dependentGraph.IsAcyclic) :
    G.solveForestDL.ret = G.minVerticalLength := by
  unfold solveForestDL
  split_ifs with hn0
  · subst hn0
    rw [TimeM.ret_pure]
    have hbot : G.dependentGraph = ⊥ := by ext u; exact Fin.elim0 u
    rw [G.minVerticalLength_eq_sum_bars_of_no_dep hbot]
    simp
  · have hn1 : 1 ≤ n := by omega
    have haug := G.augmentChart_correct hn1
    set aug := G.augmentChart.ret
    set depAdj := (buildDepAdjLoop G aug n le_rfl).ret
    have hadj : ∀ u w, w ∈ depAdj u ↔ G.dependentGraph.Adj u w :=
      fun u w => (G.buildDepAdjLoop_ret haug n le_rfl u u.isLt).1 w
    let rf := buildRootedForest hacyc depAdj hadj
    have hpar_eq : (buildForestData depAdj).ret.1 = rf.parent :=
      (buildRootedForest_parent hacyc depAdj hadj).symm
    have hpo_eq : (buildForestData depAdj).ret.2.2 = rf.postOrder :=
      (buildRootedForest_postOrder hacyc depAdj hadj).symm
    have hval0 : G.TableValid rf ∅ (fun _ _ => 0) := fun _ h => by simp at h
    have hord : ∀ v ∈ rf.postOrder, ∀ c ∈ rf.children v,
        c ∈ (∅ : Finset (Fin n)) ∨
          (c ∈ rf.postOrder ∧ rf.postOrder.idxOf c < rf.postOrder.idxOf v) := fun v _ c hc =>
      Or.inr ⟨rf.mem_postOrder c, rf.idx_lt_of_parent ((rf.mem_children_iff v c).1 hc)⟩
    have hval_all := G.processPostOrder_correct haug rf rf.postOrder ∅ (fun _ _ => 0)
      rf.postOrder_nodup (fun _ _ => Finset.notMem_empty _) hord hval0
    have huniv : (∅ : Finset (Fin n)) ∪ rf.postOrder.toFinset = Finset.univ := by
      ext x; simp [rf.mem_postOrder]
    rw [huniv] at hval_all
    simp only [TimeM.ret_bind, sumOverFin_ret]
    rw [G.minVerticalLength_eq_sum_roots_opt rf]
    have hroots_eq : rf.roots = Finset.univ.filter (fun r : Fin n => rf.parent r = none) := by
      ext r; simp [RootedForest.mem_roots]
    rw [hroots_eq, Finset.sum_filter]
    change ∑ r : Fin n,
        TimeM.ret (if (buildForestData depAdj).ret.1 r = none then
          pure ((processPostOrder G aug (buildForestData depAdj).ret.1
            (buildForestData depAdj).ret.2.2 (fun _ _ => 0)).ret r 0)
        else pure 0) = _
    rw [hpar_eq, hpo_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hnone : rf.parent r = none
    · rw [ite_eq_left hnone, ite_eq_left hnone, TimeM.ret_pure]
      exact (hval_all r (Finset.mem_univ r)).1 hnone
    · rw [ite_eq_right hnone, ite_eq_right hnone, TimeM.ret_pure]

/-! ### 4. `O(nm)` Running-Time Analysis of `solveForestDL` -/

private lemma finishForestBar_time_le [DecidableRel G.graph.Adj]
    (parent : Fin n → Option (Fin n)) (v : Fin n)
    (cL : Fin (G.leftNeighbors v).length → Fin ((G.rightNeighbors v).length + 1) → ℝ)
    (cR : Fin (G.rightNeighbors v).length → Fin ((G.leftNeighbors v).length + 1) → ℝ)
    (dDown : Fin ((G.leftNeighbors v).length + 1) → Fin ((G.rightNeighbors v).length + 1) → ℝ) :
    (G.finishForestBar parent v cL cR dDown).time ≤
      2 * (((G.leftNeighbors v).length + 1) * ((G.rightNeighbors v).length + 1)) := by
  unfold finishForestBar
  cases parent v with
  | none => simp
  | some par =>
    simp only [TimeM.time_bind, barMergeDP_time]
    split_ifs with hlt hgt
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, evalTable1D_time, TimeM.time_tick,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      nlinarith
    · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, evalTable1D_time, TimeM.time_tick,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      nlinarith
    · simp

private lemma processForestBar_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (parent : Fin n → Option (Fin n)) (P : Fin n → ℕ → ℝ) (v : Fin n) :
    (G.processForestBar aug parent P v).time ≤
      7 * (((G.leftNeighbors v).length + 1) * ((G.rightNeighbors v).length + 1)) +
      (∑ p ∈ (Finset.univ : Finset (Fin (G.leftNeighbors v).length)).filter
          (fun p => parent (G.leftNeighbors v)[p.val] = some v),
        5 * (((G.rightNeighbors v).length + 1) *
          ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1))) +
      (∑ q ∈ (Finset.univ : Finset (Fin (G.rightNeighbors v).length)).filter
          (fun q => parent (G.rightNeighbors v)[q.val] = some v),
        5 * (((G.leftNeighbors v).length + 1) *
          ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1))) := by
  have hlk := G.lookup_correct_and_const_time hc
  let a := (G.leftNeighbors v).length
  let b := (G.rightNeighbors v).length
  have hL_time : (evalTable2D (G.evalLeftBlockCost aug parent P v) a le_rfl).time ≤
      2 * a * (b + 1) +
      ∑ p ∈ (Finset.univ : Finset (Fin a)).filter
          (fun p => parent (G.leftNeighbors v)[p.val] = some v),
        5 * ((b + 1) * ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1)) := by
    rw [evalTable2D_time]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin a => parent (G.leftNeighbors v)[p.val] = some v)]
    have hch : ∑ p ∈ Finset.univ.filter
          (fun p : Fin a => parent (G.leftNeighbors v)[p.val] = some v),
        ∑ k : Fin (b + 1), (G.evalLeftBlockCost aug parent P v p k).time ≤
        ∑ p ∈ Finset.univ.filter
          (fun p : Fin a => parent (G.leftNeighbors v)[p.val] = some v),
          5 * ((b + 1) * ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpar : parent (G.leftNeighbors v)[p.val] = some v := (Finset.mem_filter.1 hp).2
      have hcell : ∀ k : Fin (b + 1),
          (G.evalLeftBlockCost aug parent P v p k).time ≤
            5 * ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1) := by
        intro k
        unfold evalLeftBlockCost
        rw [ite_eq_left hpar, minOverFinSucc_time]
        have hinner : ∀ j : Fin ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1),
            (do let w ← G.lookupDepLambda aug (G.leftNeighbors v)[p.val] v
                  (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).1
                  (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).2 j.val k.val
                TimeM.tick 1
                pure (w + P (G.leftNeighbors v)[p.val] j.val)).time = 4 := fun j => by
          simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
            (hlk.2.1 _ v _ _ j.val k.val).2]
        simp_rw [hinner]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      calc
        ∑ k : Fin (b + 1), (G.evalLeftBlockCost aug parent P v p k).time
            ≤ ∑ _k : Fin (b + 1), 5 * ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1) :=
          Finset.sum_le_sum fun k _ => hcell k
        _ = 5 * ((b + 1) * ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hnc : ∑ p ∈ Finset.univ.filter
          (fun p : Fin a => ¬ parent (G.leftNeighbors v)[p.val] = some v),
        ∑ k : Fin (b + 1), (G.evalLeftBlockCost aug parent P v p k).time ≤ 2 * a * (b + 1) := by
      let S : Finset (Fin a) := Finset.univ.filter
        (fun p : Fin a => ¬ parent (G.leftNeighbors v)[p.val] = some v)
      have hcell : ∀ p ∈ S,
          ∑ k : Fin (b + 1), (G.evalLeftBlockCost aug parent P v p k).time = 2 * (b + 1) := by
        intro p hp
        have hne : parent (G.leftNeighbors v)[p.val] ≠ some v := (Finset.mem_filter.1 hp).2
        have hk : ∀ k : Fin (b + 1), (G.evalLeftBlockCost aug parent P v p k).time = 2 := by
          intro k; unfold evalLeftBlockCost; rw [ite_eq_right hne]; exact (hlk.2.2.1 v p k.val).2
        simp_rw [hk]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      change ∑ p ∈ S, _ ≤ _
      rw [Finset.sum_congr rfl hcell, Finset.sum_const, smul_eq_mul]
      have hcard : S.card ≤ a := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      nlinarith
    simp only [Fin.eta]
    rw [add_comm]
    exact add_le_add hnc hch
  have hR_time : (evalTable2D (G.evalRightBlockCost aug parent P v) b le_rfl).time ≤
      2 * b * (a + 1) +
      ∑ q ∈ (Finset.univ : Finset (Fin b)).filter
          (fun q => parent (G.rightNeighbors v)[q.val] = some v),
        5 * ((a + 1) * ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1)) := by
    rw [evalTable2D_time]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun q : Fin b => parent (G.rightNeighbors v)[q.val] = some v)]
    have hch : ∑ q ∈ Finset.univ.filter
          (fun q : Fin b => parent (G.rightNeighbors v)[q.val] = some v),
        ∑ k : Fin (a + 1), (G.evalRightBlockCost aug parent P v q k).time ≤
        ∑ q ∈ Finset.univ.filter
          (fun q : Fin b => parent (G.rightNeighbors v)[q.val] = some v),
          5 * ((a + 1) * ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1)) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hpar : parent (G.rightNeighbors v)[q.val] = some v := (Finset.mem_filter.1 hq).2
      have hcell : ∀ k : Fin (a + 1),
          (G.evalRightBlockCost aug parent P v q k).time ≤
            5 * ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1) := by
        intro k
        unfold evalRightBlockCost
        rw [ite_eq_left hpar, minOverFinSucc_time]
        have hinner : ∀ i : Fin ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1),
            (do let w ← G.lookupDepLambda aug v (G.rightNeighbors v)[q.val]
                  (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).1
                  (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).2 k.val i.val
                TimeM.tick 1
                pure (w + P (G.rightNeighbors v)[q.val] i.val)).time = 4 := fun i => by
          simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
            (hlk.2.1 v _ _ _ k.val i.val).2]
        simp_rw [hinner]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      calc
        ∑ k : Fin (a + 1), (G.evalRightBlockCost aug parent P v q k).time
            ≤ ∑ _k : Fin (a + 1), 5 * ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1) :=
          Finset.sum_le_sum fun k _ => hcell k
        _ = 5 * ((a + 1) * ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hnc : ∑ q ∈ Finset.univ.filter
          (fun q : Fin b => ¬ parent (G.rightNeighbors v)[q.val] = some v),
        ∑ k : Fin (a + 1), (G.evalRightBlockCost aug parent P v q k).time ≤ 2 * b * (a + 1) := by
      let S : Finset (Fin b) := Finset.univ.filter
        (fun q : Fin b => ¬ parent (G.rightNeighbors v)[q.val] = some v)
      have hcell : ∀ q ∈ S,
          ∑ k : Fin (a + 1), (G.evalRightBlockCost aug parent P v q k).time = 2 * (a + 1) := by
        intro q hq
        have hne : parent (G.rightNeighbors v)[q.val] ≠ some v := (Finset.mem_filter.1 hq).2
        have hk : ∀ k : Fin (a + 1), (G.evalRightBlockCost aug parent P v q k).time = 2 := by
          intro k; unfold evalRightBlockCost; rw [ite_eq_right hne]; exact (hlk.2.2.2 v q k.val).2
        simp_rw [hk]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      change ∑ q ∈ S, _ ≤ _
      rw [Finset.sum_congr rfl hcell, Finset.sum_const, smul_eq_mul]
      have hcard : S.card ≤ b := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      nlinarith
    simp only [Fin.eta]
    rw [add_comm]
    exact add_le_add hnc hch
  simp only [processForestBar, TimeM.time_bind, barMergeDP_time]
  have hfin := G.finishForestBar_time_le parent v
    (evalTable2D (G.evalLeftBlockCost aug parent P v) a le_rfl).ret
    (evalTable2D (G.evalRightBlockCost aug parent P v) b le_rfl).ret
    (barMergeDP a b
      (evalTable2D (G.evalLeftBlockCost aug parent P v) a le_rfl).ret
      (evalTable2D (G.evalRightBlockCost aug parent P v) b le_rfl).ret).ret
  nlinarith

private lemma processPostOrder_time_le [DecidableRel G.graph.Adj] {aug : AugmentedChart G}
    (hc : aug.Correct) (parent : Fin n → Option (Fin n)) (l : List (Fin n)) (hnd : l.Nodup)
    (P : Fin n → ℕ → ℝ) :
    (processPostOrder G aug parent l P).time ≤
      ∑ v ∈ l.toFinset,
        (7 * (((G.leftNeighbors v).length + 1) * ((G.rightNeighbors v).length + 1)) +
        (∑ p ∈ (Finset.univ : Finset (Fin (G.leftNeighbors v).length)).filter
            (fun p => parent (G.leftNeighbors v)[p.val] = some v),
          5 * (((G.rightNeighbors v).length + 1) *
            ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1))) +
        (∑ q ∈ (Finset.univ : Finset (Fin (G.rightNeighbors v).length)).filter
            (fun q => parent (G.rightNeighbors v)[q.val] = some v),
          5 * (((G.leftNeighbors v).length + 1) *
            ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1)))) := by
  induction l generalizing P with
  | nil => simp [processPostOrder]
  | cons v rest ih =>
    obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.1 hnd
    simp only [processPostOrder, TimeM.time_bind, List.toFinset_cons]
    have hv_not_fin : v ∉ rest.toFinset := by simpa using hv_not
    rw [Finset.sum_insert hv_not_fin]
    exact Nat.add_le_add (G.processForestBar_time_le hc parent P v) (ih hrest_nd _)

/-- Unconditional running-time bound for `solveForestDL`: `O(n + nm)`. -/
theorem solveForestDL_time_le_uncond [DecidableRel G.graph.Adj]
    (hacyc : G.dependentGraph.IsAcyclic) :
    G.solveForestDL.time ≤ 90 * (n + n * G.numEdges) := by
  unfold solveForestDL
  split_ifs with hn0
  · simp [hn0]
  · have hn1 : 1 ≤ n := by omega
    have haug_c := G.augmentChart_correct hn1
    have haug_t := G.augmentChart_time_le hn1
    have haug_le : G.augmentChart.time ≤ 7 * (n + G.numEdges * (n + 1)) := by
      have hmin : min (n ^ 2) (n + G.numEdges * (Nat.clog 2 n + 1)) ≤
          n + G.numEdges * (Nat.clog 2 n + 1) := min_le_right _ _
      have hclog : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
      have hmul : G.numEdges * (Nat.clog 2 n + 1) ≤ G.numEdges * (n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    set aug := G.augmentChart.ret
    set depAdj := (buildDepAdjLoop G aug n le_rfl).ret
    have hadj : ∀ u w, w ∈ depAdj u ↔ G.dependentGraph.Adj u w :=
      fun u w => (G.buildDepAdjLoop_ret haug_c n le_rfl u u.isLt).1 w
    let rf := buildRootedForest hacyc depAdj hadj
    have hpar_eq : (buildForestData depAdj).ret.1 = rf.parent :=
      (buildRootedForest_parent hacyc depAdj hadj).symm
    have hpo_eq : (buildForestData depAdj).ret.2.2 = rf.postOrder :=
      (buildRootedForest_postOrder hacyc depAdj hadj).symm
    have hdepAdj_t : (buildDepAdjLoop G aug n le_rfl).time = n + 2 * G.numEdges := by
      rw [G.buildDepAdjLoop_time aug n le_rfl]
      have hsum : ∑ j : Fin n, G.graph.degree ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩ =
          2 * G.numEdges := G.sum_degrees_eq_two_mul_numEdges
      omega
    have hbfs_t : (buildForestData depAdj).time ≤ 3 * n + 2 * G.numEdges := by
      rw [buildForestData_time hadj]
      have hlen : ∑ u : Fin n, (depAdj u).length ≤ 2 * G.numEdges := by
        calc
          ∑ u : Fin n, (depAdj u).length ≤ ∑ u : Fin n, G.graph.degree u :=
            Finset.sum_le_sum fun u _ => (G.buildDepAdjLoop_ret haug_c n le_rfl u u.isLt).2
          _ = 2 * G.numEdges := G.sum_degrees_eq_two_mul_numEdges
      omega
    have hpo_t : (processPostOrder G aug rf.parent rf.postOrder (fun _ _ => 0)).time ≤
        7 * (n + 2 * G.numEdges + 2 * n * G.numEdges) + 40 * n * G.numEdges := by
      have hraw := G.processPostOrder_time_le haug_c rf.parent rf.postOrder rf.postOrder_nodup
        (fun _ _ => 0)
      have huniv : rf.postOrder.toFinset = Finset.univ := by ext x; simp [rf.mem_postOrder]
      rw [huniv, Finset.sum_add_distrib, Finset.sum_add_distrib] at hraw
      have hpart1 : ∑ v : Fin n,
          7 * (((G.leftNeighbors v).length + 1) * ((G.rightNeighbors v).length + 1)) ≤
          7 * (n + 2 * G.numEdges + 2 * n * G.numEdges) := by
        rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 7 G.sum_bar_prod_le
      have hch_bound :
          (∑ v : Fin n,
            ∑ p ∈ (Finset.univ : Finset (Fin (G.leftNeighbors v).length)).filter
                (fun p => rf.parent (G.leftNeighbors v)[p.val] = some v),
              5 * (((G.rightNeighbors v).length + 1) *
                ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1))) +
          (∑ v : Fin n,
            ∑ q ∈ (Finset.univ : Finset (Fin (G.rightNeighbors v).length)).filter
                (fun q => rf.parent (G.rightNeighbors v)[q.val] = some v),
              5 * (((G.leftNeighbors v).length + 1) *
                ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1))) ≤
          40 * n * G.numEdges := by
        have htermL : ∀ (v : Fin n),
            ∑ p ∈ (Finset.univ : Finset (Fin (G.leftNeighbors v).length)).filter
                (fun p => rf.parent (G.leftNeighbors v)[p.val] = some v),
              5 * (((G.rightNeighbors v).length + 1) *
                ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1)) ≤
            ∑ c ∈ (rf.children v).toFinset.filter (fun c => c < v),
              20 * n * G.graph.degree c := by
          intro v
          have hbij :
              ∑ p ∈ (Finset.univ : Finset (Fin (G.leftNeighbors v).length)).filter
                  (fun p => rf.parent (G.leftNeighbors v)[p.val] = some v),
                5 * (((G.rightNeighbors v).length + 1) *
                  ((G.leftNeighbors (G.leftNeighbors v)[p.val]).length + 1)) =
              ∑ c ∈ (rf.children v).toFinset.filter (fun c => c < v),
                5 * (((G.rightNeighbors v).length + 1) * ((G.leftNeighbors c).length + 1)) := by
            refine Finset.sum_bij (fun p _ => (G.leftNeighbors v)[p.val]) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro p hp
              refine Finset.mem_filter.2 ⟨List.mem_toFinset.2
                ((rf.mem_children_iff v _).2 (Finset.mem_filter.1 hp).2),
                (G.mem_leftNeighbors.1 (List.getElem_mem p.isLt)).1⟩
            · intro p₁ _ p₂ _ h
              exact (List.nodup_iff_injective_getElem.1 (G.nodup_leftNeighbors v)) h
            · intro c hc
              have hcv : c < v := (Finset.mem_filter.1 hc).2
              have hpc : rf.parent c = some v :=
                (rf.mem_children_iff v c).1 (List.mem_toFinset.1 (Finset.mem_filter.1 hc).1)
              have hadj : G.graph.Adj c v := (G.dependentGraph_le (rf.adj_of_parent hpc)).symm
              refine ⟨G.leftIdx c v hcv hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                G.getElem_leftIdx c v hcv hadj⟩
              simpa [G.getElem_leftIdx] using hpc
          rw [hbij]
          refine Finset.sum_le_sum fun c hc => ?_
          have hpc : rf.parent c = some v :=
            (rf.mem_children_iff v c).1 (List.mem_toFinset.1 (Finset.mem_filter.1 hc).1)
          have hdv : (G.rightNeighbors v).length ≤ n := by
            have := G.length_left_add_right v; have := G.degree_le_n v; omega
          have hdc_pos : 1 ≤ G.graph.degree c := by
            have hadj : G.graph.Adj c v := (G.dependentGraph_le (rf.adj_of_parent hpc)).symm
            rw [← G.graph.card_neighborFinset_eq_degree c]
            exact Finset.card_pos.2 ⟨v, (G.graph.mem_neighborFinset c v).2 hadj⟩
          have hdc_le : (G.leftNeighbors c).length ≤ G.graph.degree c := by
            have := G.length_left_add_right c; omega
          calc
            5 * (((G.rightNeighbors v).length + 1) * ((G.leftNeighbors c).length + 1))
                ≤ 5 * ((2 * n) * (2 * G.graph.degree c)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul (by omega) (by omega))
            _ = 20 * n * G.graph.degree c := by ring
        have htermR : ∀ (v : Fin n),
            ∑ q ∈ (Finset.univ : Finset (Fin (G.rightNeighbors v).length)).filter
                (fun q => rf.parent (G.rightNeighbors v)[q.val] = some v),
              5 * (((G.leftNeighbors v).length + 1) *
                ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1)) ≤
            ∑ c ∈ (rf.children v).toFinset.filter (fun c => ¬ c < v),
              20 * n * G.graph.degree c := by
          intro v
          have hbij :
              ∑ q ∈ (Finset.univ : Finset (Fin (G.rightNeighbors v).length)).filter
                  (fun q => rf.parent (G.rightNeighbors v)[q.val] = some v),
                5 * (((G.leftNeighbors v).length + 1) *
                  ((G.rightNeighbors (G.rightNeighbors v)[q.val]).length + 1)) =
              ∑ c ∈ (rf.children v).toFinset.filter (fun c => ¬ c < v),
                5 * (((G.leftNeighbors v).length + 1) * ((G.rightNeighbors c).length + 1)) := by
            refine Finset.sum_bij (fun q _ => (G.rightNeighbors v)[q.val]) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro q hq
              refine Finset.mem_filter.2 ⟨List.mem_toFinset.2
                ((rf.mem_children_iff v _).2 (Finset.mem_filter.1 hq).2),
                lt_asymm (G.mem_rightNeighbors.1 (List.getElem_mem q.isLt)).1⟩
            · intro q₁ _ q₂ _ h
              exact (List.nodup_iff_injective_getElem.1 (G.nodup_rightNeighbors v)) h
            · intro c hc
              have hnot : ¬ c < v := (Finset.mem_filter.1 hc).2
              have hpc : rf.parent c = some v :=
                (rf.mem_children_iff v c).1 (List.mem_toFinset.1 (Finset.mem_filter.1 hc).1)
              have hadj : G.graph.Adj v c := G.dependentGraph_le (rf.adj_of_parent hpc)
              have hvc : v < c := lt_of_le_of_ne (le_of_not_gt hnot) (G.graph.ne_of_adj hadj)
              refine ⟨G.rightIdx v c hvc hadj, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
                G.getElem_rightIdx v c hvc hadj⟩
              simpa [G.getElem_rightIdx] using hpc
          rw [hbij]
          refine Finset.sum_le_sum fun c hc => ?_
          have hpc : rf.parent c = some v :=
            (rf.mem_children_iff v c).1 (List.mem_toFinset.1 (Finset.mem_filter.1 hc).1)
          have hdv : (G.leftNeighbors v).length ≤ n := by
            have := G.length_left_add_right v; have := G.degree_le_n v; omega
          have hdc_pos : 1 ≤ G.graph.degree c := by
            have hadj : G.graph.Adj c v := (G.dependentGraph_le (rf.adj_of_parent hpc)).symm
            rw [← G.graph.card_neighborFinset_eq_degree c]
            exact Finset.card_pos.2 ⟨v, (G.graph.mem_neighborFinset c v).2 hadj⟩
          have hdc_le : (G.rightNeighbors c).length ≤ G.graph.degree c := by
            have := G.length_left_add_right c; omega
          calc
            5 * (((G.leftNeighbors v).length + 1) * ((G.rightNeighbors c).length + 1))
                ≤ 5 * ((2 * n) * (2 * G.graph.degree c)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul (by omega) (by omega))
            _ = 20 * n * G.graph.degree c := by ring
        have hdisj_ch : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
            (fun v => (rf.children v).toFinset) := by
          intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          have h1 := (rf.mem_children_iff v₁ c).1 (List.mem_toFinset.1 hc1)
          have h2 := (rf.mem_children_iff v₂ c).1 (List.mem_toFinset.1 hc2)
          rw [h1] at h2
          exact hne (Option.some.inj h2)
        calc
          _ ≤ (∑ v : Fin n, ∑ c ∈ (rf.children v).toFinset.filter (fun c => c < v),
                20 * n * G.graph.degree c) +
              (∑ v : Fin n, ∑ c ∈ (rf.children v).toFinset.filter (fun c => ¬ c < v),
                20 * n * G.graph.degree c) :=
            Nat.add_le_add (Finset.sum_le_sum fun v _ => htermL v)
              (Finset.sum_le_sum fun v _ => htermR v)
          _ = ∑ v : Fin n, ∑ c ∈ (rf.children v).toFinset, 20 * n * G.graph.degree c := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_filter_add_sum_filter_not ..
          _ = ∑ c ∈ Finset.univ.biUnion (fun v : Fin n => (rf.children v).toFinset),
                20 * n * G.graph.degree c := (Finset.sum_biUnion hdisj_ch).symm
          _ ≤ ∑ c : Fin n, 20 * n * G.graph.degree c :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = 20 * n * ∑ c : Fin n, G.graph.degree c := (Finset.mul_sum ..).symm
          _ = 20 * n * (2 * G.numEdges) := by rw [G.sum_degrees_eq_two_mul_numEdges]
          _ = 40 * n * G.numEdges := by ring
      omega
    have hsum_roots_t :
        (sumOverFin (fun r => do
          TimeM.tick 1
          if (buildForestData depAdj).ret.1 r = none then
            pure ((processPostOrder G aug (buildForestData depAdj).ret.1
              (buildForestData depAdj).ret.2.2 (fun _ _ => 0)).ret r 0)
          else pure 0) n le_rfl).time = 2 * n := by
      rw [sumOverFin_time]
      trans n + ∑ _j : Fin n, 1
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [TimeM.time_bind, TimeM.time_tick]
        split_ifs <;> simp
      · simp
        omega
    have htot_eq :
        (do
          let aug' ← G.augmentChart
          let depAdj' ← buildDepAdjLoop G aug' n le_rfl
          let (parent, _, postOrder) ← buildForestData depAdj'
          let P ← processPostOrder G aug' parent postOrder (fun _ _ => 0)
          sumOverFin (fun r => do
            TimeM.tick 1
            if parent r = none then pure (P r 0) else pure 0) n le_rfl).time =
        G.augmentChart.time + (buildDepAdjLoop G aug n le_rfl).time +
          (buildForestData depAdj).time +
          (processPostOrder G aug rf.parent rf.postOrder (fun _ _ => 0)).time + 2 * n := by
      simp only [TimeM.time_bind]
      change G.augmentChart.time + ((buildDepAdjLoop G aug n le_rfl).time +
        ((buildForestData depAdj).time +
          ((processPostOrder G aug (buildForestData depAdj).ret.1
              (buildForestData depAdj).ret.2.2 (fun _ _ => 0)).time +
            (sumOverFin (fun r => do
              TimeM.tick 1
              if (buildForestData depAdj).ret.1 r = none then
                pure ((processPostOrder G aug (buildForestData depAdj).ret.1
                  (buildForestData depAdj).ret.2.2 (fun _ _ => 0)).ret r 0)
              else pure 0) n le_rfl).time))) = _
      rw [hsum_roots_t, hpar_eq, hpo_eq]
      omega
    rw [htot_eq]
    have hm_le : G.numEdges ≤ n * G.numEdges := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

/-- **Theorem 1 (`\label{thm:forestDL}`, Running Time)**: When `1 ≤ m` and the dependent links
form a forest, `solveForestDL` runs in `O(nm)` time. -/
theorem solveForestDL_time_le [DecidableRel G.graph.Adj]
    (hacyc : G.dependentGraph.IsAcyclic) (hm : 1 ≤ G.numEdges) :
    G.solveForestDL.time ≤ 180 * (n * G.numEdges) := by
  have h := G.solveForestDL_time_le_uncond hacyc
  have hn_le : n ≤ n * G.numEdges := Nat.le_mul_of_pos_right n (by omega)
  nlinarith

end LinkedBarChart

end Papers.arxiv_2511_16812
