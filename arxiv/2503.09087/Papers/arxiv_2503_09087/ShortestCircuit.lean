module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "Shortest Circuits in Homology
   Classes of Graphs", arXiv:2503.09087, https://arxiv.org/abs/2503.09087. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2503_09087.Hierholzer

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgraph Contraction, Steiner Trees, and the HSCDP Solution (`A:HSCDP`, `T:HSCDP`)

Formalizes Section 4 of `arXiv:2503.09087v1` (*Shortest Circuits in Homology Classes of
Graphs*, Ye Luo): subgraph contraction `G|_H`, the Steiner Tree Problem on graphs, component
restriction of `1`-chains, Algorithm 2 (`A:HSCDP`), and Theorem `T:HSCDP`.

## Main declarations

- `contractProj_eq_iff_of_subgraph`, `contractEdges_connected`,
  `contractProj_eqOn_connectedComponent`: subgraph contraction `G|_H` (`L438--440`).
- `IsSteinerTree`, `subgraphWeight`, `IsMinSteinerTree`, `exists_isMinSteinerTree`,
  `mem_terminals_of_isLeaf_of_isMinSteinerTree`: Steiner tree minimization (`L544--546`).
- `restrictChain`, `componentCircuit`: restriction of `c` to components of `suppGraph G c`.
- `hsCdpSteinerTree`, `hsCdpDetect`, `hscdp_solves`, `isMinMetricCircuit_iff_lengthMetric_eq`:
  Algorithm `A:HSCDP` (`L549--580`) and Theorem `T:HSCDP` (`L582--592`).

## Source correspondence

- `DCC-arxiv.tex`, Section 4 (`L433--592`).
-/

public section

namespace Papers.arxiv_2503_09087

open Set
open scoped BigOperators Graph

universe u v

/-! ### Subgraph Contraction (`L438--440`) -/

section SubgraphContraction

variable {α : Type u} {β : Type v} {G H : Graph α β}

private theorem le_restrict_edgeSet (hH : H ≤ G) : H ≤ G.restrict E(H) where
  vertexSet_mono := hH.vertexSet_mono
  isLink_mono _ _ _ h := ⟨h.edge_mem, h.mono hH⟩

/-- Under `H ≤ G` and `x ∈ V(G)`, two vertices identify under `G.contractProj E(H)` iff
they are equal or mutually reachable in `H` (`L438--440`). -/
theorem contractProj_eq_iff_of_subgraph (hH : H ≤ G) {x y : α} (hx : x ∈ V(G)) :
    G.contractProj E(H) x = G.contractProj E(H) y ↔ x = y ∨ H.Reachable x y := by
  rw [G.contractProj_eq_iff_reachable_restrict hx]
  refine ⟨fun hr ↦ ?_, fun h ↦ h.elim (fun hxy ↦ hxy ▸ Graph.Reachable.refl (by simpa using hx))
    (fun hr ↦ hr.mono (le_restrict_edgeSet hH))⟩
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr; clear hr hx
  induction p with
  | nil => exact Or.inl rfl
  | @cons _ _ _ _ he _ ih =>
    rw [Graph.restrict_isLink] at he; have hL : H.IsLink _ _ _ := (hH.isLink_iff he.1).mpr he.2
    exact ih.elim (fun h ↦ h ▸ Or.inr hL.reachable) (fun hr' ↦ Or.inr (hL.reachable.trans hr'))

/-- Reachability pushes forward along edge contraction `G.contractEdges C`. -/
theorem reachable_contractEdges_of_reachable (C : Set β) {x y : α} (h : G.Reachable x y) :
    (G.contractEdges C).Reachable (G.contractProj C x) (G.contractProj C y) := by
  obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp h; clear h
  induction p with
  | nil =>
    exact Graph.Reachable.refl
      (by rw [Graph.vertexSet_contractEdges]; exact mem_image_of_mem _ hx)
  | @cons a b _ e he _ ih =>
    by_cases heC : e ∈ C
    · have hlink : (G.restrict C).IsLink e a b := by rw [Graph.restrict_isLink]; exact ⟨heC, he⟩
      rw [(G.contractProj_eq_iff_reachable_restrict he.left_mem).mpr hlink.reachable]
      exact ih he.right_mem
    · exact ((G.contractEdges_isLink C e _ _).mpr
        ⟨a, b, he, heC, rfl, rfl⟩).reachable.trans (ih he.right_mem)

/-- Contracting any edge set `C` preserves connectedness (`L438--440`). -/
theorem contractEdges_connected (hG : G.Connected) (C : Set β) :
    (G.contractEdges C).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨x₀, hx₀⟩ := hG.nonempty
  refine ⟨⟨G.contractProj C x₀, by rw [Graph.vertexSet_contractEdges]; exact ⟨x₀, hx₀, rfl⟩⟩,
    fun u v hu hv ↦ ?_⟩
  rw [Graph.vertexSet_contractEdges] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv
  exact reachable_contractEdges_of_reachable C (hG.reachable hx hy)

/-- `G.contractProj E(H)` maps each connected component `K` of `H ≤ G` to a single vertex whose
preimage is precisely `V(K)` (`L438--440`). -/
theorem contractProj_eqOn_connectedComponent (hH : H ≤ G) {K : Graph α β}
    (hK : K.IsConnectedComponentOf H) :
    ∃ w, (∀ x ∈ V(K), G.contractProj E(H) x = w) ∧
      (∀ y, G.contractProj E(H) y = w → y ∈ V(K)) := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty
  have hx₀G : x₀ ∈ V(G) := hH.vertexSet_mono (hK.le.vertexSet_mono hx₀)
  refine ⟨G.contractProj E(H) x₀, fun x hx ↦
    (contractProj_eq_iff_of_subgraph hH (hH.vertexSet_mono (hK.le.vertexSet_mono hx))).mpr
      (Or.inr ((hK.connected.reachable hx hx₀).mono hK.le)), fun y hy ↦ ?_⟩
  rcases (contractProj_eq_iff_of_subgraph hH hx₀G).mp hy.symm with rfl | hr
  · exact hx₀
  · obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    have hmem : ∀ {a b : α} (q : H.Walk a b), a ∈ V(K) → b ∈ V(K) := fun q ha ↦ by
      induction q with
      | nil => exact ha
      | cons _ he _ ih => exact ih ((hK.isClosedSubgraph.mem_iff_of_isLink he).mp ha)
    exact hmem p hx₀

/-- If `x ∈ V(H)` identifies with `y` under `G.contractProj E(H)`, then `y ∈ V(H)` and
`H.Reachable x y` (`L438--440`). -/
theorem reachable_of_contractProj_eq_of_mem (hH : H ≤ G) {x y : α} (hx : x ∈ V(H))
    (h : G.contractProj E(H) x = G.contractProj E(H) y) : y ∈ V(H) ∧ H.Reachable x y :=
  ((contractProj_eq_iff_of_subgraph hH (hH.vertexSet_mono hx)).mp h).elim
    (fun hxy ↦ hxy ▸ ⟨hx, Graph.Reachable.refl hx⟩) (fun hr ↦ ⟨hr.right_mem, hr⟩)

/-- If `x ∈ V(G) \ V(H)` identifies with `y` under `G.contractProj E(H)`, then `x = y`. -/
theorem eq_of_contractProj_eq_of_notMem (hH : H ≤ G) {x y : α} (hxG : x ∈ V(G)) (hxH : x ∉ V(H))
    (h : G.contractProj E(H) x = G.contractProj E(H) y) : x = y :=
  ((contractProj_eq_iff_of_subgraph hH hxG).mp h).elim id fun hr ↦ absurd hr.left_mem hxH

end SubgraphContraction

/-! ### The Steiner Tree Problem in Graphs (`L544--546`) -/

section SteinerTree

variable {α' : Type*} {β : Type v}

/-- A Steiner tree for terminal set `V'` in `K` is a subtree `T ≤ K` covering `V'` (`L544`). -/
def IsSteinerTree (K : Graph α' β) (V' : Set α') (T : Graph α' β) : Prop :=
  T ≤ K ∧ T.IsTree ∧ V' ⊆ V(T)

theorem isSteinerTree_def (K : Graph α' β) (V' : Set α') (T : Graph α' β) :
    IsSteinerTree K V' T ↔ T ≤ K ∧ T.IsTree ∧ V' ⊆ V(T) := Iff.rfl

/-- Total edge weight `μ(T) = ∑_{e ∈ E(T)} μ(e)` of a subgraph `T` (`L567`). -/
noncomputable def subgraphWeight (μ : β → ℝ) (T : Graph α' β) : ℝ := ∑' e : E(T), μ e.1

theorem subgraphWeight_def (μ : β → ℝ) (T : Graph α' β) :
    subgraphWeight μ T = ∑' e : E(T), μ e.1 := by rw [subgraphWeight]

@[simp] theorem subgraphWeight_eq_sum (μ : β → ℝ) {T : Graph α' β} (hfin : E(T).Finite) :
    subgraphWeight μ T = ∑ e ∈ hfin.toFinset, μ e := by
  classical
  let _ : Fintype E(T) := hfin.fintype
  rw [subgraphWeight, tsum_fintype, ← Finset.sum_coe_sort hfin.toFinset]
  exact Fintype.sum_equiv
    { toFun := fun e ↦ ⟨e.1, hfin.mem_toFinset.mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, hfin.mem_toFinset.mp e.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

theorem subgraphWeight_noEdge (μ : β → ℝ) (X : Set α') :
    subgraphWeight μ (Graph.noEdge X β) = 0 := by
  have hf : E(Graph.noEdge X β).Finite := (Graph.edgeSet_noEdge X β).symm ▸ Set.finite_empty
  rw [subgraphWeight_eq_sum μ hf, Finset.sum_eq_zero]
  intro e he; have h := hf.mem_toFinset.mp he; rw [Graph.edgeSet_noEdge] at h; exact absurd h id

theorem subgraphWeight_nonneg (μ : β → ℝ) {T : Graph α' β} (hfin : E(T).Finite)
    (hμ : ∀ e ∈ E(T), 0 ≤ μ e) : 0 ≤ subgraphWeight μ T := by
  rw [subgraphWeight_eq_sum μ hfin]
  exact Finset.sum_nonneg fun e he ↦ hμ e (hfin.mem_toFinset.mp he)

theorem subgraphWeight_mono (μ : β → ℝ) {T₁ T₂ : Graph α' β} (hle : T₁ ≤ T₂)
    (hfin : E(T₂).Finite) (hμ : ∀ e ∈ E(T₂), 0 ≤ μ e) :
    subgraphWeight μ T₁ ≤ subgraphWeight μ T₂ := by
  have hfin₁ : E(T₁).Finite := hfin.subset hle.edgeSet_mono
  rw [subgraphWeight_eq_sum μ hfin₁, subgraphWeight_eq_sum μ hfin]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun e he ↦ hfin.mem_toFinset.mpr (hle.edgeSet_mono (hfin₁.mem_toFinset.mp he)))
    (fun e he _ ↦ hμ e (hfin.mem_toFinset.mp he))

/-- A minimum Steiner tree `T` for `V'` in `K` with respect to `μ` (`L544--546`). -/
def IsMinSteinerTree (K : Graph α' β) (μ : β → ℝ) (V' : Set α') (T : Graph α' β) : Prop :=
  IsSteinerTree K V' T ∧ ∀ T', IsSteinerTree K V' T' → subgraphWeight μ T ≤ subgraphWeight μ T'

theorem isMinSteinerTree_def (K : Graph α' β) (μ : β → ℝ) (V' : Set α') (T : Graph α' β) :
    IsMinSteinerTree K μ V' T ↔ IsSteinerTree K V' T ∧
      ∀ T', IsSteinerTree K V' T' → subgraphWeight μ T ≤ subgraphWeight μ T' := Iff.rfl

/-- Every finite connected graph admits a minimum Steiner tree for any terminal subset
`V' ⊆ V(K)` (`L544--546`). -/
theorem exists_isMinSteinerTree (K : Graph α' β) [Finite V(K)] [Finite E(K)]
    (hK : K.Connected) (μ : β → ℝ) {V' : Set α'} (hV' : V' ⊆ V(K)) :
    ∃ T, IsMinSteinerTree K μ V' T := by
  classical
  let S : Set (Graph α' β) := {T | IsSteinerTree K V' T}
  have hSne : S.Nonempty :=
    let ⟨T₀, hT₀⟩ := hK.exists_isSpanningTree
    ⟨T₀, hT₀.le, hT₀.isTree, hV'.trans hT₀.vertexSet_eq.symm.subset⟩
  let φ : Graph α' β → Set V(K) × Set E(K) :=
    fun T ↦ ({v : V(K) | v.1 ∈ V(T)}, {e : E(K) | e.1 ∈ E(T)})
  have hinj : InjOn φ S := fun T₁ h₁ T₂ h₂ heq ↦ (Graph.Compatible.of_le_le h₁.1 h₂.1).ext
    (Set.ext fun v ↦ ⟨fun hv ↦ (Set.ext_iff.mp (congrArg Prod.fst heq)
      ⟨v, h₁.1.vertexSet_mono hv⟩).mp hv, fun hv ↦ (Set.ext_iff.mp (congrArg Prod.fst heq)
      ⟨v, h₂.1.vertexSet_mono hv⟩).mpr hv⟩)
    (Set.ext fun e ↦ ⟨fun he ↦ (Set.ext_iff.mp (congrArg Prod.snd heq)
      ⟨e, h₁.1.edgeSet_mono he⟩).mp he, fun he ↦ (Set.ext_iff.mp (congrArg Prod.snd heq)
      ⟨e, h₂.1.edgeSet_mono he⟩).mpr he⟩)
  have hSfin : S.Finite :=
    Set.Finite.of_finite_image ((Set.toFinite _).subset (Set.subset_univ _)) hinj
  obtain ⟨T, hT, hmin⟩ := hSfin.toFinset.exists_min_image (subgraphWeight μ)
    (by rwa [Set.Finite.toFinset_nonempty])
  exact ⟨T, hSfin.mem_toFinset.mp hT, fun T' hT' ↦ hmin T' (hSfin.mem_toFinset.mpr hT')⟩

private theorem edgeSet_deleteVerts_singleton_of_isLeaf {T : Graph α' β} {u : α'} {e₀ : β}
    (hu : T.IsLeaf u) (he₀ : T.Inc e₀ u) :
    E(T.deleteVerts {u}) = E(T) \ {e₀} ∧ e₀ ∈ E(T) := by
  obtain ⟨⟨e₁, _, huniq⟩, _⟩ := Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hu
  obtain rfl : e₀ = e₁ := huniq e₀ he₀
  refine ⟨Set.ext fun f ↦ ?_, he₀.edge_mem⟩
  simp only [Graph.edgeSet_deleteVerts, mem_sdiff, mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, _, hf, _, _⟩ ↦ ⟨hf.edge_mem, fun hfe ↦ ?_⟩, fun ⟨hfE, hfe⟩ ↦ ?_⟩
  · subst hfe; obtain ⟨_, hv⟩ := he₀
    rcases T.eq_or_eq_of_isLink_of_isLink hv hf with rfl | rfl <;> contradiction
  · obtain ⟨x, y, hxy⟩ := T.exists_isLink_of_mem_edgeSet hfE
    exact ⟨x, y, hxy, fun hx ↦ hfe (huniq f (hx ▸ hxy.inc_left)),
      fun hy ↦ hfe (huniq f (hy ▸ hxy.inc_right))⟩

/-- Every leaf of a positive-weight minimum Steiner tree with at least two vertices must belong
to the terminal set `V'` (`mem_terminals_of_isLeaf_of_isMinSteinerTree`). -/
theorem mem_terminals_of_isLeaf_of_isMinSteinerTree {K : Graph α' β} {μ : β → ℝ}
    {V' : Set α'} {T : Graph α' β} (hmin : IsMinSteinerTree K μ V' T)
    (hpos : ∀ e ∈ E(K), 0 < μ e) (hcard : 2 ≤ V(T).ncard) {u : α'} (hu : T.IsLeaf u) :
    u ∈ V' := by
  classical
  by_contra huV'
  have hVfin : V(T).Finite := Set.finite_of_ncard_pos (by omega)
  let _ : Finite V(T) := hVfin.to_subtype
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hVfin).mp (by omega : 1 < V(T).ncard)
  have hne : (V(T) \ {u}).Nonempty := by
    by_cases hau : a = u
    · exact ⟨b, hb, fun hbu ↦ hab (hau.trans hbu.symm)⟩
    · exact ⟨a, ha, hau⟩
  have hEfin : E(T).Finite := hmin.1.2.1.finite_edgeSet
  obtain ⟨⟨e₀, he₀, _⟩, _⟩ := Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hu
  obtain ⟨hEdel, he₀E⟩ := edgeSet_deleteVerts_singleton_of_isLeaf hu he₀
  let T' := T.deleteVerts {u}
  have hSteiner' : IsSteinerTree K V' T' :=
    ⟨Graph.deleteVerts_le.trans hmin.1.1,
      hmin.1.2.1.isTree_deleteVerts_singleton_of_isLeaf hu hne, fun v hv ↦ by
        rw [Graph.vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
        exact ⟨hmin.1.2.2 hv, fun hvu ↦ huV' (hvu ▸ hv)⟩⟩
  have hle := hmin.2 T' hSteiner'
  have hEfin' : E(T').Finite := hEfin.subset Graph.deleteVerts_le.edgeSet_mono
  rw [subgraphWeight_eq_sum μ hEfin, subgraphWeight_eq_sum μ hEfin'] at hle
  have hEqFin : hEfin.toFinset.erase e₀ = hEfin'.toFinset := by
    ext f; simp only [Finset.mem_erase, Set.Finite.mem_toFinset, T', hEdel, mem_sdiff,
      mem_singleton_iff]; tauto
  rw [← Finset.add_sum_erase hEfin.toFinset μ (hEfin.mem_toFinset.mpr he₀E), hEqFin] at hle
  have hμe₀ : 0 < μ e₀ := hpos e₀ (hmin.1.1.edgeSet_mono he₀E)
  linarith

end SteinerTree

/-! ### Component Restriction of `1`-Chains (`A:HSCDP` Steps 8--10, `L560--564`) -/

section ComponentRestriction

open TauCeti.SerreGraph (Path)

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Restriction `α|_S` of a `1`-chain `α` to edges in `S : Set β` (`A:HSCDP` Step 9). -/
noncomputable def restrictChain (c : Chain1 G) (S : Set β) : Chain1 G :=
  @Finsupp.filter _ _ _ (fun e : canonOrient G ↦ e.1.1.1 ∈ S)
    (fun e ↦ Classical.propDecidable (e.1.1.1 ∈ S)) c

@[simp] theorem restrictChain_apply_of_mem (c : Chain1 G) {S : Set β} {e : canonOrient G}
    (he : e.1.1.1 ∈ S) : restrictChain G c S e = c e :=
  @Finsupp.filter_apply_pos _ _ _ (fun e : canonOrient G ↦ e.1.1.1 ∈ S)
    (fun e ↦ Classical.propDecidable (e.1.1.1 ∈ S)) c e he

@[simp] theorem restrictChain_apply_of_notMem (c : Chain1 G) {S : Set β} {e : canonOrient G}
    (he : e.1.1.1 ∉ S) : restrictChain G c S e = 0 :=
  @Finsupp.filter_apply_neg _ _ _ (fun e : canonOrient G ↦ e.1.1.1 ∈ S)
    (fun e ↦ Classical.propDecidable (e.1.1.1 ∈ S)) c e he

theorem restrictChain_apply (c : Chain1 G) (S : Set β) [DecidablePred (· ∈ S)]
    (e : canonOrient G) : restrictChain G c S e = if e.1.1.1 ∈ S then c e else 0 := by
  by_cases he : e.1.1.1 ∈ S <;> simp [he]

@[simp] theorem dartDeg_restrictChain_of_mem (c : Chain1 G) {S : Set β}
    {d : G.toSerreGraph.E} (hd : d.1.1 ∈ S) :
    dartDeg G (restrictChain G c S) d = dartDeg G c d := by
  obtain ⟨e, _ | _⟩ := d
  · rw [show (e, false) = G.toSerreGraph.rev (⟨(e, true), rfl⟩ : canonOrient G).1 by simp,
      dartDeg_rev, dartDeg_rev, dartDeg_pos, dartDeg_pos, restrictChain_apply_of_mem G c hd]
  · rw [show (e, true) = (⟨(e, true), rfl⟩ : canonOrient G).1 by rfl,
      dartDeg_pos, dartDeg_pos, restrictChain_apply_of_mem G c hd]

@[simp] theorem dartDeg_restrictChain_of_notMem (c : Chain1 G) {S : Set β}
    {d : G.toSerreGraph.E} (hd : d.1.1 ∉ S) :
    dartDeg G (restrictChain G c S) d = 0 := by
  obtain ⟨e, _ | _⟩ := d
  · rw [show (e, false) = G.toSerreGraph.rev (⟨(e, true), rfl⟩ : canonOrient G).1 by simp,
      dartDeg_rev, dartDeg_pos, restrictChain_apply_of_notMem G c hd, neg_zero]
  · rw [show (e, true) = (⟨(e, true), rfl⟩ : canonOrient G).1 by rfl,
      dartDeg_pos, restrictChain_apply_of_notMem G c hd]

theorem dartDeg_restrictChain (c : Chain1 G) (S : Set β) [DecidablePred (· ∈ S)]
    (d : G.toSerreGraph.E) :
    dartDeg G (restrictChain G c S) d = if d.1.1 ∈ S then dartDeg G c d else 0 := by
  by_cases hd : d.1.1 ∈ S <;> simp [hd]

private theorem mem_edgeSet_suppGraph_of_ne_zero {c : Chain1 G} {e : canonOrient G}
    (hne : c e ≠ 0) : e.1.1.1 ∈ E(suppGraph G c) := by
  rw [edgeSet_suppGraph, mem_suppEdges_iff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨G.toSerreGraph.rev e.1, by simp, by rw [dartDeg_rev, dartDeg_pos]; omega⟩
  · exact ⟨e.1, rfl, by rwa [dartDeg_pos]⟩

private theorem vertexDeg_eq_of_eq_on_inc {c₁ c₂ : Chain1 G} (v : G.toSerreGraph.V)
    (h : ∀ e : canonOrient G,
      (G.toSerreGraph.src e.1 = v ∨ G.toSerreGraph.tgt e.1 = v) → c₁ e = c₂ e) :
    vertexDeg G c₁ v = vertexDeg G c₂ v := by
  classical
  have hO := canonOrient_isOrientation G
  rw [vertexDeg_eq_orientOutDeg_sub_orientInDeg G _ hO c₁ v,
    vertexDeg_eq_orientOutDeg_sub_orientInDeg G _ hO c₂ v,
    orientOutDeg_def, orientOutDeg_def, orientInDeg_def, orientInDeg_def]
  have hsum : ∀ (p : canonOrient G → Prop) [DecidablePred p], (∀ e, p e → c₁ e = c₂ e) →
      ((chainEquivOrient G (canonOrient G) hO c₁).sum fun d val ↦ if p d then val else 0) =
        (chainEquivOrient G (canonOrient G) hO c₂).sum fun d val ↦ if p d then val else 0 :=
    fun p _ hp ↦ by
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ ↦ by simp),
        Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (fun _ _ ↦ by simp)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp only [chainEquivOrient_apply, dartDeg_pos]
      split_ifs with hpe <;> [exact hp e hpe; rfl]
  rw [hsum (fun d ↦ G.toSerreGraph.src d.1 = v) (fun e hs ↦ h e (Or.inl hs)),
    hsum (fun d ↦ G.toSerreGraph.tgt d.1 = v) (fun e ht ↦ h e (Or.inr ht))]

theorem suppEdges_restrictChain_of_isConnectedComponentOf (c : Chain1 G) {K : Graph α β}
    (hK : K.IsConnectedComponentOf (suppGraph G c)) :
    suppEdges G (restrictChain G c E(K)) = E(K) := by
  ext e; rw [mem_suppEdges_iff]
  refine ⟨fun ⟨d, hd, hpos⟩ ↦ by_contra fun heK ↦ ?_, fun heK ↦ ?_⟩
  · rw [dartDeg_restrictChain_of_notMem G c (hd ▸ heK)] at hpos; omega
  · obtain ⟨d, rfl, hpos⟩ := (mem_suppEdges_iff G c e).mp
      (by rw [← edgeSet_suppGraph]; exact hK.le.edgeSet_mono heK)
    exact ⟨d, rfl, by rwa [dartDeg_restrictChain_of_mem G c heK]⟩

theorem suppGraph_restrictChain_of_isConnectedComponentOf (c : Chain1 G) {K : Graph α β}
    (hK : K.IsConnectedComponentOf (suppGraph G c)) :
    suppGraph G (restrictChain G c E(K)) = K := by
  have hKG : K ≤ G := hK.le.trans (suppGraph_le G c)
  have hsupp := suppEdges_restrictChain_of_isConnectedComponentOf G c hK
  refine Graph.ext (Set.ext fun v ↦ ?_) fun e x y ↦ ?_
  · rw [vertexSet_suppGraph, hsupp, mem_ofPred_eq]
    refine ⟨fun ⟨_, heK, hv⟩ ↦ ((hKG.inc_congr heK).mpr hv).vertex_mem, fun hvK ↦ ?_⟩
    obtain ⟨e, heH⟩ :=
      (noIsolatedVertices_def _).mp (suppGraph_noIsolated G c) v (hK.le.vertexSet_mono hvK)
    rw [(suppGraph G c).mem_incidenceSet] at heH
    exact ⟨e, hK.isClosedSubgraph.closed heH hvK, heH.mono (suppGraph_le G c)⟩
  · refine ⟨fun h ↦ (hKG.isLink_iff ?_).mpr ((suppGraph_le G _).isLink_mono h),
      fun h ↦ ((suppGraph_le G _).isLink_iff ?_).mpr (hKG.isLink_mono h)⟩
    · have he := h.edge_mem; rwa [edgeSet_suppGraph, hsupp] at he
    · rw [edgeSet_suppGraph, hsupp]; exact h.edge_mem

theorem restrictChain_ne_zero_of_isConnectedComponentOf (c : Chain1 G) {K : Graph α β}
    (hK : K.IsConnectedComponentOf (suppGraph G c)) : restrictChain G c E(K) ≠ 0 := by
  rw [← vertexSet_suppGraph_nonempty_iff,
    suppGraph_restrictChain_of_isConnectedComponentOf G c hK]
  exact hK.nonempty

theorem restrictChain_mem_H1_of_isConnectedComponentOf {c : Chain1 G} (hc : c ∈ H1 G)
    {K : Graph α β} (hK : K.IsConnectedComponentOf (suppGraph G c)) :
    restrictChain G c E(K) ∈ H1 G := by
  rw [mem_H1_iff]; intro v
  have hKG : K ≤ G := hK.le.trans (suppGraph_le G c)
  have hInc : ∀ e : canonOrient G,
      (G.toSerreGraph.src e.1 = v ∨ G.toSerreGraph.tgt e.1 = v) → G.Inc e.1.1.1 v.1 :=
    fun e he ↦ he.elim (fun h ↦ ⟨_, (G.toSerreGraph_isLink e.1 _ _).mpr (.inl ⟨h, rfl⟩)⟩)
      (fun h ↦ ⟨_, ((G.toSerreGraph_isLink e.1 _ _).mpr (.inl ⟨rfl, h⟩)).symm⟩)
  by_cases hv : v.1 ∈ V(K)
  · rw [vertexDeg_eq_of_eq_on_inc G v (c₁ := restrictChain G c E(K)) (c₂ := c)]
    · exact (mem_H1_iff G c).mp hc v
    · intro e he_inc
      by_cases heK : e.1.1.1 ∈ E(K)
      · exact restrictChain_apply_of_mem G c heK
      · have hc0 : c e = 0 := by_contra fun hne ↦ heK <|
          hK.isClosedSubgraph.closed (((suppGraph_le G c).inc_congr
            (mem_edgeSet_suppGraph_of_ne_zero G hne)).mpr (hInc e he_inc)) hv
        rw [restrictChain_apply_of_notMem G c heK, hc0]
  · rw [vertexDeg_eq_of_eq_on_inc G v (c₁ := restrictChain G c E(K)) (c₂ := 0)]
    · simp
    · intro e he_inc
      have heK : e.1.1.1 ∉ E(K) := fun heK ↦
        hv ((hKG.inc_congr heK).mpr (hInc e he_inc)).vertex_mem
      simp [restrictChain_apply_of_notMem G c heK]

theorem isConnected_restrictChain_of_isConnectedComponentOf (c : Chain1 G) {K : Graph α β}
    (hK : K.IsConnectedComponentOf (suppGraph G c)) :
    IsConnected G (restrictChain G c E(K)) := by
  rw [isConnected_def, suppGraph_restrictChain_of_isConnectedComponentOf G c hK]
  exact hK.connected

private theorem dartDeg_sum_darts_eq_count [DecidableEq G.toSerreGraph.E]
    (l : List G.toSerreGraph.E) (d : G.toSerreGraph.E) :
    dartDeg G (l.map (dartChain G)).sum d =
      (l.count d : ℤ) - (l.count (G.toSerreGraph.rev d) : ℤ) := by
  induction l with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons, List.sum_cons, dartDeg_add, ih]
    have hne : G.toSerreGraph.rev d ≠ d := G.toSerreGraph.rev_ne d
    by_cases hf1 : f = d
    · subst hf1; rw [dartDeg_dartChain_self, List.count_cons_self,
        List.count_cons_of_ne hne.symm]; omega
    · by_cases hf2 : f = G.toSerreGraph.rev d
      · subst hf2; rw [dartChain_rev, dartDeg_neg, dartDeg_dartChain_self,
          List.count_cons_of_ne hf1, List.count_cons_self]; omega
      · have hd2 : d ≠ G.toSerreGraph.rev f := fun h ↦
          hf2 (by simpa [TauCeti.SerreGraph.rev_rev] using congrArg G.toSerreGraph.rev h.symm)
        rw [dartDeg_dartChain_of_ne G (Ne.symm hf1) hd2, List.count_cons_of_ne hf1,
          List.count_cons_of_ne hf2]; omega

theorem dartDeg_pathAb_eq_count [DecidableEq G.toSerreGraph.E]
    {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) (d : G.toSerreGraph.E) :
    dartDeg G (pathAb G p) d =
      ((Path.darts G.toSerreGraph p).count d : ℤ) -
        ((Path.darts G.toSerreGraph p).count (G.toSerreGraph.rev d) : ℤ) := by
  rw [pathAb_eq_sum_darts, dartDeg_sum_darts_eq_count]

theorem exists_dart_src_eq_of_mem_suppGraph (C : Circuit G) {u : α}
    (hu : u ∈ V(suppGraph G C.ab)) : ∃ d ∈ C.darts, (G.toSerreGraph.src d).1 = u := by
  classical
  rw [vertexSet_suppGraph] at hu; obtain ⟨e, he_supp, w, hw⟩ := hu
  obtain ⟨d₀, hd₀e, hpos⟩ := (mem_suppEdges_iff G C.ab e).mp he_supp
  have hd₀_mem : d₀ ∈ C.darts := by
    have hcnt := dartDeg_pathAb_eq_count G C.path d₀
    rw [← Circuit.ab_def, ← Circuit.darts_def] at hcnt
    exact List.count_pos_iff.mp (by omega : 0 < C.darts.count d₀)
  have hGlink : G.IsLink e (G.toSerreGraph.src d₀).1 (G.toSerreGraph.tgt d₀).1 :=
    hd₀e ▸ (G.toSerreGraph_isLink d₀ _ _).mpr (.inl ⟨rfl, rfl⟩)
  rcases G.eq_or_eq_of_isLink_of_isLink hw hGlink with rfl | rfl
  · exact ⟨d₀, hd₀_mem, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd₀_mem
    by_cases hsucc : i + 1 < C.darts.length
    · exact ⟨C.darts[i + 1], List.getElem_mem hsucc,
        by rw [← (List.isChain_iff_getElem.mp C.isChain_darts) i hsucc]⟩
    · have hlast : C.darts[i] = C.darts.getLast C.darts_ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      exact ⟨C.darts.head C.darts_ne_nil, List.head_mem C.darts_ne_nil,
        by rw [C.head_src_eq_base, ← C.getLast_tgt_eq_base, ← hlast]⟩

/-- Circuit `C_K` produced by Algorithm 1 (`hierholzerDetect`) on the component restriction
`restrictChain G c E(K.1)` (`A:HSCDP` Step 10). -/
noncomputable def componentCircuit {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (K : (suppGraph G c).ConnectedComponent) : Circuit G :=
  hierholzerDetect G (restrictChain_ne_zero_of_isConnectedComponentOf G c K.property)
    (restrictChain_mem_H1_of_isConnectedComponentOf G hcH1 K.property)
    (isConnected_restrictChain_of_isConnectedComponentOf G c K.property)

theorem componentCircuit_mem {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (K : (suppGraph G c).ConnectedComponent) :
    componentCircuit G hcH1 K ∈
      circuitSetOfClassLen G (restrictChain G c E(K.1))
        (edgeNorm G (restrictChain G c E(K.1))) :=
  hierholzerDetect_mem G _ _ _

theorem componentCircuit_lengthMetric {μ : β → ℝ} (hμ : IsMetric G μ)
    {c : Chain1 G} (hcH1 : c ∈ H1 G) (K : (suppGraph G c).ConnectedComponent) :
    (componentCircuit G hcH1 K).lengthMetric μ = l1Norm G μ (restrictChain G c E(K.1)) := by
  have hmem := componentCircuit_mem G hcH1 K
  have hadm := isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen G hmem
  rw [mem_circuitSetOfClassLen_iff, Circuit.ab_def] at hmem
  have heq := (l1Norm_pathAb_eq_pathLength_iff G μ hμ _).mpr fun d hd ↦ by
    rw [hmem.2]
    exact (mem_alphaOrient_darts_iff G _ d).mp ((isAdmissible_def G _ _).mp hadm d hd)
  rw [Circuit.lengthMetric_def, ← heq, hmem.2]

theorem exists_dart_mem_componentCircuit_of_mem_vertexSet {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (K : (suppGraph G c).ConnectedComponent) {v : α} (hv : v ∈ V(K.1)) :
    ∃ d ∈ (componentCircuit G hcH1 K).darts, (G.toSerreGraph.src d).1 = v := by
  have hmem := componentCircuit_mem G hcH1 K
  rw [mem_circuitSetOfClassLen_iff] at hmem
  apply exists_dart_src_eq_of_mem_suppGraph
  rwa [hmem.2, suppGraph_restrictChain_of_isConnectedComponentOf G c K.property]

theorem componentCircuit_darts_subset_edgeSet {c : Chain1 G} (hcH1 : c ∈ H1 G)
    (K : (suppGraph G c).ConnectedComponent) {d : G.toSerreGraph.E}
    (hd : d ∈ (componentCircuit G hcH1 K).darts) : d.1.1 ∈ E(K.1) := by
  have hadm :=
    isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen G (componentCircuit_mem G hcH1 K)
  have hd_adm := (mem_alphaOrient_darts_iff G _ d).mp
    ((isAdmissible_def G _ _).mp hadm d (by rwa [← Circuit.darts_def]))
  have hsupp : d.1.1 ∈ suppEdges G (restrictChain G c E(K.1)) :=
    (mem_suppEdges_iff G _ d.1.1).mpr ⟨d, rfl, hd_adm⟩
  rwa [suppEdges_restrictChain_of_isConnectedComponentOf G c K.property] at hsupp

private theorem existsUnique_component_of_mem_edgeSet (c : Chain1 G) {e : β}
    (he : e ∈ E(suppGraph G c)) : ∃! K : (suppGraph G c).ConnectedComponent, e ∈ E(K.1) := by
  let H := suppGraph G c; obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
  let K₀ := H.connectedComponentOf x hxy.left_mem
  refine ⟨K₀, ((K₀.property.isClosedSubgraph.isLink_congr
    (H.mem_vertexSet_connectedComponentOf_self hxy.left_mem)).mpr hxy).edge_mem, fun K hK ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := K.1.exists_isLink_of_mem_edgeSet hK
  have hxy' : H.IsLink e u v := huv.mono K.property.le
  rcases H.eq_or_eq_of_isLink_of_isLink hxy hxy' with rfl | rfl
  · exact Graph.ConnectedComponent.eq_of_mem_of_mem huv.left_mem
      (H.mem_vertexSet_connectedComponentOf_self hxy.left_mem)
  · exact Graph.ConnectedComponent.eq_of_mem_of_mem
      ((K.property.isClosedSubgraph.mem_iff_of_isLink hxy').mp huv.left_mem)
      (H.mem_vertexSet_connectedComponentOf_self hxy.left_mem)

theorem sum_restrictChain_eq (c : Chain1 G) [Fintype (suppGraph G c).ConnectedComponent] :
    (∑ K : (suppGraph G c).ConnectedComponent, restrictChain G c E(K.1)) = c := by
  classical
  ext e; rw [Finsupp.coe_finsetSum, Finset.sum_apply]
  by_cases he : e.1.1.1 ∈ E(suppGraph G c)
  · obtain ⟨K₀, hK₀, huniq⟩ := existsUnique_component_of_mem_edgeSet G c he
    rw [Finset.sum_eq_single K₀ (fun K _ hne ↦ restrictChain_apply_of_notMem G c
      fun hK ↦ hne (huniq K hK)) (fun h ↦ absurd (Finset.mem_univ K₀) h),
      restrictChain_apply_of_mem G c hK₀]
  · have hc0 : c e = 0 := by_contra fun hne ↦ he (mem_edgeSet_suppGraph_of_ne_zero G hne)
    rw [hc0]; exact Finset.sum_eq_zero fun K _ ↦
      restrictChain_apply_of_notMem G c fun hK ↦ he (K.property.le.edgeSet_mono hK)

theorem sum_l1Norm_restrictChain_eq (μ : β → ℝ) (c : Chain1 G)
    [Fintype (suppGraph G c).ConnectedComponent] :
    (∑ K : (suppGraph G c).ConnectedComponent, l1Norm G μ (restrictChain G c E(K.1))) =
      l1Norm G μ c := by
  classical
  have hsub : ∀ K : (suppGraph G c).ConnectedComponent,
      (restrictChain G c E(K.1)).support ⊆ c.support := fun K e he ↦ by
    rw [Finsupp.mem_support_iff] at he ⊢
    by_cases heK : e.1.1.1 ∈ E(K.1)
    · rwa [restrictChain_apply_of_mem G c heK] at he
    · rw [restrictChain_apply_of_notMem G c heK] at he; exact absurd rfl he
  have hrewrite : ∀ K : (suppGraph G c).ConnectedComponent,
      l1Norm G μ (restrictChain G c E(K.1)) =
        ∑ e ∈ c.support, |(restrictChain G c E(K.1) e : ℝ)| * μ e.1.1.1 := fun K ↦ by
    rw [l1Norm_def, Finsupp.sum]
    exact Finset.sum_subset (hsub K) fun e _ he ↦ by rw [Finsupp.notMem_support_iff.mp he]; simp
  simp_rw [hrewrite]; rw [Finset.sum_comm, l1Norm_def, Finsupp.sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  obtain ⟨K₀, hK₀, huniq⟩ := existsUnique_component_of_mem_edgeSet G c
    (mem_edgeSet_suppGraph_of_ne_zero G (Finsupp.mem_support_iff.mp he))
  rw [Finset.sum_eq_single K₀ (fun K _ hne ↦ by
    rw [restrictChain_apply_of_notMem G c fun hK ↦ hne (huniq K hK)]; simp)
    (fun h ↦ absurd (Finset.mem_univ K₀) h), restrictChain_apply_of_mem G c hK₀]

end ComponentRestriction

/-! ### Algorithm 2 (`A:HSCDP`, `L549--580`) and Theorem `T:HSCDP` (`L582--592`) -/

section HSCDP

open TauCeti.SerreGraph (Path)

variable {α : Type u} {β : Type v} (G : Graph α β)

/-- Terminal vertex `w_K ∈ V(G|_H)` corresponding to component `K` of `H = supp(α)`. -/
noncomputable def compVert (c : Chain1 G) (K : (suppGraph G c).ConnectedComponent) :
    Quotient (G.contractSetoid E(suppGraph G c)) :=
  G.contractProj E(suppGraph G c) (Classical.choose K.property.nonempty)

theorem compVert_eq_of_mem (c : Chain1 G) (K : (suppGraph G c).ConnectedComponent)
    {x : α} (hx : x ∈ V(K.1)) :
    G.contractProj E(suppGraph G c) x = compVert G c K :=
  (contractProj_eq_iff_of_subgraph (suppGraph_le G c)
    ((suppGraph_le G c).vertexSet_mono (K.property.le.vertexSet_mono hx))).mpr
    (Or.inr ((K.property.connected.reachable hx (Classical.choose_spec K.property.nonempty)).mono
      K.property.le))

theorem mem_vertexSet_of_contractProj_eq_compVert (c : Chain1 G)
    (K : (suppGraph G c).ConnectedComponent) {x : α}
    (hx : G.contractProj E(suppGraph G c) x = compVert G c K) : x ∈ V(K.1) :=
  let ⟨_, h1, h2⟩ := contractProj_eqOn_connectedComponent (suppGraph_le G c) K.property
  h2 x (hx.trans (h1 _ (Classical.choose_spec K.property.nonempty)))

theorem compVert_mem_terminals (c : Chain1 G) (K : (suppGraph G c).ConnectedComponent) :
    compVert G c K ∈ G.contractProj E(suppGraph G c) '' V(suppGraph G c) :=
  ⟨_, K.property.le.vertexSet_mono (Classical.choose_spec K.property.nonempty), rfl⟩

theorem compVert_injective (c : Chain1 G) : Function.Injective (compVert G c) := fun K₁ K₂ h ↦
  let hx₁ := Classical.choose_spec K₁.property.nonempty
  Graph.ConnectedComponent.eq_of_mem_of_mem hx₁
    (mem_vertexSet_of_contractProj_eq_compVert G c K₂ ((compVert_eq_of_mem G c K₁ hx₁).trans h))

theorem compVert_surjective (c : Chain1 G) {w : Quotient (G.contractSetoid E(suppGraph G c))}
    (hw : w ∈ G.contractProj E(suppGraph G c) '' V(suppGraph G c)) :
    ∃ K : (suppGraph G c).ConnectedComponent, compVert G c K = w :=
  let ⟨x, hx, hxw⟩ := hw; let K := (suppGraph G c).connectedComponentOf x hx
  ⟨K, (compVert_eq_of_mem G c K
    ((suppGraph G c).mem_vertexSet_connectedComponentOf_self hx)).symm.trans hxw⟩

private theorem isLeaf_of_isLeaf_component_deleteEdges {α' : Type*} {T K : Graph α' β}
    {e : β} {u₀ v₀ u : α'} (hlink : T.IsLink e u₀ v₀)
    (hK : K.IsConnectedComponentOf (T.deleteEdges {e}))
    (hu₀ : u₀ ∈ V(K)) (hv₀ : v₀ ∉ V(K)) (hu : u ∈ V(K)) (hne : u ≠ u₀)
    (hleaf : K.IsLeaf u) : T.IsLeaf u := by
  have huv : u ≠ v₀ := fun h ↦ hv₀ (h ▸ hu)
  have hnot : ¬ T.Inc e u := fun ⟨_, hw⟩ ↦ by
    rcases T.eq_or_eq_of_isLink_of_isLink hw hlink with rfl | rfl <;> contradiction
  obtain ⟨⟨f₀, hf₀, huniq⟩, hloop⟩ := Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hleaf
  rw [Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt]
  refine ⟨⟨f₀, hf₀.mono (hK.le.trans Graph.deleteEdges_le), fun f hf ↦ huniq f
    ((hK.isClosedSubgraph.inc_congr hu).mpr (Graph.deleteEdges_inc.mpr
      ⟨hf, fun h ↦ hnot (h ▸ hf)⟩))⟩, fun f hfl ↦ ?_⟩
  have hd : (T.deleteEdges {e}).IsLoopAt f u :=
    Graph.deleteEdges_isLoopAt.mpr ⟨hfl, fun h ↦ hnot (h ▸ hfl.inc)⟩
  rw [← Graph.isLink_self_iff] at hd
  exact hloop f ((hK.isClosedSubgraph.isLink_congr hu).mpr hd)

private noncomputable def delComp {α' : Type*} (T : Graph α' β) (e : β) {u : α'}
    (hu : u ∈ V(T)) : (T.deleteEdges {e}).ConnectedComponent :=
  (T.deleteEdges {e}).connectedComponentOf u ((Graph.vertexSet_deleteEdges T {e}).symm ▸ hu)

private theorem tree_deleteEdges_partition {α' : Type*} {T : Graph α' β} (hT : T.IsTree)
    {e : β} {r r' : α'} (hlink : T.IsLink e r r') :
    let Cr := delComp T e hlink.left_mem; let Cr' := delComp T e hlink.right_mem
    Cr.1 ≤ T ∧ Cr'.1 ≤ T ∧ Cr.1.IsTree ∧ Cr'.1.IsTree ∧ r ∈ V(Cr.1) ∧ r' ∈ V(Cr'.1) ∧
      r' ∉ V(Cr.1) ∧ r ∉ V(Cr'.1) ∧ (∀ u ∈ V(T), u ∈ V(Cr.1) ∨ u ∈ V(Cr'.1)) ∧
      Disjoint V(Cr.1) V(Cr'.1) ∧ E(T) = insert e (E(Cr.1) ∪ E(Cr'.1)) ∧
      e ∉ E(Cr.1) ∧ e ∉ E(Cr'.1) ∧ Disjoint E(Cr.1) E(Cr'.1) := by
  intro Cr Cr'
  have hr_d : r ∈ V(T.deleteEdges {e}) :=
    (Graph.vertexSet_deleteEdges T {e}).symm ▸ hlink.left_mem
  have hr'_d : r' ∈ V(T.deleteEdges {e}) :=
    (Graph.vertexSet_deleteEdges T {e}).symm ▸ hlink.right_mem
  have hr : r ∈ V(Cr.1) := (T.deleteEdges {e}).mem_vertexSet_connectedComponentOf_self hr_d
  have hr' : r' ∈ V(Cr'.1) := (T.deleteEdges {e}).mem_vertexSet_connectedComponentOf_self hr'_d
  have hnr : ¬ (T.deleteEdges {e}).Reachable r r' :=
    (hT.isForest.isBridge hlink.edge_mem).not_reachable_deleteEdges hlink
  have hr'_not : r' ∉ V(Cr.1) := fun h ↦
    hnr ((Graph.mem_vertexSet_connectedComponentOf_iff hr_d).mp h)
  have hr_not : r ∉ V(Cr'.1) := fun h ↦
    hnr ((Graph.mem_vertexSet_connectedComponentOf_iff hr'_d).mp h).symm
  have hle_r : Cr.1 ≤ T := Cr.property.le.trans Graph.deleteEdges_le
  have hle_r' : Cr'.1 ≤ T := Cr'.property.le.trans Graph.deleteEdges_le
  have htr_r : Cr.1.IsTree :=
    (Graph.isTree_def _).mpr ⟨Cr.property.connected, hT.isForest.anti hle_r⟩
  have htr_r' : Cr'.1.IsTree :=
    (Graph.isTree_def _).mpr ⟨Cr'.property.connected, hT.isForest.anti hle_r'⟩
  have hVcov : ∀ u ∈ V(T), u ∈ V(Cr.1) ∨ u ∈ V(Cr'.1) := fun u hu ↦ by
    obtain ⟨p, hp⟩ := (hT.connected.reachable hlink.left_mem hu).exists_isPath
    by_cases hep : e ∈ p.edges
    · obtain ⟨a, b, hab, _, s, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hep
      have he_not_s : e ∉ s.edges := by
        have htr := hp.isTrail
        rw [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons] at htr
        exact (List.nodup_cons.mp (List.nodup_append.mp htr).2.1).1
      have hrb : (T.deleteEdges {e}).Reachable b u :=
        Graph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨(Graph.vertexSet_deleteEdges T {e}).symm ▸ hab.right_mem, s,
            fun f hf hfe ↦ he_not_s (hfe ▸ hf)⟩
      rcases T.eq_or_eq_of_isLink_of_isLink hab hlink with ha | ha
      · have hb : b = r' :=
          (T.eq_or_eq_of_isLink_of_isLink (ha ▸ hab).symm hlink.symm).resolve_right
            fun h ↦ hT.loopless.not_isLoopAt e r (by cases ha; cases h; exact hab)
        exact Or.inr ((Graph.mem_vertexSet_connectedComponentOf_iff hr'_d).mpr (hb ▸ hrb))
      · have hb : b = r :=
          (T.eq_or_eq_of_isLink_of_isLink (ha ▸ hab).symm hlink).resolve_right
            fun h ↦ hT.loopless.not_isLoopAt e r' (by cases ha; cases h; exact hab)
        exact Or.inl ((Graph.mem_vertexSet_connectedComponentOf_iff hr_d).mpr (hb ▸ hrb))
    · exact Or.inl ((Graph.mem_vertexSet_connectedComponentOf_iff hr_d).mpr
        (Graph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨hr_d, p, fun f hf hfe ↦ hep (hfe ▸ hf)⟩))
  have hVdisj : Disjoint V(Cr.1) V(Cr'.1) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    hnr (((Graph.mem_vertexSet_connectedComponentOf_iff hr_d).mp h1).trans
      ((Graph.mem_vertexSet_connectedComponentOf_iff hr'_d).mp h2).symm)
  have he_r : e ∉ E(Cr.1) := fun h ↦
    ((Graph.edgeSet_deleteEdges T {e} ▸ Cr.property.le.edgeSet_mono h)).2 rfl
  have he_r' : e ∉ E(Cr'.1) := fun h ↦
    ((Graph.edgeSet_deleteEdges T {e} ▸ Cr'.property.le.edgeSet_mono h)).2 rfl
  have hEdisj : Disjoint E(Cr.1) E(Cr'.1) := Set.disjoint_left.mpr fun _ hfr hfr' ↦
    have hx := (Cr.1.exists_isLink_of_mem_edgeSet hfr).choose_spec.choose_spec
    Set.disjoint_left.mp hVdisj hx.left_mem
      (((hle_r'.isLink_iff hfr').mpr (hx.mono hle_r)).left_mem)
  have hEcov : E(T) = insert e (E(Cr.1) ∪ E(Cr'.1)) := Set.ext fun f ↦
    ⟨fun hf ↦ by
      by_cases hfe : f = e
      · exact Or.inl hfe
      · obtain ⟨u, _, huv⟩ := T.exists_isLink_of_mem_edgeSet hf
        exact Or.inr ((hVcov u huv.left_mem).elim
          (fun hu ↦ Or.inl
            ((Cr.property.isClosedSubgraph.isLink_congr hu).mpr ⟨huv, hfe⟩).edge_mem)
          (fun hu ↦ Or.inr
            ((Cr'.property.isClosedSubgraph.isLink_congr hu).mpr ⟨huv, hfe⟩).edge_mem)),
    fun h ↦ h.elim (fun h1 ↦ h1 ▸ hlink.edge_mem)
      (fun h2 ↦ h2.elim (fun h3 ↦ hle_r.edgeSet_mono h3) (fun h4 ↦ hle_r'.edgeSet_mono h4))⟩
  exact ⟨hle_r, hle_r', htr_r, htr_r', hr, hr', hr'_not, hr_not,
    hVcov, hVdisj, hEcov, he_r, he_r', hEdisj⟩

private theorem tree_eq_noEdge_of_edgeSet_eq_empty {α' : Type*} {T : Graph α' β}
    (hT : T.IsTree) {r : α'} (hr : r ∈ V(T)) (hE : E(T) = ∅) :
    V(T) = {r} ∧ T = Graph.noEdge {r} β := by
  have hV : V(T) = {r} := Set.ext fun u ↦ ⟨fun hu ↦ by
    obtain ⟨q, -⟩ := (hT.connected.reachable hr hu).exists_isPath
    cases q with | nil => exact rfl | cons _ he _ => exact absurd (hE ▸ he.edge_mem) (by simp),
    by rintro rfl; exact hr⟩
  exact ⟨hV, Graph.ext hV fun _ _ _ ↦ ⟨fun h ↦ absurd (hE ▸ h.edge_mem) (by simp), by simp⟩⟩

private theorem path_length_cast {Γ : TauCeti.SerreGraph} {a b a' b' : Γ.V}
    (ha : a = a') (hb : b = b') (p : Γ.Path a b) : (p.cast ha hb).length = p.length := by
  subst ha hb; rfl

private theorem path_comp_cast {Γ : TauCeti.SerreGraph} {a a' : Γ.V} (ha : a = a')
    (p q : Γ.Path a a) : (p.cast ha ha).comp (q.cast ha ha) = (p.comp q).cast ha ha := by
  subst ha; rfl

private theorem path_cast_comp_cast {Γ : TauCeti.SerreGraph} {a b b' c : Γ.V} (h : b = b')
    (p : Γ.Path a b) (q : Γ.Path b c) : (p.cast rfl h).comp (q.cast h rfl) = p.comp q := by
  subst h; rfl

private theorem isReduced_splice_comp_self {a b : G.toSerreGraph.V}
    {q₁ : G.toSerreGraph.Path a b} {q₂ : G.toSerreGraph.Path b a}
    {B : G.toSerreGraph.Path b b} {e : β}
    (hB_len : 0 < B.length) (hB_red : Path.IsReduced G.toSerreGraph B)
    (hB_head : ∀ d ∈ (Path.darts G.toSerreGraph B).head?, d.1.1 = e)
    (hB_last : ∀ d ∈ (Path.darts G.toSerreGraph B).getLast?, d.1.1 = e)
    (hp_len : 0 < (q₁.comp q₂).length)
    (hp_cyc : Path.IsReduced G.toSerreGraph ((q₁.comp q₂).comp (q₁.comp q₂)))
    (hp_edges : ∀ d ∈ Path.darts G.toSerreGraph (q₁.comp q₂), d.1.1 ≠ e) :
    Path.IsReduced G.toSerreGraph (((q₁.comp B).comp q₂).comp ((q₁.comp B).comp q₂)) := by
  have hp_red := Path.IsReduced.of_comp_left G.toSerreGraph hp_cyc
  have hq₁_ne : ∀ d ∈ Path.darts G.toSerreGraph q₁, d.1.1 ≠ e := fun d hd ↦
    hp_edges d (by rw [Path.darts_comp, List.mem_append]; exact Or.inl hd)
  have hq₂_ne : ∀ d ∈ Path.darts G.toSerreGraph q₂, d.1.1 ≠ e := fun d hd ↦
    hp_edges d (by rw [Path.darts_comp, List.mem_append]; exact Or.inr hd)
  have hB_ne : Path.darts G.toSerreGraph B ≠ [] := fun hn ↦ by
    have := Path.length_darts G.toSerreGraph B; rw [hn, List.length_nil] at this; omega
  have hq₁B : Path.IsReduced G.toSerreGraph (q₁.comp B) := by
    rw [Path.isReduced_comp_iff]
    refine ⟨Path.IsReduced.of_comp_left G.toSerreGraph hp_red, hB_red, fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
    exact hq₁_ne d₁ (List.mem_of_mem_getLast? hd₁)
      ((by simp : d₁.1.1 = (G.toSerreGraph.rev d₁).1.1).trans (heq ▸ hB_head d₂ hd₂))
  have hS_red : Path.IsReduced G.toSerreGraph ((q₁.comp B).comp q₂) := by
    rw [Path.isReduced_comp_iff]
    refine ⟨hq₁B, Path.IsReduced.of_comp_right G.toSerreGraph hp_red, fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
    rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hB_ne] at hd₁
    exact hq₂_ne d₂ (List.mem_of_mem_head? hd₂)
      (heq.symm ▸ (by simpa using hB_last d₁ hd₁ : (G.toSerreGraph.rev d₁).1.1 = e))
  rw [Path.isReduced_comp_iff]; refine ⟨hS_red, hS_red, fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
  have hwrap := ((Path.isReduced_comp_iff G.toSerreGraph (q₁.comp q₂) (q₁.comp q₂)).mp hp_cyc).2.2
  cases hq₂d : Path.darts G.toSerreGraph q₂ with
  | nil =>
    have hq₁_ne_nil : Path.darts G.toSerreGraph q₁ ≠ [] := fun hn ↦ by
      have h1 := Path.length_darts G.toSerreGraph q₁
      have h2 := Path.length_darts G.toSerreGraph q₂
      rw [Quiver.Path.length_comp, ← h1, ← h2, hn, hq₂d, List.length_nil] at hp_len; omega
    rw [Path.darts_comp, Path.darts_comp, hq₂d, List.append_nil,
      List.getLast?_append_of_ne_nil _ hB_ne] at hd₁
    rw [Path.darts_comp, Path.darts_comp, List.append_assoc,
      List.head?_append_of_ne_nil _ hq₁_ne_nil] at hd₂
    exact hq₁_ne d₂ (List.mem_of_mem_head? hd₂)
      (heq.symm ▸ (by simpa using hB_last d₁ hd₁ : (G.toSerreGraph.rev d₁).1.1 = e))
  | cons _ _ =>
    have hq₂_ne_nil : Path.darts G.toSerreGraph q₂ ≠ [] := by rw [hq₂d]; simp
    rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hq₂_ne_nil] at hd₁
    cases hq₁d : Path.darts G.toSerreGraph q₁ with
    | nil =>
      rw [Path.darts_comp, Path.darts_comp, hq₁d, List.nil_append,
        List.head?_append_of_ne_nil _ hB_ne] at hd₂
      exact hq₂_ne d₁ (List.mem_of_mem_getLast? hd₁)
        ((by simp : (G.toSerreGraph.rev d₁).1.1 = d₁.1.1).symm.trans (heq ▸ hB_head d₂ hd₂))
    | cons _ _ =>
      have hq₁_ne_nil : Path.darts G.toSerreGraph q₁ ≠ [] := by rw [hq₁d]; simp
      rw [Path.darts_comp, Path.darts_comp, List.append_assoc,
        List.head?_append_of_ne_nil _ hq₁_ne_nil] at hd₂
      have h1 : d₁ ∈ (Path.darts G.toSerreGraph (q₁.comp q₂)).getLast? := by
        rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hq₂_ne_nil]; exact hd₁
      have h2 : d₂ ∈ (Path.darts G.toSerreGraph (q₁.comp q₂)).head? := by
        rw [Path.darts_comp, List.head?_append_of_ne_nil _ hq₁_ne_nil]; exact hd₂
      exact hwrap d₁ h1 d₂ h2 heq

private noncomputable def treeCompSet (c : Chain1 G)
    [Fintype (suppGraph G c).ConnectedComponent]
    (V : Set (Quotient (G.contractSetoid E(suppGraph G c)))) :
    Finset (suppGraph G c).ConnectedComponent :=
  @Finset.filter _ (fun K ↦ compVert G c K ∈ V) (fun _ ↦ Classical.propDecidable _) Finset.univ

private theorem mem_treeCompSet (c : Chain1 G) [Fintype (suppGraph G c).ConnectedComponent]
    (V : Set (Quotient (G.contractSetoid E(suppGraph G c))))
    (K : (suppGraph G c).ConnectedComponent) : K ∈ treeCompSet G c V ↔ compVert G c K ∈ V := by
  simp [treeCompSet]

private theorem exists_bridgeLoop (μ : β → ℝ) {c : Chain1 G}
    {T T_r' : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β}
    {e : β} {u₀ v₀ : α} (hle_r' : T_r' ≤ T) (he_Tr' : e ∉ E(T_r'))
    (he_T : e ∈ E(T)) (huv₀ : G.IsLink e u₀ v₀) (heH_not : e ∉ E(suppGraph G c))
    {P_r' : G.toSerreGraph.Path ⟨v₀, huv₀.right_mem⟩ ⟨v₀, huv₀.right_mem⟩}
    (hPr'_len : 0 < P_r'.length) (hPr'_red : Path.IsReduced G.toSerreGraph P_r')
    (hPr'_edges : ∀ d ∈ Path.darts G.toSerreGraph P_r', d.1.1 ∈ E(T_r') ∪ E(suppGraph G c)) :
    ∃ B : G.toSerreGraph.Path ⟨u₀, huv₀.left_mem⟩ ⟨u₀, huv₀.left_mem⟩,
      0 < B.length ∧ Path.IsReduced G.toSerreGraph B ∧
      (∀ d ∈ (Path.darts G.toSerreGraph B).head?, d.1.1 = e) ∧
      (∀ d ∈ (Path.darts G.toSerreGraph B).getLast?, d.1.1 = e) ∧
      (∀ d ∈ Path.darts G.toSerreGraph B, d.1.1 ∈ E(T) ∪ E(suppGraph G c)) ∧
      pathAb G B = pathAb G P_r' ∧ pathLength G μ B = 2 * μ e + pathLength G μ P_r' := by
  let d_e : Quiver.Hom (V := G.toSerreGraph.V) ⟨u₀, huv₀.left_mem⟩ ⟨v₀, huv₀.right_mem⟩ :=
    G.toSerreGraphArrow ⟨e, huv₀.edge_mem⟩ ⟨u₀, huv₀.left_mem⟩ ⟨v₀, huv₀.right_mem⟩ huv₀
  let d_rev : Quiver.Hom (V := G.toSerreGraph.V) ⟨v₀, huv₀.right_mem⟩ ⟨u₀, huv₀.left_mem⟩ :=
    Quiver.reverse d_e
  let B := (d_e.toPath.comp P_r').comp d_rev.toPath
  have hd_e : d_e.1.1.1 = e :=
    congrArg Subtype.val (G.toSerreGraphArrow_edge ⟨e, huv₀.edge_mem⟩ _ _ huv₀)
  have hrev_val : d_rev.1 = G.toSerreGraph.rev d_e.1 :=
    TauCeti.SerreGraph.reverse_val G.toSerreGraph d_e
  have hd_rev : d_rev.1.1.1 = e := by rw [hrev_val]; simpa using hd_e
  have he_not : ∀ d ∈ Path.darts G.toSerreGraph P_r', d.1.1 ≠ e := fun d hd heq ↦
    (hPr'_edges d hd).elim (fun h ↦ he_Tr' (heq ▸ h)) (fun h ↦ heH_not (heq ▸ h))
  refine ⟨B, by simp [B, Quiver.Path.length_comp], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Path.IsReduced G.toSerreGraph (d_e.toPath.comp P_r') := by
      rw [Path.isReduced_comp_iff]
      refine ⟨Path.isReduced_toPath G.toSerreGraph _, hPr'_red, fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
      rw [Path.darts_toPath, List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hd₁
      subst hd₁; exact he_not d₂ (List.mem_of_mem_head? hd₂)
        (heq.symm ▸ (by simpa using hd_e : (G.toSerreGraph.rev d_e.1).1.1 = e))
    rw [Path.isReduced_comp_iff]
    refine ⟨h1, Path.isReduced_toPath G.toSerreGraph _, fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
    rw [Path.darts_toPath, List.head?_singleton, Option.mem_def, Option.some.injEq] at hd₂
    subst hd₂
    have hne : Path.darts G.toSerreGraph P_r' ≠ [] := fun hn ↦ by
      have := Path.length_darts G.toSerreGraph P_r'; rw [hn, List.length_nil] at this; omega
    rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hne] at hd₁
    exact he_not d₁ (List.mem_of_mem_getLast? hd₁)
      ((by simp : (G.toSerreGraph.rev d₁).1.1 = d₁.1.1).symm.trans (heq ▸ hd_rev))
  · intro d hd; dsimp only [B] at hd
    rw [Quiver.Path.comp_assoc, Path.darts_comp, Path.darts_toPath, List.singleton_append,
      List.head?_cons, Option.mem_def, Option.some.injEq] at hd; exact hd ▸ hd_e
  · intro d hd; dsimp only [B] at hd
    rw [Path.darts_comp, Path.darts_toPath, List.getLast?_append_of_ne_nil _
      (List.cons_ne_nil _ _), List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hd
    exact hd ▸ hd_rev
  · intro d hd; dsimp only [B] at hd
    simp only [Path.darts_comp, Path.darts_toPath, List.mem_append, List.mem_singleton] at hd
    rcases hd with (rfl | h) | rfl
    · rw [hd_e]; exact Or.inl he_T
    · exact (hPr'_edges d h).elim (fun h1 ↦ Or.inl (hle_r'.edgeSet_mono h1)) Or.inr
    · rw [hd_rev]; exact Or.inl he_T
  · dsimp only [B]; rw [pathAb_comp, pathAb_comp,
      show pathAb G d_e.toPath = dartChain G d_e.1 by simp [Quiver.Hom.toPath],
      show pathAb G d_rev.toPath = -dartChain G d_e.1 by
        rw [Quiver.Hom.toPath, pathAb_cons, pathAb_nil, zero_add, hrev_val, dartChain_rev]]; abel
  · dsimp only [B]; rw [pathLength_comp, pathLength_comp,
      show pathLength G μ d_e.toPath = μ e by simp [Quiver.Hom.toPath, hd_e],
      show pathLength G μ d_rev.toPath = μ e by simp [Quiver.Hom.toPath, hd_rev]]; ring

private theorem exists_splicedWalk_of_isTree {μ : β → ℝ} (hμ : IsMetric G μ)
    {c : Chain1 G} (hcH1 : c ∈ H1 G) [Finite E(G)] [Fintype (suppGraph G c).ConnectedComponent] :
    ∀ (n : ℕ) (T : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β),
      E(T).ncard = n → T ≤ G.contractEdges E(suppGraph G c) → T.IsTree →
      ∀ (r : Quotient (G.contractSetoid E(suppGraph G c))), r ∈ V(T) →
      (∀ u ∈ V(T), u ≠ r → T.IsLeaf u →
        u ∈ G.contractProj E(suppGraph G c) '' V(suppGraph G c)) →
      (r ∉ G.contractProj E(suppGraph G c) '' V(suppGraph G c) → E(T).Nonempty) →
      ∀ {x₀ : α} (hx₀G : x₀ ∈ V(G)), G.contractProj E(suppGraph G c) x₀ = r →
      ∃ p : G.toSerreGraph.Path ⟨x₀, hx₀G⟩ ⟨x₀, hx₀G⟩,
        0 < p.length ∧ Path.IsReduced G.toSerreGraph p ∧
        (r ∈ G.contractProj E(suppGraph G c) '' V(suppGraph G c) →
          Path.IsReduced G.toSerreGraph (p.comp p)) ∧
        (∀ d ∈ Path.darts G.toSerreGraph p, d.1.1 ∈ E(T) ∪ E(suppGraph G c)) ∧
        pathAb G p = ∑ K ∈ treeCompSet G c V(T), restrictChain G c E(K.1) ∧
        pathLength G μ p = 2 * subgraphWeight μ T +
          ∑ K ∈ treeCompSet G c V(T), l1Norm G μ (restrictChain G c E(K.1)) ∧
        (∀ K : (suppGraph G c).ConnectedComponent, compVert G c K = r →
          ∀ v ∈ V(K.1), ∃ d ∈ Path.darts G.toSerreGraph p, (G.toSerreGraph.src d).1 = v) := by
  classical
  let H := suppGraph G c; let W := G.contractProj E(H) '' V(H)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T hn hTG hTT r hrV hleaf hr_ne x₀ hx₀G hx₀r
    have hTEfin : E(T).Finite :=
      ((Set.toFinite E(G)).sdiff).subset (Graph.edgeSet_contractEdges G E(H) ▸ hTG.edgeSet_mono)
    by_cases hEempty : E(T) = ∅
    · have hrW : r ∈ W := by_contra fun h ↦ by
        obtain ⟨_, he⟩ := hr_ne h; rw [hEempty] at he; exact he
      obtain ⟨K₀, hK₀r⟩ := compVert_surjective G c hrW
      let C₀ := componentCircuit G hcH1 K₀
      obtain ⟨d₀, hd₀, hd₀_src⟩ := exists_dart_mem_componentCircuit_of_mem_vertexSet G hcH1 K₀
        (mem_vertexSet_of_contractProj_eq_compVert G c K₀ (hx₀r.trans hK₀r.symm))
      obtain ⟨k, hk_lt, hdk⟩ := List.mem_iff_getElem.mp hd₀
      have hk : k < C₀.length := C₀.length_darts ▸ hk_lt
      let C' := C₀.translate k
      have hbase_eq : C'.base = ⟨x₀, hx₀G⟩ := by
        have hmod : ((k : ℤ) % (C₀.length : ℤ)).toNat = k := by
          rw [Int.emod_eq_of_lt (Int.natCast_nonneg k) (Int.ofNat_lt.mpr hk), Int.toNat_natCast]
        have h0 : 0 < C'.darts.length := by
          rw [C'.length_darts, Circuit.length_translate, C₀.length_eq_path_length]
          exact C₀.nonempty
        apply Subtype.ext; rw [← C'.head_src_eq_base, ← List.getElem_zero h0]
        have hrot : C'.darts[0]'h0 = C₀.darts[k]'hk_lt := by
          simp only [C', Circuit.darts_translate, hmod, List.getElem_rotate, Nat.zero_add]
          congr 1; rw [C₀.length_darts, Nat.mod_eq_of_lt hk]
        change (G.toSerreGraph.src (C'.darts[0]'h0)).1 = x₀; rw [hrot, hdk, hd₀_src]
      let p : G.toSerreGraph.Path ⟨x₀, hx₀G⟩ ⟨x₀, hx₀G⟩ := C'.path.cast hbase_eq hbase_eq
      have hp_darts : Path.darts G.toSerreGraph p = C'.darts := by
        rw [Path.darts_cast, ← Circuit.darts_def]
      have hp_cyc : Path.IsReduced G.toSerreGraph (p.comp p) := by
        rw [path_comp_cast hbase_eq, Path.isReduced_cast G.toSerreGraph]
        exact C'.cyclicallyReduced
      obtain ⟨hVT_eq, hsub_eq⟩ := tree_eq_noEdge_of_edgeSet_eq_empty hTT hrV hEempty
      have hfilt : treeCompSet G c V(T) = {K₀} := by
        ext K; rw [mem_treeCompSet, Finset.mem_singleton, hVT_eq, Set.mem_singleton_iff]
        exact ⟨fun h ↦ compVert_injective G c (h.trans hK₀r.symm), fun h ↦ h ▸ hK₀r⟩
      have hp_pos : 0 < p.length := by
        dsimp only [p]; rw [path_length_cast hbase_eq hbase_eq C'.path]; exact C'.nonempty
      refine ⟨p, hp_pos, Path.IsReduced.of_comp_left G.toSerreGraph hp_cyc, fun _ ↦ hp_cyc,
        fun d hd ↦ ?_, ?_, ?_, fun K hK v hv ↦ ?_⟩
      · rw [hp_darts, Circuit.darts_translate, List.mem_rotate] at hd
        exact Or.inr (K₀.property.le.edgeSet_mono
          (componentCircuit_darts_subset_edgeSet G hcH1 K₀ hd))
      · rw [hfilt, Finset.sum_singleton, pathAb_cast, ← Circuit.ab_def, Circuit.ab_translate]
        exact ((mem_circuitSetOfClassLen_iff G _ _ _).mp (componentCircuit_mem G hcH1 K₀)).2
      · rw [hfilt, Finset.sum_singleton, hsub_eq, subgraphWeight_noEdge, mul_zero, zero_add,
          show pathLength G μ p = C'.lengthMetric μ by
            rw [Circuit.lengthMetric_def, pathLength_def, pathLength_def, hp_darts,
              ← Circuit.darts_def],
          Circuit.lengthMetric_translate]
        exact componentCircuit_lengthMetric G hμ hcH1 K₀
      · rw [compVert_injective G c (hK.trans hK₀r.symm)] at hv
        obtain ⟨d, hd, hdv⟩ := exists_dart_mem_componentCircuit_of_mem_vertexSet G hcH1 K₀ hv
        exact ⟨d, by rwa [hp_darts, Circuit.darts_translate, List.mem_rotate], hdv⟩
    · obtain ⟨f, hfE⟩ := Set.nonempty_iff_ne_empty.mpr hEempty
      obtain ⟨a, b, hab⟩ := T.exists_isLink_of_mem_edgeSet hfE
      have ⟨z, hzV, hzr⟩ : ∃ z ∈ V(T), z ≠ r := by
        by_cases har : a = r
        · exact ⟨b, hab.right_mem,
            fun hbr ↦ hTT.loopless.not_isLoopAt f a (har.trans hbr.symm ▸ hab)⟩
        · exact ⟨a, hab.left_mem, har⟩
      obtain ⟨w₀, _⟩ := (hTT.connected.reachable hrV hzV).exists_isPath
      cases w₀ with
      | nil => exact absurd rfl hzr
      | @cons _ r' _ e hlink_e _ =>
        have hrr' : r ≠ r' := fun h ↦ hTT.loopless.not_isLoopAt e r (h ▸ hlink_e)
        have heG : (G.contractEdges E(H)).IsLink e r r' := hlink_e.mono hTG
        rw [Graph.contractEdges_isLink] at heG
        obtain ⟨u₀, v₀, huv₀, heH_not, hu₀r, hv₀r'⟩ := heG
        let Cr := delComp T e hlink_e.left_mem; let Cr' := delComp T e hlink_e.right_mem
        rcases tree_deleteEdges_partition hTT hlink_e with
          ⟨hle_r, hle_r', htree_r, htree_r', hr_Tr, hr'_Tr', hr'_not, hr_not,
            hVcov, hVdisj, hEcov, he_Tr, he_Tr', hEdisj⟩
        have hleaf_r : ∀ u ∈ V(Cr.1), u ≠ r → Cr.1.IsLeaf u → u ∈ W := fun u hu hune hl ↦
          hleaf u (hle_r.vertexSet_mono hu) hune
            (isLeaf_of_isLeaf_component_deleteEdges hlink_e Cr.property hr_Tr hr'_not hu hune hl)
        have hleaf_r' : ∀ u ∈ V(Cr'.1), u ≠ r' → Cr'.1.IsLeaf u → u ∈ W := fun u hu hune hl ↦
          hleaf u (hle_r'.vertexSet_mono hu) (fun h ↦ hr_not (h ▸ hu))
            (isLeaf_of_isLeaf_component_deleteEdges hlink_e.symm Cr'.property hr'_Tr' hr_not
              hu hune hl)
        have hr'_ne : r' ∉ W → E(Cr'.1).Nonempty := fun hr'_notW ↦ by_contra fun hemp ↦ by
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          refine hr'_notW (hleaf r' hlink_e.right_mem (Ne.symm hrr') ?_)
          rw [Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt]
          refine ⟨⟨e, hlink_e.inc_right, fun f hf ↦ by_contra fun hfe ↦ ?_⟩,
            fun f ↦ hTT.loopless.not_isLoopAt f r'⟩
          have hf_Tr' := (Cr'.property.isClosedSubgraph.inc_congr hr'_Tr').mpr
            (Graph.deleteEdges_inc.mpr ⟨hf, hfe⟩)
          exact absurd hf_Tr'.edge_mem (by rw [hemp]; simp)
        have hnc_r : E(Cr.1).ncard < n := hn ▸ Set.ncard_lt_ncard
          (Set.ssubset_iff_subset_ne.mpr
            ⟨hle_r.edgeSet_mono, fun h ↦ he_Tr (h ▸ hlink_e.edge_mem)⟩) hTEfin
        have hnc_r' : E(Cr'.1).ncard < n := hn ▸ Set.ncard_lt_ncard
          (Set.ssubset_iff_subset_ne.mpr
            ⟨hle_r'.edgeSet_mono, fun h ↦ he_Tr' (h ▸ hlink_e.edge_mem)⟩) hTEfin
        obtain ⟨P_r', hPr'_len, hPr'_red, _, hPr'_edges, hPr'_ab, hPr'_w, _⟩ :=
          ih E(Cr'.1).ncard hnc_r' Cr'.1 rfl (hle_r'.trans hTG) htree_r' r' hr'_Tr' hleaf_r'
            hr'_ne huv₀.right_mem hv₀r'
        obtain ⟨B, hB_len, hB_red, hB_head, hB_last, hB_edges, hB_ab, hB_w⟩ :=
          exists_bridgeLoop G μ hle_r' he_Tr' hlink_e.edge_mem huv₀ heH_not hPr'_len hPr'_red
            hPr'_edges
        have hweight_split : subgraphWeight μ T =
            μ e + subgraphWeight μ Cr.1 + subgraphWeight μ Cr'.1 := by
          have hEr : E(Cr.1).Finite := hTEfin.subset hle_r.edgeSet_mono
          have hEr' : E(Cr'.1).Finite := hTEfin.subset hle_r'.edgeSet_mono
          rw [subgraphWeight_eq_sum μ hTEfin, subgraphWeight_eq_sum μ hEr,
            subgraphWeight_eq_sum μ hEr']
          have hEq1 : hTEfin.toFinset = insert e (hEr.toFinset ∪ hEr'.toFinset) := by
            ext g
            simp only [Finset.mem_insert, Finset.mem_union, Set.Finite.mem_toFinset, hEcov]; rfl
          rw [hEq1, Finset.sum_insert (fun h ↦ (Finset.mem_union.mp h).elim
              (fun h1 ↦ he_Tr (hEr.mem_toFinset.mp h1))
              (fun h2 ↦ he_Tr' (hEr'.mem_toFinset.mp h2))),
            Finset.sum_union (Finset.disjoint_left.mpr fun g h1 h2 ↦ Set.disjoint_left.mp hEdisj
              (hEr.mem_toFinset.mp h1) (hEr'.mem_toFinset.mp h2))]; ring
        have hfilt_split :
            treeCompSet G c V(T) = treeCompSet G c V(Cr.1) ∪ treeCompSet G c V(Cr'.1) := by
          ext K; simp only [Finset.mem_union, mem_treeCompSet]
          exact ⟨fun h ↦ hVcov _ h, fun h ↦ h.elim
            (fun h1 ↦ hle_r.vertexSet_mono h1) (fun h2 ↦ hle_r'.vertexSet_mono h2)⟩
        have hfilt_disj : Disjoint (treeCompSet G c V(Cr.1)) (treeCompSet G c V(Cr'.1)) :=
          Finset.disjoint_left.mpr fun K h1 h2 ↦ by
            rw [mem_treeCompSet] at h1 h2; exact Set.disjoint_left.mp hVdisj h1 h2
        by_cases hrW : r ∈ W
        · obtain ⟨P_r, hPr_len, _, hPr_cyc, hPr_edges, hPr_ab, hPr_w, hPr_cov⟩ :=
            ih E(Cr.1).ncard hnc_r Cr.1 rfl (hle_r.trans hTG) htree_r r hr_Tr hleaf_r
              (fun h ↦ absurd hrW h) hx₀G hx₀r
          obtain ⟨Kr, hKr⟩ := compVert_surjective G c hrW
          obtain ⟨du, hdu_mem, hdu_src⟩ := hPr_cov Kr hKr u₀
            (mem_vertexSet_of_contractProj_eq_compVert G c Kr (hu₀r.trans hKr.symm))
          obtain ⟨q₁, q₂', hsplit⟩ :=
            Path.exists_eq_cons_comp_of_mem_darts G.toSerreGraph P_r hdu_mem
          have hmid : G.toSerreGraph.src du = ⟨u₀, huv₀.left_mem⟩ := Subtype.ext hdu_src
          let q₁' : G.toSerreGraph.Path ⟨x₀, hx₀G⟩ ⟨u₀, huv₀.left_mem⟩ := q₁.cast rfl hmid
          let q₂ : G.toSerreGraph.Path ⟨u₀, huv₀.left_mem⟩ ⟨x₀, hx₀G⟩ :=
            ((G.toSerreGraph.dart du).toPath.comp q₂').cast hmid rfl
          have hPq : P_r = q₁'.comp q₂ := by
            rw [hsplit, path_cast_comp_cast hmid, ← Quiver.Path.comp_assoc,
              Quiver.Path.comp_toPath_eq_cons]
          let p := (q₁'.comp B).comp q₂
          have hPr_no_e : ∀ d ∈ Path.darts G.toSerreGraph (q₁'.comp q₂), d.1.1 ≠ e := by
            intro d hd heq
            rcases hPr_edges d (hPq.symm ▸ hd) with h | h
            · rw [heq] at h; exact he_Tr h
            · rw [heq] at h; exact heH_not h
          have hp_cyc : Path.IsReduced G.toSerreGraph (p.comp p) :=
            isReduced_splice_comp_self G hB_len hB_red hB_head hB_last (hPq ▸ hPr_len)
              (hPq ▸ hPr_cyc hrW) hPr_no_e
          have hp_len : 0 < p.length := by
            dsimp only [p]; rw [Quiver.Path.length_comp, Quiver.Path.length_comp]
            exact Nat.add_pos_left (Nat.add_pos_right _ hB_len) _
          refine ⟨p, hp_len, Path.IsReduced.of_comp_left G.toSerreGraph hp_cyc, fun _ ↦ hp_cyc,
            fun d hd ↦ ?_, ?_, ?_, fun K hK v hv ↦ ?_⟩
          · dsimp only [p] at hd; simp only [Path.darts_comp, List.mem_append] at hd
            rcases hd with (hd | hd) | hd
            · have hd' : d ∈ Path.darts G.toSerreGraph P_r := by
                rw [hPq, Path.darts_comp, List.mem_append]; exact Or.inl hd
              exact (hPr_edges d hd').elim (fun h ↦ Or.inl (hle_r.edgeSet_mono h)) Or.inr
            · exact hB_edges d hd
            · have hd' : d ∈ Path.darts G.toSerreGraph P_r := by
                rw [hPq, Path.darts_comp, List.mem_append]; exact Or.inr hd
              exact (hPr_edges d hd').elim (fun h ↦ Or.inl (hle_r.edgeSet_mono h)) Or.inr
          · dsimp only [p]; rw [pathAb_comp, pathAb_comp, hB_ab, hfilt_split,
              Finset.sum_union hfilt_disj, ← hPr_ab, ← hPr'_ab, hPq, pathAb_comp]; abel
          · dsimp only [p]; rw [pathLength_comp, pathLength_comp, hB_w, hweight_split,
              hfilt_split, Finset.sum_union hfilt_disj]
            have hPr_eq : pathLength G μ q₁' + pathLength G μ q₂ = pathLength G μ P_r := by
              rw [hPq, pathLength_comp]
            linarith
          · obtain ⟨d, hd, hdv⟩ := hPr_cov K hK v hv
            rw [hPq, Path.darts_comp, List.mem_append] at hd
            refine ⟨d, ?_, hdv⟩; dsimp only [p]; simp only [Path.darts_comp, List.mem_append]
            exact hd.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr
        · obtain rfl := eq_of_contractProj_eq_of_notMem (suppGraph_le G c) hx₀G
            (fun hxH ↦ hrW ⟨x₀, hxH, hx₀r⟩) (hx₀r.trans hu₀r.symm)
          by_cases hE_r : E(Cr.1) = ∅
          · obtain ⟨hVT_r, hno⟩ := tree_eq_noEdge_of_edgeSet_eq_empty htree_r hr_Tr hE_r
            have hfilt_r : treeCompSet G c V(Cr.1) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro K hKV
              rw [mem_treeCompSet, hVT_r, Set.mem_singleton_iff] at hKV
              exact hrW (hKV ▸ compVert_mem_terminals G c K)
            refine ⟨B, hB_len, hB_red, fun h ↦ absurd h hrW, hB_edges, ?_, ?_,
              fun K hK ↦ absurd (hK ▸ compVert_mem_terminals G c K) hrW⟩
            · rw [hB_ab, hfilt_split, Finset.sum_union hfilt_disj, hfilt_r, Finset.sum_empty,
                zero_add, hPr'_ab]
            · rw [hB_w, hweight_split, show subgraphWeight μ Cr.1 = 0 by rw [hno,
                subgraphWeight_noEdge], hfilt_split, Finset.sum_union hfilt_disj, hfilt_r,
                Finset.sum_empty, zero_add]; linarith
          · obtain ⟨P_r, _, hPr_red, _, hPr_edges, hPr_ab, hPr_w, _⟩ :=
              ih E(Cr.1).ncard hnc_r Cr.1 rfl (hle_r.trans hTG) htree_r r hr_Tr hleaf_r
                (fun _ ↦ Set.nonempty_iff_ne_empty.mpr hE_r) hx₀G hx₀r
            have hPr_no_e : ∀ d ∈ Path.darts G.toSerreGraph P_r, d.1.1 ≠ e := by
              intro d hd heq
              rcases hPr_edges d hd with h | h
              · rw [heq] at h; exact he_Tr h
              · rw [heq] at h; exact heH_not h
            let p := B.comp P_r
            have hp_red : Path.IsReduced G.toSerreGraph p := by
              dsimp only [p]; rw [Path.isReduced_comp_iff]
              refine ⟨hB_red, hPr_red, fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
              exact hPr_no_e d₂ (List.mem_of_mem_head? hd₂)
                (heq.symm ▸
                  (by simpa using hB_last d₁ hd₁ : (G.toSerreGraph.rev d₁).1.1 = e))
            have hp_len : 0 < p.length := by
              dsimp only [p]; rw [Quiver.Path.length_comp]; exact Nat.add_pos_left hB_len _
            refine ⟨p, hp_len, hp_red, fun h ↦ absurd h hrW, fun d hd ↦ ?_, ?_, ?_,
              fun K hK ↦ absurd (hK ▸ compVert_mem_terminals G c K) hrW⟩
            · dsimp only [p] at hd; rw [Path.darts_comp, List.mem_append] at hd
              exact hd.elim (hB_edges d) fun h ↦
                (hPr_edges d h).elim (fun h1 ↦ Or.inl (hle_r.edgeSet_mono h1)) Or.inr
            · dsimp only [p]; rw [pathAb_comp, hB_ab, hfilt_split, Finset.sum_union hfilt_disj,
                ← hPr_ab, ← hPr'_ab, add_comm]
            · dsimp only [p]; rw [pathLength_comp, hB_w, hweight_split, hfilt_split,
                Finset.sum_union hfilt_disj]; linarith

/-- Minimum Steiner tree `T_α` on `G|_supp(α)` with terminal set `W = γ_H(V(supp(α)))`
(`A:HSCDP` Step 15). -/
noncomputable def hsCdpSteinerTree [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (c : Chain1 G) : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β := by
  classical
  let H := suppGraph G c; let G_H := G.contractEdges E(H)
  have hV_GH : Finite V(G_H) := by
    rw [Graph.vertexSet_contractEdges]; exact (Set.toFinite V(G)).image _ |>.to_subtype
  have hE_GH : Finite E(G_H) := by
    rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff.to_subtype
  have hW_sub : G.contractProj E(H) '' V(H) ⊆ V(G_H) := by
    rw [Graph.vertexSet_contractEdges]; exact Set.image_mono (suppGraph_le G c).vertexSet_mono
  exact Classical.choose (exists_isMinSteinerTree G_H (contractEdges_connected hG E(H)) μ hW_sub)

theorem hsCdpSteinerTree_isMin [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} {c : Chain1 G} :
    IsMinSteinerTree (G.contractEdges E(suppGraph G c)) μ
      (G.contractProj E(suppGraph G c) '' V(suppGraph G c))
      (hsCdpSteinerTree G hG (μ := μ) c) :=
  Classical.choose_spec _

private theorem hsCdp_leaves_in_terminals [Finite V(G)] {μ : β → ℝ} (hμ : IsMetric G μ)
    {c : Chain1 G} {T : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β}
    (hmin : IsMinSteinerTree (G.contractEdges E(suppGraph G c)) μ
      (G.contractProj E(suppGraph G c) '' V(suppGraph G c)) T)
    {u : Quotient (G.contractSetoid E(suppGraph G c))} (hu : T.IsLeaf u) :
    u ∈ G.contractProj E(suppGraph G c) '' V(suppGraph G c) := by
  have hpos : ∀ e ∈ E(G.contractEdges E(suppGraph G c)), 0 < μ e := fun e he ↦ by
    rw [Graph.edgeSet_contractEdges] at he; exact (isMetric_def G μ).mp hμ e he.1
  by_cases hcard : 2 ≤ V(T).ncard
  · exact mem_terminals_of_isLeaf_of_isMinSteinerTree hmin hpos hcard hu
  · obtain ⟨⟨e₀, ⟨v, hv⟩, _⟩, _⟩ := Graph.isLeaf_iff_existsUnique_inc_and_not_isLoopAt.mp hu
    have hV_GH : Finite V(G.contractEdges E(suppGraph G c)) := by
      rw [Graph.vertexSet_contractEdges]; exact (Set.toFinite V(G)).image _ |>.to_subtype
    exact absurd ((Set.one_lt_ncard ((Set.toFinite _).subset hmin.1.1.vertexSet_mono)).mpr
      ⟨u, hv.left_mem, v, hv.right_mem, fun h ↦ hmin.1.2.1.loopless.not_isLoopAt e₀ u (h ▸ hv)⟩)
      hcard

private noncomputable def hsCdpSplicedCircuit [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G) :
    { C : Circuit G // C ∈ circuitSetOfClass G c ∧
      C.lengthMetric μ =
        2 * subgraphWeight μ (hsCdpSteinerTree G hG (μ := μ) c) + l1Norm G μ c } := by
  classical
  let H := suppGraph G c; let T := hsCdpSteinerTree G hG (μ := μ) c
  have hmin := hsCdpSteinerTree_isMin G hG (μ := μ) (c := c)
  have hH_ne : V(H).Nonempty := (vertexSet_suppGraph_nonempty_iff G c).mpr hc
  let x₀ := Classical.choose hH_ne
  have hx₀H : x₀ ∈ V(H) := Classical.choose_spec hH_ne
  have hx₀G : x₀ ∈ V(G) := (suppGraph_le G c).vertexSet_mono hx₀H
  have hrW : G.contractProj E(H) x₀ ∈ G.contractProj E(H) '' V(H) := ⟨x₀, hx₀H, rfl⟩
  have hH_fin : Finite V(H) :=
    ((Set.toFinite V(G)).subset (suppGraph_le G c).vertexSet_mono).to_subtype
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hex := exists_splicedWalk_of_isTree G hμ hcH1 E(T).ncard T rfl hmin.1.1 hmin.1.2.1
    (G.contractProj E(H) x₀) (hmin.1.2.2 hrW)
    (fun u _ _ hu ↦ hsCdp_leaves_in_terminals G hμ hmin hu) (fun h ↦ absurd hrW h) hx₀G rfl
  have hspec := Classical.choose_spec hex
  have hfilt : treeCompSet G c V(T) = Finset.univ := by
    ext K; simp only [mem_treeCompSet, Finset.mem_univ, iff_true]
    exact hmin.1.2.2 (compVert_mem_terminals G c K)
  refine ⟨⟨⟨x₀, hx₀G⟩, Classical.choose hex, hspec.1, hspec.2.2.1 hrW⟩, ?_, ?_⟩
  · rw [mem_circuitSetOfClass_iff, Circuit.ab_def, hspec.2.2.2.2.1, hfilt, sum_restrictChain_eq]
  · rw [Circuit.lengthMetric_def, hspec.2.2.2.2.2.1, hfilt, sum_l1Norm_restrictChain_eq]

/-- Algorithm 2 (`A:HSCDP`, `L549--580`): detects a minimum-`μ`-length circuit in `C_G(α)`. -/
noncomputable def hsCdpDetect [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G) :
    Circuit G :=
  @dite _ (IsConnected G c) (Classical.propDecidable _)
    (fun hconn ↦ hierholzerDetect G hc hcH1 hconn)
    (fun _ ↦ (hsCdpSplicedCircuit G hG hμ hc hcH1).1)

theorem hsCdpDetect_mem_and_lengthMetric [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    {T : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β}
    (hT : IsMinSteinerTree (G.contractEdges E(suppGraph G c)) μ
      (G.contractProj E(suppGraph G c) '' V(suppGraph G c)) T) :
    hsCdpDetect G hG hμ hc hcH1 ∈ circuitSetOfClass G c ∧
      (hsCdpDetect G hG hμ hc hcH1).lengthMetric μ = 2 * subgraphWeight μ T + l1Norm G μ c := by
  classical
  let H := suppGraph G c; let W := G.contractProj E(H) '' V(H)
  by_cases hconn : IsConnected G c
  · have hd : hsCdpDetect G hG hμ hc hcH1 = hierholzerDetect G hc hcH1 hconn := by
      dsimp only [hsCdpDetect]; exact dite_eq_left_of_eq_true (eq_true hconn)
    have hmem := hierholzerDetect_mem G hc hcH1 hconn
    have hadm := isAdmissible_alphaOrient_of_mem_circuitSetOfClassLen G hmem
    rw [mem_circuitSetOfClassLen_iff] at hmem
    have hlen : (hierholzerDetect G hc hcH1 hconn).lengthMetric μ = l1Norm G μ c := by
      have heq := (l1Norm_pathAb_eq_pathLength_iff G μ hμ _).mpr fun d hd' ↦ by
        rw [← Circuit.ab_def, hmem.2]
        exact (mem_alphaOrient_darts_iff G _ d).mp ((isAdmissible_def G _ _).mp hadm d hd')
      rw [Circuit.lengthMetric_def, ← heq, ← Circuit.ab_def, hmem.2]
    obtain ⟨x₀, hx₀⟩ := (vertexSet_suppGraph_nonempty_iff G c).mpr hc
    have hW_eq : W = {G.contractProj E(H) x₀} := Set.ext fun w ↦
      ⟨fun ⟨x, hx, hxw⟩ ↦ hxw ▸ (contractProj_eq_iff_of_subgraph (suppGraph_le G c)
        ((suppGraph_le G c).vertexSet_mono hx)).mpr
        (Or.inr (((isConnected_def G c).mp hconn).reachable hx hx₀)),
        by rintro rfl; exact ⟨x₀, hx₀, rfl⟩⟩
    have hno : IsSteinerTree (G.contractEdges E(H)) W
        (Graph.noEdge {G.contractProj E(H) x₀} β) :=
      ⟨Graph.noEdge_le_iff.mpr (by
          rw [Set.singleton_subset_iff, Graph.vertexSet_contractEdges]
          exact Set.mem_image_of_mem _ ((suppGraph_le G c).vertexSet_mono hx₀)),
        Graph.isTree_noEdge_singleton _, by rw [hW_eq, Graph.vertexSet_noEdge]⟩
    have hE_GH : E(G.contractEdges E(H)).Finite := by
      rw [Graph.edgeSet_contractEdges]; exact (Set.toFinite E(G)).sdiff
    have hw_le : subgraphWeight μ T ≤ 0 := by simpa using hT.2 _ hno
    have hw_ge : 0 ≤ subgraphWeight μ T :=
      subgraphWeight_nonneg μ (hE_GH.subset hT.1.1.edgeSet_mono) fun e he ↦ by
        have heG := hT.1.1.edgeSet_mono he; rw [Graph.edgeSet_contractEdges] at heG
        exact ((isMetric_def G μ).mp hμ e heG.1).le
    rw [hd, le_antisymm hw_le hw_ge, mul_zero, zero_add, hlen]
    exact ⟨(mem_circuitSetOfClass_iff G c _).mpr hmem.2, rfl⟩
  · have hd : hsCdpDetect G hG hμ hc hcH1 = (hsCdpSplicedCircuit G hG hμ hc hcH1).1 := by
      dsimp only [hsCdpDetect]; exact dite_eq_right_of_eq_false (eq_false hconn)
    have hmin := hsCdpSteinerTree_isMin G hG (μ := μ) (c := c)
    rw [hd, ← le_antisymm (hmin.2 T hT.1) (hT.2 _ hmin.1)]
    exact (hsCdpSplicedCircuit G hG hμ hc hcH1).2

theorem hsCdpDetect_mem [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G) :
    hsCdpDetect G hG hμ hc hcH1 ∈ circuitSetOfClass G c :=
  (hsCdpDetect_mem_and_lengthMetric G hG hμ hc hcH1 (hsCdpSteinerTree_isMin G hG)).1

theorem hsCdpDetect_lengthMetric [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    {T : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β}
    (hT : IsMinSteinerTree (G.contractEdges E(suppGraph G c)) μ
      (G.contractProj E(suppGraph G c) '' V(suppGraph G c)) T) :
    (hsCdpDetect G hG hμ hc hcH1).lengthMetric μ = 2 * subgraphWeight μ T + l1Norm G μ c :=
  (hsCdpDetect_mem_and_lengthMetric G hG hμ hc hcH1 hT).2

/-! #### Lower Bound and Optimality (`T:HSCDP`, `L582--592`) -/

private theorem l1Norm_add_le (μ : β → ℝ) (hμ : ∀ e ∈ E(G), 0 ≤ μ e)
    (c₁ c₂ : Chain1 G) : l1Norm G μ (c₁ + c₂) ≤ l1Norm G μ c₁ + l1Norm G μ c₂ := by
  classical
  let s := c₁.support ∪ c₂.support
  have hs : ∀ f : Chain1 G, f.support ⊆ s → l1Norm G μ f = ∑ e ∈ s, |(f e : ℝ)| * μ e.1.1.1 :=
    fun f hf ↦ by
      rw [l1Norm_def, Finsupp.sum]
      exact Finset.sum_subset hf fun e _ he ↦ by rw [Finsupp.notMem_support_iff.mp he]; simp
  rw [hs _ Finsupp.support_add, hs _ Finset.subset_union_left, hs _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rw [Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hμ e.1.1.1 e.1.1.2)

private theorem l1Norm_dartChain_eq (μ : β → ℝ) (d : G.toSerreGraph.E) :
    l1Norm G μ (dartChain G d) = μ d.1.1 := by
  obtain ⟨e, _ | _⟩ := d
  · rw [dartChain_neg, l1Norm_def, Finsupp.sum_neg_index (by simp)]; simp [abs_neg]
  · rw [dartChain_pos, l1Norm_def]; simp

private theorem l1Norm_sum_darts_le (μ : β → ℝ) (hμ : ∀ e ∈ E(G), 0 ≤ μ e)
    (l : List G.toSerreGraph.E) :
    l1Norm G μ (l.map (dartChain G)).sum ≤ (l.map fun d ↦ μ d.1.1).sum := by
  induction l with
  | nil => simp [l1Norm_def]
  | cons d ds ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact (l1Norm_add_le G μ hμ _ _).trans (by rw [l1Norm_dartChain_eq]; linarith)

private theorem sum_double_le_of_pair_darts {μ : β → ℝ} (hμ : ∀ e ∈ E(G), 0 ≤ μ e) :
    ∀ (s : Finset β) (l : List G.toSerreGraph.E),
      (∀ e ∈ s, ∃ d₁ ∈ l, ∃ d₂ ∈ l, d₁ ≠ d₂ ∧ d₁.1.1 = e ∧ d₂.1.1 = e) →
      ∑ e ∈ s, 2 * μ e ≤ (l.map fun d ↦ μ d.1.1).sum := by
  classical
  intro s; induction s using Finset.induction with
  | empty =>
    intro l _; rw [Finset.sum_empty]
    exact List.sum_nonneg fun x hx ↦ let ⟨d, _, hd⟩ := List.mem_map.mp hx; hd ▸ hμ d.1.1 d.1.2
  | @insert e s hes ih =>
    intro l hpair
    obtain ⟨d₁, hd₁, d₂, hd₂, hdne, hd₁e, hd₂e⟩ := hpair e (Finset.mem_insert_self e s)
    let l' := (l.erase d₁).erase d₂
    have hperm : l.Perm (d₁ :: d₂ :: l') := (List.perm_cons_erase hd₁).trans
      (List.Perm.cons d₁ (List.perm_cons_erase ((List.mem_erase_of_ne hdne.symm).mpr hd₂)))
    have hsum : (l.map fun d ↦ μ d.1.1).sum = μ e + μ e + (l'.map fun d ↦ μ d.1.1).sum := by
      simpa [hd₁e, hd₂e, add_assoc] using (hperm.map (fun d : G.toSerreGraph.E ↦ μ d.1.1)).sum_eq
    have hpair' : ∀ f ∈ s, ∃ f₁ ∈ l', ∃ f₂ ∈ l', f₁ ≠ f₂ ∧ f₁.1.1 = f ∧ f₂.1.1 = f := by
      intro f hf; have hfe : f ≠ e := fun h ↦ hes (h ▸ hf)
      obtain ⟨f₁, hf₁, f₂, hf₂, hfne, hf₁f, hf₂f⟩ := hpair f (Finset.mem_insert_of_mem hf)
      have mk : ∀ {x}, x ∈ l → x.1.1 = f → x ∈ l' := fun hx hxf ↦
        (List.mem_erase_of_ne fun h ↦ hfe (hxf ▸ hd₂e ▸ congrArg (·.1.1) h)).mpr
          ((List.mem_erase_of_ne fun h ↦ hfe (hxf ▸ hd₁e ▸ congrArg (·.1.1) h)).mpr hx)
      exact ⟨f₁, mk hf₁ hf₁f, f₂, mk hf₂ hf₂f, hfne, hf₁f, hf₂f⟩
    rw [Finset.sum_insert hes, hsum]; linarith [ih l' hpair']

private noncomputable def projWalk (S : Set β) {a : G.toSerreGraph.V} :
    ∀ {b : G.toSerreGraph.V}, G.toSerreGraph.Path a b →
      (G.contractEdges S).Walk (G.contractProj S a.1) (G.contractProj S b.1)
  | _, .nil => Graph.Walk.nil
  | _, .cons q f => by
    classical
    have hG := (G.toSerreGraph_isLink f.1 _ _).mpr (.inl f.2)
    exact @dite _ (f.1.1.1 ∈ S) (Classical.propDecidable _)
      (fun hf ↦ (projWalk S q).copy rfl
        ((G.contractProj_eq_iff_reachable_restrict hG.left_mem).mpr
          (Graph.IsLink.reachable (by rw [Graph.restrict_isLink]; exact ⟨hf, hG⟩))))
      (fun hf ↦ (projWalk S q).append ((G.contractEdges_isLink S f.1.1.1 _ _).mpr
        ⟨_, _, hG, hf, rfl, rfl⟩).toWalk)

private theorem edges_projWalk (S : Set β) [DecidablePred (· ∈ S)]
    {a b : G.toSerreGraph.V} (p : G.toSerreGraph.Path a b) :
    (projWalk G S p).edges =
      ((Path.darts G.toSerreGraph p).filter fun d ↦ d.1.1 ∉ S).map fun d ↦ d.1.1 := by
  induction p with
  | nil => simp [projWalk, Path.darts_nil]
  | @cons x y q f ih =>
    rw [Path.darts_cons, List.filter_append, List.map_append]; dsimp only [projWalk]
    by_cases hf : f.1.1.1 ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true hf), Graph.Walk.edges_copy, ih]; simp [hf]
    · rw [dite_eq_right_of_eq_false (eq_false hf), Graph.Walk.edges_append, ih]
      simp [hf, Graph.IsLink.edges_toWalk]

private theorem mid_mem_support_projWalk_comp (S : Set β) {a b c : G.toSerreGraph.V}
    (p : G.toSerreGraph.Path a b) (q : G.toSerreGraph.Path b c) :
    G.contractProj S b.1 ∈ (projWalk G S (p.comp q)).support := by
  induction q with
  | nil => exact (projWalk G S p).end_mem_support
  | @cons x y q' f ih =>
    rw [Quiver.Path.comp_cons]; dsimp only [projWalk]
    by_cases hf : f.1.1.1 ∈ S
    · rw [dite_eq_left_of_eq_true (eq_true hf), Graph.Walk.support_copy]; exact ih
    · rw [dite_eq_right_of_eq_false (eq_false hf), Graph.Walk.support_append]
      exact List.mem_append_left _ ih

private theorem list_perm_filter_split {γ : Type*} (p : γ → Prop) [DecidablePred p] (l : List γ) :
    l.Perm (l.filter (fun x ↦ decide (p x)) ++ l.filter (fun x ↦ decide (¬ p x))) := by
  induction l with
  | nil => simp
  | cons d ts ih =>
    by_cases hd : p d
    · simpa [hd] using ih.cons d
    · simpa [hd] using (ih.cons d).trans List.perm_middle.symm

/-- Lower bound for Theorem `T:HSCDP` (`L591`): every circuit `C' ∈ C_G(α)` satisfies
`τ_μ(C') ≥ 2μ(T_α) + ‖α‖_μ`. -/
theorem lengthMetric_lower_bound {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G}
    {T : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β}
    (hT : IsMinSteinerTree (G.contractEdges E(suppGraph G c)) μ
      (G.contractProj E(suppGraph G c) '' V(suppGraph G c)) T)
    {C' : Circuit G} (hC' : C' ∈ circuitSetOfClass G c) :
    2 * subgraphWeight μ T + l1Norm G μ c ≤ C'.lengthMetric μ := by
  classical
  let H := suppGraph G c; let G_H := G.contractEdges E(H); let W := G.contractProj E(H) '' V(H)
  rw [mem_circuitSetOfClass_iff] at hC'
  let ds := C'.darts
  let D_in := ds.filter fun d ↦ d.1.1 ∈ E(H); let D_out := ds.filter fun d ↦ d.1.1 ∉ E(H)
  have hperm : ds.Perm (D_in ++ D_out) := list_perm_filter_split (fun d ↦ d.1.1 ∈ E(H)) ds
  have hlen_split : C'.lengthMetric μ =
      (D_in.map fun d ↦ μ d.1.1).sum + (D_out.map fun d ↦ μ d.1.1).sum := by
    rw [Circuit.lengthMetric_def, pathLength_def, ← Circuit.darts_def]
    simpa [List.map_append, List.sum_append] using (hperm.map fun d ↦ μ d.1.1).sum_eq
  have hsum_ab : (D_in.map (dartChain G)).sum + (D_out.map (dartChain G)).sum = c := by
    have h1 := (hperm.map (dartChain G)).sum_eq
    rw [List.map_append, List.sum_append] at h1
    dsimp only [ds] at h1; rw [← h1, Circuit.darts_def, ← pathAb_eq_sum_darts, ← Circuit.ab_def,
      hC']
  have hc_in : (D_in.map (dartChain G)).sum = c := by
    apply ext_dartDeg G; intro d; rw [dartDeg_sum_darts_eq_count G D_in d]
    by_cases hd : d.1.1 ∈ E(H)
    · have hc1 : D_in.count d = ds.count d := List.count_filter (decide_eq_true hd)
      have hc2 : D_in.count (G.toSerreGraph.rev d) = ds.count (G.toSerreGraph.rev d) :=
        List.count_filter (decide_eq_true (by simpa using hd))
      rw [hc1, hc2, ← dartDeg_sum_darts_eq_count G ds d]
      dsimp only [ds]; rw [Circuit.darts_def, ← pathAb_eq_sum_darts, ← Circuit.ab_def, hC']
    · rw [List.count_eq_zero.mpr (by simp [D_in, hd]),
        List.count_eq_zero.mpr (by simp [D_in, hd]), Nat.cast_zero, sub_self]
      symm; by_contra hne; apply hd; rw [edgeSet_suppGraph]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (mem_suppEdges_iff G c d.1.1).mpr
          ⟨G.toSerreGraph.rev d, by simp, by rw [dartDeg_rev]; omega⟩
      · exact (mem_suppEdges_iff G c d.1.1).mpr ⟨d, rfl, hgt⟩
  have hDout_ab : (D_out.map (dartChain G)).sum = 0 :=
    add_left_cancel ((hc_in ▸ hsum_ab).trans (add_zero c).symm)
  have hbound_in : l1Norm G μ c ≤ (D_in.map fun d ↦ μ d.1.1).sum :=
    hc_in ▸ l1Norm_sum_darts_le G μ (fun e he ↦ ((isMetric_def G μ).mp hμ e he).le) D_in
  let q := projWalk G E(H) C'.path; let K_out := G_H.walkGraph q
  have hKout_le : K_out ≤ G_H := Graph.Walk.walkGraph_le q (by
    rw [Graph.vertexSet_contractEdges]; exact ⟨C'.base.1, C'.base.2, rfl⟩)
  have hW_sub : W ⊆ V(K_out) := fun w ⟨v, hv, hw⟩ ↦ by
    subst hw; dsimp only [H] at hv
    obtain ⟨d, hd_mem, hdv⟩ := exists_dart_src_eq_of_mem_suppGraph G C' (hC'.symm ▸ hv)
    obtain ⟨q₁, q₂, hsplit⟩ := Path.exists_eq_cons_comp_of_mem_darts G.toSerreGraph C'.path
      (by rwa [← Circuit.darts_def])
    have hsplit' : C'.path = q₁.comp ((G.toSerreGraph.dart d).toPath.comp q₂) := by
      rw [hsplit, ← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]
    dsimp only [K_out, q]
    rw [Graph.Walk.vertexSet_walkGraph, Set.mem_ofPred_eq, ← hdv, hsplit']
    exact mid_mem_support_projWalk_comp G E(H) q₁ ((G.toSerreGraph.dart d).toPath.comp q₂)
  obtain ⟨T', hT'⟩ := q.connected_walkGraph.exists_isSpanningTree
  have hKout_fin : E(K_out).Finite := by
    dsimp only [K_out]; rw [Graph.Walk.edgeSet_walkGraph]
    exact q.edges.toFinset.finite_toSet.subset fun e he ↦ List.mem_toFinset.mpr he
  have hT_le_Kout : subgraphWeight μ T ≤ subgraphWeight μ K_out :=
    (hT.2 T' ⟨hT'.le.trans hKout_le, hT'.isTree, hW_sub.trans hT'.vertexSet_eq.symm.subset⟩).trans
      (subgraphWeight_mono μ hT'.le hKout_fin fun e he ↦ by
        have heG := hKout_le.edgeSet_mono he; rw [Graph.edgeSet_contractEdges] at heG
        exact ((isMetric_def G μ).mp hμ e heG.1).le)
  have hpair : ∀ e ∈ hKout_fin.toFinset,
      ∃ d₁ ∈ D_out, ∃ d₂ ∈ D_out, d₁ ≠ d₂ ∧ d₁.1.1 = e ∧ d₂.1.1 = e := fun e he ↦ by
    have heK : e ∈ E(K_out) := hKout_fin.mem_toFinset.mp he
    dsimp only [K_out, ds] at heK ⊢
    rw [Graph.Walk.mem_edgeSet_walkGraph, edges_projWalk G E(H) C'.path,
      ← Circuit.darts_def] at heK
    obtain ⟨d₀, hd₀_out, rfl⟩ := List.mem_map.mp heK
    have hcnt0 : dartDeg G (D_out.map (dartChain G)).sum d₀ = 0 := by rw [hDout_ab, dartDeg_zero]
    rw [dartDeg_sum_darts_eq_count G D_out d₀] at hcnt0
    have hpos₁ : 0 < D_out.count d₀ := List.count_pos_iff.mpr hd₀_out
    have hpos₂ : 0 < D_out.count (G.toSerreGraph.rev d₀) := by omega
    exact ⟨d₀, hd₀_out, G.toSerreGraph.rev d₀, List.count_pos_iff.mp hpos₂,
      (G.toSerreGraph.rev_ne d₀).symm, rfl, by simp⟩
  have hbound_out : 2 * subgraphWeight μ K_out ≤ (D_out.map fun d ↦ μ d.1.1).sum := by
    rw [subgraphWeight_eq_sum μ hKout_fin, Finset.mul_sum]
    exact sum_double_le_of_pair_darts G (fun e he ↦ ((isMetric_def G μ).mp hμ e he).le)
      hKout_fin.toFinset D_out hpair
  linarith

/-- **Theorem `T:HSCDP`** (`L582--592`): Algorithm 2 solves HSCDP (`Pr:HCDP`(iv)), outputting a
minimum-`μ`-length circuit `C ∈ C_G(α)` with `τ_μ(C) = 2μ(T_α) + ‖α‖_μ`. -/
theorem hscdp_solves [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    {T : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β}
    (hT : IsMinSteinerTree (G.contractEdges E(suppGraph G c)) μ
      (G.contractProj E(suppGraph G c) '' V(suppGraph G c)) T) :
    ∃ C : Circuit G, IsMinMetricCircuit G μ c C ∧
      C.lengthMetric μ = 2 * subgraphWeight μ T + l1Norm G μ c := by
  have hlen := hsCdpDetect_lengthMetric G hG hμ hc hcH1 hT
  exact ⟨hsCdpDetect G hG hμ hc hcH1,
    (isMinMetricCircuit_def G μ c _).mpr ⟨hsCdpDetect_mem G hG hμ hc hcH1,
      fun C' hC' ↦ hlen.symm ▸ lengthMetric_lower_bound G hμ hT hC'⟩,
    hlen⟩

theorem isMinMetricCircuit_iff_lengthMetric_eq [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    {μ : β → ℝ} (hμ : IsMetric G μ) {c : Chain1 G} (hc : c ≠ 0) (hcH1 : c ∈ H1 G)
    {T : Graph (Quotient (G.contractSetoid E(suppGraph G c))) β}
    (hT : IsMinSteinerTree (G.contractEdges E(suppGraph G c)) μ
      (G.contractProj E(suppGraph G c) '' V(suppGraph G c)) T)
    {C' : Circuit G} (hC' : C' ∈ circuitSetOfClass G c) :
    IsMinMetricCircuit G μ c C' ↔
      C'.lengthMetric μ = 2 * subgraphWeight μ T + l1Norm G μ c := by
  refine ⟨fun hmin ↦ ?_, fun heq ↦ ?_⟩
  · rw [isMinMetricCircuit_def] at hmin
    obtain ⟨C, hCmin, hClen⟩ := hscdp_solves G hG hμ hc hcH1 hT
    rw [isMinMetricCircuit_def] at hCmin
    exact le_antisymm (hClen ▸ hmin.2 C hCmin.1) (lengthMetric_lower_bound G hμ hT hC')
  · rw [isMinMetricCircuit_def]
    exact ⟨hC', fun C'' hC'' ↦ heq ▸ lengthMetric_lower_bound G hμ hT hC''⟩

end HSCDP

end Papers.arxiv_2503_09087
