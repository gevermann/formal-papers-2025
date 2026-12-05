module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audace A. V. Dossou-Olory, Eric O.
   Andriantiana, "On the average size of $1$-nearly independent vertex sets in graphs",
   arXiv:2510.23670, https://arxiv.org/abs/2510.23670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Papers.arxiv_2510_23670.Basic

/-!
# Vertex-Deletion Subgraphs, Neighborhoods, and Independent-Set Recurrences

This module provides induced vertex-deletion subgraphs $G - A$, edge neighborhoods
$N(v) \cup N(u)$, and vertex-deletion recurrences for $0$-nearly independent vertex sets using
`SimpleGraph.closedNeighborFinset` from `PaperLib.Combinatorics.Domination.Basic`, as used
throughout Dossou-Olory and Andriantiana, *On the average size of $1$-nearly independent vertex
sets in graphs* (`arXiv:2510.23670`).

## Main declarations

- `deleteVerts`, `edgeNeighborFinset`: $G - A$ and $N(v) \cup N(u)$.
- `nearlyIndepSetsOneEdge`, `avgSizeOneEdge`: the fiber $\mathcal{S}_1^e(G)$ and its average
  cardinality $av_1(G, e)$.
- `sigmaCard_deleteVerts_eq`, `sigma_deleteVerts_eq`, `sizeSum_deleteVerts_eq`,
  `sigma_deleteVerts_anti`, `sigma_deleteVerts_le`, `deleteVertsEmptyIso`: transfer identities
  between $G - A$ and subsets of $V(G)$ disjoint from $A$.
- `sigma_zero_deleteVerts_eq_add`, `sigma_zero_eq_delete_vertex`,
  `sizeSum_zero_eq_delete_vertex`: vertex-deletion recurrences for $\sigma_0$ and $S_0$.

## Source correspondence

- Section 2 (`\label{Sect:Prelim}`): definitions of $G - S$, $N(v)$, $N[v]$, and
  $G - (N(v) \cup N(u))$ (lines 213--223).
- Section 3 (`\label{Sect: extr}`): definition of $av_1(G, e)$ (line 866).
- Section 5 (`\label{Sect:Furth}`): classical recursion $\sigma_0(G) = \sigma_0(G - v) +
  \sigma_0(G - N[v])$ (line 1088).
-/

public section

namespace Papers.arxiv_2510_23670

open Finset SimpleGraph

section GraphOperations

/-- The subgraph $G - A$ induced by $V \setminus A$. -/
abbrev deleteVerts {V : Type*} (G : SimpleGraph V) (A : Finset V) :
    SimpleGraph ↥((A : Set V)ᶜ) :=
  G.induce ((A : Set V)ᶜ)

variable {V : Type*} (G : SimpleGraph V)

/-- The closed neighborhood $N[v]$ has cardinality $\deg(v) + 1$. -/
theorem card_closedNeighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (G.closedNeighborFinset v).card = G.degree v + 1 := by
  rw [SimpleGraph.closedNeighborFinset_def,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    SimpleGraph.card_neighborFinset_eq_degree]

/-- The union $N(v) \cup N(u)$ of neighborhoods of the endpoints of an edge $e = uv$. -/
def edgeNeighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (e : Sym2 V) : Finset V :=
  Sym2.lift ⟨fun u v ↦ G.neighborFinset v ∪ G.neighborFinset u,
    fun _ _ ↦ Finset.union_comm _ _⟩ e

@[simp]
theorem edgeNeighborFinset_mk [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    edgeNeighborFinset G s(u, v) = G.neighborFinset v ∪ G.neighborFinset u := by
  rfl

/-- For an adjacent pair $u \sim v$, $N[v] \cup N[u] = N(v) \cup N(u)$. -/
theorem closedNeighborFinset_union_of_adj [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u v : V} (h : G.Adj u v) :
    G.closedNeighborFinset v ∪ G.closedNeighborFinset u =
      G.neighborFinset v ∪ G.neighborFinset u := by
  ext w
  simp only [Finset.mem_union, SimpleGraph.mem_closedNeighborFinset, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ((rfl | hvw) | (rfl | huw))
    · exact Or.inr h
    · exact Or.inl hvw
    · exact Or.inl h.symm
    · exact Or.inr huw
  · rintro (hvw | huw)
    · exact Or.inl (Or.inr hvw)
    · exact Or.inr (Or.inr huw)

/-- Every endpoint of an edge $e \in E(G)$ belongs to $N(v) \cup N(u)$. -/
theorem mem_edgeNeighborFinset_of_mem [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) {x : V} (hx : x ∈ e) :
    x ∈ edgeNeighborFinset G e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    rw [edgeNeighborFinset_mk, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_neighborFinset]
    rw [Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hadj.symm
    · exact Or.inr hadj

/-- For every edge $e \in E(G)$, $|N(v) \cup N(u)| \ge 2$. -/
theorem two_le_card_edgeNeighborFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    2 ≤ (edgeNeighborFinset G e).card := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have huv : u ≠ v := G.ne_of_adj hadj
    have hsub : ({u, v} : Finset V) ⊆ edgeNeighborFinset G s(u, v) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx
      · rw [hx]; exact mem_edgeNeighborFinset_of_mem G he (Sym2.mem_mk_left u v)
      · rw [hx]; exact mem_edgeNeighborFinset_of_mem G he (Sym2.mem_mk_right u v)
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ (edgeNeighborFinset G s(u, v)).card := Finset.card_le_card hsub

/-- The family $\mathcal{S}_1^e(G)$ of $1$-nearly independent vertex sets containing both
endpoints of an edge $e$. -/
noncomputable def nearlyIndepSetsOneEdge [Fintype V] (e : Sym2 V) : Finset (Finset V) :=
  by classical exact (nearlyIndepSets G 1).filter (fun S ↦ ∀ x ∈ e, x ∈ S)

@[simp]
theorem mem_nearlyIndepSetsOneEdge [Fintype V] {e : Sym2 V} {S : Finset V} :
    S ∈ nearlyIndepSetsOneEdge G e ↔ isNearlyIndepSet G 1 S ∧ ∀ x ∈ e, x ∈ S := by
  classical
  unfold nearlyIndepSetsOneEdge
  simp

/-- The average size $av_1(G, e)$ of all $1$-nearly independent vertex sets of $G$ containing
both endpoints of an edge $e$. -/
noncomputable def avgSizeOneEdge [Fintype V] (e : Sym2 V) : ℚ :=
  (∑ S ∈ nearlyIndepSetsOneEdge G e, S.card : ℚ) / ((nearlyIndepSetsOneEdge G e).card : ℚ)

theorem avgSizeOneEdge_def [Fintype V] (e : Sym2 V) :
    avgSizeOneEdge G e =
      (∑ S ∈ nearlyIndepSetsOneEdge G e, S.card : ℚ) / ((nearlyIndepSetsOneEdge G e).card : ℚ) := by
  rfl

end GraphOperations

section DeleteBridge

variable {V : Type*} (G : SimpleGraph V)

private def liftComplFinset {A : Finset V} (B : Finset ↥((A : Set V)ᶜ)) : Finset V :=
  B.map ⟨Subtype.val, Subtype.val_injective⟩

private lemma disjoint_liftComplFinset {A : Finset V} (B : Finset ↥((A : Set V)ᶜ)) :
    Disjoint (liftComplFinset B) A := by
  rw [Finset.disjoint_left]
  intro x hx hxA
  simp only [liftComplFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
  rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
  exact hy hxA

private lemma card_liftComplFinset {A : Finset V} (B : Finset ↥((A : Set V)ᶜ)) :
    (liftComplFinset B).card = B.card := by
  simp [liftComplFinset]

private lemma isNearlyIndepSet_deleteVerts_iff {A : Finset V} (l : ℕ)
    (B : Finset ↥((A : Set V)ᶜ)) :
    isNearlyIndepSet (deleteVerts G A) l B ↔ isNearlyIndepSet G l (liftComplFinset B) := by
  classical
  rw [isNearlyIndepSet_def, isNearlyIndepSet_def]
  let eVert : (B : Set ↥((A : Set V)ᶜ)) ≃ ((liftComplFinset B : Finset V) : Set V) :=
    { toFun := fun ⟨⟨x, hxA⟩, hxB⟩ ↦ ⟨x, by
        simp only [liftComplFinset, Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image]
        exact ⟨⟨x, hxA⟩, hxB, rfl⟩⟩
      invFun := fun ⟨x, hx⟩ ↦ by
        simp only [liftComplFinset, Finset.coe_map, Function.Embedding.coeFn_mk,
          Set.mem_image] at hx
        exact ⟨hx.choose, hx.choose_spec.1⟩
      left_inv := fun ⟨⟨x, hxA⟩, hxB⟩ ↦ by
        ext
        have hex : ∃ a ∈ B, a.1 = x := ⟨⟨x, hxA⟩, hxB, rfl⟩
        exact hex.choose_spec.2
      right_inv := fun ⟨x, hx⟩ ↦ by
        ext
        simp only [liftComplFinset, Finset.coe_map, Function.Embedding.coeFn_mk,
          Set.mem_image] at hx ⊢
        exact hx.choose_spec.2 }
  have hiso : ((deleteVerts G A).induce (B : Set ↥((A : Set V)ᶜ))) ≃g
      (G.induce ((liftComplFinset B : Finset V) : Set V)) :=
    { toEquiv := eVert
      map_rel_iff' := by
        intro ⟨⟨x, hxA⟩, hxB⟩ ⟨⟨y, hyA⟩, hyB⟩
        simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk, eVert] }
  rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
  have hcard := Fintype.card_congr hiso.mapEdgeSet
  omega

/-- Deleting an empty vertex set yields a graph isomorphic to $G$. -/
def deleteVertsEmptyIso : deleteVerts G ∅ ≃g G where
  toFun x := x.1
  invFun x := ⟨x, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma liftComplFinset_subtype [DecidableEq V] {A S : Finset V} (h : Disjoint S A) :
    liftComplFinset (S.subtype (fun x ↦ x ∈ ((A : Set V)ᶜ))) = S := by
  ext x
  simp only [liftComplFinset, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_subtype]
  refine ⟨?_, fun hx ↦ ⟨⟨x, Finset.disjoint_left.mp h hx⟩, hx, rfl⟩⟩
  rintro ⟨⟨y, _⟩, hy, rfl⟩
  exact hy

variable [Fintype V] [DecidableEq V]

/-- Cardinality of $\mathcal{S}_{l, k}(G - A)$ as a filtered count inside $G$. -/
theorem sigmaCard_deleteVerts_eq (A : Finset V) (l k : ℕ) :
    sigmaCard (deleteVerts G A) l k =
      ((nearlyIndepSets G l).filter (fun S ↦ S.card = k ∧ Disjoint S A)).card := by
  classical
  rw [sigmaCard_def]
  refine Finset.card_bij (fun B _ ↦ liftComplFinset B) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hB ⊢
    exact ⟨(isNearlyIndepSet_deleteVerts_iff G l B).mp hB.1,
      by rw [card_liftComplFinset, hB.2], disjoint_liftComplFinset B⟩
  · intro B₁ _ B₂ _ h
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h
  · intro S hS
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hS
    have hlift := liftComplFinset_subtype hS.2.2
    refine ⟨S.subtype (fun x ↦ x ∈ ((A : Set V)ᶜ)), ?_, hlift⟩
    simp only [Finset.mem_filter, mem_nearlyIndepSets]
    refine ⟨(isNearlyIndepSet_deleteVerts_iff G l _).mpr ?_, ?_⟩
    · rw [hlift]; exact hS.1
    · rw [← card_liftComplFinset _, hlift]
      exact hS.2.1

/-- Count $\sigma_l(G - A)$ as the number of $l$-nearly independent sets of $G$ disjoint from
$A$. -/
theorem sigma_deleteVerts_eq (A : Finset V) (l : ℕ) :
    sigma (deleteVerts G A) l =
      ((nearlyIndepSets G l).filter (fun S ↦ Disjoint S A)).card := by
  classical
  rw [sigma_def]
  refine Finset.card_bij (fun B _ ↦ liftComplFinset B) ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hB ⊢
    exact ⟨(isNearlyIndepSet_deleteVerts_iff G l B).mp hB, disjoint_liftComplFinset B⟩
  · intro B₁ _ B₂ _ h
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h
  · intro S hS
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hS
    have hlift := liftComplFinset_subtype hS.2
    refine ⟨S.subtype (fun x ↦ x ∈ ((A : Set V)ᶜ)), ?_, hlift⟩
    rw [mem_nearlyIndepSets, isNearlyIndepSet_deleteVerts_iff, hlift]
    exact hS.1

/-- Sum $S_l(G - A)$ as the sum of sizes of $l$-nearly independent sets of $G$ disjoint from
$A$. -/
theorem sizeSum_deleteVerts_eq (A : Finset V) (l : ℕ) :
    sizeSum (deleteVerts G A) l =
      ∑ S ∈ (nearlyIndepSets G l).filter (fun S ↦ Disjoint S A), S.card := by
  classical
  rw [sizeSum_def]
  refine Finset.sum_bij (fun B _ ↦ liftComplFinset B) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hB ⊢
    exact ⟨(isNearlyIndepSet_deleteVerts_iff G l B).mp hB, disjoint_liftComplFinset B⟩
  · intro B₁ _ B₂ _ h
    exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ h
  · intro S hS
    simp only [Finset.mem_filter, mem_nearlyIndepSets] at hS
    have hlift := liftComplFinset_subtype hS.2
    refine ⟨S.subtype (fun x ↦ x ∈ ((A : Set V)ᶜ)), ?_, hlift⟩
    rw [mem_nearlyIndepSets, isNearlyIndepSet_deleteVerts_iff, hlift]
    exact hS.1
  · intro B _
    exact (card_liftComplFinset B).symm

/-- Deleting more vertices cannot increase $\sigma_l$. -/
theorem sigma_deleteVerts_anti {A B : Finset V} (hAB : A ⊆ B) (l : ℕ) :
    sigma (deleteVerts G B) l ≤ sigma (deleteVerts G A) l := by
  classical
  rw [sigma_deleteVerts_eq, sigma_deleteVerts_eq]
  refine Finset.card_le_card fun S hS ↦ ?_
  simp only [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, Disjoint.mono_right hAB hS.2⟩

/-- Deleting vertices cannot increase $\sigma_l$. -/
theorem sigma_deleteVerts_le (A : Finset V) (l : ℕ) :
    sigma (deleteVerts G A) l ≤ sigma G l := by
  classical
  rw [sigma_deleteVerts_eq, sigma_def]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end DeleteBridge

section ZeroVertexDeletion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private lemma isIndepSet_insert_iff {S : Finset V} {v : V} (hv : v ∉ S) :
    G.IsIndepSet ((insert v S : Finset V) : Set V) ↔
      G.IsIndepSet (S : Set V) ∧ Disjoint S (G.closedNeighborFinset v) := by
  classical
  rw [SimpleGraph.isIndepSet_iff, SimpleGraph.isIndepSet_iff, Finset.disjoint_left]
  constructor
  · intro h
    refine ⟨fun a ha b hb hab hadj ↦ h (by simp [Finset.mem_coe.mp ha])
      (by simp [Finset.mem_coe.mp hb]) hab hadj, ?_⟩
    intro w hw hwc
    rw [SimpleGraph.mem_closedNeighborFinset] at hwc
    rcases hwc with rfl | hvw
    · exact hv hw
    · exact h (by simp) (by simp [hw]) (G.ne_of_adj hvw) hvw
  · rintro ⟨hS, hdisj⟩ a ha b hb hab hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact hab rfl
    · exact hdisj hb ((SimpleGraph.mem_closedNeighborFinset G a b).mpr (Or.inr hadj))
    · exact hdisj ha ((SimpleGraph.mem_closedNeighborFinset G b a).mpr (Or.inr hadj.symm))
    · exact hS ha hb hab hadj

/-- Vertex-deletion recurrence for $\sigma_0(G - A)$ at any vertex $v \notin A$. -/
theorem sigma_zero_deleteVerts_eq_add (A : Finset V) {v : V} (hvA : v ∉ A) :
    sigma (deleteVerts G A) 0 =
      sigma (deleteVerts G (insert v A)) 0 +
        sigma (deleteVerts G (A ∪ G.closedNeighborFinset v)) 0 := by
  classical
  rw [sigma_deleteVerts_eq, sigma_deleteVerts_eq, sigma_deleteVerts_eq]
  let F := (nearlyIndepSets G 0).filter (fun S ↦ Disjoint S A)
  have hpart : F.card = (F.filter (fun S ↦ v ∉ S)).card + (F.filter (fun S ↦ v ∈ S)).card := by
    have hunion : F.filter (fun S ↦ v ∉ S) ∪ F.filter (fun S ↦ v ∈ S) = F := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (F.filter (fun S ↦ v ∉ S)) (F.filter (fun S ↦ v ∈ S)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  change F.card = _
  rw [hpart]
  congr 1
  · congr 1
    ext S
    simp only [F, Finset.mem_filter, Finset.disjoint_insert_right]
    tauto
  · refine Finset.card_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_
    · intro S hS
      simp only [F, Finset.mem_filter, mem_nearlyIndepSets, isNearlyIndepSet_zero_iff] at hS ⊢
      have hins : insert v (S.erase v) = S := Finset.insert_erase hS.2
      have hsub : G.IsIndepSet ((insert v (S.erase v) : Finset V) : Set V) := by
        rw [hins]; exact hS.1.1
      obtain ⟨hInd, hdisjN⟩ := (isIndepSet_insert_iff G (Finset.notMem_erase v S)).mp hsub
      refine ⟨hInd, Finset.disjoint_union_right.mpr
        ⟨Disjoint.mono_left (Finset.erase_subset v S) hS.1.2, hdisjN⟩⟩
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [F, Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h]
    · intro T hT
      simp only [Finset.mem_filter, mem_nearlyIndepSets, isNearlyIndepSet_zero_iff,
        Finset.disjoint_union_right] at hT
      have hvT : v ∉ T := fun h ↦ Finset.disjoint_left.mp hT.2.2 h (by simp)
      refine ⟨insert v T, ?_, Finset.erase_insert hvT⟩
      simp only [F, Finset.mem_filter, mem_nearlyIndepSets, isNearlyIndepSet_zero_iff]
      refine ⟨⟨(isIndepSet_insert_iff G hvT).mpr ⟨hT.1, hT.2.2⟩,
        Finset.disjoint_insert_left.mpr ⟨hvA, hT.2.1⟩⟩, Finset.mem_insert_self v T⟩

/-- Classical vertex-deletion recurrence $\sigma_0(G) = \sigma_0(G - v) + \sigma_0(G - N[v])$. -/
theorem sigma_zero_eq_delete_vertex (v : V) :
    sigma G 0 =
      sigma (deleteVerts G {v}) 0 + sigma (deleteVerts G (G.closedNeighborFinset v)) 0 := by
  have h := sigma_zero_deleteVerts_eq_add G ∅ (Finset.notMem_empty v)
  rw [sigma_iso (deleteVertsEmptyIso G) 0, Finset.empty_union] at h
  exact h

/-- Vertex-deletion recurrence for $S_0(G)$:
$S_0(G) = S_0(G - v) + S_0(G - N[v]) + \sigma_0(G - N[v])$. -/
theorem sizeSum_zero_eq_delete_vertex (v : V) :
    sizeSum G 0 =
      sizeSum (deleteVerts G {v}) 0 + sizeSum (deleteVerts G (G.closedNeighborFinset v)) 0 +
        sigma (deleteVerts G (G.closedNeighborFinset v)) 0 := by
  classical
  rw [sizeSum_def, sizeSum_deleteVerts_eq, sizeSum_deleteVerts_eq, sigma_deleteVerts_eq]
  rw [← Finset.sum_filter_add_sum_filter_not (nearlyIndepSets G 0) (fun S ↦ v ∉ S)]
  have hleft :
      ∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ v ∉ S), S.card =
        ∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ Disjoint S {v}), S.card := by
    congr 1
    ext S
    simp
  have hright :
      ∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ ¬ v ∉ S), S.card =
        (∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (G.closedNeighborFinset v)),
          S.card) +
          ((nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (G.closedNeighborFinset v))).card := by
    have hsum :
        (∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (G.closedNeighborFinset v)),
          S.card) +
          ((nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (G.closedNeighborFinset v))).card =
        ∑ S ∈ (nearlyIndepSets G 0).filter (fun S ↦ Disjoint S (G.closedNeighborFinset v)),
          (S.card + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum]
    refine Finset.sum_bij (fun S _ ↦ S.erase v) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, mem_nearlyIndepSets, isNearlyIndepSet_zero_iff,
        not_not] at hS ⊢
      have hins : insert v (S.erase v) = S := Finset.insert_erase hS.2
      have hsub : G.IsIndepSet ((insert v (S.erase v) : Finset V) : Set V) := by
        rw [hins]; exact hS.1
      exact (isIndepSet_insert_iff G (Finset.notMem_erase v S)).mp hsub
    · intro S₁ hS₁ S₂ hS₂ h
      simp only [Finset.mem_filter, not_not] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, h]
    · intro T hT
      simp only [Finset.mem_filter, mem_nearlyIndepSets, isNearlyIndepSet_zero_iff] at hT
      have hvT : v ∉ T := fun h ↦ Finset.disjoint_left.mp hT.2 h (by simp)
      refine ⟨insert v T, ?_, Finset.erase_insert hvT⟩
      simp only [Finset.mem_filter, mem_nearlyIndepSets, isNearlyIndepSet_zero_iff, not_not]
      exact ⟨(isIndepSet_insert_iff G hvT).mpr hT, Finset.mem_insert_self v T⟩
    · intro S hS
      simp only [Finset.mem_filter, not_not] at hS
      have hcard := Finset.card_erase_add_one hS.2
      omega
  rw [hleft, hright, add_assoc]

end ZeroVertexDeletion

end Papers.arxiv_2510_23670
