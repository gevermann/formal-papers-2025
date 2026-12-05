module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_21433.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card

/-!
# Spanning-Tree and Minimal-Steiner-Tree Bounds (Sections 2 and 3)

This module proves the structural tree-counting bounds from Sections 2 and 3 of Mallek and
Simonov, *Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes*
(`arXiv:2505.21433`):

- **Claim `clm:spann-stein`** (`main.tex:261-267`): `σ(G, S) ≤ g · τ(G)` for any finite connected
  graph `G` and nonempty terminal sets `S₁, …, S_g`.
- **Section 3.1.1** (`main.tex:336-340`): For any finite connected `n`-vertex, `m`-edge graph `G`,
  every feedback edge set has cardinality at least `m - n + 1` (achieved by deleting the complement
  of any spanning tree), and if `G` admits a feedback edge set of size at most `k` then
  `τ(G) ≤ (n - 1 + k).choose k`.
- **Section 3.1.2** (`main.tex:342-354`): If every simple cycle of a finite connected graph `G`
  has length at most `k`, then `τ(G) ≤ k ^ |cycleEdgeSets G|`.
- **Section 3.2** (`main.tex:361-381`): If a terminal set `S` is contained in an induced connected
  subgraph `H` attached to the rest of `G` by at most one bridge edge, every minimal `S`-Steiner
  tree of `G` lies inside `H`, so `minimalSteinerTreeCount G S ≤ spanningTreeCount H.coe`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section MinimalSteinerExtension

variable {V : Type*}

/-- Every vertex on a non-nil walk in `T.spanningCoe` lies in `T.verts`. -/
private lemma mem_verts_of_mem_support_spanningCoe {G : SimpleGraph V} {T : G.Subgraph}
    {u v : V} {p : T.spanningCoe.Walk u v} (hne : ¬p.Nil) :
    ∀ w ∈ p.support, w ∈ T.verts := by
  induction p with
  | nil => exact (hne Walk.Nil.nil).elim
  | @cons a b c hab q ih =>
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact T.edge_vert hab
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hw'
        exact hw' ▸ T.edge_vert hab.symm
      | cons hbc r =>
        exact ih (fun h ↦ by cases h) w hw'

/-- Lifting a walk in `T.spanningCoe` whose support lies in `T.verts` to a walk in `T.coe`. -/
private def liftWalkToCoe {G : SimpleGraph V} {T : G.Subgraph} :
    ∀ {u v : V}, T.spanningCoe.Walk u v → ∀ (hu : u ∈ T.verts) (hv : v ∈ T.verts),
      T.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _ => .nil
  | a, _, .cons (v := b) hab q, ha, hv =>
    let hb : b ∈ T.verts := T.edge_vert hab.symm
    let hadj : T.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    .cons hadj (liftWalkToCoe q hb hv)

private lemma liftWalkToCoe_map {G : SimpleGraph V} {T : G.Subgraph}
    {u v : V} (p : T.spanningCoe.Walk u v) (hu : u ∈ T.verts) (hv : v ∈ T.verts) :
    (liftWalkToCoe p hu hv).map
      (⟨Subtype.val, fun h ↦ h⟩ : T.coe →g T.spanningCoe) = p := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    change Walk.cons hab
      ((liftWalkToCoe q (T.edge_vert hab.symm) hv).map ⟨Subtype.val, fun h ↦ h⟩) =
      Walk.cons hab q
    rw [ih (T.edge_vert hab.symm) hv]

/-- The spanning graph `T.spanningCoe` of a tree subgraph `T` is acyclic. -/
private lemma isAcyclic_spanningCoe_of_isTree {G : SimpleGraph V} {T : G.Subgraph}
    (hT : T.coe.IsTree) : T.spanningCoe.IsAcyclic := by
  intro v c hc
  have hne : ¬c.Nil := fun h ↦ hc.ne_nil (by cases h; rfl)
  have hmem : ∀ w ∈ c.support, w ∈ T.verts := mem_verts_of_mem_support_spanningCoe hne
  have hv : v ∈ T.verts := hmem v c.start_mem_support
  let c' : T.coe.Walk ⟨v, hv⟩ ⟨v, hv⟩ := liftWalkToCoe c hv hv
  let hom : T.coe →g T.spanningCoe := ⟨Subtype.val, fun h ↦ h⟩
  have hmap : c'.map hom = c := liftWalkToCoe_map c hv hv
  have hcyc : c'.IsCycle := by
    rw [Walk.isCycle_def] at hc ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def] at hc ⊢
      have hedges : c.edges = c'.edges.map (Sym2.map hom) := by
        rw [← hmap, Walk.edges_map]
      rw [hedges] at hc
      exact List.Nodup.of_map _ hc.1
    · intro hnil
      apply hc.2.1
      rw [← hmap, hnil, Walk.map_nil]
    · have hsupp : c.support.tail = c'.support.tail.map hom := by
        rw [← hmap, Walk.support_map, List.map_tail]
      rw [hsupp] at hc
      exact List.Nodup.of_map _ hc.2.2
  exact hT.isAcyclic c' hcyc

/-- If `T` is a finite minimal `S`-Steiner tree and `u, w` are adjacent in `T.coe`, then deleting
the bridge `s(u, w)` from `T.coe` leaves a terminal vertex of `S` in the connected component of
`u`. -/
private lemma exists_terminal_in_bridge_side [Finite V] {G : SimpleGraph V} {S : Finset V}
    {T : G.Subgraph} (hT : IsMinimalSteinerTree G S T) {u w : T.verts} (huw : T.coe.Adj u w) :
    ∃ s : T.verts, (s : V) ∈ S ∧ (T.coe.deleteEdges {s(u, w)}).Reachable u s := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype T.verts := Fintype.ofFinite T.verts
  let H : SimpleGraph T.verts := T.coe.deleteEdges {s(u, w)}
  let C : H.ConnectedComponent := H.connectedComponentMk u
  have hHacyc : H.IsAcyclic := hT.isSteinerTree.isTree.isAcyclic.anti (deleteEdges_le _)
  have hCtree : C.toSimpleGraph.IsTree := hHacyc.isTree_connectedComponent C
  have : Fintype C.supp := Fintype.ofFinite C.supp
  have hnot_uw : ¬H.Reachable u w :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hT.isSteinerTree.isTree.isAcyclic) huw)
  by_cases hnt : Nontrivial C.supp
  · obtain ⟨a, b, hab, ha_deg, hb_deg⟩ := hCtree.exists_ne_and_degree_eq_one
    have hex : ∃ z : C.supp, (z : T.verts) ≠ u ∧ C.toSimpleGraph.degree z = 1 := by
      by_cases hau : (a : T.verts) = u
      · refine ⟨b, ?_, hb_deg⟩
        intro hbu
        exact hab (Subtype.ext (hau.trans hbu.symm))
      · exact ⟨a, hau, ha_deg⟩
    obtain ⟨z, hzu, hz_deg⟩ := hex
    have hzw : (z : T.verts) ≠ w := by
      intro hEq
      have hzC : H.Reachable u z.1 := (ConnectedComponent.exact z.2).symm
      rw [hEq] at hzC
      exact hnot_uw hzC
    have hdeg_T : T.coe.degree (z : T.verts) = 1 := by
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj] at hz_deg ⊢
      obtain ⟨y, hzy, huniq⟩ := hz_deg
      refine ⟨y.1, (deleteEdges_le _ hzy), fun x hzx ↦ ?_⟩
      have hzxH : H.Adj z.1 x := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hzx, ?_⟩
        intro hmem
        have hEq : s(z.1, x) = s(u, w) := Set.mem_singleton_iff.mp hmem
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hzu h1
        · exact hzw h1
      have hxC : x ∈ C.supp := by
        have hzC : H.Reachable z.1 u := ConnectedComponent.exact z.2
        exact ConnectedComponent.sound (hzxH.symm.reachable.trans hzC)
      have hxy : (⟨x, hxC⟩ : C.supp) = y := huniq ⟨x, hxC⟩ hzxH
      exact congrArg Subtype.val hxy
    refine ⟨z.1, hT.mem_of_degree_eq_one z.1 hdeg_T, ?_⟩
    exact (ConnectedComponent.exact z.2).symm
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hdeg_u : T.coe.degree u = 1 := by
      rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
      refine ⟨w, huw, fun x hux ↦ ?_⟩
      by_contra hxw
      have huxH : H.Adj u x := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hux, ?_⟩
        intro hmem
        have hEq : s(u, x) = s(u, w) := Set.mem_singleton_iff.mp hmem
        rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hxw h2
        · exact huw.ne h1
      have hxC : x ∈ C.supp := ConnectedComponent.sound huxH.symm.reachable
      have huC : u ∈ C.supp := rfl
      have hxu : (⟨x, hxC⟩ : C.supp) = ⟨u, huC⟩ := Subsingleton.elim _ _
      exact hux.ne (congrArg Subtype.val hxu).symm
    exact ⟨u, hT.mem_of_degree_eq_one u hdeg_u, Reachable.refl u⟩

/-- In a finite minimal `S`-Steiner tree `T` contained in a spanning tree `F`, every edge of `T`
belongs to the unique `F`-path connecting some pair of terminals in `S`. -/
private lemma mem_unique_path_edges_of_mem_minimal_steiner [Finite V] {G F : SimpleGraph V}
    {S : Finset V} {T : G.Subgraph} (hT : IsMinimalSteinerTree G S T)
    (hTF : T.spanningCoe ≤ F) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    ∃ s₁ ∈ S, ∃ s₂ ∈ S, ∃ p : F.Walk s₁ s₂, p.IsPath ∧ e ∈ p.edges := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have huv : T.Adj u v := he
    have hu : u ∈ T.verts := T.edge_vert huv
    have hv : v ∈ T.verts := T.edge_vert huv.symm
    have huv' : T.coe.Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    obtain ⟨s₁, hs₁, hreach₁⟩ := exists_terminal_in_bridge_side hT huv'
    obtain ⟨s₂, hs₂, hreach₂⟩ := exists_terminal_in_bridge_side hT huv'.symm
    obtain ⟨p₁, hp₁⟩ := hreach₁.exists_isPath
    obtain ⟨p₂, hp₂⟩ := hreach₂.exists_isPath
    have hnot : ¬(T.coe.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      have hbr := (isAcyclic_iff_forall_adj_isBridge.mp hT.isSteinerTree.isTree.isAcyclic) huv'
      exact isBridge_iff.mp hbr
    have hdisj : ∀ z ∈ p₁.support, z ∉ p₂.support := by
      intro z hz₁ hz₂
      have hr1 : (T.coe.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)}).Reachable ⟨u, hu⟩ z :=
        (p₁.takeUntil z hz₁).reachable
      have hr2 : (T.coe.deleteEdges {s(⟨v, hv⟩, ⟨u, hu⟩)}).Reachable ⟨v, hv⟩ z :=
        (p₂.takeUntil z hz₂).reachable
      rw [Sym2.eq_swap] at hr2
      exact hnot (hr1.trans hr2.symm)
    let p₁T : T.coe.Walk s₁ ⟨u, hu⟩ := (p₁.mapLe (deleteEdges_le _)).reverse
    let p₂T : T.coe.Walk ⟨v, hv⟩ s₂ := p₂.mapLe (deleteEdges_le _)
    have hp₁T : p₁T.IsPath := (hp₁.mapLe (deleteEdges_le _)).reverse
    have hp₂T : p₂T.IsPath := hp₂.mapLe (deleteEdges_le _)
    let qT : T.coe.Walk s₁ s₂ := p₁T.append (Walk.cons huv' p₂T)
    have hqT_path : qT.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
      have hnd1 : p₁T.support.Nodup := hp₁T.support_nodup
      have hnd2 : p₂T.support.Nodup := hp₂T.support_nodup
      rw [List.nodup_append]
      refine ⟨hnd1, hnd2, ?_⟩
      intro x hx₁ y hy₂ hxy
      subst hxy
      have hx₁' : x ∈ p₁.support := by simpa [p₁T] using hx₁
      have hx₂' : x ∈ p₂.support := by simpa [p₂T] using hy₂
      exact hdisj x hx₁' hx₂'
    let homF : T.coe →g F :=
      ⟨Subtype.val, fun h ↦ hTF h⟩
    have hinj : Function.Injective homF := Subtype.val_injective
    refine ⟨s₁.1, hs₁, s₂.1, hs₂, qT.map homF, hqT_path.map hinj, ?_⟩
    rw [Walk.edges_map, List.mem_map]
    refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
    simp [qT, Walk.edges_append]

/-- Two finite minimal `S`-Steiner trees contained in the same spanning tree `F` must be equal. -/
private lemma eq_of_isMinimalSteinerTree_le_tree [Finite V] {G F : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) {T₁ T₂ : G.Subgraph} (h₁ : IsMinimalSteinerTree G S T₁)
    (h₂ : IsMinimalSteinerTree G S T₂) (hF : F.IsTree) (h₁F : T₁.spanningCoe ≤ F)
    (h₂F : T₂.spanningCoe ≤ F) : T₁ = T₂ := by
  have hsub : ∀ {A B : G.Subgraph}, IsMinimalSteinerTree G S A → IsMinimalSteinerTree G S B →
      A.spanningCoe ≤ F → B.spanningCoe ≤ F → A.edgeSet ⊆ B.edgeSet := by
    intro A B hA hB hAF hBF e he
    obtain ⟨s₁, hs₁, s₂, hs₂, pF, hpF, hep⟩ :=
      mem_unique_path_edges_of_mem_minimal_steiner hA hAF he
    have hs₁B : s₁ ∈ B.verts := hB.isSteinerTree.subset_verts hs₁
    have hs₂B : s₂ ∈ B.verts := hB.isSteinerTree.subset_verts hs₂
    obtain ⟨pB, hpB⟩ := hB.isSteinerTree.isTree.connected.exists_isPath ⟨s₁, hs₁B⟩ ⟨s₂, hs₂B⟩
    let homB : B.coe →g F := ⟨Subtype.val, fun h ↦ hBF h⟩
    have hpB_map : (pB.map homB).IsPath := hpB.map Subtype.val_injective
    have heq : pB.map homB = pF :=
      congrArg Subtype.val
        ((hF.isAcyclic.subsingleton_path s₁ s₂).elim ⟨pB.map homB, hpB_map⟩ ⟨pF, hpF⟩)
    rw [← heq, Walk.edges_map, List.mem_map] at hep
    obtain ⟨e', he', rfl⟩ := hep
    induction e' using Sym2.ind with
    | _ x y =>
      exact pB.adj_of_mem_edges he'
  have hedges : T₁.edgeSet = T₂.edgeSet :=
    Set.Subset.antisymm (hsub h₁ h₂ h₁F h₂F) (hsub h₂ h₁ h₂F h₁F)
  have hverts_eq : ∀ {A : G.Subgraph}, IsMinimalSteinerTree G S A →
      A.verts = (S : Set V) ∪ {v : V | ∃ e ∈ A.edgeSet, v ∈ e} := by
    intro A hA
    ext v
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hv
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · right
        obtain ⟨s, hs⟩ := hS
        have hsA : s ∈ A.verts := hA.isSteinerTree.subset_verts hs
        have hvs : (⟨v, hv⟩ : A.verts) ≠ ⟨s, hsA⟩ := by
          intro h
          have hvEq : v = s := congrArg Subtype.val h
          exact hvS (hvEq ▸ hs)
        obtain ⟨p⟩ := hA.isSteinerTree.isTree.connected ⟨v, hv⟩ ⟨s, hsA⟩
        cases p with
        | nil => exact (hvs rfl).elim
        | @cons _ w _ hvw _ =>
          exact ⟨s(v, w.1), hvw, Sym2.mem_mk_left v w.1⟩
    · rintro (hvS | ⟨e, he, hve⟩)
      · exact hA.isSteinerTree.subset_verts hvS
      · induction e using Sym2.ind with
        | _ x y =>
          rcases Sym2.mem_iff.mp hve with rfl | rfl
          · exact A.edge_vert he
          · exact A.edge_vert he.symm
  have hverts : T₁.verts = T₂.verts := by
    rw [hverts_eq h₁, hverts_eq h₂, hedges]
  ext v w
  · simp only [hverts]
  · exact Set.ext_iff.mp hedges s(v, w)

/-- For a finite connected graph `G` and a nonempty terminal set `S`, the number of minimal
`S`-Steiner trees in `G` is at most the number `τ(G)` of spanning trees of `G`. -/
theorem minimalSteinerTreeCount_le_spanningTreeCount [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    minimalSteinerTreeCount G S ≤ spanningTreeCount G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hex : ∀ T : {T : G.Subgraph // IsMinimalSteinerTree G S T},
      ∃ F : {F : SimpleGraph V // G.IsSpanningTree F}, T.1.spanningCoe ≤ F.1 := by
    intro ⟨T, hT⟩
    obtain ⟨F, hTF, hFG, hFtree⟩ :=
      hG.exists_isTree_le_of_le_of_isAcyclic T.spanningCoe_le
        (isAcyclic_spanningCoe_of_isTree hT.isSteinerTree.isTree)
    exact ⟨⟨F, hFG, hFtree⟩, hTF⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ hfeq
    have h₁F : T₁.spanningCoe ≤ (f ⟨T₁, h₁⟩).1 := hf ⟨T₁, h₁⟩
    have h₂F : T₂.spanningCoe ≤ (f ⟨T₁, h₁⟩).1 := hfeq ▸ hf ⟨T₂, h₂⟩
    exact Subtype.ext (eq_of_isMinimalSteinerTree_le_tree hS h₁ h₂ (f ⟨T₁, h₁⟩).2.2 h₁F h₂F)
  rw [minimalSteinerTreeCount_eq_natCard, spanningTreeCount_eq_natCard]
  exact Nat.card_le_card_of_injective f hinj

/-- **Claim `clm:spann-stein`** (`main.tex:261-267`): In a finite connected graph `G = (V, E)` with
nonempty terminal sets `S₁, …, S_g`, the total number of minimal Steiner trees satisfies
`σ(G, S) ≤ g · τ(G)`. -/
theorem sigma_le_mul_spanningTreeCount [Finite V] {g : ℕ} {G : SimpleGraph V}
    (hG : G.Connected) {S : Fin g → Finset V} (hS : ∀ i, (S i).Nonempty) :
    sigma G S ≤ g * spanningTreeCount G := by
  rw [sigma_eq_sum]
  calc ∑ i : Fin g, minimalSteinerTreeCount G (S i)
      ≤ ∑ _i : Fin g, spanningTreeCount G :=
        Finset.sum_le_sum fun i _ ↦ minimalSteinerTreeCount_le_spanningTreeCount hG (hS i)
    _ = g * spanningTreeCount G := by
        simp [Finset.sum_const, Finset.card_univ]

end MinimalSteinerExtension

section FeedbackEdgeSetBound

variable {V : Type*}

/-- Monotonicity of `(m + a).choose a` in `a`. -/
private lemma choose_add_mono {m a b : ℕ} (hab : a ≤ b) :
    (m + a).choose a ≤ (m + b).choose b := by
  induction hab with
  | refl => exact le_rfl
  | @step k hle ih =>
    calc (m + a).choose a ≤ (m + k).choose k := ih
      _ ≤ (m + k).choose k + (m + k).choose (k + 1) := Nat.le_add_right _ _
      _ = (m + (k + 1)).choose (k + 1) := by
          rw [← Nat.add_assoc, Nat.choose_succ_succ]

/-- A set of edges `F ⊆ G.edgeSet` is a feedback edge set of `G` if deleting `F` leaves an
acyclic graph (`main.tex:338`). -/
def IsFeedbackEdgeSet (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic

/-- Characterization of `IsFeedbackEdgeSet`. -/
theorem isFeedbackEdgeSet_iff (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsFeedbackEdgeSet G F ↔ F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic := Iff.rfl

/-- For a finite connected `n`-vertex, `m`-edge graph `G`, every feedback edge set `F` has size
at least `m - n + 1` (`main.tex:338`). -/
theorem card_edgeFinset_sub_le_of_isFeedbackEdgeSet [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) {F : Finset (Sym2 V)}
    (hF : IsFeedbackEdgeSet G (F : Set (Sym2 V))) :
    G.edgeFinset.card + 1 - Fintype.card V ≤ F.card := by
  classical
  have hacyc := hF.2.ncard_edgeSet_add_card_connectedComponent
  have hcomp_pos : 1 ≤ Nat.card (G.deleteEdges (F : Set (Sym2 V))).ConnectedComponent :=
    Nat.card_pos_iff.mpr ⟨⟨(G.deleteEdges _).connectedComponentMk hG.nonempty.some⟩,
      Finite.of_surjective _ (Quot.mk_surjective)⟩
  have hdiff : (G.deleteEdges (F : Set (Sym2 V))).edgeSet.ncard + (F : Set (Sym2 V)).ncard =
      G.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_sdiff_add_ncard_of_subset hF.1 (Set.toFinite _)
  have hFcard : (F : Set (Sym2 V)).ncard = F.card := Set.ncard_coe_finset F
  have hGcard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  have hVcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  omega

/-- Every finite connected `n`-vertex, `m`-edge graph `G` admits a feedback edge set of size
exactly `m - n + 1` (the complement of any spanning tree, `main.tex:338`). -/
theorem exists_isFeedbackEdgeSet_card_eq [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) :
    ∃ F : Finset (Sym2 V), IsFeedbackEdgeSet G (F : Set (Sym2 V)) ∧
      F.card = G.edgeFinset.card + 1 - Fintype.card V := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  let F : Finset (Sym2 V) := G.edgeFinset \ T.edgeFinset
  have hsub : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1
  · have hdel : G.deleteEdges (F : Set (Sym2 V)) = T := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, F, Finset.mem_sdiff,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨hGuv, hnot⟩
        by_contra hTuv
        exact hnot ⟨hGuv, hTuv⟩
      · intro hTuv
        exact ⟨hTG hTuv, fun h ↦ h.2 hTuv⟩
    rw [hdel]
    exact hT.isAcyclic
  · have hTcard := hT.card_edgeFinset
    have hFcard : F.card = G.edgeFinset.card - T.edgeFinset.card :=
      Finset.card_sdiff_of_subset hsub
    have hle : T.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
    omega

/-- **Section 3.1.1** (`main.tex:336-340`): If a finite connected `n`-vertex graph `G` admits a
feedback edge set of size at most `k`, then its number of spanning trees satisfies
`τ(G) ≤ (n - 1 + k).choose k`. -/
theorem spanningTreeCount_le_choose_of_feedbackEdgeSet [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {F : Finset (Sym2 V)} (hF : IsFeedbackEdgeSet G (F : Set (Sym2 V)))
    {k : ℕ} (hk : F.card ≤ k) :
    spanningTreeCount G ≤ (Fintype.card V - 1 + k).choose k := by
  classical
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
  let toEdges : {T : SimpleGraph V // G.IsSpanningTree T} →
      (G.edgeFinset.powersetCard (Fintype.card V - 1)) := fun ⟨T, hT⟩ ↦
    ⟨T.edgeFinset, Finset.mem_powersetCard.mpr ⟨by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hT.1 he, by
      have hcard := hT.2.card_edgeFinset
      omega⟩⟩
  have hinj : Function.Injective toEdges := by
    intro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ heq
    have hedges : T₁.edgeSet = T₂.edgeSet := by
      have hfin : T₁.edgeFinset = T₂.edgeFinset := congrArg Subtype.val heq
      rw [← SimpleGraph.coe_edgeFinset T₁, ← SimpleGraph.coe_edgeFinset T₂, hfin]
    exact Subtype.ext (SimpleGraph.edgeSet_inj.mp hedges)
  have hle : spanningTreeCount G ≤ (G.edgeFinset.powersetCard (Fintype.card V - 1)).card := by
    rw [spanningTreeCount_eq_natCard, ← Fintype.card_coe]
    exact (Nat.card_le_card_of_injective toEdges hinj).trans (by rw [Nat.card_eq_fintype_card])
  rw [Finset.card_powersetCard] at hle
  have hmin := card_edgeFinset_sub_le_of_isFeedbackEdgeSet hG hF
  obtain ⟨T₀, hT₀G, hT₀⟩ := hG.exists_isTree_le
  have hedge_ge : Fintype.card V - 1 ≤ G.edgeFinset.card := by
    have hT₀card := hT₀.card_edgeFinset
    have hsub : T₀.edgeFinset ⊆ G.edgeFinset := fun e he ↦
      SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.edgeSet_mono hT₀G (SimpleGraph.mem_edgeFinset.mp he))
    have := Finset.card_le_card hsub
    omega
  let d := G.edgeFinset.card + 1 - Fintype.card V
  have hedge : G.edgeFinset.card = Fintype.card V - 1 + d := by omega
  have hdk : d ≤ k := hmin.trans hk
  rw [hedge, Nat.choose_symm_add] at hle
  exact hle.trans (choose_add_mono hdk)

end FeedbackEdgeSetBound

section ShortCyclesBound

variable {V : Type*}

/-- The set of edge sets (as finite sets of edges) of simple cycles in `G`. -/
def cycleEdgeSets (G : SimpleGraph V) : Set (Finset (Sym2 V)) := by
  classical
  exact {E : Finset (Sym2 V) | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ E = c.edges.toFinset}

/-- Membership characterization for `cycleEdgeSets`. -/
theorem mem_cycleEdgeSets_iff [DecidableEq V] (G : SimpleGraph V) (E : Finset (Sym2 V)) :
    E ∈ cycleEdgeSets G ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ E = c.edges.toFinset := by
  unfold cycleEdgeSets
  simp only [Set.mem_ofPred_eq, Finset.ext_iff, List.mem_toFinset]

/-- Lifting a walk in `G` whose edges all lie in `T` to a walk in `T`. -/
private def liftWalkSubgraph {G T : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), (∀ e ∈ p.edges, e ∈ T.edgeSet) →
      {q : T.Walk u v // q.edges = p.edges ∧ q.support = p.support}
  | _, _, .nil, _ => ⟨.nil, rfl, rfl⟩
  | _, _, .cons hab p, hsub =>
    let habT : T.Adj _ _ := hsub s(_, _) (by simp)
    let ⟨q, hqe, hqs⟩ := liftWalkSubgraph p (fun e he ↦ hsub e (by simp [he]))
    ⟨.cons habT q, by simp [hqe], by simp [hqs]⟩

/-- **Section 3.1.2** (`main.tex:342-354`): In a finite graph `G`, if every simple cycle has at
most `k` edges, then the number of spanning trees satisfies
`τ(G) ≤ k ^ (cycleEdgeSets G).ncard`. -/
theorem spanningTreeCount_le_pow_of_short_cycles [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hk : ∀ E ∈ cycleEdgeSets G, E.card ≤ k) :
    spanningTreeCount G ≤ k ^ (cycleEdgeSets G).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hhit : ∀ (T : {T : SimpleGraph V // G.IsSpanningTree T}) (C : cycleEdgeSets G),
      ∃ e : C.1, e.1 ∈ G.edgeFinset \ T.1.edgeFinset := by
    intro ⟨T, hT⟩ ⟨E, u, c, hc, hE⟩
    by_contra hall
    push Not at hall
    have hsub : ∀ e ∈ c.edges, e ∈ T.edgeSet := by
      intro e he
      have heE : e ∈ E := by rw [hE, List.mem_toFinset]; exact he
      have heG : e ∈ G.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        exact c.edges_subset_edgeSet he
      have hnot := hall ⟨e, heE⟩
      rw [Finset.mem_sdiff, not_and_or, not_not] at hnot
      rcases hnot with h1 | h2
      · exact (h1 heG).elim
      · exact SimpleGraph.mem_edgeFinset.mp h2
    obtain ⟨c', hc'e, hc's⟩ := liftWalkSubgraph (T := T) c hsub
    have hc' : c'.IsCycle := by
      rw [Walk.isCycle_def] at hc ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [Walk.isTrail_def] at hc ⊢; rw [hc'e]; exact hc.1
      · intro hnil
        apply hc.2.1
        have hlen : c.support.length = 1 := by
          rw [← hc's, hnil]; rfl
        cases c with
        | nil => rfl
        | cons _ _ => simp at hlen
      · rw [hc's]; exact hc.2.2
    exact hT.2.isAcyclic c' hc'
  choose φ hφ using hhit
  have hsurj : ∀ (T : {T : SimpleGraph V // G.IsSpanningTree T}) (e : Sym2 V),
      e ∈ G.edgeFinset \ T.1.edgeFinset → ∃ C : cycleEdgeSets G, (φ T C).1 = e := by
    intro ⟨T, hT⟩ e he
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huvG : G.Adj u v := he.1
      have huvT : ¬T.Adj u v := he.2
      obtain ⟨p, hp⟩ := hT.2.connected.exists_isPath v u
      let pG : G.Walk v u := p.mapLe hT.1
      let cyc : G.Walk u u := Walk.cons huvG pG
      have hcyc : cyc.IsCycle := by
        have hpG : pG.IsPath := hp.mapLe hT.1
        have hnotedge : s(u, v) ∉ pG.edges := by
          intro hmem
          have hmem' : s(u, v) ∈ p.edges := by simpa [pG] using hmem
          exact huvT (p.adj_of_mem_edges hmem')
        rw [Walk.isCycle_def]
        refine ⟨?_, by simp [cyc], ?_⟩
        · rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
          exact ⟨hnotedge, hpG.isTrail.edges_nodup⟩
        · simpa [cyc, Walk.support_cons] using hpG.support_nodup
      let C : cycleEdgeSets G := ⟨cyc.edges.toFinset, u, cyc, hcyc, rfl⟩
      refine ⟨C, ?_⟩
      have hmemC : (φ ⟨T, hT⟩ C).1 ∈ cyc.edges := List.mem_toFinset.mp (φ ⟨T, hT⟩ C).2
      have hnotT : (φ ⟨T, hT⟩ C).1 ∉ T.edgeFinset := (Finset.mem_sdiff.mp (hφ ⟨T, hT⟩ C)).2
      simp only [cyc, Walk.edges_cons, List.mem_cons] at hmemC
      rcases hmemC with hEq | hInP
      · exact hEq
      · exfalso
        have hInP' : (φ ⟨T, hT⟩ C).1 ∈ p.edges := by simpa [pG] using hInP
        exact hnotT (SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet hInP'))
  have hinj : Function.Injective φ := by
    intro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ hEq
    have hsdiff : G.edgeFinset \ T₁.edgeFinset = G.edgeFinset \ T₂.edgeFinset := by
      ext e
      constructor
      · intro he
        obtain ⟨C, hC⟩ := hsurj ⟨T₁, h₁⟩ e he
        rw [← hC, hEq]
        exact hφ ⟨T₂, h₂⟩ C
      · intro he
        obtain ⟨C, hC⟩ := hsurj ⟨T₂, h₂⟩ e he
        rw [← hC, ← hEq]
        exact hφ ⟨T₁, h₁⟩ C
    have hedges : T₁.edgeSet = T₂.edgeSet := by
      ext e
      constructor
      · intro he
        have heG : e ∈ G.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono h₁.1 he)
        by_contra he₂
        have : e ∈ G.edgeFinset \ T₂.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨heG, by rwa [SimpleGraph.mem_edgeFinset]⟩
        rw [← hsdiff, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at this
        exact this.2 (SimpleGraph.mem_edgeFinset.mpr he)
      · intro he
        have heG : e ∈ G.edgeFinset :=
          SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono h₂.1 he)
        by_contra he₁
        have : e ∈ G.edgeFinset \ T₁.edgeFinset :=
          Finset.mem_sdiff.mpr ⟨heG, by rwa [SimpleGraph.mem_edgeFinset]⟩
        rw [hsdiff, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset] at this
        exact this.2 (SimpleGraph.mem_edgeFinset.mpr he)
    exact Subtype.ext (SimpleGraph.edgeSet_inj.mp hedges)
  have : Fintype (cycleEdgeSets G) := Fintype.ofFinite (cycleEdgeSets G)
  have hcard : spanningTreeCount G ≤ ∏ C : cycleEdgeSets G, C.1.card := by
    rw [spanningTreeCount_eq_natCard]
    calc Nat.card {T : SimpleGraph V // G.IsSpanningTree T}
        ≤ Nat.card (∀ C : cycleEdgeSets G, C.1) := Nat.card_le_card_of_injective φ hinj
      _ = Fintype.card (∀ C : cycleEdgeSets G, C.1) := Nat.card_eq_fintype_card
      _ = ∏ C : cycleEdgeSets G, C.1.card := by
          rw [Fintype.card_pi]
          congr 1
          ext C
          exact Fintype.card_coe C.1
  calc spanningTreeCount G
      ≤ ∏ C : cycleEdgeSets G, C.1.card := hcard
    _ ≤ ∏ _C : cycleEdgeSets G, k :=
        Finset.prod_le_prod (fun C _ ↦ hk C.1 C.2)
    _ = k ^ (cycleEdgeSets G).ncard := by
        rw [Finset.prod_const, Finset.card_univ, Set.ncard_eq_toFinset_card']
        congr 1
        exact (Set.toFinset_card (cycleEdgeSets G)).symm

end ShortCyclesBound

section BridgeSubgraphBound

variable {V : Type*}

/-- The boundary edge set of a vertex set `U` in `G`: edges of `G` with one endpoint in `U` and
one endpoint outside `U`. -/
def boundaryEdges (G : SimpleGraph V) (U : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ U, ∃ v ∉ U, e = s(u, v)}

/-- Membership characterization for `boundaryEdges`. -/
theorem mem_boundaryEdges_iff (G : SimpleGraph V) (U : Set V) (e : Sym2 V) :
    e ∈ boundaryEdges G U ↔ e ∈ G.edgeSet ∧ ∃ u ∈ U, ∃ v ∉ U, e = s(u, v) := Iff.rfl

/-- **Section 3.2** (`main.tex:361-381`): If a nonempty terminal set `S` lies inside an induced
subgraph `H` connected to the rest of `G` by at most one boundary edge, then every minimal
`S`-Steiner tree of `G` is contained in `H`. -/
theorem minimalSteinerTree_le_of_bridge_subgraph [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) {H : G.Subgraph} (hHind : H.IsInduced) (hSH : (S : Set V) ⊆ H.verts)
    (hbridge : (boundaryEdges G H.verts).ncard ≤ 1) {T : G.Subgraph}
    (hT : IsMinimalSteinerTree G S T) : T ≤ H := by
  classical
  have hverts : T.verts ⊆ H.verts := by
    intro v hv
    by_contra hvH
    obtain ⟨s, hs⟩ := hS
    have hsT : s ∈ T.verts := hT.isSteinerTree.subset_verts hs
    have hsH : s ∈ H.verts := hSH hs
    obtain ⟨p⟩ := hT.isSteinerTree.isTree.connected ⟨s, hsT⟩ ⟨v, hv⟩
    let U : Set T.verts := {x : T.verts | (x : V) ∈ H.verts}
    obtain ⟨d, _, hdu, hdw⟩ := p.exists_boundary_dart U hsH hvH
    have hd_adj : T.coe.Adj d.fst d.snd := d.adj
    have he₁ : s(d.fst.1, d.snd.1) ∈ boundaryEdges G H.verts :=
      ⟨T.adj_sub hd_adj, d.fst.1, hdu, d.snd.1, hdw, rfl⟩
    obtain ⟨s', hs'S, hreach⟩ := exists_terminal_in_bridge_side hT hd_adj.symm
    obtain ⟨q⟩ := hreach
    have hs'H : s'.1 ∈ H.verts := hSH hs'S
    let U' : Set T.verts := {x : T.verts | (x : V) ∉ H.verts}
    obtain ⟨d', _, hd'a, hd'b⟩ := q.exists_boundary_dart U' hdw (by simp [U', hs'H])
    have hd'bH : d'.snd.1 ∈ H.verts := by simpa [U'] using hd'b
    have hd'_adj : (T.coe.deleteEdges {s(d.snd, d.fst)}).Adj d'.fst d'.snd := d'.adj
    have hd'_T : T.coe.Adj d'.fst d'.snd := hd'_adj.1
    have hd'_ne : s(d'.fst, d'.snd) ≠ s(d.snd, d.fst) := by
      simpa using hd'_adj.2
    have he₂ : s(d'.snd.1, d'.fst.1) ∈ boundaryEdges G H.verts :=
      ⟨T.adj_sub hd'_T.symm, d'.snd.1, hd'bH, d'.fst.1, hd'a, rfl⟩
    have hne_edge : s(d'.snd.1, d'.fst.1) ≠ s(d.fst.1, d.snd.1) := by
      intro heq
      apply hd'_ne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : d'.snd = d.fst := Subtype.ext h1
        have h2' : d'.fst = d.snd := Subtype.ext h2
        rw [h1', h2']
      · have h1' : d'.snd = d.snd := Subtype.ext h1
        have h2' : d'.fst = d.fst := Subtype.ext h2
        rw [h1', h2', Sym2.eq_swap]
    have hsub : ({s(d.fst.1, d.snd.1), s(d'.snd.1, d'.fst.1)} : Set (Sym2 V)) ⊆
        boundaryEdges G H.verts := by
      intro x hx
      rcases hx with rfl | rfl
      · exact he₁
      · exact he₂
    have h2 : 2 ≤ (boundaryEdges G H.verts).ncard := by
      calc 2 = ({s(d.fst.1, d.snd.1), s(d'.snd.1, d'.fst.1)} : Set (Sym2 V)).ncard :=
            (Set.ncard_pair hne_edge.symm).symm
        _ ≤ (boundaryEdges G H.verts).ncard := Set.ncard_le_ncard hsub
    omega
  refine ⟨hverts, fun x y hxy ↦ ?_⟩
  exact hHind (hverts (T.edge_vert hxy)) (hverts (T.edge_vert hxy.symm)) (T.adj_sub hxy)

/-- **Section 3.2 Corollary** (`main.tex:361-381`): Under the bridge-attached subgraph condition,
the number of minimal `S`-Steiner trees in `G` is at most the spanning-tree count `τ(H)` of the
induced subgraph `H.coe`, regardless of `τ(G)`. -/
theorem minimalSteinerTreeCount_le_spanningTreeCount_of_bridge_subgraph [Finite V]
    {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty) {H : G.Subgraph}
    (hHind : H.IsInduced) (hHconn : H.coe.Connected) (hSH : (S : Set V) ⊆ H.verts)
    (hbridge : (boundaryEdges G H.verts).ncard ≤ 1) :
    minimalSteinerTreeCount G S ≤ spanningTreeCount H.coe := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype H.verts := Fintype.ofFinite H.verts
  let S_H : Finset H.verts := Finset.univ.filter fun v : H.verts ↦ (v : V) ∈ S
  have hS_H_ne : S_H.Nonempty := by
    obtain ⟨s, hs⟩ := hS
    exact ⟨⟨s, hSH hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  let toH : {T : G.Subgraph // IsMinimalSteinerTree G S T} →
      {T' : H.coe.Subgraph // IsMinimalSteinerTree H.coe S_H T'} := fun ⟨T, hT⟩ ↦ by
    have hTH : T ≤ H := minimalSteinerTree_le_of_bridge_subgraph hS hHind hSH hbridge hT
    let T' : H.coe.Subgraph :=
      { verts := {v : H.verts | (v : V) ∈ T.verts}
        Adj := fun u v ↦ T.Adj u.1 v.1
        adj_sub := fun h ↦ hTH.2 h
        edge_vert := fun h ↦ T.edge_vert h
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    let hiso : T'.coe ≃g T.coe :=
      { toFun := fun v ↦ ⟨v.1.1, v.2⟩
        invFun := fun v ↦ ⟨⟨v.1, hTH.1 v.2⟩, v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨T', (isMinimalSteinerTree_iff H.coe S_H T').mpr ⟨(isSteinerTree_iff H.coe S_H T').mpr
      ⟨hiso.isTree_iff.mpr hT.isSteinerTree.isTree, ?_⟩, ?_⟩⟩
    · intro v hv
      have hvS : (v : V) ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
      exact hT.isSteinerTree.subset_verts hvS
    · intro v _ hdeg
      have hdeg' : T.coe.degree ⟨v.1.1, v.2⟩ = 1 := by
        have hd := hiso.degree_eq v
        change T.coe.degree ⟨v.1.1, v.2⟩ = T'.coe.degree v at hd
        omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hT.mem_of_degree_eq_one ⟨v.1.1, v.2⟩ hdeg'⟩
  have hinj : Function.Injective toH := by
    intro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ heq
    have h₁H : T₁ ≤ H := minimalSteinerTree_le_of_bridge_subgraph hS hHind hSH hbridge h₁
    have h₂H : T₂ ≤ H := minimalSteinerTree_le_of_bridge_subgraph hS hHind hSH hbridge h₂
    have hv : T₁.verts = T₂.verts := by
      ext x
      constructor
      · intro hx
        have hxH : x ∈ H.verts := h₁H.1 hx
        have hmem : (⟨x, hxH⟩ : H.verts) ∈ (toH ⟨T₁, h₁⟩).1.verts := hx
        rw [heq] at hmem
        exact hmem
      · intro hx
        have hxH : x ∈ H.verts := h₂H.1 hx
        have hmem : (⟨x, hxH⟩ : H.verts) ∈ (toH ⟨T₂, h₂⟩).1.verts := hx
        rw [← heq] at hmem
        exact hmem
    have ha : ∀ x y, T₁.Adj x y ↔ T₂.Adj x y := by
      intro x y
      constructor
      · intro hxy
        have hxH : x ∈ H.verts := h₁H.1 (T₁.edge_vert hxy)
        have hyH : y ∈ H.verts := h₁H.1 (T₁.edge_vert hxy.symm)
        have hadj : (toH ⟨T₁, h₁⟩).1.Adj ⟨x, hxH⟩ ⟨y, hyH⟩ := hxy
        rw [heq] at hadj
        exact hadj
      · intro hxy
        have hxH : x ∈ H.verts := h₂H.1 (T₂.edge_vert hxy)
        have hyH : y ∈ H.verts := h₂H.1 (T₂.edge_vert hxy.symm)
        have hadj : (toH ⟨T₂, h₂⟩).1.Adj ⟨x, hxH⟩ ⟨y, hyH⟩ := hxy
        rw [← heq] at hadj
        exact hadj
    exact Subtype.ext (Subgraph.ext hv (funext₂ fun x y ↦ propext (ha x y)))
  calc minimalSteinerTreeCount G S
      = Nat.card {T : G.Subgraph // IsMinimalSteinerTree G S T} :=
        minimalSteinerTreeCount_eq_natCard G S
    _ ≤ Nat.card {T' : H.coe.Subgraph // IsMinimalSteinerTree H.coe S_H T'} :=
        Nat.card_le_card_of_injective toH hinj
    _ = minimalSteinerTreeCount H.coe S_H :=
        (minimalSteinerTreeCount_eq_natCard H.coe S_H).symm
    _ ≤ spanningTreeCount H.coe :=
        minimalSteinerTreeCount_le_spanningTreeCount hHconn hS_H_ne

end BridgeSubgraphBound

end Papers.arxiv_2505_21433
