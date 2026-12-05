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
import Papers.arxiv_2505_21433.LinearProgram
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Lemma `lem:ILP` Disproof, Sharp Repair, and `IP-Steiner` Exactness (Section 4.1)

This module formalizes the cut-characterization results of Section 4.1 of Mallek and Simonov,
*Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes*
(`arXiv:2505.21433`, `main.tex:389-449`):

- **Lemma `lem:ILP` literal counterexample** (`lem_ILP_literal_counterexample`,
  `main.tex:414-417`): The literal wording equating "all spanning trees over `G_{S_i}` are cut
  at least `r_i - 1` times" with "`S_i` lies in at least `r_i` components" is false on the
  `4`-vertex path `P₄` (`0 - 1 - 2 - 3`) with `S = {0, 2, 3}`, `r = 3`, and
  `C = {s(0, 1), s(1, 2)}`.
- **Lemma `lem:ILP` sharp repair** (`lem_ILP_repaired_iff`, `main.tex:414-444`): Replacing
  spanning trees of `G_{S_i}` by `S_i`-Steiner trees (or minimal `S_i`-Steiner trees) in
  `G_{S_i}`, or equivalently by spanning trees of the terminal clique `K_{S_i}`, yields an exact
  characterization of `r_i ≤ terminalComponentCount G C S_i`.
- **Exactness of `IP-Steiner`** (`isIPSteinerFeasible_iff_isFeasibleCut`, `main.tex:389-394`):
  `IsIPSteinerFeasible I C ↔ IsFeasibleCut I C`.
- **Steiner-Multicut (`r = 2`) equivalence**
  (`two_le_terminalComponentCount_iff_all_minimal_steiner_cut`): `2 ≤ terminalComponentCount G C S`
  holds if and only if `C` intersects every minimal `S`-Steiner tree in `G`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section LemmaILPAndIPSteiner

variable {V : Type*}

/-- Every Steiner tree `T` in a graph `H` satisfies `|T.edgeSet ∩ C| ≥ k - 1` whenever `S`
intersects at least `k` connected components of `H.deleteEdges C`. -/
private lemma steinerTree_cut_edges_ge [Finite V] {H : SimpleGraph V} {S : Finset V}
    {C : Set (Sym2 V)} {T : H.Subgraph} (hT : IsSteinerTree H S T) :
    terminalComponentCount H C S - 1 ≤ (T.edgeSet ∩ C).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype T.verts := Fintype.ofFinite T.verts
  let CT : Set (Sym2 T.verts) := {e ∈ T.coe.edgeSet | Sym2.map Subtype.val e ∈ C}
  let F : SimpleGraph T.verts := T.coe.deleteEdges CT
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  have hF_acyc : F.IsAcyclic := hT.isTree.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have hF_eq : F.edgeSet.ncard + Nat.card F.ConnectedComponent = Nat.card T.verts :=
    hF_acyc.ncard_edgeSet_add_card_connectedComponent
  have hT_eq : T.coe.edgeSet.ncard + 1 = Nat.card T.verts := hT.isTree.ncard_edgeSet_add_one
  have hCT_sub : CT ⊆ T.coe.edgeSet := fun _ h ↦ h.1
  have hdiff : F.edgeSet.ncard + CT.ncard = T.coe.edgeSet.ncard := by
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.ncard_sdiff_add_ncard_of_subset hCT_sub (Set.toFinite _)
  have hCT_eq : CT.ncard = (T.edgeSet ∩ C).ncard := by
    have himg : Sym2.map Subtype.val '' CT = T.edgeSet ∩ C := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_image, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_edgeSet, CT,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨e', ⟨he', heC⟩, heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : T.Adj a.1 b.1 := he'
            change s(a.1, b.1) = s(x, y) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hab, heC⟩
            · exact ⟨hab.symm, by change s(a.1, b.1) ∈ C at heC; rwa [Sym2.eq_swap] at heC⟩
        · rintro ⟨hxy, heC⟩
          exact ⟨s(⟨x, T.edge_vert hxy⟩, ⟨y, T.edge_vert hxy.symm⟩), ⟨hxy, heC⟩, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  have hcomp_ge : terminalComponentCount H C S ≤ Nat.card F.ConnectedComponent := by
    let hom : F →g H.deleteEdges C :=
      { toFun := Subtype.val
        map_rel' := by
          intro a b hab
          rw [SimpleGraph.deleteEdges_adj] at hab ⊢
          refine ⟨T.adj_sub hab.1, ?_⟩
          intro hC
          exact hab.2 ⟨hab.1, hC⟩ }
    let f : F.ConnectedComponent → (H.deleteEdges C).ConnectedComponent :=
      ConnectedComponent.map hom
    have hsub : S.image (H.deleteEdges C).connectedComponentMk ⊆
        (Finset.univ : Finset F.ConnectedComponent).image f := by
      intro comp hcomp
      obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hcomp
      refine Finset.mem_image.mpr ⟨F.connectedComponentMk ⟨s, hT.subset_verts hsS⟩,
        Finset.mem_univ _, rfl⟩
    rw [terminalComponentCount_eq_card_image]
    calc (S.image (H.deleteEdges C).connectedComponentMk).card
        ≤ ((Finset.univ : Finset F.ConnectedComponent).image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset F.ConnectedComponent).card := Finset.card_image_le
      _ = Nat.card F.ConnectedComponent := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  omega

/-- Every finite `S`-Steiner tree contains a minimal `S`-Steiner tree (obtained by iteratively
pruning non-terminal leaves). -/
theorem exists_minimalSteinerTree_le [Finite V] {G : SimpleGraph V} {S : Finset V}
    (hS : S.Nonempty) {T : G.Subgraph} (hT : IsSteinerTree G S T) :
    ∃ T' : G.Subgraph, T' ≤ T ∧ IsMinimalSteinerTree G S T' := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices h : ∀ n : ℕ, ∀ T : G.Subgraph,
      IsSteinerTree G S T → T.verts.ncard = n →
      ∃ T' : G.Subgraph, T' ≤ T ∧ IsMinimalSteinerTree G S T' from
    h T.verts.ncard T hT rfl
  intro n
  induction n with
  | zero =>
    intro T hT hn
    exfalso
    obtain ⟨s, hs⟩ := hS
    have hpos : 0 < T.verts.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨s, hT.subset_verts hs⟩
    omega
  | succ m ih =>
    intro T hT hn
    have : Fintype T.verts := Fintype.ofFinite T.verts
    by_cases hmin : ∀ v : T.verts, T.coe.degree v = 1 → (v : V) ∈ S
    · exact ⟨T, le_rfl, (isMinimalSteinerTree_iff G S T).mpr
        ⟨hT, fun v _ hdeg ↦ hmin v (by convert hdeg)⟩⟩
    · push Not at hmin
      obtain ⟨v, hvdeg, hvS⟩ := hmin
      let T₁ : G.Subgraph := T.deleteVerts {v.1}
      have hT₁_le : T₁ ≤ T := SimpleGraph.Subgraph.deleteVerts_le
      have hT₁_verts : T₁.verts = T.verts \ {v.1} := rfl
      have hT₁_sub : (S : Set V) ⊆ T₁.verts := by
        intro s hs
        refine ⟨hT.subset_verts hs, ?_⟩
        intro hsv
        exact hvS (hsv ▸ hs)
      have hiso : T₁.coe ≃g T.coe.induce ({v}ᶜ : Set T.verts) :=
        { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
          invFun := fun x ↦ ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by
            intro a b
            change T.Adj a.1 b.1 ↔ T₁.Adj a.1 b.1
            simp only [T₁, SimpleGraph.Subgraph.deleteVerts_adj]
            exact ⟨fun h ↦ ⟨a.2.1, a.2.2, b.2.1, b.2.2, h⟩, fun h ↦ h.2.2.2.2⟩ }
      have hT₁_conn : T₁.coe.Connected :=
        hiso.connected_iff.mpr (hT.isTree.connected.induce_compl_singleton_of_degree_eq_one hvdeg)
      have hT₁_tree : T₁.coe.IsTree :=
        ⟨hT₁_conn, hiso.isAcyclic_iff.mpr (hT.isTree.isAcyclic.induce _)⟩
      have hcard₁ : T₁.verts.ncard = m := by
        rw [hT₁_verts, Set.ncard_sdiff_singleton_of_mem v.2]
        omega
      obtain ⟨T', hT'le, hT'min⟩ :=
        ih T₁ ((isSteinerTree_iff G S T₁).mpr ⟨hT₁_tree, hT₁_sub⟩) hcard₁
      exact ⟨T', hT'le.trans hT₁_le, hT'min⟩

/-- Constructing an `S`-Steiner tree in `cliqueGraph G S` whose cut edges are at most
`terminalComponentCount G C S - 1`. -/
private lemma exists_steinerTree_in_cliqueGraph_cut_le [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : S.Nonempty) {C : Set (Sym2 V)} :
    ∃ T : (cliqueGraph G S).Subgraph,
      IsSteinerTree (cliqueGraph G S) S T ∧
      (T.edgeSet ∩ (C ∪ ((cliqueGraph G S).edgeSet \ G.edgeSet))).ncard ≤
        terminalComponentCount G C S - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G' : SimpleGraph V := G.deleteEdges C
  let active : Finset G'.ConnectedComponent := S.image G'.connectedComponentMk
  have hact_card : active.card = terminalComponentCount G C S :=
    (terminalComponentCount_eq_card_image G C S).symm
  have hact_ne : active.Nonempty := hS.image _
  let U : Set V := {v : V | G'.connectedComponentMk v ∈ active}
  have hS_sub_U : (S : Set V) ⊆ U := fun s hs ↦ Finset.mem_image_of_mem _ hs
  have hex_span : ∀ c : active, ∃ F : SimpleGraph c.1.supp, F ≤ c.1.toSimpleGraph ∧ F.IsTree :=
    fun c ↦ c.1.connected_toSimpleGraph.exists_isTree_le
  choose F hF_le hF_tree using hex_span
  have hex_rep : ∀ c : active, ∃ s : U, (s : V) ∈ S ∧ G'.connectedComponentMk s.1 = c.1 := by
    intro c
    obtain ⟨s, hsS, hsc⟩ := Finset.mem_image.mp c.2
    exact ⟨⟨s, hS_sub_U hsS⟩, hsS, hsc⟩
  choose rep hrepS hrepC using hex_rep
  let blk : U → active := fun u ↦ ⟨G'.connectedComponentMk u.1, u.2⟩
  let c₀ : active := ⟨hact_ne.choose, hact_ne.choose_spec⟩
  let toBlk (c : active) : c.1.supp ≃ {u : U // blk u = c} :=
    { toFun := fun x ↦
        ⟨⟨x.1, by
            change G'.connectedComponentMk x.1 ∈ active
            have hx : G'.connectedComponentMk x.1 = c.1 := x.2
            rw [hx]; exact c.2⟩,
          Subtype.ext x.2⟩
      invFun := fun y ↦ ⟨y.1.1, congrArg Subtype.val y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let Uc : ∀ c : active, SimpleGraph {u : U // blk u = c} := fun c ↦
    (F c).map (toBlk c).toEmbedding
  have hUc_tree : ∀ c : active, (Uc c).IsTree := fun c ↦
    (SimpleGraph.Iso.map (toBlk c) (F c)).isTree_iff.mp (hF_tree c)
  let rep' : ∀ c : active, {u : U // blk u = c} := fun c ↦ ⟨rep c, Subtype.ext (hrepC c)⟩
  obtain ⟨M, hM_tree, hM_sum⟩ := exists_merged_tree_on_partition blk c₀ Uc hUc_tree rep'
  let CS : Set (Sym2 V) := C ∪ ((cliqueGraph G S).edgeSet \ G.edgeSet)
  have hM_sub : ∀ {a b : U}, M.Adj a b → (cliqueGraph G S).Adj a.1 b.1 := by
    intro a b hab
    let ind : Sym2 U → ℝ := fun e ↦ if e = s(a, b) then 1 else 0
    have hlhs : ∑ᶠ e ∈ M.edgeSet, ind e = 1 := by
      rw [← M.coe_edgeFinset, finsum_mem_coe_finset]
      have hmem : s(a, b) ∈ M.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      rw [Finset.sum_eq_single s(a, b)]
      · simp [ind]
      · intro e _ hne; simp [ind, hne]
      · intro hnot; exact (hnot hmem).elim
    have hrhs := hM_sum ind
    rw [hlhs] at hrhs
    by_cases hstar : ∃ c ∈ Finset.univ.erase c₀, s((rep' c₀).1, (rep' c).1) = s(a, b)
    · obtain ⟨c, hc, heq⟩ := hstar
      have hne : (rep' c₀).1.1 ≠ (rep' c).1.1 := by
        intro h
        have hc0 := hrepC c₀
        have hcc := hrepC c
        rw [h] at hc0
        exact (Finset.mem_erase.mp hc).1 (Subtype.ext (hcc.symm.trans hc0))
      rw [cliqueGraph_adj_iff]
      right
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact ⟨hrepS c₀, hrepS c, hne⟩
      · rw [← h1, ← h2]; exact ⟨hrepS c, hrepS c₀, hne.symm⟩
    · have hstar0 : ∑ c ∈ Finset.univ.erase c₀, ind s((rep' c₀).1, (rep' c).1) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        have hne : s((rep' c₀).1, (rep' c).1) ≠ s(a, b) := fun h ↦ hstar ⟨c, hc, h⟩
        simp [ind, hne]
      rw [hstar0, add_zero] at hrhs
      have hpos : ∃ c : active, ∑ᶠ e ∈ (Uc c).edgeSet, ind (Sym2.map Subtype.val e) ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ c : active, ∑ᶠ e ∈ (Uc c).edgeSet, ind (Sym2.map Subtype.val e) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ hall c
        linarith
      obtain ⟨c, hc⟩ := hpos
      rw [← (Uc c).coe_edgeFinset, finsum_mem_coe_finset] at hc
      obtain ⟨e', he', hind⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have heq : Sym2.map Subtype.val e' = s(a, b) := by
        by_contra hne
        exact hind (by simp [ind, hne])
      rw [SimpleGraph.mem_edgeFinset] at he'
      induction e' using Sym2.ind with
      | _ x y =>
        change s(x.1, y.1) = s(a, b) at heq
        have hxy : (Uc c).Adj x y := he'
        obtain ⟨_, x₀, y₀, hFxy, hx, hy⟩ := hxy
        have hG'adj : G'.Adj x₀.1 y₀.1 := hF_le c hFxy
        have hGadj : G.Adj x₀.1 y₀.1 := (SimpleGraph.deleteEdges_le _) hG'adj
        have hxval : x.1.1 = x₀.1 := by rw [← hx]; rfl
        have hyval : y.1.1 = y₀.1 := by rw [← hy]; rfl
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have ha' : a.1 = x₀.1 := by rw [← h1, hxval]
          have hb' : b.1 = y₀.1 := by rw [← h2, hyval]
          rw [ha', hb']
          exact le_cliqueGraph G S hGadj
        · have ha' : a.1 = y₀.1 := by rw [← h2, hyval]
          have hb' : b.1 = x₀.1 := by rw [← h1, hxval]
          rw [ha', hb']
          exact le_cliqueGraph G S hGadj.symm
  let T : (cliqueGraph G S).Subgraph :=
    { verts := U
      Adj := fun x y ↦ ∃ (hx : x ∈ U) (hy : y ∈ U), M.Adj ⟨x, hx⟩ ⟨y, hy⟩
      adj_sub := fun ⟨_, _, h⟩ ↦ hM_sub h
      edge_vert := fun ⟨hx, _, _⟩ ↦ hx
      symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩ }
  have hiso : M ≃g T.coe :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        simp only [Subgraph.coe_adj, T]
        exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.2, b.2, h⟩⟩ }
  have hT_steiner : IsSteinerTree (cliqueGraph G S) S T :=
    (isSteinerTree_iff _ _ _).mpr ⟨hiso.isTree_iff.mp hM_tree, hS_sub_U⟩
  refine ⟨T, hT_steiner, ?_⟩
  let indCS : Sym2 U → ℝ := fun e ↦ if Sym2.map Subtype.val e ∈ CS then 1 else 0
  have hsum_CS := hM_sum indCS
  have hblock_zero : ∀ c : active,
      ∑ᶠ e ∈ (Uc c).edgeSet, indCS (Sym2.map Subtype.val e) = 0 := by
    intro c
    rw [← (Uc c).coe_edgeFinset, finsum_mem_coe_finset]
    apply Finset.sum_eq_zero
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : (Uc c).Adj x y := he
      obtain ⟨_, x₀, y₀, hFxy, hx, hy⟩ := hxy
      have hG'adj : G'.Adj x₀.1 y₀.1 := hF_le c hFxy
      have hnotC : s(x₀.1, y₀.1) ∉ C := (SimpleGraph.deleteEdges_adj.mp hG'adj).2
      have hGadj : s(x₀.1, y₀.1) ∈ G.edgeSet := (SimpleGraph.deleteEdges_adj.mp hG'adj).1
      have hnotCS : s(x₀.1, y₀.1) ∉ CS := by
        rintro (h1 | ⟨_, h2⟩)
        · exact hnotC h1
        · exact h2 hGadj
      have hxval : x.1.1 = x₀.1 := by rw [← hx]; rfl
      have hyval : y.1.1 = y₀.1 := by rw [← hy]; rfl
      change (if s(x.1.1, y.1.1) ∈ CS then (1 : ℝ) else 0) = 0
      rw [hxval, hyval]
      simp [hnotCS]
  have hlhs_eq : ∑ᶠ e ∈ M.edgeSet, indCS e = ((T.edgeSet ∩ CS).ncard : ℝ) := by
    rw [← M.coe_edgeFinset, finsum_mem_coe_finset]
    have hmap_eq : (T.edgeSet ∩ CS).toFinset =
        (M.edgeFinset.filter fun e ↦ Sym2.map Subtype.val e ∈ CS).image (Sym2.map Subtype.val) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_toFinset, Set.mem_inter_iff, SimpleGraph.Subgraph.mem_edgeSet,
          Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨⟨hx, hy, hxy⟩, hCS⟩
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ⟨hxy, hCS⟩, rfl⟩
        · rintro ⟨e', ⟨he', hCS⟩, heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            have hab : M.Adj a b := he'
            change s(a.1, b.1) = s(x, y) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨a.2, b.2, hab⟩, hCS⟩
            · exact ⟨⟨b.2, a.2, hab.symm⟩,
                by change s(a.1, b.1) ∈ CS at hCS; rwa [Sym2.eq_swap] at hCS⟩
    rw [Set.ncard_eq_toFinset_card', hmap_eq,
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hstar_le :
      ∑ c ∈ Finset.univ.erase c₀, indCS s((rep' c₀).1, (rep' c).1) ≤
        ((active.card - 1 : ℕ) : ℝ) := by
    calc ∑ c ∈ Finset.univ.erase c₀, indCS s((rep' c₀).1, (rep' c).1)
        ≤ ∑ _c ∈ Finset.univ.erase c₀, (1 : ℝ) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          dsimp only [indCS]
          split_ifs <;> norm_num
      _ = ((active.card - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
            Fintype.card_coe, nsmul_eq_mul, mul_one]
  simp_rw [hblock_zero, Finset.sum_const_zero, zero_add] at hsum_CS
  rw [hlhs_eq] at hsum_CS
  have hle_r : ((T.edgeSet ∩ CS).ncard : ℝ) ≤ ((active.card - 1 : ℕ) : ℝ) :=
    hsum_CS.le.trans hstar_le
  rw [← hact_card]
  exact_mod_cast hle_r

/-- Equal-graph invariance of `terminalComponentCount`. -/
private lemma terminalComponentCount_congr_deleteEdges {G₁ G₂ : SimpleGraph V}
    {C₁ C₂ : Set (Sym2 V)} (h : G₁.deleteEdges C₁ = G₂.deleteEdges C₂) (S : Finset V) :
    terminalComponentCount G₁ C₁ S = terminalComponentCount G₂ C₂ S := by
  classical
  rw [terminalComponentCount_eq_card_image, terminalComponentCount_eq_card_image]
  let f : (G₁.deleteEdges C₁).ConnectedComponent ≃ (G₂.deleteEdges C₂).ConnectedComponent :=
    { toFun := ConnectedComponent.map (SimpleGraph.Hom.ofLE h.le)
      invFun := ConnectedComponent.map (SimpleGraph.Hom.ofLE h.symm.le)
      left_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with
        | _ v => rfl
      right_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with
        | _ v => rfl }
  have himg : S.image (G₂.deleteEdges C₂).connectedComponentMk =
      (S.image (G₁.deleteEdges C₁).connectedComponentMk).image f := by
    rw [Finset.image_image]
    rfl
  rw [himg, Finset.card_image_of_injective _ f.injective]

/-- **Lemma `lem:ILP` (Sharp Repair)** (`main.tex:414-444`): For a finite graph `G`, nonempty
terminal set `S`, requirement `r`, and cut `C` (with added `0`-cost clique edges included in
`C_S = C ∪ (E(G_S) \ E(G))`), the following are equivalent:
1. `r ≤ terminalComponentCount G C S`,
2. every `S`-Steiner tree in `cliqueGraph G S` has at least `r - 1` edges in `C_S`,
3. every minimal `S`-Steiner tree in `cliqueGraph G S` has at least `r - 1` edges in `C_S`,
4. every spanning tree of the terminal clique on `S` has `cutMetric G C`-length at least
   `r - 1`. -/
theorem lem_ILP_repaired_iff [Finite V] {G : SimpleGraph V} {S : Finset V} (hS : S.Nonempty)
    (r : ℕ) {C : Set (Sym2 V)} :
    let CS : Set (Sym2 V) := C ∪ ((cliqueGraph G S).edgeSet \ G.edgeSet)
    (r ≤ terminalComponentCount G C S ↔
      ∀ T : (cliqueGraph G S).Subgraph, IsSteinerTree (cliqueGraph G S) S T →
        r - 1 ≤ (T.edgeSet ∩ CS).ncard) ∧
    (r ≤ terminalComponentCount G C S ↔
      ∀ T : (cliqueGraph G S).Subgraph, IsMinimalSteinerTree (cliqueGraph G S) S T →
        r - 1 ≤ (T.edgeSet ∩ CS).ncard) ∧
    (r ≤ terminalComponentCount G C S ↔
      ∀ T : SimpleGraph S, T.IsTree →
        ((r - 1 : ℕ) : ℝ) ≤
          ∑ᶠ e ∈ T.edgeSet, sym2Dist (cutMetric G C) (Sym2.map Subtype.val e)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro CS
  have hdel_eq : (cliqueGraph G S).deleteEdges CS = G.deleteEdges C := by
    ext u v
    simp only [SimpleGraph.deleteEdges_adj, Set.mem_union, Set.mem_sdiff, SimpleGraph.mem_edgeSet,
      CS]
    constructor
    · rintro ⟨hcliq, hnot⟩
      refine ⟨?_, fun hCuv ↦ hnot (Or.inl hCuv)⟩
      by_contra hnotG
      exact hnot (Or.inr ⟨hcliq, hnotG⟩)
    · rintro ⟨hG, hnotC⟩
      refine ⟨le_cliqueGraph G S hG, ?_⟩
      rintro (h1 | ⟨_, h2⟩)
      · exact hnotC h1
      · exact h2 hG
  have hcount_eq : terminalComponentCount (cliqueGraph G S) CS S =
      terminalComponentCount G C S :=
    terminalComponentCount_congr_deleteEdges hdel_eq S
  have h12 : r ≤ terminalComponentCount G C S →
      ∀ T : (cliqueGraph G S).Subgraph, IsSteinerTree (cliqueGraph G S) S T →
        r - 1 ≤ (T.edgeSet ∩ CS).ncard := by
    intro hr T hT
    have hge := steinerTree_cut_edges_ge (H := cliqueGraph G S) (C := CS) hT
    rw [hcount_eq] at hge
    omega
  have h23 :
      (∀ T : (cliqueGraph G S).Subgraph, IsSteinerTree (cliqueGraph G S) S T →
        r - 1 ≤ (T.edgeSet ∩ CS).ncard) →
      (∀ T : (cliqueGraph G S).Subgraph, IsMinimalSteinerTree (cliqueGraph G S) S T →
        r - 1 ≤ (T.edgeSet ∩ CS).ncard) :=
    fun h T hT ↦ h T hT.isSteinerTree
  have h31 :
      (∀ T : (cliqueGraph G S).Subgraph, IsMinimalSteinerTree (cliqueGraph G S) S T →
        r - 1 ≤ (T.edgeSet ∩ CS).ncard) →
      r ≤ terminalComponentCount G C S := by
    intro h
    obtain ⟨T, hT, hTle⟩ := exists_steinerTree_in_cliqueGraph_cut_le (G := G) (C := C) hS
    obtain ⟨T', hT'le, hT'min⟩ := exists_minimalSteinerTree_le hS hT
    have hge := h T' hT'min
    have hsub : T'.edgeSet ∩ CS ⊆ T.edgeSet ∩ CS :=
      Set.inter_subset_inter_left CS (SimpleGraph.Subgraph.edgeSet_mono hT'le)
    have hle : (T'.edgeSet ∩ CS).ncard ≤ (T.edgeSet ∩ CS).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have hTle' : (T.edgeSet ∩ CS).ncard ≤ terminalComponentCount G C S - 1 := hTle
    have hpos := terminalComponentCount_pos G C hS
    omega
  have h14 : r ≤ terminalComponentCount G C S ↔
      ∀ T : SimpleGraph S, T.IsTree →
        ((r - 1 : ℕ) : ℝ) ≤
          ∑ᶠ e ∈ T.edgeSet, sym2Dist (cutMetric G C) (Sym2.map Subtype.val e) := by
    have hmet := cutMetric_isBoundedSemiMetric G C
    constructor
    · intro hr T hT
      let Ccut : Set (Sym2 S) :=
        {e ∈ T.edgeSet | sym2Dist (cutMetric G C) (Sym2.map Subtype.val e) = 1}
      let F : SimpleGraph S := T.deleteEdges Ccut
      have : Fintype F.ConnectedComponent := Fintype.ofFinite _
      have hF_acyc : F.IsAcyclic := hT.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
      have hF_eq := hF_acyc.ncard_edgeSet_add_card_connectedComponent
      have hT_eq := hT.ncard_edgeSet_add_one
      have hdiff : F.edgeSet.ncard + Ccut.ncard = T.edgeSet.ncard := by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact Set.ncard_sdiff_add_ncard_of_subset (fun _ h ↦ h.1) (Set.toFinite _)
      have hcomp_le : terminalComponentCount G C S ≤ Nat.card F.ConnectedComponent := by
        have hstep : ∀ {x y : S}, F.Adj x y →
            (G.deleteEdges C).connectedComponentMk x.1 =
              (G.deleteEdges C).connectedComponentMk y.1 := by
          intro x y hxy
          rw [SimpleGraph.deleteEdges_adj] at hxy
          have hne1 : sym2Dist (cutMetric G C) (Sym2.map Subtype.val s(x, y)) ≠ 1 :=
            fun h1 ↦ hxy.2 ⟨hxy.1, h1⟩
          change sym2Dist (cutMetric G C) s(x.1, y.1) ≠ 1 at hne1
          rw [hmet.sym2Dist_mk] at hne1
          by_contra hneq
          have hnotr : ¬(G.deleteEdges C).Reachable x.1 y.1 :=
            fun hr ↦ hneq (ConnectedComponent.sound hr)
          exact hne1 (cutMetric_eq_one_of_not_reachable hnotr)
        let f : F.ConnectedComponent → (G.deleteEdges C).ConnectedComponent :=
          Quot.lift (fun s : S ↦ (G.deleteEdges C).connectedComponentMk s.1)
            (fun a b hr ↦ by
              obtain ⟨p⟩ := hr
              induction p with
              | nil => rfl
              | @cons x y z hxy _ ih => exact (hstep hxy).trans ih)
        have hsub : S.image (G.deleteEdges C).connectedComponentMk ⊆
            (Finset.univ : Finset F.ConnectedComponent).image f := by
          intro comp hcomp
          obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hcomp
          exact Finset.mem_image.mpr ⟨F.connectedComponentMk ⟨s, hsS⟩, Finset.mem_univ _, rfl⟩
        rw [terminalComponentCount_eq_card_image]
        calc (S.image (G.deleteEdges C).connectedComponentMk).card
            ≤ ((Finset.univ : Finset F.ConnectedComponent).image f).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset F.ConnectedComponent).card := Finset.card_image_le
          _ = Nat.card F.ConnectedComponent := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
      have hsum_eq :
          ∑ᶠ e ∈ T.edgeSet, sym2Dist (cutMetric G C) (Sym2.map Subtype.val e) =
            (Ccut.ncard : ℝ) := by
        rw [← T.coe_edgeFinset, finsum_mem_coe_finset, Set.ncard_eq_toFinset_card']
        have hpart :
            ∑ e ∈ T.edgeFinset, sym2Dist (cutMetric G C) (Sym2.map Subtype.val e) =
              ∑ e ∈ T.edgeFinset, if e ∈ Ccut.toFinset then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro e he
          have heT : e ∈ T.edgeSet := SimpleGraph.mem_edgeFinset.mp he
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Set.mem_toFinset, Ccut, Set.mem_ofPred_eq, heT, true_and]
            change sym2Dist (cutMetric G C) s(a.1, b.1) =
              if sym2Dist (cutMetric G C) s(a.1, b.1) = 1 then 1 else 0
            rw [hmet.sym2Dist_mk]
            by_cases hreach : (G.deleteEdges C).Reachable a.1 b.1
            · rw [cutMetric_eq_zero_of_reachable hreach]; simp
            · rw [cutMetric_eq_one_of_not_reachable hreach]; simp
        rw [hpart, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 2
        ext e
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Set.mem_toFinset, Ccut,
          Set.mem_ofPred_eq, and_iff_right_iff_imp]
        exact fun h ↦ h.1
      rw [hsum_eq]
      exact_mod_cast (show r - 1 ≤ Ccut.ncard by omega)
    · intro hall
      let G' : SimpleGraph V := G.deleteEdges C
      let active : Finset G'.ConnectedComponent := S.image G'.connectedComponentMk
      let blk : S → active := fun s ↦ ⟨G'.connectedComponentMk s.1, Finset.mem_image_of_mem _ s.2⟩
      have hsurj : Function.Surjective blk := by
        rintro ⟨c, hc⟩
        obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨⟨s, hsS⟩, rfl⟩
      have hact_ne : active.Nonempty := hS.image _
      let c₀ : active := ⟨hact_ne.choose, hact_ne.choose_spec⟩
      have hex_tree : ∀ c : active, ∃ U : SimpleGraph {s : S // blk s = c}, U.IsTree := by
        intro c
        obtain ⟨s, hs⟩ := hsurj c
        have : Nonempty {s : S // blk s = c} := ⟨⟨s, hs⟩⟩
        obtain ⟨U, _, hU⟩ :=
          (SimpleGraph.connected_top :
            (⊤ : SimpleGraph {s : S // blk s = c}).Connected).exists_isTree_le
        exact ⟨U, hU⟩
      choose Uc hUc using hex_tree
      have hex_rep : ∀ c : active, Nonempty {s : S // blk s = c} := fun c ↦
        let ⟨s, hs⟩ := hsurj c; ⟨⟨s, hs⟩⟩
      let rep : ∀ c : active, {s : S // blk s = c} := fun c ↦ (hex_rep c).some
      obtain ⟨M, hM_tree, hM_sum⟩ := exists_merged_tree_on_partition blk c₀ Uc hUc rep
      have hge := hall M hM_tree
      have hMeq := hM_sum (fun e ↦ sym2Dist (cutMetric G C) (Sym2.map Subtype.val e))
      have hblk0 : ∀ c : active,
          ∑ᶠ e ∈ (Uc c).edgeSet,
            sym2Dist (cutMetric G C) (Sym2.map Subtype.val (Sym2.map Subtype.val e)) = 0 := by
        intro c
        rw [← (Uc c).coe_edgeFinset, finsum_mem_coe_finset]
        apply Finset.sum_eq_zero
        intro e _
        induction e using Sym2.ind with
        | _ a b =>
          change sym2Dist (cutMetric G C) s(a.1.1, b.1.1) = 0
          rw [hmet.sym2Dist_mk]
          have hreach : (G.deleteEdges C).Reachable a.1.1 b.1.1 := by
            have ha : G'.connectedComponentMk a.1.1 = c.1 := congrArg Subtype.val a.2
            have hb : G'.connectedComponentMk b.1.1 = c.1 := congrArg Subtype.val b.2
            exact ConnectedComponent.exact (ha.trans hb.symm)
          exact cutMetric_eq_zero_of_reachable hreach
      simp_rw [hblk0, Finset.sum_const_zero, zero_add] at hMeq
      have hstar_le :
          ∑ c ∈ Finset.univ.erase c₀,
              sym2Dist (cutMetric G C) (Sym2.map Subtype.val s((rep c₀).1, (rep c).1)) ≤
            ((active.card - 1 : ℕ) : ℝ) := by
        calc _ ≤ ∑ _c ∈ Finset.univ.erase c₀, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ (hmet.sym2Dist_mem_Icc _).2
          _ = ((active.card - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀),
                Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
      have hle_nat : r - 1 ≤ active.card - 1 := by
        have hle_r : ((r - 1 : ℕ) : ℝ) ≤ ((active.card - 1 : ℕ) : ℝ) :=
          hge.trans (hMeq.le.trans hstar_le)
        exact_mod_cast hle_r
      have hact_eq : active.card = terminalComponentCount G C S :=
        (terminalComponentCount_eq_card_image G C S).symm
      have hpos := terminalComponentCount_pos G C hS
      omega
  exact ⟨⟨h12, fun h ↦ h31 (h23 h)⟩, ⟨fun h ↦ h23 (h12 h), h31⟩, h14⟩

/-- **Exactness of `IP-Steiner`** (`main.tex:389-394`, `main.tex:405`): A cut `C ⊆ I.G.edgeSet` is
feasible for `IP-Steiner` (on `G_V = ⊤`) if and only if it is a feasible Requirement Cut. -/
theorem isIPSteinerFeasible_iff_isFeasibleCut [Finite V] {g : ℕ}
    {I : RequirementCutInstance V g} {C : Finset (Sym2 V)} :
    IsIPSteinerFeasible I C ↔ IsFeasibleCut I C := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [isIPSteinerFeasible_iff, isFeasibleCut_iff]
  refine and_congr_right fun _ ↦ ?_
  refine forall_congr' fun i ↦ ?_
  have hS := I.terminals_nonempty i
  let CS : Set (Sym2 V) :=
    (C : Set (Sym2 V)) ∪ ((cliqueGraph I.G (I.terminals i)).edgeSet \ I.G.edgeSet)
  let Ctop : Set (Sym2 V) := (C : Set (Sym2 V)) ∪ I.G.edgeSetᶜ
  constructor
  · intro hall
    rw [(lem_ILP_repaired_iff hS (I.req i)).1]
    intro T hT
    let Ttop : (⊤ : SimpleGraph V).Subgraph := T.map (SimpleGraph.Hom.ofLE le_top)
    have hTtop_verts : Ttop.verts = T.verts := by ext v; simp [Ttop]
    have hTtop_edges : Ttop.edgeSet = T.edgeSet := by simp [Ttop, SimpleGraph.Subgraph.edgeSet_map]
    have hiso : T.coe ≃g Ttop.coe :=
      { toFun := fun v ↦ ⟨v.1, by rw [hTtop_verts]; exact v.2⟩
        invFun := fun v ↦ ⟨v.1, by rw [← hTtop_verts]; exact v.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          simp only [Subgraph.coe_adj, Ttop, Subgraph.map_adj, SimpleGraph.Hom.coe_ofLE]
          exact ⟨fun ⟨_, _, h, h1, h2⟩ ↦ h1 ▸ h2 ▸ h, fun h ↦ ⟨a.1, b.1, h, rfl, rfl⟩⟩ }
    have hTtop : IsSteinerTree (⊤ : SimpleGraph V) (I.terminals i) Ttop :=
      (isSteinerTree_iff _ _ _).mpr
        ⟨hiso.isTree_iff.mp hT.isTree, hTtop_verts.symm ▸ hT.subset_verts⟩
    have hge : I.req i - 1 ≤ (Ttop.edgeSet ∩ Ctop).ncard := hall Ttop hTtop
    have hEq : Ttop.edgeSet ∩ Ctop = T.edgeSet ∩ CS := by
      rw [hTtop_edges]
      ext e
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Ctop, CS]
      constructor
      · rintro ⟨heT, h1 | h2⟩
        · exact ⟨heT, Or.inl h1⟩
        · exact ⟨heT, Or.inr ⟨T.edgeSet_subset heT, h2⟩⟩
      · rintro ⟨heT, h1 | ⟨_, h2⟩⟩
        · exact ⟨heT, Or.inl h1⟩
        · exact ⟨heT, Or.inr h2⟩
    rwa [← hEq]
  · intro hreq T hT
    have hdel : (⊤ : SimpleGraph V).deleteEdges Ctop = I.G.deleteEdges (C : Set (Sym2 V)) := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, top_adj, Set.mem_union, Set.mem_compl_iff,
        SimpleGraph.mem_edgeSet, Ctop]
      constructor
      · rintro ⟨_, hnot⟩
        refine ⟨?_, fun h1 ↦ hnot (Or.inl h1)⟩
        by_contra hnotG
        exact hnot (Or.inr hnotG)
      · rintro ⟨hG, hnotC⟩
        refine ⟨hG.ne, ?_⟩
        rintro (h1 | h2)
        · exact hnotC h1
        · exact h2 hG
    have hge := steinerTree_cut_edges_ge (H := (⊤ : SimpleGraph V)) (C := Ctop) hT
    have hcnt : terminalComponentCount (⊤ : SimpleGraph V) Ctop (I.terminals i) =
        terminalComponentCount I.G (C : Set (Sym2 V)) (I.terminals i) :=
      terminalComponentCount_congr_deleteEdges hdel (I.terminals i)
    rw [hcnt] at hge
    change I.req i - 1 ≤ (T.edgeSet ∩ Ctop).ncard
    omega

/-- **Steiner Multicut (`r = 2`) equivalence**: For a finite graph `G` and nonempty terminal set
`S`, a cut `C` splits `S` into at least `2` connected components if and only if `C` intersects
every minimal `S`-Steiner tree in `G`. -/
theorem two_le_terminalComponentCount_iff_all_minimal_steiner_cut [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : S.Nonempty) {C : Set (Sym2 V)} :
    2 ≤ terminalComponentCount G C S ↔
      ∀ T : G.Subgraph, IsMinimalSteinerTree G S T → (T.edgeSet ∩ C).Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  constructor
  · intro h2 T hT
    have hge := steinerTree_cut_edges_ge (H := G) (C := C) hT.isSteinerTree
    have hpos : 0 < (T.edgeSet ∩ C).ncard := by omega
    exact (Set.ncard_pos (Set.toFinite _)).mp hpos
  · intro hall
    by_contra hlt
    have hpos := terminalComponentCount_pos G C hS
    have h1 : terminalComponentCount G C S = 1 := by omega
    obtain ⟨s₀, hs₀⟩ := hS
    let c₀ : (G.deleteEdges C).ConnectedComponent := (G.deleteEdges C).connectedComponentMk s₀
    have hall_c₀ : ∀ s ∈ S, (G.deleteEdges C).connectedComponentMk s = c₀ := by
      intro s hs
      have himg_card : (S.image (G.deleteEdges C).connectedComponentMk).card = 1 := by
        rwa [← terminalComponentCount_eq_card_image]
      have hmem1 : (G.deleteEdges C).connectedComponentMk s ∈
          S.image (G.deleteEdges C).connectedComponentMk := Finset.mem_image_of_mem _ hs
      have hmem2 : c₀ ∈ S.image (G.deleteEdges C).connectedComponentMk :=
        Finset.mem_image_of_mem _ hs₀
      exact Finset.card_le_one.mp himg_card.le _ hmem1 _ hmem2
    obtain ⟨F, hF_le, hF_tree⟩ := c₀.connected_toSimpleGraph.exists_isTree_le
    let T : G.Subgraph :=
      { verts := c₀.supp
        Adj := fun x y ↦ ∃ (hx : x ∈ c₀.supp) (hy : y ∈ c₀.supp), F.Adj ⟨x, hx⟩ ⟨y, hy⟩
        adj_sub := fun ⟨_, _, h⟩ ↦ (SimpleGraph.deleteEdges_le C) (hF_le h)
        edge_vert := fun ⟨hx, _, _⟩ ↦ hx
        symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩ }
    have hiso : F ≃g T.coe :=
      { toFun := fun x ↦ x
        invFun := fun x ↦ x
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro a b
          simp only [Subgraph.coe_adj, T]
          exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨a.2, b.2, h⟩⟩ }
    have hT : IsSteinerTree G S T :=
      (isSteinerTree_iff G S T).mpr ⟨hiso.isTree_iff.mp hF_tree, fun s hs ↦ hall_c₀ s hs⟩
    obtain ⟨T', hT'le, hT'min⟩ := exists_minimalSteinerTree_le ⟨s₀, hs₀⟩ hT
    obtain ⟨e, heT', heC⟩ := hall T' hT'min
    have heT : e ∈ T.edgeSet := SimpleGraph.Subgraph.edgeSet_mono hT'le heT'
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨hx, hy, hFxy⟩ := heT
      have hG'adj : (G.deleteEdges C).Adj x y := hF_le hFxy
      exact (SimpleGraph.deleteEdges_adj.mp hG'adj).2 heC

/-- **Literal Counterexample to Lemma `lem:ILP`** (`main.tex:414-417`): On the `4`-vertex connected
path `P₄ = pathGraph 4` (`0 - 1 - 2 - 3`), with terminal set `S = {0, 2, 3}`, requirement `r = 3`,
cut `C = {s(0, 1), s(1, 2)}`, and cut semi-metric `d = cutMetric P₄ C`:
- `P₄` is connected and `C ⊆ P₄.edgeSet`;
- `d` is a `{0, 1}`-valued bounded semi-metric agreeing with `1_C` on `P₄.edgeSet`;
- every `S`-Steiner tree `T` in `P₄` satisfies `d(T) ≥ r - 1 = 2`;
- every spanning tree `T` of `cliqueGraph P₄ S` (spanning all `4` vertices) is cut at least
  `r - 1 = 2` times;
- yet `S` lies in only `2 < 3 = r` connected components of `P₄.deleteEdges C`. -/
theorem lem_ILP_literal_counterexample :
    let G : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4
    let S : Finset (Fin 4) := {0, 2, 3}
    let C : Set (Sym2 (Fin 4)) := {s(0, 1), s(1, 2)}
    let d : Fin 4 → Fin 4 → ℝ := cutMetric G C
    G.Connected ∧
    C ⊆ G.edgeSet ∧
    IsBoundedSemiMetric d ∧
    (∀ u v : Fin 4, d u v = 0 ∨ d u v = 1) ∧
    (∀ e ∈ G.edgeSet, sym2Dist d e = if e ∈ C then 1 else 0) ∧
    (∀ T : G.Subgraph, IsSteinerTree G S T →
      ((3 - 1 : ℕ) : ℝ) ≤ steinerTreeLength T (sym2Dist d)) ∧
    (∀ T : SimpleGraph (Fin 4), (cliqueGraph G S).IsSpanningTree T →
      ((3 - 1 : ℕ) : ℝ) ≤ ∑ᶠ e ∈ T.edgeSet, sym2Dist d e) ∧
    terminalComponentCount G C S = 2 := by
  classical
  intro G S C d
  have hG_conn : G.Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hC_sub : C ⊆ G.edgeSet := by
    intro e he
    rcases he with rfl | rfl <;>
      simp [G, SimpleGraph.pathGraph_adj]
  have hd_met : IsBoundedSemiMetric d := cutMetric_isBoundedSemiMetric G C
  have hd_01 : ∀ u v : Fin 4, d u v = 0 ∨ d u v = 1 := by
    intro u v
    by_cases h : (G.deleteEdges C).Reachable u v
    · exact Or.inl (cutMetric_eq_zero_of_reachable h)
    · exact Or.inr (cutMetric_eq_one_of_not_reachable h)
  have hdel_adj : ∀ u v : Fin 4, (G.deleteEdges C).Adj u v ↔
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
    intro u v
    simp only [SimpleGraph.deleteEdges_adj, G, SimpleGraph.pathGraph_adj, C, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> decide
  have hreach_iff : ∀ u v : Fin 4, (G.deleteEdges C).Reachable u v ↔
      u = v ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
    intro u v
    constructor
    · rintro ⟨p⟩
      induction p with
      | nil => exact Or.inl rfl
      | @cons a b c hab _ ih =>
        have h1 := (hdel_adj a b).mp hab
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases ih with rfl | ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp_all
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Reachable.refl _
      · exact ((hdel_adj 2 3).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
      · exact ((hdel_adj 3 2).mpr (Or.inr ⟨rfl, rfl⟩)).reachable
  have hd_val : ∀ u v : Fin 4,
      d u v = if u = v ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 0 else 1 := by
    intro u v
    by_cases h : u = v ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
    · simp only [h, ↓reduceIte]
      exact cutMetric_eq_zero_of_reachable ((hreach_iff u v).mpr h)
    · simp only [h, ↓reduceIte]
      exact cutMetric_eq_one_of_not_reachable (fun hr ↦ h ((hreach_iff u v).mp hr))
  have hd_on_G : ∀ e ∈ G.edgeSet, sym2Dist d e = if e ∈ C then 1 else 0 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [hd_met.sym2Dist_mk, hd_val]
      have huv : G.Adj u v := he
      simp only [G, SimpleGraph.pathGraph_adj] at huv
      fin_cases u <;> fin_cases v <;> simp at huv <;> simp [C]
  have hsteiner_ge :
      ∀ T : G.Subgraph, IsSteinerTree G S T →
        ((3 - 1 : ℕ) : ℝ) ≤ steinerTreeLength T (sym2Dist d) := by
    intro T hT
    have h0 : (0 : Fin 4) ∈ T.verts := hT.subset_verts (by simp [S])
    have h2 : (2 : Fin 4) ∈ T.verts := hT.subset_verts (by simp [S])
    obtain ⟨p, hp⟩ := hT.isTree.connected.exists_isPath ⟨0, h0⟩ ⟨2, h2⟩
    let pG : G.Walk (0 : Fin 4) 2 := p.map T.hom
    have hpG : pG.IsPath := hp.map Subtype.val_injective
    have hGtree : G.IsTree := SimpleGraph.isTree_pathGraph_add_one 3
    let q02 : G.Walk (0 : Fin 4) 2 :=
      Walk.cons (by simp [G, SimpleGraph.pathGraph_adj] : G.Adj 0 1)
        (Walk.cons (by simp [G, SimpleGraph.pathGraph_adj] : G.Adj 1 2) Walk.nil)
    have hq02 : q02.IsPath := by
      rw [Walk.isPath_def]
      decide
    have hpeq : pG = q02 :=
      congrArg Subtype.val
        ((hGtree.isAcyclic.subsingleton_path (0 : Fin 4) 2).elim ⟨pG, hpG⟩ ⟨q02, hq02⟩)
    have hpG_edges : pG.edges = p.edges.map (Sym2.map T.hom) := Walk.edges_map T.hom p
    have h01 : s((0 : Fin 4), 1) ∈ T.edgeSet := by
      have hm : s((0 : Fin 4), 1) ∈ pG.edges := by rw [hpeq]; simp [q02]
      rw [hpG_edges, List.mem_map] at hm
      obtain ⟨e', he', heq⟩ := hm
      induction e' using Sym2.ind with
      | _ a b =>
        have hab := p.adj_of_mem_edges he'
        change s(a.1, b.1) = s((0 : Fin 4), 1) at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb]; exact hab
        · rw [← ha, ← hb]; exact hab.symm
    have h12 : s((1 : Fin 4), 2) ∈ T.edgeSet := by
      have hm : s((1 : Fin 4), 2) ∈ pG.edges := by rw [hpeq]; simp [q02]
      rw [hpG_edges, List.mem_map] at hm
      obtain ⟨e', he', heq⟩ := hm
      induction e' using Sym2.ind with
      | _ a b =>
        have hab := p.adj_of_mem_edges he'
        change s(a.1, b.1) = s((1 : Fin 4), 2) at heq
        rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [← ha, ← hb]; exact hab
        · rw [← ha, ← hb]; exact hab.symm
    rw [steinerTreeLength_eq_sum]
    have hsub : ({s((0 : Fin 4), 1), s(1, 2)} : Finset (Sym2 (Fin 4))) ⊆ T.edgeSet.toFinset := by
      intro e he
      rw [Set.mem_toFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact h01
      · exact h12
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun e _ _ ↦ (hd_met.sym2Dist_mem_Icc e).1)
    have hne : s((0 : Fin 4), 1) ≠ s(1, 2) := by decide
    rw [Finset.sum_pair hne] at hle
    have hv1 : sym2Dist d s((0 : Fin 4), 1) = 1 := by
      rw [hd_on_G _ (hC_sub (by simp [C]))]; simp [C]
    have hv2 : sym2Dist d s((1 : Fin 4), 2) = 1 := by
      rw [hd_on_G _ (hC_sub (by simp [C]))]; simp [C]
    rw [hv1, hv2] at hle
    norm_num at hle ⊢
    exact hle
  have hspan_ge :
      ∀ T : SimpleGraph (Fin 4), (cliqueGraph G S).IsSpanningTree T →
        ((3 - 1 : ℕ) : ℝ) ≤ ∑ᶠ e ∈ T.edgeSet, sym2Dist d e := by
    intro T hT
    rw [← T.coe_edgeFinset, finsum_mem_coe_finset]
    have hcard : T.edgeFinset.card = 3 := by
      have := hT.2.card_edgeFinset
      simp only [Fintype.card_fin] at this
      omega
    have h0_le : ∀ e ∈ T.edgeFinset,
        (if e = s((2 : Fin 4), 3) then (0 : ℝ) else 1) ≤ sym2Dist d e := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hne : u ≠ v := huv.ne
        rw [hd_met.sym2Dist_mk, hd_val]
        fin_cases u <;> fin_cases v <;> simp at hne <;> simp
    have hsum_le :
        ∑ e ∈ T.edgeFinset, (if e = s((2 : Fin 4), 3) then (0 : ℝ) else 1) ≤
          ∑ e ∈ T.edgeFinset, sym2Dist d e := Finset.sum_le_sum h0_le
    have hlhs_ge :
        (2 : ℝ) ≤ ∑ e ∈ T.edgeFinset, (if e = s((2 : Fin 4), 3) then (0 : ℝ) else 1) := by
      by_cases h23 : s((2 : Fin 4), 3) ∈ T.edgeFinset
      · rw [← Finset.add_sum_erase _ _ h23]
        simp only [↓reduceIte, zero_add]
        have h1 : ∑ e ∈ T.edgeFinset.erase s((2 : Fin 4), 3),
            (if e = s((2 : Fin 4), 3) then (0 : ℝ) else 1) =
            ∑ _e ∈ T.edgeFinset.erase s((2 : Fin 4), 3), (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro e he
          simp [(Finset.mem_erase.mp he).1]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem h23, hcard, nsmul_eq_mul, mul_one]
        norm_num
      · have h1 : ∑ e ∈ T.edgeFinset, (if e = s((2 : Fin 4), 3) then (0 : ℝ) else 1) =
            ∑ _e ∈ T.edgeFinset, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro e he
          have hne : e ≠ s((2 : Fin 4), 3) := fun h ↦ h23 (h ▸ he)
          simp [hne]
        rw [h1, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
        norm_num
    norm_num
    linarith
  have hcount : terminalComponentCount G C S = 2 := by
    rw [terminalComponentCount_eq_card_image]
    have h23_eq : (G.deleteEdges C).connectedComponentMk 2 =
        (G.deleteEdges C).connectedComponentMk 3 :=
      ConnectedComponent.sound ((hreach_iff 2 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h02_ne : (G.deleteEdges C).connectedComponentMk 0 ≠
        (G.deleteEdges C).connectedComponentMk 2 := by
      intro h
      have hr := (hreach_iff 0 2).mp (ConnectedComponent.exact h)
      simp at hr
    have himg : S.image (G.deleteEdges C).connectedComponentMk =
        {(G.deleteEdges C).connectedComponentMk 0, (G.deleteEdges C).connectedComponentMk 2} := by
      ext x
      simp only [Finset.mem_image, S, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr h23_eq.symm
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
    rw [himg, Finset.card_pair h02_ne]
  exact ⟨hG_conn, hC_sub, hd_met, hd_01, hd_on_G, hsteiner_ge, hspan_ge, hcount⟩

end LemmaILPAndIPSteiner

end Papers.arxiv_2505_21433
