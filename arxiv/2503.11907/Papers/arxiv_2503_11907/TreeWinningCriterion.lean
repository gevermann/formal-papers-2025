module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Csilla Bujtás, Pakanun Dokyeesun, Sandi
   Klavžar, Miloš Stojaković, "Criticality for Maker-Breaker domination games with
   predomination", arXiv:2503.11907v1, https://arxiv.org/abs/2503.11907. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11907.SubdividedTreeWins
public import Papers.arxiv_2503_11907.SubstructureExtension
import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Characterization of Staller-Win Predominated and Unpredominated Trees

Formalization of Theorem 4.6 (`\label{thm:tree-St-wins}`) and Theorem 4.3 (`\label{thm:cS}`)
from Section 4.1–4.2 of `arXiv:2503.11907v1` (*Criticality for Maker-Breaker domination games with
predomination* by Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, and Miloš Stojaković), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».stallerWins_tree_iff`: Staller wins the MBD game on a finite
  predominated tree `(T, D)` if and only if `T` contains a substructure `(F, X) ∈ 𝒮` with
  `Disjoint X D`.
- `Papers.«arxiv-2503.11907».stallerWins_tree_empty_iff`: Staller wins the unpredominated MBD
  game on a finite tree `T` if and only if `T` contains a substructure `(F, X) ∈ 𝒮`.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `\label{thm:cS}` (`main.tex:399-401`): `stallerWins_tree_empty_iff`.
  - `\label{thm:tree-St-wins}` (`main.tex:498-516`): `stallerWins_tree_iff`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

section TheoremTreeStWins
universe u
variable {V : Type u}

private lemma exists_two_leaves_in_isTreeSubstructure [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (_hNontriv : Nontrivial V) {F : T.Subgraph} {X : Set V}
    (hSub : IsTreeSubstructure T F X) :
    ∃ x₁ x₂ : V,
      x₁ ∈ X ∧ x₂ ∈ X ∧ x₁ ≠ x₂ ∧ T.IsTerminalVertex x₁ ∧ T.IsTerminalVertex x₂ := by
  classical
  let _ : Fintype F.verts := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite V
  have hS := (isTreeSubstructure_iff.mp hSub).2.1
  obtain ⟨hXne, _, hDeg2⟩ := hS.nonempty_and_bipartite_and_deg_two
  have hNontrivF : Nontrivial F.verts := by
    obtain ⟨⟨x₀, hx₀F⟩, hx₀X⟩ := hXne
    have hNonIso : ¬ T.IsIsolated x₀ := hT.connected.preconnected.not_isIsolated x₀
    rw [← SimpleGraph.exists_adj_iff_not_isIsolated] at hNonIso
    obtain ⟨w, hxw⟩ := hNonIso
    have hwF : w ∈ F.neighborSet x₀ := (hSub.neighborSet_eq hx₀X).symm ▸ hxw
    have hwV : w ∈ F.verts := F.edge_vert hwF.symm
    exact ⟨⟨⟨x₀, hx₀F⟩, ⟨w, hwV⟩, fun h ↦ hxw.ne (congrArg Subtype.val h)⟩⟩
  have h2F : 2 ≤ Fintype.card F.verts := Fintype.one_lt_card
  have hLeaves : 2 ≤ F.coe.leaves.card := hSub.isTree.two_le_card_leaves h2F
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) hLeaves)
  have haTerm : F.coe.IsTerminalVertex a := mem_leaves_iff_isTerminalVertex.mp ha
  have hbTerm : F.coe.IsTerminalVertex b := mem_leaves_iff_isTerminalVertex.mp hb
  have haDeg1 : (F.coe.neighborSet a).ncard = 1 := by
    have hFin : (F.coe.neighborFinset a : Set F.verts) = F.coe.neighborSet a :=
      F.coe.coe_neighborFinset a
    rw [← hFin, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    have hDeg := mem_leaves_iff.mp ha
    convert hDeg
  have hbDeg1 : (F.coe.neighborSet b).ncard = 1 := by
    have hFin : (F.coe.neighborFinset b : Set F.verts) = F.coe.neighborSet b :=
      F.coe.coe_neighborFinset b
    rw [← hFin, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    have hDeg := mem_leaves_iff.mp hb
    convert hDeg
  have haX : a.1 ∈ X := by
    by_contra haNot
    have hNotMem : a ∉ {u : F.verts | u.1 ∈ X} := haNot
    have h2 : (F.coe.neighborSet a).ncard = 2 := hDeg2 a hNotMem
    rw [h2] at haDeg1; omega
  have hbX : b.1 ∈ X := by
    by_contra hbNot
    have hNotMem : b ∉ {u : F.verts | u.1 ∈ X} := hbNot
    have h2 : (F.coe.neighborSet b).ncard = 2 := hDeg2 b hNotMem
    rw [h2] at hbDeg1; omega
  have haTermT : T.IsTerminalVertex a.1 := by
    obtain ⟨z, hzAdj, hzUniq⟩ := haTerm
    refine ⟨z.1, hzAdj.adj_sub, fun w hwAdj ↦ ?_⟩
    have hwF : w ∈ F.neighborSet a.1 := (hSub.neighborSet_eq haX).symm ▸ hwAdj
    have hwV : w ∈ F.verts := F.edge_vert hwF.symm
    exact congrArg Subtype.val (hzUniq ⟨w, hwV⟩ hwF)
  have hbTermT : T.IsTerminalVertex b.1 := by
    obtain ⟨z, hzAdj, hzUniq⟩ := hbTerm
    refine ⟨z.1, hzAdj.adj_sub, fun w hwAdj ↦ ?_⟩
    have hwF : w ∈ F.neighborSet b.1 := (hSub.neighborSet_eq hbX).symm ▸ hwAdj
    have hwV : w ∈ F.verts := F.edge_vert hwF.symm
    exact congrArg Subtype.val (hzUniq ⟨w, hwV⟩ hwF)
  exact ⟨a.1, b.1, haX, hbX, fun h ↦ hab (Subtype.ext h), haTermT, hbTermT⟩

private lemma dominatorWins_tree_of_hit [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hHit : ∀ (F : T.Subgraph) (X : Set V), IsTreeSubstructure T F X → (X ∩ D).Nonempty) :
    DominatorWins T D := by
  suffices ∀ k, ∀ {W : Type u} [Finite W] (G : SimpleGraph W), G.IsTree → ∀ E : Set W,
      (Set.univ : Set W).ncard + E.ncard = k →
      (∀ (F : G.Subgraph) (X : Set W), IsTreeSubstructure G F X → (X ∩ E).Nonempty) →
      DominatorWins G E from
    this ((Set.univ : Set V).ncard + D.ncard) T hT D rfl hHit
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro W _ G hG E hk hHitG
    by_cases hSub : Subsingleton W
    · obtain ⟨w₀⟩ := hG.connected.nonempty
      have : Nonempty W := ⟨w₀⟩
      have hSubTop : IsTreeSubstructure G ⊤ Set.univ := by
        rw [isTreeSubstructure_iff]
        refine ⟨Set.Subset.rfl, ?_, fun _ _ ↦ by simp⟩
        rw [inClassS_iff_exists_tree]
        let T₁ : SimpleGraph W := ⊥
        have hT₁ : T₁.IsTree := IsTree.of_subsingleton
        let e₁ : subdivideGraph T₁ ≃g (⊤ : G.Subgraph).coe :=
          (subdivideGraphBotIsoOfSubsingleton T₁).trans
            { toEquiv :=
                { toFun := fun w ↦ ⟨w, trivial⟩
                  invFun := Subtype.val
                  left_inv := fun _ ↦ rfl
                  right_inv := fun _ ↦ rfl }
              map_rel_iff' := by
                intro a b
                simp [T₁, Subsingleton.elim a b] }
        refine ⟨W, T₁, e₁, hT₁, ?_⟩
        ext ⟨x, hxTop⟩
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        refine ⟨.inl w₀, mem_subdivideBlackSet_inl T₁ w₀, Subtype.ext ?_⟩
        exact Subsingleton.elim _ _
      obtain ⟨d, _, hdE⟩ := hHitG ⊤ Set.univ hSubTop
      have hEqUniv : E = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦
        Subsingleton.elim w d ▸ hdE
      rw [hEqUniv]
      exact dominatorWins_univ G
    · rw [not_subsingleton_iff_nontrivial] at hSub
      by_cases hAllLeaves : ∀ x : W, G.IsTerminalVertex x → x ∈ E
      · classical
        let _ : Fintype W := Fintype.ofFinite W
        have h2W : 2 ≤ Fintype.card W := Fintype.one_lt_card
        obtain ⟨l, hl⟩ := Finset.card_pos.mp
          (lt_of_lt_of_le (by omega) (hG.two_le_card_leaves h2W))
        have hlTerm : G.IsTerminalVertex l := mem_leaves_iff_isTerminalVertex.mp hl
        have hlE : l ∈ E := hAllLeaves l hlTerm
        have hLt : (Set.univ : Set W).ncard + (E \ {l}).ncard < k := by
          have hCard : (E \ {l}).ncard < E.ncard :=
            Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hlE) (Set.toFinite _)
          omega
        have hHitDiff : ∀ (F : G.Subgraph) (X : Set W), IsTreeSubstructure G F X →
            (X ∩ (E \ {l})).Nonempty := by
          intro F X hFX
          obtain ⟨x₁, x₂, hx₁X, hx₂X, hne, hx₁T, hx₂T⟩ :=
            exists_two_leaves_in_isTreeSubstructure hG hSub hFX
          by_cases h1 : x₁ = l
          · exact ⟨x₂, hx₂X, hAllLeaves x₂ hx₂T, fun hEq ↦ hne (h1.trans hEq.symm)⟩
          · exact ⟨x₁, hx₁X, hAllLeaves x₁ hx₁T, h1⟩
        exact (ih _ hLt G hG (E \ {l}) rfl hHitDiff).mono_predominated Set.sdiff_subset
      · push Not at hAllLeaves
        obtain ⟨x, hxTerm, hxNotE⟩ := hAllLeaves
        have hxTerm' : G.IsTerminalVertex x := hxTerm
        obtain ⟨y, hxy, _⟩ := hxTerm
        let H := G.induce ({x, y}ᶜ : Set W)
        let Hpair : Hypergraph W :=
          { vertexSet := {x, y}
            edgeSet := {{x, y}}
            subset_vertexSet_of_mem_edgeSet' := by intro e he; rw [Set.mem_singleton_iff.mp he] }
        let Hcomp (C : H.ConnectedComponent) : Hypergraph W :=
          (closedNeighborHypergraph (H.induce C.supp) {u : C.supp | u.1.1 ∈ E}).image
            (fun u ↦ u.1.1)
        let ι := Option H.ConnectedComponent
        let Hi : ι → Hypergraph W
          | none => Hpair
          | some C => Hcomp C
        have hPairBreaker : Hpair.BreakerWins := by
          refine BreakerWins.of_pairing (P := {{x, y}}) (Set.toFinite _)
            (Set.pairwiseDisjoint_singleton _ _) ?_ fun e he ↦ ⟨e, he, Set.Subset.rfl⟩
          intro p hp
          rw [Set.mem_singleton_iff.mp hp]
          exact ⟨Set.Subset.rfl, Set.ncard_pair hxy.ne⟩
        have hCompBreaker : ∀ C : H.ConnectedComponent, (Hcomp C).BreakerWins := by
          intro C
          have hInj : Set.InjOn (fun u : C.supp ↦ u.1.1)
              V(closedNeighborHypergraph (H.induce C.supp) {u : C.supp | u.1.1 ∈ E}) :=
            fun a _ b _ hEq ↦ Subtype.ext (Subtype.ext hEq)
          rw [breakerWins_image_iff_of_injOn hInj,
            ← dominatorWins_iff_breakerWins_closedNeighborHypergraph]
          have hCTree : (H.induce C.supp).IsTree := by
            have hC := hG.isAcyclic.induce ({x, y}ᶜ : Set W) |>.isTree_connectedComponent C
            let eC : (H.induce C.supp) ≃g C.toSimpleGraph :=
              { toEquiv := Equiv.refl _
                map_rel_iff' := Iff.rfl }
            exact eC.isTree_iff.mpr hC
          have hCardLt :
              (Set.univ : Set C.supp).ncard + ({u : C.supp | u.1.1 ∈ E}).ncard < k := by
            have hSubW : (fun u : C.supp ↦ u.1.1) '' Set.univ ⊆ ({x, y}ᶜ : Set W) := by
              rintro _ ⟨u, _, rfl⟩; exact u.1.2
            have hCard1 : (Set.univ : Set C.supp).ncard ≤ ({x, y}ᶜ : Set W).ncard := by
              rw [← Set.ncard_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h))]
              exact Set.ncard_le_ncard hSubW (Set.toFinite _)
            have hComplLt : ({x, y}ᶜ : Set W).ncard < (Set.univ : Set W).ncard :=
              Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hEq ↦
                (hEq ▸ Set.mem_univ x : x ∈ ({x, y}ᶜ : Set W)) (Or.inl rfl)) (Set.toFinite _)
            have hSubE : (fun u : C.supp ↦ u.1.1) '' {u : C.supp | u.1.1 ∈ E} ⊆ E := by
              rintro _ ⟨u, hu, rfl⟩; exact hu
            have hCard2 : ({u : C.supp | u.1.1 ∈ E}).ncard ≤ E.ncard := by
              rw [← Set.ncard_image_of_injective _ (fun a b h ↦ Subtype.ext (Subtype.ext h))]
              exact Set.ncard_le_ncard hSubE (Set.toFinite _)
            omega
          exact ih _ hCardLt (H.induce C.supp) hCTree {u : C.supp | u.1.1 ∈ E} rfl
            fun F' X' hSub' ↦ claim_one_substructure_hit hG hHitG hxTerm' hxNotE hxy C hSub'
        rw [dominatorWins_iff_breakerWins_closedNeighborHypergraph]
        refine BreakerWins.of_pairwiseDisjoint_family (Set.toFinite _) Hi ?_ ?_ ?_ ?_
        · rintro (_ | C₁) (_ | C₂) hne
          · exact False.elim (hne rfl)
          · rw [Set.disjoint_left]; rintro w hw ⟨u, _, rfl⟩; exact u.1.2 hw
          · rw [Set.disjoint_left]; rintro w ⟨u, _, rfl⟩ hw; exact u.1.2 hw
          · rw [Set.disjoint_left]
            rintro w ⟨u₁, _, rfl⟩ ⟨u₂, _, hEq⟩
            have hEq' : u₁.1 = u₂.1 := Subtype.ext hEq.symm
            have h1 : H.connectedComponentMk u₁.1 = C₁ :=
              (ConnectedComponent.mem_supp_iff C₁ u₁.1).mp u₁.2
            have h2 : H.connectedComponentMk u₁.1 = C₂ :=
              (ConnectedComponent.mem_supp_iff C₂ u₁.1).mp (hEq' ▸ u₂.2)
            exact hne (congrArg some (h1.symm.trans h2))
        · rintro (_ | C) <;> simp [Hi, Hpair, Hcomp]
        · intro e he
          rw [mem_closedNeighborHypergraph_edgeSet_iff] at he
          obtain ⟨v, hvE, rfl⟩ := he
          by_cases hvx : v = x
          · refine ⟨none, ({x, y} : Set W), rfl, fun z hz ↦ ?_⟩
            rcases hz with hzx | hzy
            · rw [hzx, hvx]
              exact SimpleGraph.self_mem_closedNeighborSet G x
            · rw [hzy, hvx]
              exact Or.inr hxy
          · by_cases hvy : v = y
            · refine ⟨none, ({x, y} : Set W), rfl, fun z hz ↦ ?_⟩
              rcases hz with hzx | hzy
              · rw [hzx, hvy]
                exact Or.inr hxy.symm
              · rw [hzy, hvy]
                exact SimpleGraph.self_mem_closedNeighborSet G y
            · have hvCompl : v ∈ ({x, y}ᶜ : Set W) := fun h ↦ by
                rcases h with rfl | rfl <;> contradiction
              let vH : ({x, y}ᶜ : Set W) := ⟨v, hvCompl⟩
              let C := H.connectedComponentMk vH
              let vC : C.supp := ⟨vH, (ConnectedComponent.mem_supp_iff C vH).mpr rfl⟩
              refine ⟨some C, (fun u : C.supp ↦ u.1.1) ''
                  (H.induce C.supp).closedNeighborSet vC, ?_, ?_⟩
              · rw [mem_edgeSet_image]
                refine ⟨(H.induce C.supp).closedNeighborSet vC,
                  closedNeighborSet_mem_closedNeighborHypergraph (fun h ↦ hvE h), rfl⟩
              · rintro _ ⟨u, hu, rfl⟩
                rcases hu with rfl | hadj
                · exact SimpleGraph.self_mem_closedNeighborSet G v
                · exact Or.inr (hadj : G.Adj v u.1.1)
        · rintro (_ | C)
          · exact hPairBreaker
          · exact hCompBreaker C

private lemma inClassF_image_closedNeighborHypergraph {U W : Type*} {F : SimpleGraph U}
    {X : Set U} (hS : InClassS F X) {f : U → W} (hf : Function.Injective f) :
    InClassF ((closedNeighborHypergraph F Xᶜ).image f) := by
  rw [inClassF_iff]
  let H := (closedNeighborHypergraph F Xᶜ).image f
  let toVH : U → V(H) := fun u ↦ ⟨f u, by simp [H, Hypergraph.image_vertexSet]⟩
  have hBij : Function.Bijective toVH :=
    ⟨fun a b h ↦ hf (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
      simp only [H, Hypergraph.image_vertexSet, closedNeighborHypergraph_vertexSet,
        Set.image_univ, Set.mem_range] at hw
      obtain ⟨u, rfl⟩ := hw
      exact ⟨u, rfl⟩⟩
  let φ : U ≃ V(H) := Equiv.ofBijective toVH hBij
  let eIso : F ≃g F.comap φ.symm :=
    { toEquiv := φ
      map_rel_iff' := by intro a b; simp [Equiv.symm_apply_apply] }
  refine ⟨F.comap φ.symm, eIso '' X, (inClassS_iso_iff eIso X).mpr hS, ?_⟩
  have hCompl : (eIso '' X)ᶜ = eIso '' Xᶜ := (Equiv.image_compl eIso.toEquiv X).symm
  rw [hCompl, ← image_closedNeighborHypergraph_iso eIso Xᶜ]
  ext s
  · simp [H, Hypergraph.image_vertexSet]
  · simp only [H, mem_edgeSet_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨eIso '' e, ⟨e, he, rfl⟩, ?_⟩
      ext w; simp [Set.mem_image, eIso, φ, toVH]
    · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
      refine ⟨e, he, ?_⟩
      ext w; simp [Set.mem_image, eIso, φ, toVH]

/-- **Theorem 4.6 (`thm:tree-St-wins`)**: On a finite predominated tree `(T, D)`, Staller wins if
and only if `T` contains a substructure `(F, X) ∈ 𝒮` with `Disjoint X D`. -/
theorem stallerWins_tree_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {D : Set V} :
    StallerWins T D ↔ ∃ F X, IsTreeSubstructure T F X ∧ Disjoint X D := by
  constructor
  · contrapose!
    intro hHit
    rw [stallerWins_iff_not_dominatorWins, not_not]
    exact dominatorWins_tree_of_hit hT fun F X hFX ↦ Set.not_disjoint_iff.mp (hHit F X hFX)
  · rintro ⟨F, X, hSub, hDisj⟩
    have hInS := (isTreeSubstructure_iff.mp hSub).2.1
    rw [stallerWins_iff_makerWins_closedNeighborHypergraph]
    refine makerWins_of_contains_inClassF (H := closedNeighborHypergraph T D) (Set.toFinite _) ?_
    refine ⟨(closedNeighborHypergraph F.coe {u : F.verts | u.1 ∈ X}ᶜ).image Subtype.val, ?_, ?_⟩
    · refine ⟨by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _, ?_⟩
      intro e he
      rw [mem_edgeSet_image] at he
      obtain ⟨e₀, he₀, rfl⟩ := he
      rw [mem_closedNeighborHypergraph_edgeSet_iff] at he₀
      obtain ⟨⟨v, hvF⟩, hvX, rfl⟩ := he₀
      have hvX' : v ∈ X := by simpa using hvX
      rw [mem_closedNeighborHypergraph_edgeSet_iff]
      refine ⟨v, fun hvD ↦ Set.disjoint_left.mp hDisj hvX' hvD, ?_⟩
      exact (hSub.closedNeighborSet_eq hvX').symm
    · exact inClassF_image_closedNeighborHypergraph hInS Subtype.val_injective

/-- **Theorem 4.3 (`thm:cS`)**: Staller wins the unpredominated MBD game on a finite tree `T` if
and only if `T` contains a substructure `(F, X) ∈ 𝒮`. -/
theorem stallerWins_tree_empty_iff [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    StallerWins T ∅ ↔ ∃ F X, IsTreeSubstructure T F X := by
  rw [stallerWins_tree_iff hT]
  simp

end TheoremTreeStWins

end Papers.arxiv_2503_11907
