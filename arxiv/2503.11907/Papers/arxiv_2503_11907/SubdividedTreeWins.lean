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

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2503_11907.Substructures
import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Subdivided-Tree Staller Wins and Maker-Win Hypergraph Family `ℱ`

Formalization of Staller's winning strategy on 1-subdivided trees `(S(T), V(S(T)) \ X(S(T)))`
and Proposition 4.4 (`\label{prop:cF}`) from Section 4.1 of `arXiv:2503.11907v1` (*Criticality
for Maker-Breaker domination games with predomination* by Csilla Bujtás, Pakanun Dokyeesun, Sandi
Klavžar, and Miloš Stojaković), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».stallerWins_of_inClassS`: Staller wins on `(F, Xᶜ)` for every finite
  graph `(F, X) ∈ 𝒮`.
- `Papers.«arxiv-2503.11907».makerWins_of_isSubhypergraph_inClassF`,
  `Papers.«arxiv-2503.11907».makerWins_of_contains_inClassF`: Maker wins the Maker–Breaker game
  on any hypergraph containing a finite subhypergraph from `ℱ`.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `\label{prop:cF}` (`main.tex:408-410`): `stallerWins_of_inClassS`,
    `makerWins_of_isSubhypergraph_inClassF`, `makerWins_of_contains_inClassF`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

section PropCF
universe u
variable {V : Type u} {W : Type*}

private lemma isTree_induce_splitSide {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {u v : U}
    (hadj : T.Adj u v) : (T.induce (hT.splitSide u v)).IsTree := by
  have hu : u ∈ hT.splitSide u v := hT.self_mem_splitSide u v
  refine ⟨(connected_iff _).mpr ⟨?_, ⟨⟨u, hu⟩⟩⟩, hT.isAcyclic.induce _⟩
  have hreach : ∀ x : hT.splitSide u v, (T.induce (hT.splitSide u v)).Reachable ⟨u, hu⟩ x := by
    intro x
    refine ⟨(hT.uniquePath u x.1).induce (hT.splitSide u v) fun z hz ↦ ?_⟩
    have hxAnc : u ∈ (hT.uniquePath v x.1).support := by
      have hxMem : x.1 ∈ hT.sector v u := (hT.splitSide_def u v) ▸ x.2
      rwa [IsTree.mem_sector_iff, IsTree.isAncestor_def] at hxMem
    have hzSupp : z ∈ (hT.uniquePath v x.1).support := by
      rw [← hT.uniquePath_append_of_mem_support hxAnc]
      exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hzSupp
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
    have h3 : T.dist x.1 u < T.dist x.1 v := (hT.mem_splitSide_iff_dist_lt hadj).mp x.2
    rw [T.dist_comm (u := x.1), T.dist_comm (u := x.1)] at h3
    rw [hT.mem_splitSide_iff_dist_lt hadj, T.dist_comm (u := z), T.dist_comm (u := z)]
    omega
  exact fun x y ↦ (hreach x).symm.trans (hreach y)

private def splitSideSubdivideMap {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    hT.splitSide u v ⊕ (T.induce (hT.splitSide u v)).edgeSet → U ⊕ T.edgeSet
  | .inl x => .inl x.1
  | .inr e =>
    .inr ⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with | _ a b =>
        exact T.mem_edgeSet.mpr ((T.induce (hT.splitSide u v)).mem_edgeSet.mp hs)⟩

private lemma splitSideSubdivideMap_injective {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    (u v : U) : Function.Injective (splitSideSubdivideMap hT u v) := by
  rintro (a | ⟨s₁, hs₁⟩) (b | ⟨s₂, hs₂⟩) hEq
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hEq))
  · cases hEq
  · cases hEq
  · refine congrArg Sum.inr (Subtype.ext ?_)
    have hSym : Sym2.map Subtype.val s₁ = Sym2.map Subtype.val s₂ :=
      congrArg Subtype.val (Sum.inr.inj hEq)
    exact (Sym2.map.injective Subtype.val_injective) hSym

private lemma disjoint_range_splitSideSubdivideMap {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {u v : U} (hadj : T.Adj u v) :
    Disjoint (Set.range (splitSideSubdivideMap hT u v))
      (Set.range (splitSideSubdivideMap hT v u)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a | ⟨s₁, hs₁⟩, rfl⟩ ⟨b | ⟨s₂, hs₂⟩, hEq⟩
  · exact Set.disjoint_left.mp (hT.disjoint_splitSide hadj) a.2 (Sum.inl.inj hEq ▸ b.2)
  · cases hEq
  · cases hEq
  · have hSym : Sym2.map Subtype.val s₁ = Sym2.map Subtype.val s₂ :=
      (congrArg Subtype.val (Sum.inr.inj hEq)).symm
    induction s₁ using Sym2.ind with | _ x₁ y₁ =>
      have hx₁Mem : x₁.1 ∈ Sym2.map Subtype.val s₂ := by
        rw [← hSym]
        exact Sym2.mem_map.mpr ⟨x₁, Sym2.mem_mk_left x₁ y₁, rfl⟩
      obtain ⟨z, _, hzEq⟩ := Sym2.mem_map.mp hx₁Mem
      exact Set.disjoint_left.mp (hT.disjoint_splitSide hadj) x₁.2 (hzEq ▸ z.2)

private lemma exists_closedNeighbor_subset_splitSide {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {u v : U} (hadj : T.Adj u v)
    {e₁ : Set (U ⊕ T.edgeSet)}
    (he₁ : e₁ ∈ E((closedNeighborHypergraph
      (subdivideGraph (T.induce (hT.splitSide u v)))
      (subdivideBlackSet (T.induce (hT.splitSide u v)))ᶜ).image (splitSideSubdivideMap hT u v))) :
    ∃ e₂ ∈ E(closedNeighborHypergraph (subdivideGraph T) (subdivideBlackSet T)ᶜ),
      e₂ ⊆ e₁ ∪ {Sum.inr ⟨s(u, v), T.mem_edgeSet.mpr hadj⟩} := by
  rw [mem_edgeSet_image] at he₁
  obtain ⟨e₀, he₀, rfl⟩ := he₁
  rw [mem_closedNeighborHypergraph_edgeSet_iff] at he₀
  obtain ⟨z₀, hz₀, rfl⟩ := he₀
  rw [Set.mem_compl_iff, not_not, subdivideBlackSet_def] at hz₀
  obtain ⟨w, rfl⟩ := hz₀
  refine ⟨(subdivideGraph T).closedNeighborSet (.inl w.1),
    closedNeighborSet_mem_closedNeighborHypergraph
      (not_not.mpr (mem_subdivideBlackSet_inl T w.1)), ?_⟩
  rintro (a | ⟨s, hs⟩) hMem
  · rw [SimpleGraph.mem_closedNeighborSet] at hMem
    rcases hMem with hEq | hAdj
    · exact Or.inl ⟨.inl w, SimpleGraph.self_mem_closedNeighborSet _ _,
        by simp [splitSideSubdivideMap, Sum.inl.inj hEq]⟩
    · exact False.elim (subdivideGraph_adj_inl_inl T w.1 a hAdj)
  · rw [SimpleGraph.mem_closedNeighborSet] at hMem
    rcases hMem with hEq | hAdj
    · cases hEq
    · rw [subdivideGraph_adj_inl_inr] at hAdj
      change w.1 ∈ s at hAdj
      let z : U := Sym2.Mem.other hAdj
      have hsEq : s = s(w.1, z) := (Sym2.other_spec hAdj).symm
      have hwz : T.Adj w.1 z := T.mem_edgeSet.mp (hsEq ▸ hs)
      by_cases hzSide : z ∈ hT.splitSide u v
      · let eSub : (T.induce (hT.splitSide u v)).edgeSet :=
          ⟨s(w, ⟨z, hzSide⟩), (T.induce (hT.splitSide u v)).mem_edgeSet.mpr hwz⟩
        refine Or.inl ⟨.inr eSub, Or.inr ?_, ?_⟩
        · rw [SimpleGraph.mem_neighborSet, subdivideGraph_adj_inl_inr]
          exact Sym2.mem_mk_left w ⟨z, hzSide⟩
        · simp only [splitSideSubdivideMap]
          exact congrArg Sum.inr (Subtype.ext hsEq.symm)
      · have hzOther : z ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
        obtain ⟨hwu, hzv⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj hwz w.2 hzOther
        refine Or.inr (Set.mem_singleton_iff.mpr (congrArg Sum.inr (Subtype.ext ?_)))
        change s = s(u, v)
        rw [hsEq, hwu, hzv]

private lemma stallerWins_subdivideGraph {U : Type u} [Finite U] {T : SimpleGraph U}
    (hT : T.IsTree) : StallerWins (subdivideGraph T) (subdivideBlackSet T)ᶜ := by
  suffices ∀ n, ∀ {W : Type u} [Finite W] (G : SimpleGraph W), G.IsTree →
      (Set.univ : Set W).ncard = n → StallerWins (subdivideGraph G) (subdivideBlackSet G)ᶜ from
    this (Set.univ : Set U).ncard T hT rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ G hG hn
    rw [stallerWins_iff_makerWins_closedNeighborHypergraph]
    by_cases hle : n ≤ 1
    · obtain ⟨w₀⟩ := hG.connected.nonempty
      have hSub : Subsingleton W := by
        refine ⟨fun a b ↦ ?_⟩
        have hUniv : ({w₀} : Set W) = Set.univ :=
          Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by simp [hn, hle]) (Set.toFinite _)
        have ha : a = w₀ := Set.mem_singleton_iff.mp (hUniv.symm ▸ Set.mem_univ a)
        have hb : b = w₀ := Set.mem_singleton_iff.mp (hUniv.symm ▸ Set.mem_univ b)
        exact ha.trans hb.symm
      refine MakerWins.of_singleton_mem (v := Sum.inl w₀) ?_
      have hCN : (subdivideGraph G).closedNeighborSet (.inl w₀) = {.inl w₀} := by
        ext z; rcases z with w | ⟨s, hs⟩
        · simp [SimpleGraph.mem_closedNeighborSet, Subsingleton.elim w w₀]
        · induction s using Sym2.ind with | _ a b =>
            exact False.elim (G.ne_of_adj (G.mem_edgeSet.mp hs) (Subsingleton.elim a b))
      rw [← hCN]
      exact closedNeighborSet_mem_closedNeighborHypergraph
        (not_not.mpr (mem_subdivideBlackSet_inl G w₀))
    · have h2 : 1 < (Set.univ : Set W).ncard := by omega
      obtain ⟨x, _, z, _, hxz⟩ := Set.one_lt_ncard_iff_nontrivial.mp h2
      obtain ⟨p⟩ := hG.connected x z
      cases p with
      | nil => exact False.elim (hxz rfl)
      | @cons _ y _ hadj _ =>
        let e₀ : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩
        let u₀ : W ⊕ G.edgeSet := .inr e₀
        let T₁ := G.induce (hG.splitSide x y)
        let T₂ := G.induce (hG.splitSide y x)
        have hCard₁ : (Set.univ : Set (hG.splitSide x y)).ncard < n := by
          have hImg : Subtype.val '' (Set.univ : Set (hG.splitSide x y)) = hG.splitSide x y := by
            ext w; simp
          rw [← hn, ← Set.ncard_image_of_injective _ Subtype.val_injective, hImg]
          refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hEq ↦ ?_) (Set.toFinite _)
          exact hG.notMem_splitSide_of_adj hadj (hEq ▸ Set.mem_univ y)
        have hCard₂ : (Set.univ : Set (hG.splitSide y x)).ncard < n := by
          have hImg : Subtype.val '' (Set.univ : Set (hG.splitSide y x)) = hG.splitSide y x := by
            ext w; simp
          rw [← hn, ← Set.ncard_image_of_injective _ Subtype.val_injective, hImg]
          refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hEq ↦ ?_) (Set.toFinite _)
          exact hG.notMem_splitSide_of_adj hadj.symm (hEq ▸ Set.mem_univ x)
        have hWin₁ :
            (closedNeighborHypergraph (subdivideGraph T₁) (subdivideBlackSet T₁)ᶜ).MakerWins :=
          stallerWins_iff_makerWins_closedNeighborHypergraph.mp
            (ih _ hCard₁ T₁ (isTree_induce_splitSide hG hadj) rfl)
        have hWin₂ :
            (closedNeighborHypergraph (subdivideGraph T₂) (subdivideBlackSet T₂)ᶜ).MakerWins :=
          stallerWins_iff_makerWins_closedNeighborHypergraph.mp
            (ih _ hCard₂ T₂ (isTree_induce_splitSide hG hadj.symm) rfl)
        let H₁ := (closedNeighborHypergraph (subdivideGraph T₁) (subdivideBlackSet T₁)ᶜ).image
          (splitSideSubdivideMap hG x y)
        let H₂ := (closedNeighborHypergraph (subdivideGraph T₂) (subdivideBlackSet T₂)ᶜ).image
          (splitSideSubdivideMap hG y x)
        have hH₁ : H₁.MakerWins :=
          (makerWins_image_iff_of_injOn (splitSideSubdivideMap_injective hG x y).injOn).mpr hWin₁
        have hH₂ : H₂.MakerWins :=
          (makerWins_image_iff_of_injOn (splitSideSubdivideMap_injective hG y x).injOn).mpr hWin₂
        rw [makerWins_iff]
        refine MakerWinsFrom.move u₀ (by simp) (Or.inr ⟨⟨.inl x, by simp [u₀]⟩, fun w hw ↦ ?_⟩)
        have hDisj12 : Disjoint V(H₁) V(H₂) := by
          simpa [H₁, H₂, Hypergraph.image_vertexSet] using
            disjoint_range_splitSideSubdivideMap hG hadj
        by_cases hw₁ : w ∈ V(H₁)
        · have hw₂ : Disjoint V(H₂) (insert w ∅) := by
            rw [Set.disjoint_right]
            rintro z hz
            obtain rfl : z = w := by simpa using hz
            exact fun hw₂Mem ↦ Set.disjoint_left.mp hDisj12 hw₁ hw₂Mem
          refine hH₂.makerWinsFrom_of_forall_exists_subset_union
            (by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _) hw₂
            fun e₁ he₁ ↦ ?_
          obtain ⟨e₂, he₂, hSub⟩ := exists_closedNeighbor_subset_splitSide hG hadj.symm he₁
          refine ⟨e₂, he₂, hSub.trans ?_⟩
          have he₀Swap : (⟨s(y, x), G.mem_edgeSet.mpr hadj.symm⟩ : G.edgeSet) = e₀ :=
            Subtype.ext Sym2.eq_swap
          simp [u₀, he₀Swap]
        · have hw₁Disj : Disjoint V(H₁) (insert w ∅) := by
            rw [Set.disjoint_right]
            rintro z hz
            obtain rfl : z = w := by simpa using hz
            exact hw₁
          refine hH₁.makerWinsFrom_of_forall_exists_subset_union
            (by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _) hw₁Disj
            fun e₁ he₁ ↦ ?_
          obtain ⟨e₂, he₂, hSub⟩ := exists_closedNeighbor_subset_splitSide hG hadj he₁
          exact ⟨e₂, he₂, by simpa [u₀, e₀] using hSub⟩

/-- For every finite graph `(F, X) ∈ 𝒮`, Staller wins on `(F, Xᶜ)`. -/
theorem stallerWins_of_inClassS [Finite V] {F : SimpleGraph V} {X : Set V} (h : InClassS F X) :
    StallerWins F Xᶜ := by
  rw [inClassS_iff] at h
  obtain ⟨T, e, hT, hX⟩ := h
  have hCompl : e '' (subdivideBlackSet T)ᶜ = Xᶜ := by
    ext v
    simp only [Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩ hvX
      have hvX' : e z ∈ e '' subdivideBlackSet T := hX.symm ▸ hvX
      obtain ⟨z', hz', hEq⟩ := hvX'
      exact hz (e.injective hEq ▸ hz')
    · intro hvX
      refine ⟨e.symm v, fun hz ↦ hvX ?_, by simp⟩
      exact hX.subset ⟨e.symm v, hz, by simp⟩
  rw [← hCompl, stallerWins_iso_iff]
  exact stallerWins_subdivideGraph hT

/-- **Proposition 4.4 (subhypergraph form)**: if a hypergraph `H` contains a finite
subhypergraph `H' ∈ ℱ`, then Maker wins the Maker–Breaker game on `H`. -/
theorem makerWins_of_isSubhypergraph_inClassF {H H' : Hypergraph W} (hFin : V(H').Finite)
    (hSub : H'.IsSubhypergraph H) (hF : InClassF H') : H.MakerWins := by
  rw [inClassF_iff] at hF
  obtain ⟨F, X, hInS, hEq⟩ := hF
  have : Finite V(H') := hFin.to_subtype
  have hMakerF : (closedNeighborHypergraph F Xᶜ).MakerWins :=
    stallerWins_iff_makerWins_closedNeighborHypergraph.mp (stallerWins_of_inClassS hInS)
  have hMakerH' : H'.MakerWins := by
    rw [hEq]
    exact (makerWins_image_iff_of_injOn Subtype.val_injective.injOn).mpr hMakerF
  exact hMakerH'.mono_isSubhypergraph hSub

/-- **Proposition 4.4**: on a finite-vertex hypergraph `H`, if `H` contains a subhypergraph
from `ℱ`, then Maker wins the Maker–Breaker game on `H`. -/
theorem makerWins_of_contains_inClassF {H : Hypergraph W} (hV : V(H).Finite)
    (h : ∃ H', H'.IsSubhypergraph H ∧ InClassF H') : H.MakerWins := by
  obtain ⟨H', hSub, hF⟩ := h
  exact makerWins_of_isSubhypergraph_inClassF (hV.subset hSub.1) hSub hF

end PropCF

end Papers.arxiv_2503_11907
