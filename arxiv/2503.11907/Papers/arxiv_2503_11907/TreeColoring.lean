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

public import Papers.arxiv_2503_11907.Substructures
import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Substructure Coloring and Vertex Partition in Trees

Formalization of Proposition 4.5 (`\label{prop:coloring-substructures}`) and the resulting
black/white/gray vertex partition from Section 4.2 of `arXiv:2503.11907v1` (*Criticality for
Maker-Breaker domination games with predomination* by Csilla Bujtás, Pakanun Dokyeesun, Sandi
Klavžar, and Miloš Stojaković), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».subgraph_adj_of_connected_of_isAcyclic`: any edge of an acyclic graph
  between two vertices of a connected subgraph belongs to the subgraph.
- `Papers.«arxiv-2503.11907».exists_ncard_neighborSet_le_one_of_isTree`: every finite tree has a
  vertex of neighbor-set cardinality at most `1`.
- `Papers.«arxiv-2503.11907».mem_black_iff_of_isTreeSubstructure`: compatibility of substructure
  bipartitions on overlapping substructures in a finite tree.
- `Papers.«arxiv-2503.11907».treeBlackVertices`, `Papers.«arxiv-2503.11907».treeWhiteVertices`,
  `Papers.«arxiv-2503.11907».treeGrayVertices`,
  `Papers.«arxiv-2503.11907».disjoint_treeBlackVertices_treeWhiteVertices`,
  `Papers.«arxiv-2503.11907».treeBlack_white_gray_partition`: black, white, and gray vertex sets of
  a tree and their partition property.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `\label{prop:coloring-substructures}` (`main.tex:417-433`):
    `mem_black_iff_of_isTreeSubstructure`, `treeBlackVertices`, `treeWhiteVertices`,
    `treeGrayVertices`, `disjoint_treeBlackVertices_treeWhiteVertices`,
    `treeBlack_white_gray_partition`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

section PropColoring
variable {V : Type*}

/-- In an acyclic graph `G`, any `G`-edge between two vertices of a connected subgraph `F` already
belongs to `F`. -/
theorem subgraph_adj_of_connected_of_isAcyclic {G : SimpleGraph V} (hG : G.IsAcyclic)
    {F : G.Subgraph} (hConn : F.Connected) {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts)
    (hAdj : G.Adj u v) : F.Adj u v := by
  classical
  by_contra hNot
  obtain ⟨p⟩ := hConn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  let q : F.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩ := p.toPath.1
  have hq : q.IsPath := p.toPath.2
  have hMapPath : (q.map F.hom).IsPath := hq.map F.hom_injective
  have hNotMemEdge : s(u, v) ∉ (q.map F.hom).edges := by
    intro hMem
    rw [Walk.edges_map, List.mem_map] at hMem
    obtain ⟨e, he, hEq⟩ := hMem
    induction e using Sym2.ind with | _ a b =>
      have hadjF : F.Adj a.1 b.1 := q.adj_of_mem_edges he
      have hPair : s(a.1, b.1) = s(u, v) := hEq
      rw [Sym2.eq_iff] at hPair
      rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hNot hadjF
      · exact hNot hadjF.symm
  have hNotMemEdge' : s(v, u) ∉ (q.map F.hom).edges := by
    rwa [Sym2.eq_swap]
  have hAdj' : G.Adj (F.hom ⟨v, hv⟩) (F.hom ⟨u, hu⟩) := hAdj.symm
  have hc : (Walk.cons hAdj' (q.map F.hom)).IsCycle := by
    refine ⟨⟨⟨?_⟩, fun h ↦ by cases h⟩, ?_⟩
    · exact List.nodup_cons.mpr ⟨hNotMemEdge', hMapPath.isTrail.edges_nodup⟩
    · rw [Walk.support_cons, List.tail_cons]
      exact hMapPath.support_nodup
  exact hG _ hc

/-- Every finite tree `T` has a vertex whose neighbor set has cardinality at most `1`. -/
theorem exists_ncard_neighborSet_le_one_of_isTree [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : ∃ u : V, (T.neighborSet u).ncard ≤ 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hCard : Fintype.card V ≤ 1
  · obtain ⟨u⟩ := hT.connected.nonempty
    have hSub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hCard
    refine ⟨u, ?_⟩
    have hEmp : T.neighborSet u = ∅ := by
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj; exact hadj.ne (Subsingleton.elim u w)
    rw [hEmp, Set.ncard_empty]
    omega
  · have h2 : 2 ≤ Fintype.card V := by omega
    have hLeaves : 2 ≤ T.leaves.card := hT.two_le_card_leaves h2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < T.leaves.card)
    refine ⟨u, ?_⟩
    have hDeg := mem_leaves_iff.mp hu
    have hFin : (T.neighborFinset u : Set V) = T.neighborSet u := T.coe_neighborFinset u
    rw [← hFin, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
    exact hDeg.le

/-- **Proposition 4.5**: If `F₁, F₂ ∈ 𝒮` are substructures in a finite tree `T` sharing a vertex
`v ∈ V(F₁) ∩ V(F₂)`, then `v ∈ X(F₁) ↔ v ∈ X(F₂)`. -/
theorem mem_black_iff_of_isTreeSubstructure [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    {F₁ F₂ : T.Subgraph} {X₁ X₂ : Set V}
    (h₁ : IsTreeSubstructure T F₁ X₁) (h₂ : IsTreeSubstructure T F₂ X₂)
    {v : V} (hv₁ : v ∈ F₁.verts) (hv₂ : v ∈ F₂.verts) : v ∈ X₁ ↔ v ∈ X₂ := by
  let S : Set V := F₁.verts ∩ F₂.verts
  have hSub₁ : F₁.IsSubtree := ⟨h₁.isTree.connected, h₁.isTree.isAcyclic⟩
  have hSub₂ : F₂.IsSubtree := ⟨h₂.isTree.connected, h₂.isTree.isAcyclic⟩
  let H₁₂ : T.Subgraph := F₁ ⊓ F₂
  have hvS : v ∈ S := ⟨hv₁, hv₂⟩
  have hInf : H₁₂.IsSubtree := by
    have hsInf := Subgraph.isSubtree_sInf_of_forall_subset hT.isAcyclic
      (S := {F₁, F₂}) (Set.insert_nonempty _ _)
      (fun H hH ↦ by rcases hH with rfl | rfl <;> assumption)
      ⟨v, hvS⟩ (fun H hH ↦ by
        rcases hH with rfl | rfl
        · exact Set.inter_subset_left
        · exact Set.inter_subset_right)
    have hEq : sInf ({F₁, F₂} : Set T.Subgraph) = F₁ ⊓ F₂ := by simp
    rwa [hEq] at hsInf
  obtain ⟨⟨u, huS⟩, huDeg⟩ := exists_ncard_neighborSet_le_one_of_isTree hInf.isTree
  have hInd₁ : ∀ {a b}, a ∈ F₁.verts → b ∈ F₁.verts → T.Adj a b → F₁.Adj a b :=
    fun ha hb hab ↦ subgraph_adj_of_connected_of_isAcyclic hT.isAcyclic hSub₁.connected ha hb hab
  have hInd₂ : ∀ {a b}, a ∈ F₂.verts → b ∈ F₂.verts → T.Adj a b → F₂.Adj a b :=
    fun ha hb hab ↦ subgraph_adj_of_connected_of_isAcyclic hT.isAcyclic hSub₂.connected ha hb hab
  have hInter : (F₁.neighborSet u ∩ F₂.neighborSet u).ncard ≤ 1 := by
    have hInj : Subtype.val '' H₁₂.coe.neighborSet ⟨u, huS⟩ =
        F₁.neighborSet u ∩ F₂.neighborSet u := by
      ext w
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.coe_adj,
        Set.mem_inter_iff, SimpleGraph.Subgraph.mem_neighborSet]
      constructor
      · rintro ⟨⟨z, hz⟩, hadj, rfl⟩
        exact ⟨hadj.1, hadj.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨w, F₁.edge_vert h1.symm, F₂.edge_vert h2.symm⟩, ⟨h1, h2⟩, rfl⟩
    rw [← hInj, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact huDeg
  have hS₁ := (isTreeSubstructure_iff.mp h₁).2.1
  have hS₂ := (isTreeSubstructure_iff.mp h₂).2.1
  obtain ⟨_, hBip₁, hDeg₁⟩ := hS₁.nonempty_and_bipartite_and_deg_two
  obtain ⟨_, hBip₂, hDeg₂⟩ := hS₂.nonempty_and_bipartite_and_deg_two
  have hDegCoe₁ :
      ∀ x : F₁.verts, (F₁.coe.neighborSet x).ncard = (F₁.neighborSet x.1).ncard := by
    intro x
    have hEq : Subtype.val '' F₁.coe.neighborSet x = F₁.neighborSet x.1 := by
      ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.coe_adj,
        SimpleGraph.Subgraph.mem_neighborSet]
      exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun hw ↦ ⟨⟨w, F₁.edge_vert hw.symm⟩, hw, rfl⟩⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hDegCoe₂ :
      ∀ x : F₂.verts, (F₂.coe.neighborSet x).ncard = (F₂.neighborSet x.1).ncard := by
    intro x
    have hEq : Subtype.val '' F₂.coe.neighborSet x = F₂.neighborSet x.1 := by
      ext w; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subgraph.coe_adj,
        SimpleGraph.Subgraph.mem_neighborSet]
      exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ hz, fun hw ↦ ⟨⟨w, F₂.edge_vert hw.symm⟩, hw, rfl⟩⟩
    rw [← hEq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have huEq : u ∈ X₁ ↔ u ∈ X₂ := by
    by_cases h1le : (F₁.neighborSet u).ncard ≤ 1
    · have huX₁ : u ∈ X₁ := by
        by_contra huNot
        have h2 : (F₁.coe.neighborSet ⟨u, huS.1⟩).ncard = 2 := hDeg₁ ⟨u, huS.1⟩ huNot
        rw [hDegCoe₁ ⟨u, huS.1⟩] at h2; dsimp at h2; omega
      have hSub : F₂.neighborSet u ⊆ F₁.neighborSet u := by
        rw [h₁.neighborSet_eq huX₁]
        exact F₂.neighborSet_subset u
      have h2le : (F₂.neighborSet u).ncard ≤ 1 :=
        (Set.ncard_le_ncard hSub (Set.toFinite _)).trans h1le
      have huX₂ : u ∈ X₂ := by
        by_contra huNot
        have h2 : (F₂.coe.neighborSet ⟨u, huS.2⟩).ncard = 2 := hDeg₂ ⟨u, huS.2⟩ huNot
        rw [hDegCoe₂ ⟨u, huS.2⟩] at h2; dsimp at h2; omega
      exact iff_of_true huX₁ huX₂
    · by_cases h2le : (F₂.neighborSet u).ncard ≤ 1
      · have huX₂ : u ∈ X₂ := by
          by_contra huNot
          have h2 : (F₂.coe.neighborSet ⟨u, huS.2⟩).ncard = 2 := hDeg₂ ⟨u, huS.2⟩ huNot
          rw [hDegCoe₂ ⟨u, huS.2⟩] at h2; dsimp at h2; omega
        have hSub : F₁.neighborSet u ⊆ F₂.neighborSet u := by
          rw [h₂.neighborSet_eq huX₂]
          exact F₁.neighborSet_subset u
        have h1le' : (F₁.neighborSet u).ncard ≤ 1 :=
          (Set.ncard_le_ncard hSub (Set.toFinite _)).trans h2le
        exact False.elim (h1le h1le')
      · have hNot₁ : u ∉ X₁ := by
          intro huX₁
          have hEqN : F₁.neighborSet u = T.neighborSet u := h₁.neighborSet_eq huX₁
          have hSub : F₂.neighborSet u ⊆ F₁.neighborSet u :=
            hEqN.symm ▸ F₂.neighborSet_subset u
          have hInterEq : F₁.neighborSet u ∩ F₂.neighborSet u = F₂.neighborSet u :=
            Set.inter_eq_right.mpr hSub
          rw [hInterEq] at hInter
          exact h2le hInter
        have hNot₂ : u ∉ X₂ := by
          intro huX₂
          have hEqN : F₂.neighborSet u = T.neighborSet u := h₂.neighborSet_eq huX₂
          have hSub : F₁.neighborSet u ⊆ F₂.neighborSet u :=
            hEqN.symm ▸ F₁.neighborSet_subset u
          have hInterEq : F₁.neighborSet u ∩ F₂.neighborSet u = F₁.neighborSet u :=
            Set.inter_eq_left.mpr hSub
          rw [hInterEq] at hInter
          exact h1le hInter
        exact iff_of_false hNot₁ hNot₂
  obtain ⟨p⟩ := hInf.connected ⟨u, huS⟩ ⟨v, hvS⟩
  let q : (T.induce S).Walk ⟨u, huS⟩ ⟨v, hvS⟩ :=
    p.map (⟨fun x ↦ x, fun hadj ↦ ((H₁₂.coe_adj _ _).mp hadj).adj_sub⟩ :
      H₁₂.coe →g T.induce S)
  have hStep : ∀ {a b : S}, (T.induce S).Adj a b →
      ((a.1 ∈ X₁ ↔ b.1 ∉ X₁) ∧ (a.1 ∈ X₂ ↔ b.1 ∉ X₂)) := by
    intro a b hab
    have hadj₁ : F₁.coe.Adj ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := hInd₁ a.2.1 b.2.1 hab
    have hadj₂ : F₂.coe.Adj ⟨a.1, a.2.2⟩ ⟨b.1, b.2.2⟩ := hInd₂ a.2.2 b.2.2 hab
    constructor
    · rcases hBip₁.2 hadj₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact iff_of_true ha hb
      · exact iff_of_false ha (not_not.mpr hb)
    · rcases hBip₂.2 hadj₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact iff_of_true ha hb
      · exact iff_of_false ha (not_not.mpr hb)
  have hWalk : ∀ {x y : S} (r : (T.induce S).Walk x y), (x.1 ∈ X₁ ↔ x.1 ∈ X₂) →
      (y.1 ∈ X₁ ↔ y.1 ∈ X₂) := by
    intro x y r hxy
    induction r with
    | nil => exact hxy
    | @cons a b c hab _ ih =>
      apply ih
      have ⟨h1, h2⟩ := hStep hab
      tauto
  exact hWalk q huEq

/-- A vertex `v` of `G` is *black* (`v ∈ treeBlackVertices G`) if `v ∈ X(F)` for some
substructure `(F, X)` in `G`. -/
def treeBlackVertices (G : SimpleGraph V) : Set V :=
  {v | ∃ F X, IsTreeSubstructure G F X ∧ v ∈ X}

lemma treeBlackVertices_def (G : SimpleGraph V) :
    treeBlackVertices G = {v | ∃ F X, IsTreeSubstructure G F X ∧ v ∈ X} := by rfl

@[simp, grind =] theorem mem_treeBlackVertices_iff {G : SimpleGraph V} {v : V} :
    v ∈ treeBlackVertices G ↔ ∃ F X, IsTreeSubstructure G F X ∧ v ∈ X := by rfl

/-- A vertex `v` of `G` is *white* (`v ∈ treeWhiteVertices G`) if `v ∈ V(F) \ X(F)` for some
substructure `(F, X)` in `G`. -/
def treeWhiteVertices (G : SimpleGraph V) : Set V :=
  {v | ∃ F X, IsTreeSubstructure G F X ∧ v ∈ F.verts ∧ v ∉ X}

lemma treeWhiteVertices_def (G : SimpleGraph V) :
    treeWhiteVertices G = {v | ∃ F X, IsTreeSubstructure G F X ∧ v ∈ F.verts ∧ v ∉ X} := by rfl

@[simp, grind =] theorem mem_treeWhiteVertices_iff {G : SimpleGraph V} {v : V} :
    v ∈ treeWhiteVertices G ↔ ∃ F X, IsTreeSubstructure G F X ∧ v ∈ F.verts ∧ v ∉ X := by rfl

/-- A vertex `v` of `G` is *gray* (`v ∈ treeGrayVertices G`) if it belongs to no substructure of
`G`. -/
def treeGrayVertices (G : SimpleGraph V) : Set V :=
  {v | ∀ F X, IsTreeSubstructure G F X → v ∉ F.verts}

lemma treeGrayVertices_def (G : SimpleGraph V) :
    treeGrayVertices G = {v | ∀ F X, IsTreeSubstructure G F X → v ∉ F.verts} := by rfl

@[simp, grind =] theorem mem_treeGrayVertices_iff {G : SimpleGraph V} {v : V} :
    v ∈ treeGrayVertices G ↔ ∀ F X, IsTreeSubstructure G F X → v ∉ F.verts := by rfl

/-- In a finite tree `T`, no vertex is both black and white. -/
theorem disjoint_treeBlackVertices_treeWhiteVertices [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : Disjoint (treeBlackVertices T) (treeWhiteVertices T) := by
  rw [Set.disjoint_left]
  rintro v ⟨F₁, X₁, h₁, hv₁⟩ ⟨F₂, X₂, h₂, hvF₂, hv₂⟩
  have hvF₁ : v ∈ F₁.verts := (isTreeSubstructure_iff.mp h₁).1 hv₁
  exact hv₂ ((mem_black_iff_of_isTreeSubstructure hT h₁ h₂ hvF₁ hvF₂).mp hv₁)

/-- In a finite tree `T`, the black, white, and gray vertex sets are pairwise disjoint and
partition `Set.univ`. -/
theorem treeBlack_white_gray_partition [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    Disjoint (treeBlackVertices T) (treeWhiteVertices T) ∧
      Disjoint (treeBlackVertices T) (treeGrayVertices T) ∧
      Disjoint (treeWhiteVertices T) (treeGrayVertices T) ∧
      treeBlackVertices T ∪ treeWhiteVertices T ∪ treeGrayVertices T = Set.univ := by
  refine ⟨disjoint_treeBlackVertices_treeWhiteVertices hT, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v ⟨F, X, h, hv⟩ hvGray
    exact hvGray F X h ((isTreeSubstructure_iff.mp h).1 hv)
  · rw [Set.disjoint_left]
    rintro v ⟨F, X, h, hvF, _⟩ hvGray
    exact hvGray F X h hvF
  · ext v
    simp only [Set.mem_union, mem_treeBlackVertices_iff, mem_treeWhiteVertices_iff,
      mem_treeGrayVertices_iff, Set.mem_univ, iff_true]
    by_cases hGray : ∀ F X, IsTreeSubstructure T F X → v ∉ F.verts
    · exact Or.inr hGray
    · push Not at hGray
      obtain ⟨F, X, h, hvF⟩ := hGray
      by_cases hvX : v ∈ X
      · exact Or.inl (Or.inl ⟨F, X, h, hvX⟩)
      · exact Or.inl (Or.inr ⟨F, X, h, hvF, hvX⟩)

end PropColoring

end Papers.arxiv_2503_11907
