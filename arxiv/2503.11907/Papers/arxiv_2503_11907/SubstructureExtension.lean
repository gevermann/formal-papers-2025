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
# Substructure Transport and Leaf-Extension Lemma (Claim 1)

Embedding and isomorphism transport for `IsTreeSubstructure`, component-pair neighbor uniqueness,
leaf-adjoining substructure extension, and Claim 1 (`claim_one_substructure_hit`) from Section 4.2
of `arXiv:2503.11907v1` (*Criticality for Maker-Breaker domination games with predomination* by
Csilla Bujtás, Pakanun Dokyeesun, Sandi Klavžar, and Miloš Stojaković), under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».isTreeSubstructure_of_map_embedding`: transport of
  `IsTreeSubstructure` along a graph embedding preserving neighborhoods of fixed-degree vertices.
- `Papers.«arxiv-2503.11907».isTreeSubstructure_of_iso`: isomorphism invariance of
  `IsTreeSubstructure`.
- `Papers.«arxiv-2503.11907».unique_adj_of_connectedComponent_compl_pair`: in a tree `T`, a
  vertex `y` has at most one neighbor in any connected component of `T - {x, y}`.
- `Papers.«arxiv-2503.11907».claim_one_substructure_hit`: Claim 1 (`\label{claim:1}`), showing
  that if `D` hits every substructure in `T` and `x ∉ D` is a leaf with neighbor `y`, then `D`
  hits every substructure in each component of `T - {x, y}`.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`):
  - `\label{claim:1}` (`main.tex:510-515`): `claim_one_substructure_hit`.
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph

/-! ### 1. Transport of Tree Substructures Along Embeddings and Isomorphisms -/

section SubstructureTransport
variable {V W : Type*}

/-- Transport a tree substructure along a graph embedding `emb : H₁ ↪g H₂` that preserves the
full neighborhood of every fixed-degree vertex `v ∈ X`. -/
theorem isTreeSubstructure_of_map_embedding {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (emb : H₁ ↪g H₂) {F : H₁.Subgraph} {X : Set V} (hSub : IsTreeSubstructure H₁ F X)
    (hNeighbor : ∀ v ∈ X, H₂.neighborSet (emb v) = emb '' H₁.neighborSet v) :
    IsTreeSubstructure H₂ (F.map emb.toHom) (emb '' X) := by
  classical
  rw [isTreeSubstructure_iff] at hSub ⊢
  obtain ⟨hSubX, hInS, hDeg⟩ := hSub
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨v, hSubX hv, rfl⟩
  · have hPre : ∀ w : (F.map emb.toHom).verts, ∃ u : F.verts, emb u.1 = w.1 := by
      rintro ⟨w, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    let φ : F.verts ≃ (F.map emb.toHom).verts :=
      { toFun := fun u ↦ ⟨emb u.1, ⟨u.1, u.2, rfl⟩⟩
        invFun := fun w ↦ (hPre w).choose
        left_inv := fun u ↦ Subtype.ext (emb.injective (hPre _).choose_spec)
        right_inv := fun w ↦ Subtype.ext (hPre w).choose_spec }
    let eF : F.coe ≃g (F.map emb.toHom).coe :=
      { toEquiv := φ
        map_rel_iff' := by
          intro a b
          simp only [Subgraph.coe_adj, Subgraph.map_adj, RelEmbedding.coe_toRelHom]
          constructor
          · rintro ⟨x, y, hadj, hx, hy⟩
            rw [← emb.injective hx, ← emb.injective hy]
            exact hadj
          · intro hadj
            exact ⟨a.1, b.1, hadj, rfl, rfl⟩ }
    have hImg : eF '' {u : F.verts | u.1 ∈ X} =
        {w : (F.map emb.toHom).verts | w.1 ∈ emb '' X} := by
      ext ⟨w, hw⟩
      simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.ext_iff]
      constructor
      · rintro ⟨⟨x, hx⟩, hxX, hEq⟩
        exact ⟨x, hxX, hEq⟩
      · rintro ⟨x, hxX, rfl⟩
        exact ⟨⟨x, hSubX hxX⟩, hxX, rfl⟩
    rw [← hImg]
    exact (inClassS_iso_iff eF {u : F.verts | u.1 ∈ X}).mpr hInS
  · rintro _ ⟨v, hvX, rfl⟩
    have hN : (F.map emb.toHom).neighborSet (emb v) = emb '' F.neighborSet v := by
      ext w
      simp only [SimpleGraph.Subgraph.mem_neighborSet, Subgraph.map_adj,
        RelEmbedding.coe_toRelHom, Set.mem_image]
      constructor
      · rintro ⟨a, b, hadj, ha, hb⟩
        rw [emb.injective ha] at hadj
        exact ⟨b, hadj, hb⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨v, z, hz, rfl, rfl⟩
    rw [hNeighbor v hvX, hN, Set.ncard_image_of_injective _ emb.injective,
      Set.ncard_image_of_injective _ emb.injective]
    exact hDeg v hvX

/-- Transport a tree substructure along a graph isomorphism `e : G₁ ≃g G₂`. -/
theorem isTreeSubstructure_of_iso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {F₁ : G₁.Subgraph} {X₁ : Set V}
    (h : IsTreeSubstructure G₁ F₁ X₁) :
    IsTreeSubstructure G₂ (F₁.map e.toHom) (e '' X₁) := by
  refine isTreeSubstructure_of_map_embedding e.toEmbedding h fun v _ ↦ ?_
  ext w
  simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
  refine ⟨fun hw ↦ ⟨e.symm w, e.map_rel_iff.mp (by simpa using hw), by simp⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact e.map_rel_iff.mpr hz

end SubstructureTransport

/-! ### 2. Component-Pair Uniqueness and Leaf-Adjoining Extension -/

section SubstructureExtension
variable {V : Type*}

/-- In a tree `T`, a vertex `y` can be adjacent to at most one vertex in any connected component
`C` of `T - {x, y}`. -/
theorem unique_adj_of_connectedComponent_compl_pair {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (C : (T.induce ({x, y}ᶜ : Set V)).ConnectedComponent) :
    ∀ u₁ ∈ C.supp, ∀ u₂ ∈ C.supp, T.Adj y u₁.1 → T.Adj y u₂.1 → u₁ = u₂ := by
  classical
  intro u₁ hu₁ u₂ hu₂ hadj₁ hadj₂
  by_contra hne
  have hReach : (T.induce ({x, y}ᶜ : Set V)).Reachable u₁ u₂ := by
    have h1 : (T.induce ({x, y}ᶜ : Set V)).connectedComponentMk u₁ = C :=
      (ConnectedComponent.mem_supp_iff C u₁).mp hu₁
    have h2 : (T.induce ({x, y}ᶜ : Set V)).connectedComponentMk u₂ = C :=
      (ConnectedComponent.mem_supp_iff C u₂).mp hu₂
    exact ConnectedComponent.exact (h1.trans h2.symm)
  obtain ⟨p⟩ := hReach
  let q := p.toPath.1
  have hq : q.IsPath := p.toPath.2
  let q' : T.Walk u₁.1 u₂.1 := q.map (Embedding.induce (G := T) ({x, y}ᶜ : Set V)).toHom
  have hq' : q'.IsPath := hq.map Subtype.val_injective
  have hyNotMem : y ∉ q'.support := by
    intro hMem
    have hSupp : q'.support = q.support.map Subtype.val := Walk.support_map _ q
    rw [hSupp, List.mem_map] at hMem
    obtain ⟨z, _, hz⟩ := hMem
    exact z.2 (Or.inr hz)
  let pWalk : T.Walk u₁.1 y := q'.concat hadj₂.symm
  have hpPath : pWalk.IsPath := by
    refine Walk.IsPath.mk' ?_
    rw [Walk.support_concat]
    refine List.nodup_append.mpr ⟨hq'.support_nodup, List.nodup_singleton y, ?_⟩
    intro a ha b hb hEq
    rw [List.mem_singleton] at hb
    rw [hEq, hb] at ha
    exact hyNotMem ha
  have hNotEdge : s(y, u₁.1) ∉ pWalk.edges := by
    intro hMem
    have hEd : pWalk.edges = q'.edges.concat s(u₂.1, y) := Walk.edges_concat q' hadj₂.symm
    rw [hEd, List.concat_eq_append, List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hMem' | hEq
    · exact hyNotMem (Walk.fst_mem_support_of_mem_edges _ hMem')
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hadj₂.ne h1
      · exact hne (Subtype.ext h2)
  have hrCyc : (Walk.cons hadj₁ pWalk).IsCycle :=
    Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk
      (List.nodup_cons.mpr ⟨hNotEdge, hpPath.isTrail.edges_nodup⟩)) (by simp))
      (by simpa [pWalk, Walk.support_cons] using hpPath.support_nodup)
  exact hT.isAcyclic (Walk.cons hadj₁ pWalk) hrCyc

private def adjoinLeafSubgraph {V₁ : Type*} {T : SimpleGraph V₁} {x y : V₁}
    (hxy : T.Adj x y) {x₀ : ({x, y}ᶜ : Set V₁)} (hx₀ : T.Adj y x₀.1)
    (F' : (T.induce ({x, y}ᶜ : Set V₁)).Subgraph) (hx₀Vert : x₀ ∈ F'.verts) :
    T.Subgraph where
  verts := insert x (insert y (Subtype.val '' F'.verts))
  Adj a b :=
    (∃ a' b' : ({x, y}ᶜ : Set V₁), a'.1 = a ∧ b'.1 = b ∧ F'.Adj a' b') ∨
      (a = x₀.1 ∧ b = y) ∨ (a = y ∧ b = x₀.1) ∨
      (a = y ∧ b = x) ∨ (a = x ∧ b = y)
  adj_sub := by
    intro a b hab
    rcases hab with ⟨a', b', rfl, rfl, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj.adj_sub
    · exact hx₀.symm
    · exact hx₀
    · exact hxy.symm
    · exact hxy
  edge_vert := by
    intro a b hab
    rcases hab with ⟨a', b', rfl, rfl, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨a', F'.edge_vert hadj, rfl⟩)
    · exact Or.inr (Or.inr ⟨x₀, hx₀Vert, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  symm := ⟨by
    intro a b hab
    rcases hab with ⟨a', b', rfl, rfl, hadj⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨b', a', rfl, rfl, hadj.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

private lemma adjoinLeafSubgraph_adj_x_iff {V₁ : Type*} {T : SimpleGraph V₁} {x y : V₁}
    (hxy : T.Adj x y) {x₀ : ({x, y}ᶜ : Set V₁)} (hx₀ : T.Adj y x₀.1)
    (F' : (T.induce ({x, y}ᶜ : Set V₁)).Subgraph) (hx₀Vert : x₀ ∈ F'.verts) (b : V₁) :
    (adjoinLeafSubgraph hxy hx₀ F' hx₀Vert).Adj x b ↔ b = y := by
  have hx₀NeX : x₀.1 ≠ x := fun h ↦ x₀.2 (Or.inl h)
  constructor
  · rintro (⟨a', _, ha', _, _⟩ | ⟨ha', _⟩ | ⟨hxy', _⟩ | ⟨hxy', _⟩ | ⟨_, rfl⟩)
    · exact False.elim (a'.2 (Or.inl ha'))
    · exact False.elim (hx₀NeX ha'.symm)
    · exact False.elim (hxy.ne hxy')
    · exact False.elim (hxy.ne hxy')
    · rfl
  · rintro rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

private lemma adjoinLeafSubgraph_adj_y_iff {V₁ : Type*} {T : SimpleGraph V₁} {x y : V₁}
    (hxy : T.Adj x y) {x₀ : ({x, y}ᶜ : Set V₁)} (hx₀ : T.Adj y x₀.1)
    (F' : (T.induce ({x, y}ᶜ : Set V₁)).Subgraph) (hx₀Vert : x₀ ∈ F'.verts) (b : V₁) :
    (adjoinLeafSubgraph hxy hx₀ F' hx₀Vert).Adj y b ↔ b = x₀.1 ∨ b = x := by
  have hx₀NeY : x₀.1 ≠ y := fun h ↦ x₀.2 (Or.inr h)
  constructor
  · rintro (⟨a', _, ha', _, _⟩ | ⟨ha', _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hyx, _⟩)
    · exact False.elim (a'.2 (Or.inr ha'))
    · exact False.elim (hx₀NeY ha'.symm)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hxy.ne hyx.symm)
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private lemma adjoinLeafSubgraph_adj_compl_iff {V₁ : Type*} {T : SimpleGraph V₁} {x y : V₁}
    (hxy : T.Adj x y) {x₀ : ({x, y}ᶜ : Set V₁)} (hx₀ : T.Adj y x₀.1)
    (F' : (T.induce ({x, y}ᶜ : Set V₁)).Subgraph) (hx₀Vert : x₀ ∈ F'.verts)
    (u v : ({x, y}ᶜ : Set V₁)) :
    (adjoinLeafSubgraph hxy hx₀ F' hx₀Vert).Adj u.1 v.1 ↔ F'.Adj u v := by
  constructor
  · rintro (⟨a', b', ha', hb', hadj⟩ | ⟨_, hvy⟩ | ⟨huy, _⟩ | ⟨huy, _⟩ | ⟨hux, _⟩)
    · obtain rfl : a' = u := Subtype.ext ha'
      obtain rfl : b' = v := Subtype.ext hb'
      exact hadj
    · exact False.elim (v.2 (Or.inr hvy))
    · exact False.elim (u.2 (Or.inr huy))
    · exact False.elim (u.2 (Or.inr huy))
    · exact False.elim (u.2 (Or.inl hux))
  · intro hadj
    exact Or.inl ⟨u, v, rfl, rfl, hadj⟩

private lemma adjoinLeafSubgraph_neighborSet_x₀ {V₁ : Type*} {T : SimpleGraph V₁} {x y : V₁}
    (hxy : T.Adj x y) {x₀ : ({x, y}ᶜ : Set V₁)} (hx₀ : T.Adj y x₀.1)
    (F' : (T.induce ({x, y}ᶜ : Set V₁)).Subgraph) (hx₀Vert : x₀ ∈ F'.verts) :
    (adjoinLeafSubgraph hxy hx₀ F' hx₀Vert).neighborSet x₀.1 =
      insert y (Subtype.val '' F'.neighborSet x₀) := by
  have hx₀NeX : x₀.1 ≠ x := fun h ↦ x₀.2 (Or.inl h)
  have hx₀NeY : x₀.1 ≠ y := fun h ↦ x₀.2 (Or.inr h)
  ext z
  simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro (⟨a', b', ha', rfl, hadj⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · obtain rfl : a' = x₀ := Subtype.ext ha'
      exact Or.inr ⟨b', hadj, rfl⟩
    · exact Or.inl rfl
    · exact False.elim (hx₀NeY h1)
    · exact False.elim (hx₀NeY h1)
    · exact False.elim (hx₀NeX h1)
  · rintro (rfl | ⟨b', hadj, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨x₀, b', rfl, rfl, hadj⟩

private lemma adjoinLeafSubgraph_neighborSet_compl {V₁ : Type*} {T : SimpleGraph V₁} {x y : V₁}
    (hxy : T.Adj x y) {x₀ : ({x, y}ᶜ : Set V₁)} (hx₀ : T.Adj y x₀.1)
    (F' : (T.induce ({x, y}ᶜ : Set V₁)).Subgraph) (hx₀Vert : x₀ ∈ F'.verts)
    {w : ({x, y}ᶜ : Set V₁)} (hwx₀ : w ≠ x₀) :
    (adjoinLeafSubgraph hxy hx₀ F' hx₀Vert).neighborSet w.1 =
      Subtype.val '' F'.neighborSet w := by
  ext z
  simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_image]
  constructor
  · rintro (⟨a', b', ha', rfl, hadj⟩ | ⟨ha', _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · obtain rfl : a' = w := Subtype.ext ha'
      exact ⟨b', hadj, rfl⟩
    · exact False.elim (hwx₀ (Subtype.ext ha'))
    · exact False.elim (w.2 (Or.inr h1))
    · exact False.elim (w.2 (Or.inr h1))
    · exact False.elim (w.2 (Or.inl h1))
  · rintro ⟨b', hadj, rfl⟩
    exact Or.inl ⟨w, b', rfl, rfl, hadj⟩

private def adjoinLeafEdgeMap {W : Type*} (T₀ : SimpleGraph W) (t₀ : W) :
    Option T₀.edgeSet → (T₀.adjoinLeaf t₀).edgeSet
  | none => ⟨s(some t₀, none), by rw [mem_edgeSet, attachLeaf_adj_some_none]⟩
  | some ⟨s, hs⟩ =>
      ⟨Sym2.map some s, by
        induction s using Sym2.ind with | _ a b =>
          change (T₀.adjoinLeaf t₀).Adj (some a) (some b)
          rw [attachLeaf_adj_some_some]
          exact T₀.mem_edgeSet.mp hs⟩

private lemma adjoinLeafEdgeMap_bijective {W : Type*} (T₀ : SimpleGraph W) (t₀ : W) :
    Function.Bijective (adjoinLeafEdgeMap T₀ t₀) := by
  constructor
  · rintro (_ | ⟨s₁, hs₁⟩) (_ | ⟨s₂, hs₂⟩) hEq
    · rfl
    · induction s₂ using Sym2.ind with | _ a b =>
        have hS : s(some t₀, none) = s(some a, some b) := congrArg Subtype.val hEq
        rw [Sym2.eq_iff] at hS
        rcases hS with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · induction s₁ using Sym2.ind with | _ a b =>
        have hS : s(some a, some b) = s(some t₀, none) := congrArg Subtype.val hEq
        rw [Sym2.eq_iff] at hS
        rcases hS with ⟨_, h⟩ | ⟨h, _⟩ <;> cases h
    · have hS : Sym2.map some s₁ = Sym2.map some s₂ := congrArg Subtype.val hEq
      congr 1; apply Subtype.ext
      induction s₁ using Sym2.ind with | _ a₁ b₁ =>
        induction s₂ using Sym2.ind with | _ a₂ b₂ =>
          change s(some a₁, some b₁) = s(some a₂, some b₂) at hS
          rw [Sym2.eq_iff] at hS ⊢
          rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Option.some.inj h1, Option.some.inj h2⟩
          · exact Or.inr ⟨Option.some.inj h1, Option.some.inj h2⟩
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with | _ a b =>
      have hadj : (T₀.adjoinLeaf t₀).Adj a b := (T₀.adjoinLeaf t₀).mem_edgeSet.mp hs
      rcases a with _ | a <;> rcases b with _ | b
      · exact False.elim (attachLeaf_adj_none_none T₀ t₀ hadj)
      · have hb : b = t₀ := (attachLeaf_adj_none_some T₀ t₀ b).mp hadj
        subst hb
        exact ⟨none, Subtype.ext Sym2.eq_swap⟩
      · have ha : a = t₀ := (attachLeaf_adj_some_none T₀ t₀ a).mp hadj
        subst ha
        exact ⟨none, rfl⟩
      · exact ⟨some ⟨s(a, b), T₀.mem_edgeSet.mpr
          ((attachLeaf_adj_some_some T₀ t₀ a b).mp hadj)⟩, rfl⟩

private lemma adj_of_isTreeSubstructure_adjoin_leaf {V₁ : Type*} [Finite V₁] {T : SimpleGraph V₁}
    {x y : V₁} (hx : T.IsTerminalVertex x) (hxy : T.Adj x y)
    {x₀ : ({x, y}ᶜ : Set V₁)} (hx₀ : T.Adj y x₀.1)
    {F' : (T.induce ({x, y}ᶜ : Set V₁)).Subgraph} {X' : Set ({x, y}ᶜ : Set V₁)}
    (hSub' : IsTreeSubstructure (T.induce ({x, y}ᶜ : Set V₁)) F' X') (hx₀Mem : x₀ ∈ X')
    (hNoOther : ∀ w : ({x, y}ᶜ : Set V₁), w ∈ F'.verts → T.Adj y w.1 → w = x₀) :
    ∃ (F : T.Subgraph) (X : Set V₁),
      IsTreeSubstructure T F X ∧ X = insert x (Subtype.val '' X') := by
  classical
  have notMemX : ∀ u : ({x, y}ᶜ : Set V₁), u.1 ≠ x := fun u h ↦ u.2 (Or.inl h)
  have notMemY : ∀ u : ({x, y}ᶜ : Set V₁), u.1 ≠ y := fun u h ↦ u.2 (Or.inr h)
  have hx₀NeY : x₀.1 ≠ y := notMemY x₀
  rw [isTreeSubstructure_iff] at hSub'
  obtain ⟨hSubX', hInS', hDeg'⟩ := hSub'
  have hx₀Vert : x₀ ∈ F'.verts := hSubX' hx₀Mem
  let FExt : T.Subgraph := adjoinLeafSubgraph hxy hx₀ F' hx₀Vert
  let XExt : Set V₁ := insert x (Subtype.val '' X')
  refine ⟨FExt, XExt, ?_, rfl⟩
  rw [isTreeSubstructure_iff]
  rw [inClassS_iff] at hInS'
  obtain ⟨T₀, e₀, hT₀, hX₀⟩ := hInS'
  let V₀ := {u : F'.verts | u.1 ∈ X'}
  have hExT₀ : ∃ t : V₀, e₀ (.inl t) = ⟨x₀, hx₀Vert⟩ := by
    have hx₀Black : (⟨x₀, hx₀Vert⟩ : F'.verts) ∈ e₀ '' subdivideBlackSet T₀ := by
      rw [hX₀]; exact hx₀Mem
    obtain ⟨z, hz, hEq⟩ := hx₀Black
    rw [subdivideBlackSet_def] at hz
    obtain ⟨t, rfl⟩ := hz
    exact ⟨t, hEq⟩
  let t₀ : V₀ := hExT₀.choose
  have ht₀Eq : e₀ (.inl t₀) = ⟨x₀, hx₀Vert⟩ := hExT₀.choose_spec
  let TExt : SimpleGraph (Option V₀) := T₀.adjoinLeaf t₀
  have hTExt : TExt.IsTree := isTree_attachLeaf hT₀ t₀
  let edgeEquiv : Option T₀.edgeSet ≃ TExt.edgeSet :=
    Equiv.ofBijective (adjoinLeafEdgeMap T₀ t₀) (adjoinLeafEdgeMap_bijective T₀ t₀)
  let eMid : (Option V₀ ⊕ Option T₀.edgeSet) ≃ (Option V₀ ⊕ TExt.edgeSet) :=
    Equiv.sumCongr (Equiv.refl _) edgeEquiv
  let toVert : Option V₀ ⊕ Option T₀.edgeSet → FExt.verts
    | .inl none => ⟨x, Or.inl rfl⟩
    | .inl (some t) =>
        ⟨(e₀ (.inl t)).1.1, Or.inr (Or.inr ⟨(e₀ (.inl t)).1, (e₀ (.inl t)).2, rfl⟩)⟩
    | .inr none => ⟨y, Or.inr (Or.inl rfl)⟩
    | .inr (some ed) =>
        ⟨(e₀ (.inr ed)).1.1, Or.inr (Or.inr ⟨(e₀ (.inr ed)).1, (e₀ (.inr ed)).2, rfl⟩)⟩
  have hToVertInj : Function.Injective toVert := by
    intro a b hEq
    have hVal : (toVert a).1 = (toVert b).1 := congrArg Subtype.val hEq
    rcases a with (_ | t₁) | (_ | ed₁) <;> rcases b with (_ | t₂) | (_ | ed₂)
    · rfl
    · exact False.elim (notMemX _ hVal.symm)
    · exact False.elim (hxy.ne hVal)
    · exact False.elim (notMemX _ hVal.symm)
    · exact False.elim (notMemX _ hVal)
    · have hEq' : e₀ (.inl t₁) = e₀ (.inl t₂) := Subtype.ext (Subtype.ext hVal)
      exact congrArg (fun t ↦ Sum.inl (some t)) (Sum.inl.inj (e₀.injective hEq'))
    · exact False.elim (notMemY _ hVal)
    · have hEq' : e₀ (.inl t₁) = e₀ (.inr ed₂) := Subtype.ext (Subtype.ext hVal)
      cases e₀.injective hEq'
    · exact False.elim (hxy.ne hVal.symm)
    · exact False.elim (notMemY _ hVal.symm)
    · rfl
    · exact False.elim (notMemY _ hVal.symm)
    · exact False.elim (notMemX _ hVal)
    · have hEq' : e₀ (.inr ed₁) = e₀ (.inl t₂) := Subtype.ext (Subtype.ext hVal)
      cases e₀.injective hEq'
    · exact False.elim (notMemY _ hVal)
    · have hEq' : e₀ (.inr ed₁) = e₀ (.inr ed₂) := Subtype.ext (Subtype.ext hVal)
      exact congrArg (fun ed ↦ Sum.inr (some ed)) (Sum.inr.inj (e₀.injective hEq'))
  have hToVertSurj : Function.Surjective toVert := by
    rintro ⟨v, hv⟩
    rcases hv with rfl | rfl | ⟨v', hv', rfl⟩
    · exact ⟨.inl none, rfl⟩
    · exact ⟨.inr none, rfl⟩
    · rcases hPre : e₀.symm ⟨v', hv'⟩ with t | ed
      · refine ⟨.inl (some t), Subtype.ext ?_⟩
        exact congrArg (fun z ↦ z.1.1) ((e₀.eq_symm_apply).mp hPre.symm)
      · refine ⟨.inr (some ed), Subtype.ext ?_⟩
        exact congrArg (fun z ↦ z.1.1) ((e₀.eq_symm_apply).mp hPre.symm)
  let eVert : (Option V₀ ⊕ Option T₀.edgeSet) ≃ FExt.verts :=
    Equiv.ofBijective toVert ⟨hToVertInj, hToVertSurj⟩
  let eqv : Option V₀ ⊕ TExt.edgeSet ≃ FExt.verts := eMid.symm.trans eVert
  have hAdjMid : ∀ p q : Option V₀ ⊕ Option T₀.edgeSet,
      (subdivideGraph TExt).Adj (eMid p) (eMid q) ↔ FExt.coe.Adj (eVert p) (eVert q) := by
    intro p q
    change (subdivideGraph TExt).Adj (eMid p) (eMid q) ↔ FExt.Adj (toVert p).1 (toVert q).1
    have hInlInr : ∀ (o : Option V₀) (oe : Option T₀.edgeSet),
        (subdivideGraph TExt).Adj (.inl o) (.inr (adjoinLeafEdgeMap T₀ t₀ oe)) ↔
          FExt.Adj (toVert (.inl o)).1 (toVert (.inr oe)).1 := by
      intro o oe
      rcases o with _ | t <;> rcases oe with _ | ⟨s₀, hs₀⟩
      · simp [adjoinLeafEdgeMap, toVert, FExt, adjoinLeafSubgraph_adj_x_iff]
      · simp only [adjoinLeafEdgeMap, subdivideGraph_adj_inl_inr, Sym2.mem_map,
          Option.some_ne_none, and_false, exists_false, false_iff]
        change ¬ FExt.Adj x (e₀ (.inr ⟨s₀, hs₀⟩)).1.1
        rw [adjoinLeafSubgraph_adj_x_iff]
        exact notMemY _
      · simp only [adjoinLeafEdgeMap, subdivideGraph_adj_inl_inr, Sym2.mem_iff,
          Option.some.injEq, Option.some_ne_none, or_false]
        change t = t₀ ↔ FExt.Adj (e₀ (.inl t)).1.1 y
        rw [FExt.adj_comm, adjoinLeafSubgraph_adj_y_iff]
        constructor
        · rintro rfl; left; exact congrArg (fun z ↦ z.1.1) ht₀Eq
        · rintro (hEq | hEq)
          · have h1 : e₀ (.inl t) = e₀ (.inl t₀) :=
              (Subtype.ext (Subtype.ext hEq)).trans ht₀Eq.symm
            exact Sum.inl.inj (e₀.injective h1)
          · exact False.elim (notMemX _ hEq)
      · rw [subdivideGraph_adj_inl_inr]
        dsimp [adjoinLeafEdgeMap, toVert]
        rw [adjoinLeafSubgraph_adj_compl_iff]
        change some t ∈ Sym2.map some s₀ ↔ F'.coe.Adj (e₀ (.inl t)) (e₀ (.inr ⟨s₀, hs₀⟩))
        rw [e₀.map_rel_iff, subdivideGraph_adj_inl_inr]
        simp
    rcases p with o | oe <;> rcases q with o' | oe'
    · simp only [eMid, Equiv.sumCongr_apply, Equiv.coe_refl, id_eq, Sum.map_inl,
        subdivideGraph_adj_inl_inl, false_iff]
      rcases o with _ | t <;> rcases o' with _ | t'
      · exact fun h ↦ h.adj_sub.ne rfl
      · rw [adjoinLeafSubgraph_adj_x_iff]; exact notMemY _
      · rw [FExt.adj_comm, adjoinLeafSubgraph_adj_x_iff]; exact notMemY _
      · rw [adjoinLeafSubgraph_adj_compl_iff]
        change ¬ F'.coe.Adj (e₀ (.inl t)) (e₀ (.inl t'))
        rw [e₀.map_rel_iff]
        exact subdivideGraph_adj_inl_inl T₀ t t'
    · exact hInlInr o oe'
    · rw [SimpleGraph.adj_comm, FExt.adj_comm]
      exact hInlInr o' oe
    · simp only [eMid, Equiv.sumCongr_apply, Sum.map_inr, subdivideGraph_adj_inr_inr, false_iff]
      have hInrNeX₀ : ∀ ed : T₀.edgeSet, (e₀ (.inr ed)).1.1 ≠ x₀.1 := fun ed h ↦ by
        have h1 : e₀ (.inr ed) = e₀ (.inl t₀) := (Subtype.ext (Subtype.ext h)).trans ht₀Eq.symm
        cases e₀.injective h1
      rcases oe with _ | ed <;> rcases oe' with _ | ed'
      · exact fun h ↦ h.adj_sub.ne rfl
      · rw [adjoinLeafSubgraph_adj_y_iff]
        rintro (h | h)
        · exact hInrNeX₀ ed' h
        · exact notMemX (e₀ (.inr ed')).1 h
      · rw [FExt.adj_comm, adjoinLeafSubgraph_adj_y_iff]
        rintro (h | h)
        · exact hInrNeX₀ ed h
        · exact notMemX (e₀ (.inr ed)).1 h
      · rw [adjoinLeafSubgraph_adj_compl_iff]
        change ¬ F'.coe.Adj (e₀ (.inr ed)) (e₀ (.inr ed'))
        rw [e₀.map_rel_iff]
        exact subdivideGraph_adj_inr_inr T₀ ed ed'
  let eExt : subdivideGraph TExt ≃g FExt.coe :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        have hMid : ∀ z, eMid (eMid.symm z) = z := eMid.apply_symm_apply
        have h := (hAdjMid (eMid.symm a) (eMid.symm b)).symm
        rwa [hMid a, hMid b] at h }
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rcases hv with rfl | ⟨w, hw, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨w, hSubX' hw, rfl⟩)
  · refine inClassS_iff_exists_tree.mpr ⟨Option V₀, TExt, eExt, hTExt, ?_⟩
    ext ⟨v, hv⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, hEq⟩
      rw [subdivideBlackSet_def] at hz
      obtain ⟨o, rfl⟩ := hz
      change toVert (.inl o) = ⟨v, hv⟩ at hEq
      have hVal : v = (toVert (.inl o)).1 := (congrArg Subtype.val hEq).symm
      rcases o with _ | t
      · rw [hVal]; exact Or.inl rfl
      · have hMemBlack : e₀ (.inl t) ∈ e₀ '' subdivideBlackSet T₀ :=
          ⟨.inl t, mem_subdivideBlackSet_inl T₀ t, rfl⟩
        rw [hX₀] at hMemBlack
        exact Or.inr ⟨(e₀ (.inl t)).1, hMemBlack, hVal.symm⟩
    · intro hvX
      rcases hvX with rfl | ⟨w, hwX', hVal⟩
      · exact ⟨.inl none, mem_subdivideBlackSet_inl TExt none, rfl⟩
      · have hMem : (⟨w, hSubX' hwX'⟩ : F'.verts) ∈ e₀ '' subdivideBlackSet T₀ := by
          rw [hX₀]; exact hwX'
        obtain ⟨z, hz, hEq⟩ := hMem
        rw [subdivideBlackSet_def] at hz
        obtain ⟨t, rfl⟩ := hz
        refine ⟨.inl (some t), mem_subdivideBlackSet_inl TExt (some t), ?_⟩
        exact Subtype.ext ((congrArg (fun p ↦ p.1.1) hEq).trans hVal)
  · intro v hvX
    rcases hvX with hvx | ⟨w, hwX', hvw⟩
    · rw [hvx]
      have hN1 : T.neighborSet x = {y} := by
        ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        exact ⟨fun hxz ↦ (hx.unique hxy hxz).symm, fun hzy ↦ hzy ▸ hxy⟩
      have hN2 : FExt.neighborSet x = {y} := by
        ext z; simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_singleton_iff]
        exact adjoinLeafSubgraph_adj_x_iff hxy hx₀ F' hx₀Vert z
      rw [hN1, hN2]
    · rw [← hvw]
      by_cases hwx₀ : w = x₀
      · rw [hwx₀]
        have hN1 : T.neighborSet x₀.1 =
            insert y (Subtype.val '' (T.induce ({x, y}ᶜ : Set V₁)).neighborSet x₀) := by
          ext z
          simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_image, comap_adj]
          constructor
          · intro hAdj
            by_cases hzy : z = y
            · exact Or.inl hzy
            · have hzx : z ≠ x := fun hzx ↦ hx₀NeY (hx.unique (hzx ▸ hAdj.symm) hxy)
              refine Or.inr ⟨⟨z, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩,
                hAdj, rfl⟩
          · rintro (rfl | ⟨z', hAdj, rfl⟩)
            · exact hx₀.symm
            · exact hAdj
        have hN2 : FExt.neighborSet x₀.1 = insert y (Subtype.val '' F'.neighborSet x₀) :=
          adjoinLeafSubgraph_neighborSet_x₀ hxy hx₀ F' hx₀Vert
        have hNotIn1 : y ∉ Subtype.val '' (T.induce ({x, y}ᶜ : Set V₁)).neighborSet x₀ := by
          rintro ⟨z', _, hzEq⟩; exact z'.2 (Or.inr hzEq)
        have hNotIn2 : y ∉ Subtype.val '' F'.neighborSet x₀ := by
          rintro ⟨z', _, hzEq⟩; exact z'.2 (Or.inr hzEq)
        rw [hN1, hN2, Set.ncard_insert_of_notMem hNotIn1 (Set.toFinite _),
          Set.ncard_insert_of_notMem hNotIn2 (Set.toFinite _),
          Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_image_of_injective _ Subtype.val_injective, hDeg' x₀ (hwx₀ ▸ hwX')]
      · have hwNotY : ¬ T.Adj y w.1 := fun hadjY ↦ hwx₀ (hNoOther w (hSubX' hwX') hadjY)
        have hwNotX : ¬ T.Adj x w.1 :=
          fun hadjX ↦ w.2 (Or.inr (hx.unique hxy hadjX).symm)
        have hN1 : T.neighborSet w.1 =
            Subtype.val '' (T.induce ({x, y}ᶜ : Set V₁)).neighborSet w := by
          ext z
          simp only [SimpleGraph.mem_neighborSet, Set.mem_image, comap_adj]
          constructor
          · intro hAdj
            have hzx : z ≠ x := fun h ↦ hwNotX (h ▸ hAdj.symm)
            have hzy : z ≠ y := fun h ↦ hwNotY (h ▸ hAdj.symm)
            exact ⟨⟨z, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩, hAdj, rfl⟩
          · rintro ⟨z', hAdj, rfl⟩; exact hAdj
        have hN2 : FExt.neighborSet w.1 = Subtype.val '' F'.neighborSet w :=
          adjoinLeafSubgraph_neighborSet_compl hxy hx₀ F' hx₀Vert hwx₀
        rw [hN1, hN2, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_image_of_injective _ Subtype.val_injective, hDeg' w hwX']

/-! ### 3. Claim 1 (`claim:1`) -/

/-- **Claim 1**: In a finite tree `T`, if `D` hits the fixed-degree set `X(F)` of every
substructure `(F, X)` in `T`, and `x ∉ D` is a leaf of `T` with neighbor `y`, then for every
connected component `C` of `T - {x, y}` and every substructure `(F', X')` of the component tree
`T.induce C.supp`, `X'` hits `{u : C.supp | u.1.1 ∈ D}`. -/
theorem claim_one_substructure_hit [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hHit : ∀ (F : T.Subgraph) (X : Set V), IsTreeSubstructure T F X → (X ∩ D).Nonempty)
    {x y : V} (hx : T.IsTerminalVertex x) (hxD : x ∉ D) (hxy : T.Adj x y)
    (C : (T.induce ({x, y}ᶜ : Set V)).ConnectedComponent)
    {F' : ((T.induce ({x, y}ᶜ : Set V)).induce C.supp).Subgraph}
    {X' : Set C.supp}
    (hSub : IsTreeSubstructure ((T.induce ({x, y}ᶜ : Set V)).induce C.supp) F' X') :
    (X' ∩ {u : C.supp | u.1.1 ∈ D}).Nonempty := by
  let H := T.induce ({x, y}ᶜ : Set V)
  let embC : H.induce C.supp ↪g H := SimpleGraph.Embedding.induce C.supp
  let F₁ : H.Subgraph := F'.map embC.toHom
  let X₁ : Set ({x, y}ᶜ : Set V) := embC '' X'
  have hSub₁ : IsTreeSubstructure H F₁ X₁ := by
    refine isTreeSubstructure_of_map_embedding embC hSub fun u _ ↦ ?_
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
    constructor
    · intro hadj
      have huC : H.connectedComponentMk u.1 = C :=
        (ConnectedComponent.mem_supp_iff C u.1).mp u.2
      have hEq : H.connectedComponentMk w = H.connectedComponentMk u.1 :=
        ConnectedComponent.eq.mpr (Adj.reachable hadj.symm)
      exact ⟨⟨w, (ConnectedComponent.mem_supp_iff C w).mpr (hEq.trans huC)⟩, hadj, rfl⟩
    · rintro ⟨z, hadj, rfl⟩
      exact hadj
  by_cases hHitY : ∃ x₀ ∈ X₁, T.Adj y x₀.1
  · obtain ⟨x₀, hx₀Mem, hx₀Adj⟩ := hHitY
    have hNoOther : ∀ w : ({x, y}ᶜ : Set V), w ∈ F₁.verts → T.Adj y w.1 → w = x₀ := by
      intro w hwF hwAdj
      have hwC : w ∈ C.supp := by
        obtain ⟨u, _, rfl⟩ := hwF; exact u.2
      have hx₀C : x₀ ∈ C.supp := by
        obtain ⟨u, _, rfl⟩ := hx₀Mem; exact u.2
      exact unique_adj_of_connectedComponent_compl_pair hT C w hwC x₀ hx₀C hwAdj hx₀Adj
    obtain ⟨F, X, hSubT, hXEq⟩ :=
      adj_of_isTreeSubstructure_adjoin_leaf hx hxy hx₀Adj hSub₁ hx₀Mem hNoOther
    obtain ⟨d, hdX, hdD⟩ := hHit F X hSubT
    rw [hXEq, Set.mem_insert_iff] at hdX
    rcases hdX with rfl | ⟨w, hwX₁, rfl⟩
    · exact False.elim (hxD hdD)
    · obtain ⟨u, huX', rfl⟩ := hwX₁
      exact ⟨u, huX', hdD⟩
  · push Not at hHitY
    let embH : H ↪g T := SimpleGraph.Embedding.induce ({x, y}ᶜ : Set V)
    let F₂ : T.Subgraph := F₁.map embH.toHom
    let X₂ : Set V := embH '' X₁
    have hSub₂ : IsTreeSubstructure T F₂ X₂ := by
      refine isTreeSubstructure_of_map_embedding embH hSub₁ fun u huX ↦ ?_
      ext w
      simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
      constructor
      · intro hadj
        have hwx : w ≠ x := fun h ↦ u.2 (Or.inr (hx.unique hxy (h ▸ hadj.symm)).symm)
        have hwy : w ≠ y := fun h ↦ hHitY u huX (h ▸ hadj.symm)
        exact ⟨⟨w, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩, hadj, rfl⟩
      · rintro ⟨z, hadj, rfl⟩
        exact hadj
    obtain ⟨d, ⟨w, hwX₁, rfl⟩, hdD⟩ := hHit F₂ X₂ hSub₂
    obtain ⟨u, huX', rfl⟩ := hwX₁
    exact ⟨u, huX', hdD⟩

end SubstructureExtension

end Papers.arxiv_2503_11907
