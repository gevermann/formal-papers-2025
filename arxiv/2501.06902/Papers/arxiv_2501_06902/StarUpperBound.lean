module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Ning Yang,
   "On decycling and forest numbers of Cartesian products of trees", arXiv:2501.06902,
   https://arxiv.org/abs/2501.06902, DOI: https://doi.org/10.1007/s40840-025-01972-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ForestNumber

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Star Upper Bound for Forest Numbers of Cartesian Products of Trees (`arXiv:2501.06902`)

Formalization of Sections 1 and 2 of *On decycling and forest numbers of Cartesian products of
trees* by Ali Ghalavand, Sandi Klavžar, and Ning Yang (`arXiv:2501.06902`,
`GKN-Revised_version.tex`), proving the conjecture of Wang and Wu
that among all pairs of trees of given orders `n` and `n'`, the Cartesian product of stars
`S_n □ S_{n'}` maximizes the forest number (and equivalently minimizes the decycling number):

1. **Double-layer cross subgraph and pigeonhole empty-layer obstruction**: for two vertical fibers
   `v₁ ≠ v₂` and two horizontal fibers `u₁ ≠ u₂` of `T □ T'`, the induced cross subgraph on
   `boxProdCrossSet` is connected, has vertex count `2 * |V| + 2 * |W| - 4`, and for
   finite trees `T` and `T'` has at least `2 * |V| + 2 * |W| - 4` edges, hence contains a cycle and
   obstructs any feedback vertex set disjoint from all four fibers. Together with the pigeonhole
   empty-fiber lemmas, this yields `|V| - 1 ≤ (T □ T').decyclingNum` whenever `|V| ≤ |W|`.
2. **Star-center slice induced tree**: deleting `starCenterSlice v₁ r` (all center-fiber
   vertices except `(v₁, r)`) from `T □ starGraph r` leaves an induced tree on arbitrary vertex
   types, yielding `(T □ S).decyclingNum ≤ |V| - 1` for every finite tree `T` and star `S`.
3. **Sharp decycling lower bound, star extremality, and Wang–Wu conjecture**: combining both
   directions proves `(T □ S).decyclingNum = |V| - 1` for `|V| ≤ |U|`, the main sharp lower bound
   and star attainment theorem, unconditional resolution of the Wang–Wu conjecture across all finite
   tree orders `n, n' ≥ 1` (both `n ≤ n'` and `n' < n`), and the exact forest number formula for
   `T □ S_{n'}` when `n' ≥ |V|`.

## Main declarations

- **Double-layer cross subgraph & pigeonhole empty-layer obstruction**:
  `Papers.arxiv_2501_06902.boxProdCrossSet`, `Papers.arxiv_2501_06902.boxProdCrossSet_def`,
  `Papers.arxiv_2501_06902.mem_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.connected_induce_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.card_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.two_mul_add_sub_four_le_ncard_edgeSet_induce_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.not_isAcyclic_induce_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.not_isFeedbackVertexSet_of_two_disjoint_layers`,
  `Papers.arxiv_2501_06902.exists_two_empty_right_layers_of_card_add_two_le`,
  `Papers.arxiv_2501_06902.exists_two_empty_left_layers_of_card_add_two_le`.
- **Star-center slice induced tree & universal star-product upper bound**:
  `Papers.arxiv_2501_06902.starCenterSlice`, `Papers.arxiv_2501_06902.starCenterSlice_def`,
  `Papers.arxiv_2501_06902.mem_starCenterSlice`,
  `Papers.arxiv_2501_06902.isTree_induce_compl_starCenterSlice`,
  `Papers.arxiv_2501_06902.isFeedbackVertexSet_starCenterSlice`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_starGraph_le`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_isStar_le`.
- **Sharp decycling lower bound, Wang–Wu conjecture & star-product forest number**:
  `Papers.arxiv_2501_06902.decyclingNum_add_forestNum_eq_card`,
  `Papers.arxiv_2501_06902.card_sub_one_le_decyclingNum_boxProd`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_isStar_eq`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_starGraph_eq`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_ge_and_eq_starGraph`,
  `Papers.arxiv_2501_06902.decyclingNum_isStar_boxProd_le`,
  `Papers.arxiv_2501_06902.decyclingNum_starGraph_boxProd_le`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_le_of_isStar`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_le_starGraph`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_isStar_eq`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_starGraph_eq`.

## Source correspondence

- Section 1, Equation (1) (`∇(G) + f(G) = |V(G)|`, lines 58–61):
  `Papers.arxiv_2501_06902.decyclingNum_add_forestNum_eq_card`.
- Abstract & Conjecture 1.1 (lines 43–45, 76–80, 113–119):
  `Papers.arxiv_2501_06902.forestNum_boxProd_le_starGraph`,
  `Papers.arxiv_2501_06902.decyclingNum_starGraph_boxProd_le`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_le_of_isStar`,
  `Papers.arxiv_2501_06902.decyclingNum_isStar_boxProd_le`.
- Section 2, Theorem 2.1 (lines 97–110):
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_ge_and_eq_starGraph`,
  `Papers.arxiv_2501_06902.card_sub_one_le_decyclingNum_boxProd`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_starGraph_eq`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_isStar_eq`, together with the cross-subgraph and
  star-slice infrastructure (`Papers.arxiv_2501_06902.boxProdCrossSet`,
  `Papers.arxiv_2501_06902.connected_induce_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.card_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.two_mul_add_sub_four_le_ncard_edgeSet_induce_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.not_isAcyclic_induce_boxProdCrossSet`,
  `Papers.arxiv_2501_06902.not_isFeedbackVertexSet_of_two_disjoint_layers`,
  `Papers.arxiv_2501_06902.starCenterSlice`,
  `Papers.arxiv_2501_06902.isTree_induce_compl_starCenterSlice`,
  `Papers.arxiv_2501_06902.isFeedbackVertexSet_starCenterSlice`).
- Section 2, Corollary 2.2 (lines 124–127):
  `Papers.arxiv_2501_06902.forestNum_boxProd_starGraph_eq`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_isStar_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_06902

open SimpleGraph

/-! ### 1. Double-Layer Cross Subgraph and Pigeonhole Empty-Layer Obstruction -/

section CrossSubgraph

/-- The double-layer cross vertex subset of `V × W` consisting of all vertices lying in one of the
two vertical fibers `p.1 = v₁`, `p.1 = v₂` or one of the two horizontal fibers `p.2 = u₁`,
`p.2 = u₂`. -/
def boxProdCrossSet {V W : Type*} (v₁ v₂ : V) (u₁ u₂ : W) : Set (V × W) :=
  {p | p.1 = v₁ ∨ p.1 = v₂ ∨ p.2 = u₁ ∨ p.2 = u₂}

/-- Definitional expansion of `boxProdCrossSet`. -/
lemma boxProdCrossSet_def {V W : Type*} (v₁ v₂ : V) (u₁ u₂ : W) :
    boxProdCrossSet v₁ v₂ u₁ u₂ = {p | p.1 = v₁ ∨ p.1 = v₂ ∨ p.2 = u₁ ∨ p.2 = u₂} := by
  unfold boxProdCrossSet
  rfl

@[simp, grind =]
theorem mem_boxProdCrossSet {V W : Type*} {v₁ v₂ : V} {u₁ u₂ : W} {p : V × W} :
    p ∈ boxProdCrossSet v₁ v₂ u₁ u₂ ↔ p.1 = v₁ ∨ p.1 = v₂ ∨ p.2 = u₁ ∨ p.2 = u₂ := by
  unfold boxProdCrossSet
  exact Iff.rfl

private def inducedRightFiberHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {X : Set (V × W)} {v : V} (hv : ∀ w : W, (v, w) ∈ X) : H →g (G □ H).induce X where
  toFun w := ⟨(v, w), hv w⟩
  map_rel' hadj := boxProd_adj_right.mpr hadj

private def inducedLeftFiberHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {X : Set (V × W)} {w : W} (hw : ∀ v : V, (v, w) ∈ X) : G →g (G □ H).induce X where
  toFun v := ⟨(v, w), hw v⟩
  map_rel' hadj := boxProd_adj_left.mpr hadj

private lemma reachable_induce_right_fiber {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {X : Set (V × W)} (hH : H.Connected) {v : V} (hv : ∀ w : W, (v, w) ∈ X) (w₁ w₂ : W) :
    ((G □ H).induce X).Reachable ⟨(v, w₁), hv w₁⟩ ⟨(v, w₂), hv w₂⟩ :=
  (hH w₁ w₂).map (inducedRightFiberHom hv)

private lemma reachable_induce_left_fiber {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {X : Set (V × W)} (hG : G.Connected) {w : W} (hw : ∀ v : V, (v, w) ∈ X) (v₁ v₂ : V) :
    ((G □ H).induce X).Reachable ⟨(v₁, w), hw v₁⟩ ⟨(v₂, w), hw v₂⟩ :=
  (hG v₁ v₂).map (inducedLeftFiberHom hw)

/-- If `G` and `H` are connected graphs, then the subgraph of `G □ H` induced by
`boxProdCrossSet v₁ v₂ u₁ u₂` is connected. -/
theorem connected_induce_boxProdCrossSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (v₁ v₂ : V) (u₁ u₂ : W) :
    ((G □ H).induce (boxProdCrossSet v₁ v₂ u₁ u₂)).Connected := by
  set X := boxProdCrossSet v₁ v₂ u₁ u₂
  have hv₁ : ∀ w : W, (v₁, w) ∈ X := fun _ ↦ Or.inl rfl
  have hv₂ : ∀ w : W, (v₂, w) ∈ X := fun _ ↦ Or.inr (Or.inl rfl)
  have hu₁ : ∀ v : V, (v, u₁) ∈ X := fun _ ↦ Or.inr (Or.inr (Or.inl rfl))
  have hu₂ : ∀ v : V, (v, u₂) ∈ X := fun _ ↦ Or.inr (Or.inr (Or.inr rfl))
  let x₀ : X := ⟨(v₁, u₁), hv₁ u₁⟩
  have hreach : ∀ x : X, ((G □ H).induce X).Reachable x₀ x := by
    rintro ⟨⟨v, u⟩, hx⟩
    rcases mem_boxProdCrossSet.mp hx with hv | hv | hu | hu
    · dsimp only at hv; subst v
      exact reachable_induce_right_fiber hH hv₁ u₁ u
    · dsimp only at hv; subst v
      exact (reachable_induce_left_fiber hG hu₁ v₁ v₂).trans
        (reachable_induce_right_fiber hH hv₂ u₁ u)
    · dsimp only at hu; subst u
      exact reachable_induce_left_fiber hG hu₁ v₁ v
    · dsimp only at hu; subst u
      exact (reachable_induce_right_fiber hH hv₁ u₁ u₂).trans
        (reachable_induce_left_fiber hG hu₂ v₁ v)
  exact @Connected.mk _ ((G □ H).induce X) (fun x y ↦ (hreach x).symm.trans (hreach y)) ⟨x₀⟩

/-- For distinct `v₁ ≠ v₂` in `V` and distinct `u₁ ≠ u₂` in `W`, the cross set
`boxProdCrossSet v₁ v₂ u₁ u₂` has `Set.ncard` equal to
`2 * Fintype.card V + 2 * Fintype.card W - 4`. -/
theorem card_boxProdCrossSet {V W : Type*} [Fintype V] [Fintype W] {v₁ v₂ : V} {u₁ u₂ : W}
    (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂) :
    (boxProdCrossSet v₁ v₂ u₁ u₂).ncard = 2 * Fintype.card V + 2 * Fintype.card W - 4 := by
  classical
  let A : Finset (V × W) := ({v₁, v₂} : Finset V) ×ˢ Finset.univ
  let B : Finset (V × W) := Finset.univ ×ˢ ({u₁, u₂} : Finset W)
  have hcoe : ((A ∪ B : Finset (V × W)) : Set (V × W)) = boxProdCrossSet v₁ v₂ u₁ u₂ := by
    ext ⟨v, u⟩
    simp [A, B, mem_boxProdCrossSet, or_assoc]
  have hinter : A ∩ B = ({v₁, v₂} : Finset V) ×ˢ ({u₁, u₂} : Finset W) := by
    ext ⟨v, u⟩
    simp [A, B, and_comm]
  have hA : A.card = 2 * Fintype.card W := by simp [A, Finset.card_pair hv]
  have hB : B.card = Fintype.card V * 2 := by simp [B, Finset.card_pair hu]
  have hAB : (A ∩ B).card = 4 := by
    rw [hinter, Finset.card_product, Finset.card_pair hv, Finset.card_pair hu]
  have hunion := Finset.card_union_add_card_inter A B
  rw [← hcoe, Set.ncard_coe_finset]
  omega

private def liftHomEdge {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G →g H) (e : G.edgeSet) : H.edgeSet :=
  ⟨Sym2.map f e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b => exact H.mem_edgeSet.mpr (f.map_rel (G.mem_edgeSet.mp he))⟩

private lemma exists_endpoints_liftHomEdge {α β γ : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (g : β → γ) (f : G →g H) (e : G.edgeSet) :
    ∃ x₁ x₂ : α, G.Adj x₁ x₂ ∧ e.1 = s(x₁, x₂) ∧
      Sym2.map g (liftHomEdge f e).1 = s(g (f x₁), g (f x₂)) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x₁ x₂ => exact ⟨x₁, x₂, G.mem_edgeSet.mp he, rfl, rfl⟩

private lemma liftLeftFiberEdge_eq_iff {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    {X : Set (V × W)} {uₐ u_b : W} (huₐ : ∀ v : V, (v, uₐ) ∈ X) (hu_b : ∀ v : V, (v, u_b) ∈ X)
    {e₁ e₂ : T.edgeSet}
    (h : liftHomEdge (inducedLeftFiberHom (G := T) (H := T') huₐ) e₁ =
      liftHomEdge (inducedLeftFiberHom (G := T) (H := T') hu_b) e₂) :
    uₐ = u_b ∧ e₁ = e₂ := by
  obtain ⟨x₁, x₂, -, he₁, hm₁⟩ :=
    exists_endpoints_liftHomEdge Subtype.val (inducedLeftFiberHom (G := T) (H := T') huₐ) e₁
  obtain ⟨y₁, y₂, -, he₂, hm₂⟩ :=
    exists_endpoints_liftHomEdge Subtype.val (inducedLeftFiberHom (G := T) (H := T') hu_b) e₂
  have hpair : s((x₁, uₐ), (x₂, uₐ)) = s((y₁, u_b), (y₂, u_b)) :=
    hm₁.symm.trans ((congrArg (Sym2.map Subtype.val ∘ Subtype.val) h).trans hm₂)
  rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(Prod.mk.inj h1).2, Subtype.ext ?_⟩
    rw [he₁, he₂, (Prod.mk.inj h1).1, (Prod.mk.inj h2).1]
  · refine ⟨(Prod.mk.inj h1).2, Subtype.ext ?_⟩
    rw [he₁, he₂, (Prod.mk.inj h1).1, (Prod.mk.inj h2).1, Sym2.eq_swap]

private lemma liftRightFiberEdge_eq_iff {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    {X : Set (V × W)} {vₐ v_b : V} (hvₐ : ∀ w : W, (vₐ, w) ∈ X) (hv_b : ∀ w : W, (v_b, w) ∈ X)
    {e₁ e₂ : T'.edgeSet}
    (h : liftHomEdge (inducedRightFiberHom (G := T) (H := T') hvₐ) e₁ =
      liftHomEdge (inducedRightFiberHom (G := T) (H := T') hv_b) e₂) :
    vₐ = v_b ∧ e₁ = e₂ := by
  obtain ⟨x₁, x₂, -, he₁, hm₁⟩ :=
    exists_endpoints_liftHomEdge Subtype.val (inducedRightFiberHom (G := T) (H := T') hvₐ) e₁
  obtain ⟨y₁, y₂, -, he₂, hm₂⟩ :=
    exists_endpoints_liftHomEdge Subtype.val (inducedRightFiberHom (G := T) (H := T') hv_b) e₂
  have hpair : s((vₐ, x₁), (vₐ, x₂)) = s((v_b, y₁), (v_b, y₂)) :=
    hm₁.symm.trans ((congrArg (Sym2.map Subtype.val ∘ Subtype.val) h).trans hm₂)
  rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(Prod.mk.inj h1).1, Subtype.ext ?_⟩
    rw [he₁, he₂, (Prod.mk.inj h1).2, (Prod.mk.inj h2).2]
  · refine ⟨(Prod.mk.inj h1).1, Subtype.ext ?_⟩
    rw [he₁, he₂, (Prod.mk.inj h1).2, (Prod.mk.inj h2).2, Sym2.eq_swap]

private lemma liftLeftFiberEdge_ne_liftRightFiberEdge {V W : Type*} {T : SimpleGraph V}
    {T' : SimpleGraph W} {X : Set (V × W)} {u : W} (hu : ∀ v : V, (v, u) ∈ X) {v : V}
    (hv : ∀ w : W, (v, w) ∈ X) (e₁ : T.edgeSet) (e₂ : T'.edgeSet) :
    liftHomEdge (inducedLeftFiberHom (G := T) (H := T') hu) e₁ ≠
      liftHomEdge (inducedRightFiberHom (G := T) (H := T') hv) e₂ := by
  intro h
  obtain ⟨x₁, x₂, hadj, -, hm₁⟩ :=
    exists_endpoints_liftHomEdge Subtype.val (inducedLeftFiberHom (G := T) (H := T') hu) e₁
  obtain ⟨y₁, y₂, -, -, hm₂⟩ :=
    exists_endpoints_liftHomEdge Subtype.val (inducedRightFiberHom (G := T) (H := T') hv) e₂
  have hpair : s((x₁, u), (x₂, u)) = s((v, y₁), (v, y₂)) :=
    hm₁.symm.trans ((congrArg (Sym2.map Subtype.val ∘ Subtype.val) h).trans hm₂)
  rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact hadj.ne ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)

/-- For finite trees `T` on `V` and `T'` on `W` and pairs of distinct vertices `v₁ ≠ v₂` in `V` and
`u₁ ≠ u₂` in `W`, the cross subgraph `(T □ T').induce (boxProdCrossSet v₁ v₂ u₁ u₂)` has at least
`2 * Fintype.card V + 2 * Fintype.card W - 4` edges. -/
theorem two_mul_add_sub_four_le_ncard_edgeSet_induce_boxProdCrossSet {V W : Type*}
    [Fintype V] [Fintype W] {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree) {v₁ v₂ : V} {u₁ u₂ : W}
    (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂) :
    2 * Fintype.card V + 2 * Fintype.card W - 4 ≤
      ((T □ T').induce (boxProdCrossSet v₁ v₂ u₁ u₂)).edgeSet.ncard := by
  set X := boxProdCrossSet v₁ v₂ u₁ u₂
  have hv₁ : ∀ w : W, (v₁, w) ∈ X := fun _ ↦ Or.inl rfl
  have hv₂ : ∀ w : W, (v₂, w) ∈ X := fun _ ↦ Or.inr (Or.inl rfl)
  have hu₁ : ∀ v : V, (v, u₁) ∈ X := fun _ ↦ Or.inr (Or.inr (Or.inl rfl))
  have hu₂ : ∀ v : V, (v, u₂) ∈ X := fun _ ↦ Or.inr (Or.inr (Or.inr rfl))
  let Φ : (T.edgeSet ⊕ T.edgeSet) ⊕ (T'.edgeSet ⊕ T'.edgeSet) → ((T □ T').induce X).edgeSet :=
    Sum.elim
      (Sum.elim (liftHomEdge (inducedLeftFiberHom hu₁)) (liftHomEdge (inducedLeftFiberHom hu₂)))
      (Sum.elim (liftHomEdge (inducedRightFiberHom hv₁)) (liftHomEdge (inducedRightFiberHom hv₂)))
  have hΦ : Function.Injective Φ := by
    rintro ((e₁ | e₁) | (e₁ | e₁)) ((e₂ | e₂) | (e₂ | e₂)) h
    · exact congrArg (Sum.inl ∘ Sum.inl) (liftLeftFiberEdge_eq_iff hu₁ hu₁ h).2
    · exact absurd (liftLeftFiberEdge_eq_iff hu₁ hu₂ h).1 hu
    · exact absurd h (liftLeftFiberEdge_ne_liftRightFiberEdge hu₁ hv₁ e₁ e₂)
    · exact absurd h (liftLeftFiberEdge_ne_liftRightFiberEdge hu₁ hv₂ e₁ e₂)
    · exact absurd (liftLeftFiberEdge_eq_iff hu₂ hu₁ h).1 hu.symm
    · exact congrArg (Sum.inl ∘ Sum.inr) (liftLeftFiberEdge_eq_iff hu₂ hu₂ h).2
    · exact absurd h (liftLeftFiberEdge_ne_liftRightFiberEdge hu₂ hv₁ e₁ e₂)
    · exact absurd h (liftLeftFiberEdge_ne_liftRightFiberEdge hu₂ hv₂ e₁ e₂)
    · exact absurd h.symm (liftLeftFiberEdge_ne_liftRightFiberEdge hu₁ hv₁ e₂ e₁)
    · exact absurd h.symm (liftLeftFiberEdge_ne_liftRightFiberEdge hu₂ hv₁ e₂ e₁)
    · exact congrArg (Sum.inr ∘ Sum.inl) (liftRightFiberEdge_eq_iff hv₁ hv₁ h).2
    · exact absurd (liftRightFiberEdge_eq_iff hv₁ hv₂ h).1 hv
    · exact absurd h.symm (liftLeftFiberEdge_ne_liftRightFiberEdge hu₁ hv₂ e₂ e₁)
    · exact absurd h.symm (liftLeftFiberEdge_ne_liftRightFiberEdge hu₂ hv₂ e₂ e₁)
    · exact absurd (liftRightFiberEdge_eq_iff hv₂ hv₁ h).1 hv.symm
    · exact congrArg (Sum.inr ∘ Sum.inr) (liftRightFiberEdge_eq_iff hv₂ hv₂ h).2
  have hle : Nat.card ((T.edgeSet ⊕ T.edgeSet) ⊕ (T'.edgeSet ⊕ T'.edgeSet)) ≤
      Nat.card ((T □ T').induce X).edgeSet :=
    Nat.card_le_card_of_injective Φ hΦ
  simp only [Nat.card_sum, Nat.card_coe_set_eq] at hle
  have hTe := hT.ncard_edgeSet_add_one
  have hT'e := hT'.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at hTe hT'e
  omega

/-- For finite trees `T` and `T'` and distinct fiber indices `v₁ ≠ v₂`, `u₁ ≠ u₂`, the induced
double-layer cross subgraph `(T □ T').induce (boxProdCrossSet v₁ v₂ u₁ u₂)` is not acyclic. -/
theorem not_isAcyclic_induce_boxProdCrossSet {V W : Type*} [Finite V] [Finite W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (hT : T.IsTree) (hT' : T'.IsTree)
    {v₁ v₂ : V} {u₁ u₂ : W} (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂) :
    ¬ ((T □ T').induce (boxProdCrossSet v₁ v₂ u₁ u₂)).IsAcyclic := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  intro hacyc
  have : Nonempty (boxProdCrossSet v₁ v₂ u₁ u₂) := ⟨⟨(v₁, u₁), Or.inl rfl⟩⟩
  have hupper := hacyc.ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq, card_boxProdCrossSet hv hu] at hupper
  have hlower := two_mul_add_sub_four_le_ncard_edgeSet_induce_boxProdCrossSet hT hT' hv hu
  omega

/-- No vertex subset `S ⊆ V × W` disjoint from two distinct vertical fibers `v₁ ≠ v₂` and two
distinct horizontal fibers `u₁ ≠ u₂` can be a feedback vertex set of `T □ T'` for finite trees `T`
and `T'`. -/
theorem not_isFeedbackVertexSet_of_two_disjoint_layers {V W : Type*} [Finite V] [Finite W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (hT : T.IsTree) (hT' : T'.IsTree)
    {S : Set (V × W)} {v₁ v₂ : V} {u₁ u₂ : W} (hv : v₁ ≠ v₂) (hu : u₁ ≠ u₂)
    (hv₁ : ∀ u, (v₁, u) ∉ S) (hv₂ : ∀ u, (v₂, u) ∉ S)
    (hu₁ : ∀ v, (v, u₁) ∉ S) (hu₂ : ∀ v, (v, u₂) ∉ S) :
    ¬ (T □ T').IsFeedbackVertexSet S := by
  intro hS
  have hsub : boxProdCrossSet v₁ v₂ u₁ u₂ ⊆ Sᶜ := by
    rintro ⟨v, u⟩ hp
    rcases mem_boxProdCrossSet.mp hp with rfl | rfl | rfl | rfl
    · exact hv₁ u
    · exact hv₂ u
    · exact hu₁ v
    · exact hu₂ v
  exact not_isAcyclic_induce_boxProdCrossSet hT hT' hv hu
    ((isFeedbackVertexSet_iff.mp hS).embedding ((T □ T').induceHomOfLE hsub))

/-- Pigeonhole empty-layer principle for vertical fibers: if `S : Finset (V × W)` satisfies
`S.card + 2 ≤ Fintype.card V`, then there exist two distinct vertices `v₁ ≠ v₂` in `V` whose
vertical fibers `{v₁} × W` and `{v₂} × W` are both disjoint from `S`. -/
theorem exists_two_empty_right_layers_of_card_add_two_le {V : Type*} [Fintype V] {W : Type*}
    {S : Finset (V × W)} (hcard : S.card + 2 ≤ Fintype.card V) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ (∀ u : W, (v₁, u) ∉ S) ∧ (∀ u : W, (v₂, u) ∉ S) := by
  classical
  let P : Finset V := S.image Prod.fst
  have hP_le : P.card ≤ S.card := Finset.card_image_le
  have hsum : P.card + Pᶜ.card = Fintype.card V := Finset.card_add_card_compl P
  have hgt : 1 < Pᶜ.card := by omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hgt
  refine ⟨v₁, v₂, hne, fun u hmem ↦ ?_, fun u hmem ↦ ?_⟩
  · exact (Finset.mem_compl.mp hv₁) (Finset.mem_image.mpr ⟨(v₁, u), hmem, rfl⟩)
  · exact (Finset.mem_compl.mp hv₂) (Finset.mem_image.mpr ⟨(v₂, u), hmem, rfl⟩)

/-- Pigeonhole empty-layer principle for horizontal fibers: if `S : Finset (V × W)` satisfies
`S.card + 2 ≤ Fintype.card W`, then there exist two distinct vertices `u₁ ≠ u₂` in `W` whose
horizontal fibers `V × {u₁}` and `V × {u₂}` are both disjoint from `S`. -/
theorem exists_two_empty_left_layers_of_card_add_two_le {V W : Type*} [Fintype W]
    {S : Finset (V × W)} (hcard : S.card + 2 ≤ Fintype.card W) :
    ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ (∀ v : V, (v, u₁) ∉ S) ∧ (∀ v : V, (v, u₂) ∉ S) := by
  let S' : Finset (W × V) := S.map (Equiv.prodComm V W).toEmbedding
  obtain ⟨u₁, u₂, hne, hu₁, hu₂⟩ :=
    exists_two_empty_right_layers_of_card_add_two_le (S := S') (by simpa [S'] using hcard)
  refine ⟨u₁, u₂, hne, fun v hv ↦ hu₁ v ?_, fun v hv ↦ hu₂ v ?_⟩ <;>
    exact Finset.mem_map.mpr ⟨(v, _), hv, rfl⟩

end CrossSubgraph

/-! ### 2. Star-Center Slice Induced Tree and Universal Star-Product Upper Bound -/

section StarSlice

/-- The punctured star-center fiber in `V × U` consisting of all vertices `(v, r)` at the star
center `r : U` with `v ≠ v₁`. -/
def starCenterSlice {V U : Type*} (v₁ : V) (r : U) : Set (V × U) :=
  {p | p.1 ≠ v₁ ∧ p.2 = r}

/-- Definitional expansion of `starCenterSlice`. -/
lemma starCenterSlice_def {V U : Type*} (v₁ : V) (r : U) :
    starCenterSlice v₁ r = {p | p.1 ≠ v₁ ∧ p.2 = r} := by
  unfold starCenterSlice
  rfl

@[simp, grind =]
theorem mem_starCenterSlice {V U : Type*} {v₁ : V} {r : U} {p : V × U} :
    p ∈ starCenterSlice v₁ r ↔ p.1 ≠ v₁ ∧ p.2 = r := by
  unfold starCenterSlice
  exact Iff.rfl

private lemma eq_penultimate_of_adj_of_dist_le {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {v₁ x y : V} {p : T.Walk v₁ x} (hp : p.IsPath)
    (hadj : T.Adj x y) (hle : T.dist v₁ y ≤ T.dist v₁ x) :
    y = p.penultimate := by
  classical
  have hne_dist : T.dist v₁ x ≠ T.dist v₁ y := hT.dist_ne_of_adj v₁ hadj
  have hlt : T.dist v₁ y < T.dist v₁ x := by omega
  obtain ⟨q, hq, hqlen⟩ := hT.connected.exists_path_of_dist v₁ y
  have hx_not : x ∉ q.support := fun hx ↦ by
    have h1 : T.dist v₁ x ≤ (q.takeUntil x hx).length := T.dist_le _
    have h2 : (q.takeUntil x hx).length ≤ q.length := q.length_takeUntil_le_length hx
    omega
  have hy_supp : y ∈ p.support :=
    hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hadj hx_not
  exact hT.isAcyclic.eq_penultimate_of_adj_end hp hadj hy_supp

/-- Deleting `starCenterSlice v₁ r` from `T □ starGraph r` leaves an induced tree whenever `T` is a
tree: the `T`-layers away from `r` attach as branches to the single remaining center vertex
`(v₁, r)`. -/
theorem isTree_induce_compl_starCenterSlice {V U : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v₁ : V) (r : U) :
    ((T □ starGraph r).induce (starCenterSlice v₁ r)ᶜ).IsTree := by
  set F : Set (V × U) := (starCenterSlice v₁ r)ᶜ
  have hF_v₁ : ∀ u : U, (v₁, u) ∈ F := fun u h ↦ h.1 rfl
  have hF_ne : ∀ {u : U}, u ≠ r → ∀ v : V, (v, u) ∈ F := fun hu _ h ↦ hu h.2
  have hF_eq : ∀ {x : F}, x.1.2 = r → x.1.1 = v₁ := fun {x} hxr ↦ by
    by_contra hne
    exact x.2 ⟨hne, hxr⟩
  let x₀ : F := ⟨(v₁, r), hF_v₁ r⟩
  have hconn : ((T □ starGraph r).induce F).Connected := by
    have hreach : ∀ x : F, ((T □ starGraph r).induce F).Reachable x₀ x := by
      rintro ⟨⟨v, u⟩, hx⟩
      by_cases hur : u = r
      · have hv : v = v₁ := hF_eq (x := ⟨(v, u), hx⟩) hur
        subst hur hv
        exact Reachable.rfl
      · have hadj₀ : ((T □ starGraph r).induce F).Adj x₀ ⟨(v₁, u), hF_v₁ u⟩ :=
          boxProd_adj_right.mpr (starGraph_center_adj (Ne.symm hur))
        exact hadj₀.reachable.trans
          (reachable_induce_left_fiber hT.connected (hF_ne hur) v₁ v)
    exact @Connected.mk _ ((T □ starGraph r).induce F)
      (fun x y ↦ (hreach x).symm.trans (hreach y)) ⟨x₀⟩
  have hacyc : ((T □ starGraph r).induce F).IsAcyclic := by
    classical
    let height : F → ℕ := fun x ↦ if x.1.2 = r then 0 else 1 + T.dist v₁ x.1.1
    refine isAcyclic_of_forall_adj_le_eq height fun x y z hxy hxz hyx hzx ↦ ?_
    by_cases hxr : x.1.2 = r
    · have hy0 : height y = 0 := by
        dsimp only [height] at hyx ⊢
        simp only [hxr, ↓reduceIte] at hyx
        omega
      have hyr : y.1.2 = r := by
        by_contra hne
        dsimp only [height] at hy0
        simp only [hne, ↓reduceIte] at hy0
        omega
      have hxy_eq : y = x :=
        Subtype.ext (Prod.ext ((hF_eq hyr).trans (hF_eq hxr).symm) (hyr.trans hxr.symm))
      exact absurd hxy_eq.symm hxy.ne
    · by_cases hxv : x.1.1 = v₁
      · have hx1 : height x = 1 := by
          dsimp only [height]
          simp [hxr, hxv]
        have heq_x₀ : ∀ {w : F}, ((T □ starGraph r).induce F).Adj x w → height w ≤ height x →
            w = x₀ := by
          intro w hxw hwx
          have hxw' : (T □ starGraph r).Adj x.1 w.1 := hxw
          rw [hx1] at hwx
          rcases boxProd_adj.mp hxw' with ⟨hadjT, hu_eq⟩ | ⟨hadjS, hv_eq⟩
          · rw [hxv] at hadjT
            have hwr : w.1.2 ≠ r := hu_eq ▸ hxr
            have hd1 : T.dist v₁ w.1.1 = 1 := dist_eq_one_iff_adj.mpr hadjT
            dsimp only [height] at hwx
            simp only [hwr, ↓reduceIte, hd1] at hwx
            omega
          · have hwr : w.1.2 = r := (starGraph_adj.mp hadjS).2.resolve_left hxr
            exact Subtype.ext (Prod.ext (hv_eq.symm.trans hxv) hwr)
        exact (heq_x₀ hxy hyx).trans (heq_x₀ hxz hzx).symm
      · obtain ⟨p, hp, -⟩ := hT.connected.exists_path_of_dist v₁ x.1.1
        have heq_pen : ∀ {w : F}, ((T □ starGraph r).induce F).Adj x w → height w ≤ height x →
            w.1 = (p.penultimate, x.1.2) := by
          intro w hxw hwx
          have hxw' : (T □ starGraph r).Adj x.1 w.1 := hxw
          rcases boxProd_adj.mp hxw' with ⟨hadjT, hu_eq⟩ | ⟨hadjS, hv_eq⟩
          · have hwr : w.1.2 ≠ r := hu_eq ▸ hxr
            dsimp only [height] at hwx
            simp only [hwr, hxr, ↓reduceIte] at hwx
            exact Prod.ext (eq_penultimate_of_adj_of_dist_le hT hp hadjT (by omega))
              hu_eq.symm
          · have hwr : w.1.2 = r := (starGraph_adj.mp hadjS).2.resolve_left hxr
            exact absurd (hv_eq.trans (hF_eq hwr)) hxv
        exact Subtype.ext ((heq_pen hxy hyx).trans (heq_pen hxz hzx).symm)
  exact ⟨hconn, hacyc⟩

/-- For every tree `T`, vertex `v₁ : V`, and center `r : U`, `starCenterSlice v₁ r` is a feedback
vertex set of `T □ starGraph r`. -/
theorem isFeedbackVertexSet_starCenterSlice {V U : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v₁ : V) (r : U) :
    (T □ starGraph r).IsFeedbackVertexSet (starCenterSlice v₁ r) :=
  isFeedbackVertexSet_iff.mpr (isTree_induce_compl_starCenterSlice hT v₁ r).isAcyclic

/-- Universal star-product upper bound: for any finite tree `T` on `V` and any finite vertex type
`U` with center `r : U`, `(T □ starGraph r).decyclingNum ≤ Fintype.card V - 1`. -/
theorem decyclingNum_boxProd_starGraph_le {V U : Type*} [Fintype V] [Fintype U]
    {T : SimpleGraph V} (hT : T.IsTree) (r : U) :
    (T □ starGraph r).decyclingNum ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨v₁⟩ := hT.connected.nonempty
  let S : Finset (V × U) :=
    (Finset.univ.erase v₁).map ⟨fun v ↦ (v, r), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hS_coe : (S : Set (V × U)) = starCenterSlice v₁ r := by
    ext ⟨v, u⟩
    rw [Finset.mem_coe, Finset.mem_map, mem_starCenterSlice]
    refine ⟨fun ⟨w, hw, hwu⟩ ↦ ?_, fun ⟨hne, hur⟩ ↦ ⟨v, ?_, Prod.ext rfl hur.symm⟩⟩
    · exact ⟨(Prod.mk.inj hwu).1 ▸ (Finset.mem_erase.mp hw).1, (Prod.mk.inj hwu).2.symm⟩
    · exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩
  have hS_fvs : (T □ starGraph r).IsFeedbackVertexSet (S : Set (V × U)) :=
    hS_coe ▸ isFeedbackVertexSet_starCenterSlice hT v₁ r
  calc (T □ starGraph r).decyclingNum ≤ S.card := hS_fvs.decyclingNum_le_card
    _ = Fintype.card V - 1 := by simp [S]

/-- For any finite tree `T` on `V` and any finite star graph `S` on `U`,
`(T □ S).decyclingNum ≤ Fintype.card V - 1`. -/
theorem decyclingNum_boxProd_isStar_le {V U : Type*} [Fintype V] [Fintype U]
    {T : SimpleGraph V} {S : SimpleGraph U} (hT : T.IsTree) (hS : S.IsStar) :
    (T □ S).decyclingNum ≤ Fintype.card V - 1 := by
  obtain ⟨r, rfl⟩ := hS
  exact decyclingNum_boxProd_starGraph_le hT r

end StarSlice

/-! ### 3. Sharp Decycling Lower Bound, Wang–Wu Conjecture, and Star-Product Forest Number -/

section MainResults

/-- Complement duality identity: for every finite simple graph `G`, the decycling number and forest
number sum to `Fintype.card V`. -/
theorem decyclingNum_add_forestNum_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.decyclingNum + G.forestNum = Fintype.card V :=
  SimpleGraph.decyclingNum_add_forestNum G

/-- Sharp decycling lower bound for Cartesian products of finite trees: whenever `T` and `T'` are
finite trees with `Fintype.card V ≤ Fintype.card W`,
`Fintype.card V - 1 ≤ (T □ T').decyclingNum`. -/
theorem card_sub_one_le_decyclingNum_boxProd {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (hT : T.IsTree) (hT' : T'.IsTree)
    (hle : Fintype.card V ≤ Fintype.card W) :
    Fintype.card V - 1 ≤ (T □ T').decyclingNum := by
  by_cases hV : Fintype.card V ≤ 1
  · omega
  · refine le_decyclingNum_iff.mpr fun S hS ↦ ?_
    by_contra hlt
    obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ :=
      exists_two_empty_right_layers_of_card_add_two_le (S := S) (by omega)
    obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ :=
      exists_two_empty_left_layers_of_card_add_two_le (S := S) (by omega)
    exact not_isFeedbackVertexSet_of_two_disjoint_layers hT hT' hv hu hv₁ hv₂ hu₁ hu₂ hS

/-- For any finite tree `T` on `V` and finite star graph `S` on `U` with
`Fintype.card V ≤ Fintype.card U`, `(T □ S).decyclingNum = Fintype.card V - 1`. -/
theorem decyclingNum_boxProd_isStar_eq {V U : Type*} [Fintype V] [Fintype U]
    {T : SimpleGraph V} {S : SimpleGraph U}
    (hT : T.IsTree) (hS : S.IsStar) (hle : Fintype.card V ≤ Fintype.card U) :
    (T □ S).decyclingNum = Fintype.card V - 1 :=
  le_antisymm (decyclingNum_boxProd_isStar_le hT hS)
    (card_sub_one_le_decyclingNum_boxProd hT (isTree_of_isStar hS) hle)

/-- For any finite tree `T` of order `n` with `2 ≤ n ≤ n'`, the Cartesian product of `T` with the
canonical star graph on `Fin n'` has decycling number `n - 1`. -/
theorem decyclingNum_boxProd_starGraph_eq {V : Type*} [Fintype V]
    {T : SimpleGraph V} {n n' : ℕ}
    (hT : T.IsTree) (hn : Fintype.card V = n) (hn2 : 2 ≤ n) (hnn' : n ≤ n') :
    (T □ starGraph (⟨0, by omega⟩ : Fin n')).decyclingNum = n - 1 := by
  calc (T □ starGraph (⟨0, by omega⟩ : Fin n')).decyclingNum
      = Fintype.card V - 1 :=
        decyclingNum_boxProd_isStar_eq hT (isStar_starGraph _) (by simp [hn, hnn'])
    _ = n - 1 := by rw [hn]

/-- For finite trees `T` and `T'` of orders `n` and `n'` with `2 ≤ n ≤ n'`, the decycling number of
`T □ T'` is at least `n - 1`, and `T □ starGraph ⟨0, _⟩` on `Fin n'` attains `n - 1`. -/
theorem decyclingNum_boxProd_ge_and_eq_starGraph {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} {n n' : ℕ}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n')
    (hn2 : 2 ≤ n) (hnn' : n ≤ n') :
    n - 1 ≤ (T □ T').decyclingNum ∧
      (T □ starGraph (⟨0, by omega⟩ : Fin n')).decyclingNum = n - 1 := by
  refine ⟨?_, decyclingNum_boxProd_starGraph_eq hT hn hn2 hnn'⟩
  rw [← hn]
  exact card_sub_one_le_decyclingNum_boxProd hT hT' (by omega)

/-- Among finite trees of matching orders, Cartesian products of star graphs minimize the decycling
number: `(S □ S').decyclingNum ≤ (T □ T').decyclingNum` whenever `T, T'` are trees and `S, S'` are
stars of the same respective orders. -/
theorem decyclingNum_isStar_boxProd_le {V W U U' : Type*}
    [Fintype V] [Fintype W] [Fintype U] [Fintype U']
    {T : SimpleGraph V} {T' : SimpleGraph W} {S : SimpleGraph U} {S' : SimpleGraph U'}
    (hT : T.IsTree) (hT' : T'.IsTree) (hS : S.IsStar) (hS' : S'.IsStar)
    (hVU : Fintype.card V = Fintype.card U) (hWU' : Fintype.card W = Fintype.card U') :
    (S □ S').decyclingNum ≤ (T □ T').decyclingNum := by
  by_cases hle : Fintype.card V ≤ Fintype.card W
  · rw [decyclingNum_boxProd_isStar_eq (isTree_of_isStar hS) hS' (by omega), ← hVU]
    exact card_sub_one_le_decyclingNum_boxProd hT hT' hle
  · rw [decyclingNum_congr (boxProdComm S S'), decyclingNum_congr (boxProdComm T T'),
      decyclingNum_boxProd_isStar_eq (isTree_of_isStar hS') hS (by omega), ← hWU']
    exact card_sub_one_le_decyclingNum_boxProd hT' hT (by omega)

/-- For any finite trees `T` and `T'` of orders `n` and `n'`, the canonical star product
`S_n □ S_{n'}` has decycling number at most `(T □ T').decyclingNum`. -/
theorem decyclingNum_starGraph_boxProd_le {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} {n n' : ℕ}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n') :
    (starGraph (⟨0, hn ▸ Fintype.card_pos_iff.mpr hT.connected.nonempty⟩ : Fin n) □
      starGraph (⟨0, hn' ▸ Fintype.card_pos_iff.mpr hT'.connected.nonempty⟩ : Fin n')).decyclingNum
        ≤ (T □ T').decyclingNum :=
  decyclingNum_isStar_boxProd_le hT hT' (isStar_starGraph _) (isStar_starGraph _)
    (by simp [hn]) (by simp [hn'])

/-- Among finite trees of matching orders, Cartesian products of star graphs maximize the forest
number: `(T □ T').forestNum ≤ (S □ S').forestNum` whenever `T, T'` are trees and `S, S'` are stars
of the same respective orders. -/
theorem forestNum_boxProd_le_of_isStar {V W U U' : Type*}
    [Fintype V] [Fintype W] [Fintype U] [Fintype U']
    {T : SimpleGraph V} {T' : SimpleGraph W} {S : SimpleGraph U} {S' : SimpleGraph U'}
    (hT : T.IsTree) (hT' : T'.IsTree) (hS : S.IsStar) (hS' : S'.IsStar)
    (hVU : Fintype.card V = Fintype.card U) (hWU' : Fintype.card W = Fintype.card U') :
    (T □ T').forestNum ≤ (S □ S').forestNum := by
  have hdec := decyclingNum_isStar_boxProd_le hT hT' hS hS' hVU hWU'
  rw [forestNum_eq_card_sub_decyclingNum, forestNum_eq_card_sub_decyclingNum,
    Fintype.card_prod, Fintype.card_prod, ← hVU, ← hWU']
  omega

/-- Resolution of the Wang–Wu conjecture: for all finite trees `T` and `T'` of orders `n` and `n'`,
`(T □ T').forestNum ≤ (S_n □ S_{n'}).forestNum`. -/
theorem forestNum_boxProd_le_starGraph {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} {n n' : ℕ}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n') :
    (T □ T').forestNum ≤
      (starGraph (⟨0, hn ▸ Fintype.card_pos_iff.mpr hT.connected.nonempty⟩ : Fin n) □
        starGraph
          (⟨0, hn' ▸ Fintype.card_pos_iff.mpr hT'.connected.nonempty⟩ : Fin n')).forestNum :=
  forestNum_boxProd_le_of_isStar hT hT' (isStar_starGraph _) (isStar_starGraph _)
    (by simp [hn]) (by simp [hn'])

/-- Exact forest number of the Cartesian product of a finite tree `T` on `V` and a finite star
graph `S` on `U` when `Fintype.card V ≤ Fintype.card U`:
`(T □ S).forestNum = Fintype.card V * Fintype.card U - Fintype.card V + 1`. -/
theorem forestNum_boxProd_isStar_eq {V U : Type*} [Fintype V] [Fintype U]
    {T : SimpleGraph V} {S : SimpleGraph U}
    (hT : T.IsTree) (hS : S.IsStar) (hle : Fintype.card V ≤ Fintype.card U) :
    (T □ S).forestNum = Fintype.card V * Fintype.card U - Fintype.card V + 1 := by
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hmul : Fintype.card V ≤ Fintype.card V * Fintype.card U :=
    Nat.le_mul_of_pos_right _ (lt_of_lt_of_le hV_pos hle)
  rw [forestNum_eq_card_sub_decyclingNum, Fintype.card_prod,
    decyclingNum_boxProd_isStar_eq hT hS hle]
  omega

/-- For any finite nontrivial tree `T` on `V` and integer `n' ≥ Fintype.card V`, the Cartesian
product `T □ S_{n'}` has forest number `Fintype.card V * n' - Fintype.card V + 1`. -/
theorem forestNum_boxProd_starGraph_eq {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} {n' : ℕ} (hT : T.IsTree) (hn' : Fintype.card V ≤ n') :
    (T □ starGraph (⟨0, pos_of_gt (lt_of_lt_of_le Fintype.one_lt_card hn')⟩ : Fin n')).forestNum =
      Fintype.card V * n' - Fintype.card V + 1 := by
  simpa using forestNum_boxProd_isStar_eq hT
    (isStar_starGraph (⟨0, pos_of_gt (lt_of_lt_of_le Fintype.one_lt_card hn')⟩ : Fin n'))
    (by simpa using hn')

end MainResults

end Papers.arxiv_2501_06902
