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

public import Papers.arxiv_2503_11907.CriticalTrees
import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Recursive Families `𝒮` and `ℒ` and Atomic Maker–Breaker Critical Hypergraphs

Formalization of the recursive graph-join characterization of `𝒮` (Definition 6.6,
`main.tex:1215-1223`), the hypergraph join `(ℋ₁, e₁) + (ℋ₂, e₂)` and recursive hypergraph family
`ℒ` (Definition 6.7 `\label{def:cL}`, `main.tex:1225-1239`), the correspondence
`ℒ = {𝒩(S, V(S) \ X(S)) : S ∈ 𝒮}`, and Proposition 6.8 (`\label{prop:cL}`, `main.tex:1241-1244`)
from Section 6.3 of `arXiv:2503.11907v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2503.11907».graphVertexJoin`, `Papers.«arxiv-2503.11907».graphVertexJoinBlack`,
  `Papers.«arxiv-2503.11907».InClassSRec`, `Papers.«arxiv-2503.11907».inClassSRec_iff_inClassS`:
  recursive graph-join characterization of `𝒮` (Definition 6.6).
- `Papers.«arxiv-2503.11907».hypergraphEdgeJoin`,
  `Papers.«arxiv-2503.11907».oneUniformSingletonHypergraph`, `Papers.«arxiv-2503.11907».InClassL`:
  hypergraph join `(ℋ₁, e₁) + (ℋ₂, e₂)` and recursive critical hypergraph family `ℒ`
  (Definition 6.7, `\label{def:cL}`).
- `Papers.«arxiv-2503.11907».InClassL.exists_inClassSRec`,
  `Papers.«arxiv-2503.11907».InClassSRec.inClassL_closedNeighborHypergraph`,
  `Papers.«arxiv-2503.11907».isAtomicMakerBreakerCritical_of_inClassL`: equivalence between
  `ℒ` and `𝒩(S, V(S) \ X(S))` for `S ∈ 𝒮`, and Proposition 6.8 (`\label{prop:cL}`).
- `Papers.«arxiv-2503.11907».inClassL_closedNeighborHypergraph_pathGraph_three`: concrete witness.

## Source correspondence

- `main.tex` (`arXiv:2503.11907v1`): Section 6.3 (`main.tex:1209-1244`), Definition 6.6
  (recursive `𝒮`), Definition 6.7 (`\label{def:cL}`), and Proposition 6.8 (`\label{prop:cL}`).
-/

public section

namespace Papers.arxiv_2503_11907

open SimpleGraph Hypergraph

/-! ### 1. Graph Join `(G₁, x₁) + (G₂, x₂)` and Recursive Family `𝒮` -/

section RecursiveClassS
universe u

/-- The vertex join `(G₁, x₁) + (G₂, x₂)` on `V₁ ⊕ V₂ ⊕ PUnit.{u + 1}`, adding a fresh degree-`2`
vertex `.inr (.inr .unit)` adjacent solely to `.inl x₁` and `.inr (.inl x₂)`. -/
def graphVertexJoin {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (x₁ : V₁)
    (G₂ : SimpleGraph V₂) (x₂ : V₂) : SimpleGraph (V₁ ⊕ V₂ ⊕ PUnit.{u + 1}) where
  Adj
    | .inl u, .inl v => G₁.Adj u v
    | .inr (.inl u), .inr (.inl v) => G₂.Adj u v
    | .inl u, .inr (.inr _) => u = x₁
    | .inr (.inr _), .inl v => v = x₁
    | .inr (.inl u), .inr (.inr _) => u = x₂
    | .inr (.inr _), .inr (.inl v) => v = x₂
    | _, _ => False
  symm := ⟨fun a b h ↦ by
    rcases a with u | (u | ⟨⟩) <;> rcases b with v | (v | ⟨⟩) <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun a ↦ by rcases a with u | (u | ⟨⟩) <;> simp⟩

section GraphVertexJoinAPI
variable {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (x₁ : V₁) (G₂ : SimpleGraph V₂) (x₂ : V₂)

lemma graphVertexJoin_def (a b : V₁ ⊕ V₂ ⊕ PUnit.{u + 1}) :
    (graphVertexJoin G₁ x₁ G₂ x₂).Adj a b ↔
      match a, b with
      | .inl u, .inl v => G₁.Adj u v | .inr (.inl u), .inr (.inl v) => G₂.Adj u v
      | .inl u, .inr (.inr _) => u = x₁ | .inr (.inr _), .inl v => v = x₁
      | .inr (.inl u), .inr (.inr _) => u = x₂ | .inr (.inr _), .inr (.inl v) => v = x₂
      | _, _ => False := by rfl

@[simp] theorem graphVertexJoin_adj_inl_inl (u v : V₁) :
    (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inl u) (.inl v) ↔ G₁.Adj u v := by rfl
@[simp] theorem graphVertexJoin_adj_inr_inl_inr_inl (u v : V₂) :
    (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inr (.inl u)) (.inr (.inl v)) ↔ G₂.Adj u v := by rfl
@[simp] theorem graphVertexJoin_adj_inl_inr_inr (u : V₁) (p : PUnit.{u + 1}) :
    (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inl u) (.inr (.inr p)) ↔ u = x₁ := by rfl
@[simp] theorem graphVertexJoin_adj_inr_inr_inl (p : PUnit.{u + 1}) (v : V₁) :
    (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inr (.inr p)) (.inl v) ↔ v = x₁ := by rfl
@[simp] theorem graphVertexJoin_adj_inr_inl_inr_inr (u : V₂) (p : PUnit.{u + 1}) :
    (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inr (.inl u)) (.inr (.inr p)) ↔ u = x₂ := by rfl
@[simp] theorem graphVertexJoin_adj_inr_inr_inr_inl (p : PUnit.{u + 1}) (v : V₂) :
    (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inr (.inr p)) (.inr (.inl v)) ↔ v = x₂ := by rfl
@[simp] theorem graphVertexJoin_adj_inl_inr_inl (u : V₁) (v : V₂) :
    ¬ (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inl u) (.inr (.inl v)) := by simp [graphVertexJoin]
@[simp] theorem graphVertexJoin_adj_inr_inl_inl (u : V₂) (v : V₁) :
    ¬ (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inr (.inl u)) (.inl v) := by simp [graphVertexJoin]
theorem graphVertexJoin_adj_inr_inr_inr_inr (p q : PUnit.{u + 1}) :
    ¬ (graphVertexJoin G₁ x₁ G₂ x₂).Adj (.inr (.inr p)) (.inr (.inr q)) := by
  simp [graphVertexJoin]

/-- The combined black vertex set `X₁ ∪ X₂` inside `V₁ ⊕ V₂ ⊕ PUnit.{u + 1}`. -/
def graphVertexJoinBlack (X₁ : Set V₁) (X₂ : Set V₂) : Set (V₁ ⊕ V₂ ⊕ PUnit.{u + 1}) :=
  (Sum.inl '' X₁) ∪ ((Sum.inr ∘ Sum.inl) '' X₂)

lemma graphVertexJoinBlack_def (X₁ : Set V₁) (X₂ : Set V₂) :
    graphVertexJoinBlack X₁ X₂ = (Sum.inl '' X₁) ∪ ((Sum.inr ∘ Sum.inl) '' X₂) := by rfl

@[simp] theorem mem_graphVertexJoinBlack_inl {X₁ : Set V₁} {X₂ : Set V₂} {u : V₁} :
    Sum.inl u ∈ graphVertexJoinBlack X₁ X₂ ↔ u ∈ X₁ := by simp [graphVertexJoinBlack]
@[simp] theorem mem_graphVertexJoinBlack_inr_inl {X₁ : Set V₁} {X₂ : Set V₂} {v : V₂} :
    Sum.inr (.inl v) ∈ graphVertexJoinBlack X₁ X₂ ↔ v ∈ X₂ := by simp [graphVertexJoinBlack]
@[simp] theorem notMem_graphVertexJoinBlack_inr_inr {X₁ : Set V₁} {X₂ : Set V₂}
    {p : PUnit.{u + 1}} : Sum.inr (.inr p) ∉ graphVertexJoinBlack X₁ X₂ := by
  simp [graphVertexJoinBlack]

end GraphVertexJoinAPI

/-- Recursive definition of the subdivided-tree family `𝒮` (Definition 6.6, `main.tex:1217-1223`),
closed under graph isomorphism. -/
inductive InClassSRec : ∀ {W : Type u}, SimpleGraph W → Set W → Prop where
  | unit : InClassSRec (⊥ : SimpleGraph PUnit.{u + 1}) Set.univ
  | iso {W W' : Type u} {S : SimpleGraph W} {S' : SimpleGraph W'} {X : Set W}
      (h : InClassSRec S X) (e : S ≃g S') : InClassSRec S' (e '' X)
  | join {V₁ V₂ : Type u} {S₁ : SimpleGraph V₁} {S₂ : SimpleGraph V₂}
      {X₁ : Set V₁} {X₂ : Set V₂} (h₁ : InClassSRec S₁ X₁) {z₁ : V₁} (hz₁ : z₁ ∈ X₁)
      (h₂ : InClassSRec S₂ X₂) {z₂ : V₂} (hz₂ : z₂ ∈ X₂) :
      InClassSRec (graphVertexJoin S₁ z₁ S₂ z₂) (graphVertexJoinBlack X₁ X₂)

/-- Every recursively constructed graph in `𝒮` has finite vertex type. -/
theorem InClassSRec.finite {W : Type u} {F : SimpleGraph W} {X : Set W} (h : InClassSRec F X) :
    Finite W := by
  induction h with
  | unit => infer_instance
  | iso _ e ih => exact Finite.of_equiv _ e.toEquiv
  | join _ _ _ _ ih₁ ih₂ => have := ih₁; have := ih₂; infer_instance

private def subdivideGraphIsoOfIso {V W : Type u} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : subdivideGraph G ≃g subdivideGraph G' where
  toEquiv := Equiv.sumCongr e.toEquiv e.mapEdgeSet
  map_rel_iff' := fun {a b} ↦ by
    rcases a with x | ⟨s, _⟩ <;> rcases b with y | ⟨t, _⟩ <;>
      simp [Iso.mapEdgeSet, e.injective.eq_iff]

private lemma image_subdivideBlackSet_subdivideGraphIsoOfIso {V W : Type u} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') :
    subdivideGraphIsoOfIso e '' subdivideBlackSet G = subdivideBlackSet G' := by
  ext z; rcases z with w | ed <;> simp only [Set.mem_image, subdivideBlackSet_def, Set.mem_range]
  · exact ⟨fun _ ↦ ⟨w, rfl⟩,
      fun _ ↦ ⟨.inl (e.symm w), ⟨e.symm w, rfl⟩, by simp [subdivideGraphIsoOfIso]⟩⟩
  · exact ⟨(by rintro ⟨_, ⟨v, rfl⟩, h⟩; cases h), (by rintro ⟨_, h⟩; cases h)⟩

private def graphVertexJoinIso {V₁ V₂ W₁ W₂ : Type u} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂)
    (x₁ : V₁) (x₂ : V₂) :
    graphVertexJoin G₁ x₁ G₂ x₂ ≃g graphVertexJoin H₁ (e₁ x₁) H₂ (e₂ x₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv (Equiv.sumCongr e₂.toEquiv (Equiv.refl PUnit.{u + 1}))
  map_rel_iff' := fun {a b} ↦ by
    rcases a with u | (u | ⟨⟩) <;> rcases b with v | (v | ⟨⟩) <;>
      simp [e₁.map_rel_iff, e₂.map_rel_iff, e₁.injective.eq_iff, e₂.injective.eq_iff]

private def joinTree {U₁ U₂ : Type u} (T₁ : SimpleGraph U₁) (u₁ : U₁)
    (T₂ : SimpleGraph U₂) (u₂ : U₂) : SimpleGraph (U₁ ⊕ U₂) where
  Adj | .inl x, .inl y => T₁.Adj x y | .inr x, .inr y => T₂.Adj x y
      | .inl x, .inr y => x = u₁ ∧ y = u₂ | .inr x, .inl y => x = u₂ ∧ y = u₁
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h.symm⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

private def joinTreeSymmIso {U₁ U₂ : Type u} (T₁ : SimpleGraph U₁) (u₁ : U₁)
    (T₂ : SimpleGraph U₂) (u₂ : U₂) : joinTree T₁ u₁ T₂ u₂ ≃g joinTree T₂ u₂ T₁ u₁ where
  toEquiv := Equiv.sumComm U₁ U₂
  map_rel_iff' := fun {a b} ↦ by cases a <;> cases b <;> simp [joinTree]

private lemma isBridge_joinTree_inl {U₁ U₂ : Type u} {T₁ : SimpleGraph U₁} (hT₁ : T₁.IsTree)
    (u₁ : U₁) (T₂ : SimpleGraph U₂) (u₂ : U₂) {x y : U₁} (hab : T₁.Adj x y) :
    (joinTree T₁ u₁ T₂ u₂).IsBridge s(.inl x, .inl y) := by
  rw [isBridge_iff]; rintro ⟨p⟩
  let proj : U₁ ⊕ U₂ → U₁ := Sum.elim id (fun _ ↦ u₁)
  have hProj : ∀ {c d} (q : ((joinTree T₁ u₁ T₂ u₂).deleteEdges {s(.inl x, .inl y)}).Walk c d),
      (T₁.deleteEdges {s(x, y)}).Reachable (proj c) (proj d) := by
    intro c d q; induction q with
    | nil => exact Reachable.refl _
    | @cons c d _ hcd _ ih =>
      rw [deleteEdges_adj, Set.mem_singleton_iff] at hcd
      rcases c with c₁ | c₂ <;> rcases d with d₁ | d₂
      · refine Reachable.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hcd.1, fun h ↦ hcd.2 ?_⟩)) ih
        dsimp [proj] at h
        simp only [Set.mem_singleton_iff, Sym2.eq_iff] at h ⊢
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · rcases hcd.1 with ⟨rfl, _⟩; exact ih
      · rcases hcd.1 with ⟨_, rfl⟩; exact ih
      · exact ih
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT₁.isAcyclic hab) (hProj p)

private lemma isTree_joinTree {U₁ U₂ : Type u} {T₁ : SimpleGraph U₁} {T₂ : SimpleGraph U₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (u₁ : U₁) (u₂ : U₂) :
    (joinTree T₁ u₁ T₂ u₂).IsTree := by
  let J := joinTree T₁ u₁ T₂ u₂
  have : Nonempty (U₁ ⊕ U₂) := ⟨.inl u₁⟩
  have hEdge : J.Adj (.inl u₁) (.inr u₂) := ⟨rfl, rfl⟩
  have hReach : ∀ z : U₁ ⊕ U₂, J.Reachable (.inl u₁) z := fun
    | .inl x => (hT₁.connected u₁ x).map ⟨Sum.inl, fun h ↦ h⟩
    | .inr y => hEdge.reachable.trans ((hT₂.connected u₂ y).map ⟨Sum.inr, fun h ↦ h⟩)
  have hCross : J.IsBridge s(.inl u₁, .inr u₂) := by
    rw [isBridge_iff]; rintro ⟨p⟩
    have hPres : ∀ {c d} (q : (J.deleteEdges {s(.inl u₁, .inr u₂)}).Walk c d),
        c.isLeft ↔ d.isLeft := by
      intro c d q; induction q with
      | nil => exact Iff.rfl
      | @cons c d _ hcd _ ih =>
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hcd
        rcases c with _ | _ <;> rcases d with _ | _
        · exact ih
        · rcases hcd.1 with ⟨rfl, rfl⟩; exact (hcd.2 rfl).elim
        · rcases hcd.1 with ⟨rfl, rfl⟩; exact (hcd.2 Sym2.eq_swap).elim
        · exact ih
    simpa using hPres p
  refine ⟨⟨fun a b ↦ (hReach a).symm.trans (hReach b)⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with x | x <;> rcases b with y | y
  · exact isBridge_joinTree_inl hT₁ u₁ T₂ u₂ hab
  · rcases hab with ⟨rfl, rfl⟩; exact hCross
  · rcases hab with ⟨rfl, rfl⟩; rw [Sym2.eq_swap]; exact hCross
  · have hBr := isBridge_joinTree_inl hT₂ u₂ T₁ u₁ hab
    let e := joinTreeSymmIso T₁ u₁ T₂ u₂
    rw [isBridge_iff] at hBr ⊢; rintro ⟨p⟩
    refine hBr ⟨(p.map ⟨e, fun {c d} hcd ↦ ?_⟩).copy rfl rfl⟩
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hcd ⊢
    exact ⟨e.map_rel_iff.mpr hcd.1, fun h ↦ hcd.2 (Sym2.map.injective e.injective
      (by simpa [e, joinTreeSymmIso] using h))⟩

private noncomputable def joinTreeEdgeEquiv {U₁ U₂ : Type u} (T₁ : SimpleGraph U₁) (u₁ : U₁)
    (T₂ : SimpleGraph U₂) (u₂ : U₂) :
    (T₁.edgeSet ⊕ T₂.edgeSet) ⊕ PUnit.{u + 1} ≃ (joinTree T₁ u₁ T₂ u₂).edgeSet := by
  let f : (T₁.edgeSet ⊕ T₂.edgeSet) ⊕ PUnit.{u + 1} → (joinTree T₁ u₁ T₂ u₂).edgeSet
    | .inl (.inl ⟨s, hs⟩) =>
        ⟨Sym2.map Sum.inl s, by induction s using Sym2.ind with | _ a b => exact hs⟩
    | .inl (.inr ⟨s, hs⟩) =>
        ⟨Sym2.map Sum.inr s, by induction s using Sym2.ind with | _ a b => exact hs⟩
    | .inr _ => ⟨s(.inl u₁, .inr u₂), ⟨rfl, rfl⟩⟩
  have hNeLR {s₁ : Sym2 U₁} {s₂ : Sym2 U₂} : Sym2.map Sum.inl s₁ ≠ Sym2.map Sum.inr s₂ := by
    induction s₁ using Sym2.ind with | _ x _ =>
      intro h; rcases Sym2.mem_map.mp (h ▸ Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left _ _, rfl⟩)
        with ⟨_, _, h'⟩; cases h'
  have hNeL {e₁ : T₁.edgeSet} : Sym2.map Sum.inl e₁.1 ≠ s(.inl u₁, .inr u₂) := by
    rcases e₁ with ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
      intro h; have hx : Sum.inl x ∈ s(.inl u₁, .inr u₂) := h ▸ by simp
      have hy : Sum.inl y ∈ s(.inl u₁, .inr u₂) := h ▸ by simp
      simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hx hy
      exact T₁.ne_of_adj hs (hx.trans hy.symm)
  have hNeR {e₂ : T₂.edgeSet} : Sym2.map Sum.inr e₂.1 ≠ s(.inl u₁, .inr u₂) := by
    rcases e₂ with ⟨s, hs⟩; induction s using Sym2.ind with | _ x y =>
      intro h; have hx : Sum.inr x ∈ s(.inl u₁, .inr u₂) := h ▸ by simp
      have hy : Sum.inr y ∈ s(.inl u₁, .inr u₂) := h ▸ by simp
      simp only [Sym2.mem_iff, Sum.inr.injEq, reduceCtorEq, false_or] at hx hy
      exact T₂.ne_of_adj hs (hx.trans hy.symm)
  refine Equiv.ofBijective f ⟨fun a b h ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · have hV := congrArg Subtype.val h
    rcases a with (e₁ | e₁) | ⟨⟩ <;> rcases b with (e₂ | e₂) | ⟨⟩
    · exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Sym2.map.injective Sum.inl_injective hV))
    · exact (hNeLR hV).elim
    · exact (hNeL hV).elim
    · exact (hNeLR hV.symm).elim
    · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Sym2.map.injective Sum.inr_injective hV))
    · exact (hNeR hV).elim
    · exact (hNeL hV.symm).elim
    · exact (hNeR hV.symm).elim
    · rfl
  · induction s using Sym2.ind with | _ a b => rcases a with x | x <;> rcases b with y | y
      <;> [exact ⟨.inl (.inl ⟨s(x, y), hs⟩), rfl⟩;
        (rcases hs with ⟨rfl, rfl⟩; exact ⟨.inr .unit, rfl⟩);
        (rcases hs with ⟨rfl, rfl⟩; exact ⟨.inr .unit, Subtype.ext Sym2.eq_swap⟩);
        exact ⟨.inl (.inr ⟨s(x, y), hs⟩), rfl⟩]

private noncomputable def subdivideGraphJoinTreeIso {U₁ U₂ : Type u} (T₁ : SimpleGraph U₁)
    (u₁ : U₁) (T₂ : SimpleGraph U₂) (u₂ : U₂) :
    subdivideGraph (joinTree T₁ u₁ T₂ u₂) ≃g
      graphVertexJoin (subdivideGraph T₁) (.inl u₁) (subdivideGraph T₂) (.inl u₂) := by
  let ee := joinTreeEdgeEquiv T₁ u₁ T₂ u₂
  let toF : (U₁ ⊕ U₂) ⊕ (joinTree T₁ u₁ T₂ u₂).edgeSet →
      (U₁ ⊕ T₁.edgeSet) ⊕ (U₂ ⊕ T₂.edgeSet) ⊕ PUnit.{u + 1}
    | .inl (.inl x) => .inl (.inl x)
    | .inl (.inr y) => .inr (.inl (.inl y))
    | .inr e => match ee.symm e with
      | .inl (.inl e₁) => .inl (.inr e₁)
      | .inl (.inr e₂) => .inr (.inl (.inr e₂))
      | .inr p => .inr (.inr p)
  let invF : (U₁ ⊕ T₁.edgeSet) ⊕ (U₂ ⊕ T₂.edgeSet) ⊕ PUnit.{u + 1} →
      (U₁ ⊕ U₂) ⊕ (joinTree T₁ u₁ T₂ u₂).edgeSet
    | .inl (.inl x) => .inl (.inl x) | .inl (.inr e₁) => .inr (ee (.inl (.inl e₁)))
    | .inr (.inl (.inl y)) => .inl (.inr y) | .inr (.inl (.inr e₂)) => .inr (ee (.inl (.inr e₂)))
    | .inr (.inr p) => .inr (ee (.inr p))
  have hL : Function.LeftInverse invF toF := by
    rintro ((x | y) | e); · rfl
    · rfl
    · dsimp [toF]; cases h : ee.symm e with
      | inl e' => cases e' <;> simp [invF, ← h] | inr p => simp [invF, ← h]
  have hR : Function.RightInverse invF toF := by
    rintro ((x | e₁) | ((y | e₂) | p)) <;> simp [invF, toF]
  refine ⟨⟨toF, invF, hL, hR⟩, fun {a b} ↦ ?_⟩
  have hVE : ∀ (w : U₁ ⊕ U₂) (e : (joinTree T₁ u₁ T₂ u₂).edgeSet),
      (graphVertexJoin (subdivideGraph T₁) (.inl u₁) (subdivideGraph T₂) (.inl u₂)).Adj
        (toF (.inl w)) (toF (.inr e)) ↔
      (subdivideGraph (joinTree T₁ u₁ T₂ u₂)).Adj (.inl w) (.inr e) := fun w e ↦ by
    rw [subdivideGraph_adj_inl_inr]
    have hEq := ee.apply_symm_apply e
    dsimp [toF]
    rcases hSym : ee.symm e with (e₁ | e₂) | p <;>
      have hVal := congrArg Subtype.val (hSym ▸ hEq)
    · change Sym2.map Sum.inl e₁.1 = e.1 at hVal; rw [← hVal]
      rcases w with x | y <;> simp [Sym2.mem_map]
    · change Sym2.map Sum.inr e₂.1 = e.1 at hVal; rw [← hVal]
      rcases w with x | y <;> simp [Sym2.mem_map]
    · change s(.inl u₁, .inr u₂) = e.1 at hVal; rw [← hVal]
      rcases w with x | y <;> simp [Sym2.mem_iff]
  rcases a with w | e <;> rcases b with w' | e'
  · rcases w with x | y <;> rcases w' with x' | y' <;> simp [toF]
  · exact hVE w e'
  · exact SimpleGraph.adj_comm .. |>.trans ((hVE w' e).trans (SimpleGraph.adj_comm ..))
  · dsimp [toF]
    rcases ee.symm e with (e₁ | e₂) | p <;> rcases ee.symm e' with (e₁' | e₂') | p' <;> simp

private lemma image_subdivideBlackSet_subdivideGraphJoinTreeIso {U₁ U₂ : Type u}
    (T₁ : SimpleGraph U₁) (u₁ : U₁) (T₂ : SimpleGraph U₂) (u₂ : U₂) :
    subdivideGraphJoinTreeIso T₁ u₁ T₂ u₂ '' subdivideBlackSet (joinTree T₁ u₁ T₂ u₂) =
      graphVertexJoinBlack (subdivideBlackSet T₁) (subdivideBlackSet T₂) := by
  ext z; rcases z with (x | e₁) | ((y | e₂) | p) <;>
    simp only [Set.mem_image, subdivideBlackSet_def, Set.mem_range]
  · exact ⟨fun _ ↦ mem_graphVertexJoinBlack_inl.mpr ⟨x, rfl⟩,
      fun _ ↦ ⟨.inl (.inl x), ⟨.inl x, rfl⟩, rfl⟩⟩
  · exact ⟨(by rintro ⟨_, ⟨a, rfl⟩, h⟩; cases a <;> cases h), fun h ↦ by
      rw [mem_graphVertexJoinBlack_inl, Set.mem_range] at h; rcases h with ⟨_, h⟩; cases h⟩
  · exact ⟨fun _ ↦ mem_graphVertexJoinBlack_inr_inl.mpr ⟨y, rfl⟩,
      fun _ ↦ ⟨.inl (.inr y), ⟨.inr y, rfl⟩, rfl⟩⟩
  · exact ⟨(by rintro ⟨_, ⟨a, rfl⟩, h⟩; cases a <;> cases h), fun h ↦ by
      rw [mem_graphVertexJoinBlack_inr_inl, Set.mem_range] at h; rcases h with ⟨_, h⟩; cases h⟩
  · exact ⟨(by rintro ⟨_, ⟨a, rfl⟩, h⟩; cases a <;> cases h),
      fun h ↦ False.elim (notMem_graphVertexJoinBlack_inr_inr h)⟩

/-- Every recursively constructed graph in `𝒮` belongs to `InClassS`. -/
theorem InClassSRec.inClassS {W : Type u} {F : SimpleGraph W} {X : Set W}
    (h : InClassSRec F X) : InClassS F X := by
  induction h with
  | unit =>
    refine inClassS_iff_exists_tree.mpr ⟨PUnit.{u + 1}, ⊥,
      subdivideGraphBotIsoOfSubsingleton (⊥ : SimpleGraph PUnit.{u + 1}),
      SimpleGraph.IsTree.of_subsingleton, ?_⟩
    ext ⟨⟩; simp [subdivideBlackSet_def]
  | iso _ e ih => exact (inClassS_iso_iff e _).mpr ih
  | @join V₁ V₂ S₁ S₂ X₁ X₂ _ z₁ hz₁ _ z₂ hz₂ ih₁ ih₂ =>
    obtain ⟨U₁, T₁, e₁, hT₁, hX₁⟩ := inClassS_iff_exists_tree.mp ih₁
    obtain ⟨U₂, T₂, e₂, hT₂, hX₂⟩ := inClassS_iff_exists_tree.mp ih₂
    have hz₁' : z₁ ∈ e₁ '' subdivideBlackSet T₁ := hX₁.symm ▸ hz₁
    have hz₂' : z₂ ∈ e₂ '' subdivideBlackSet T₂ := hX₂.symm ▸ hz₂
    rw [Set.mem_image] at hz₁' hz₂'
    obtain ⟨_, hw₁, rfl⟩ := hz₁'; obtain ⟨_, hw₂, rfl⟩ := hz₂'
    rw [subdivideBlackSet_def] at hw₁ hw₂; obtain ⟨u₁, rfl⟩ := hw₁; obtain ⟨u₂, rfl⟩ := hw₂
    let jIso := graphVertexJoinIso e₁ e₂ (.inl u₁) (.inl u₂)
    let iso := (subdivideGraphJoinTreeIso T₁ u₁ T₂ u₂).trans jIso
    refine inClassS_iff_exists_tree.mpr ⟨U₁ ⊕ U₂, joinTree T₁ u₁ T₂ u₂, iso,
      isTree_joinTree hT₁ hT₂ u₁ u₂, ?_⟩
    have hComp : (⇑iso : _ → _) = ⇑jIso ∘ ⇑(subdivideGraphJoinTreeIso T₁ u₁ T₂ u₂) :=
      funext fun _ ↦ RelIso.trans_apply _ _ _
    rw [hComp, Set.image_comp, image_subdivideBlackSet_subdivideGraphJoinTreeIso,
      graphVertexJoinBlack_def, Set.image_union, ← Set.image_comp, ← Set.image_comp,
      show (⇑jIso ∘ Sum.inl : _ → _) = Sum.inl ∘ ⇑e₁ from rfl,
      show (⇑jIso ∘ Sum.inr ∘ Sum.inl : _ → _) = (Sum.inr ∘ Sum.inl) ∘ ⇑e₂ from rfl,
      Set.image_comp, Set.image_comp, hX₁, hX₂, graphVertexJoinBlack_def]

private lemma isTree_induce_splitSide {W : Type u} {T : SimpleGraph W} (hT : T.IsTree)
    {u v : W} (hadj : T.Adj u v) : (T.induce (hT.splitSide u v)).IsTree := by
  classical
  let S := hT.splitSide u v; let r₀ : S := ⟨u, hT.self_mem_splitSide u v⟩
  refine ⟨(connected_iff _).mpr ⟨?_, ⟨r₀⟩⟩, hT.isAcyclic.induce S⟩
  have hWalk : ∀ {a b : Option S} (q : (hT.splitTree u v).Walk a b), q.IsPath →
      ∀ x y : S, a = some x → b = some y → (T.induce S).Reachable x y := by
    intro a b q hq; induction q with
    | nil => intro x y ha hb; subst ha; cases hb; exact Reachable.refl _
    | @cons a b c hab q' ih =>
      intro x y ha hb; cases b with
      | some w =>
        subst ha
        have hAdj : (T.induce S).Adj x w := (hT.splitTree_adj_some_some u v x w).mp hab
        exact hAdj.reachable.trans (ih hq.of_cons w y rfl hb)
      | none =>
        cases q' with
        | nil => cases hb
        | @cons _ d _ hbd _ =>
          rcases d with _ | w
          · simp at hbd
          · subst ha
            have hx : x = r₀ := Subtype.ext ((hT.splitTree_adj_some_none u v x).mp hab)
            have hw : w = r₀ := Subtype.ext ((hT.splitTree_adj_none_some u v w).mp hbd)
            subst hx hw; have hN := hq.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hN
            exact (hN.1 (Or.inr (by simp))).elim
  have hReach : ∀ x : S, (T.induce S).Reachable r₀ x := fun x ↦ by
    obtain ⟨w⟩ := (hT.isTree_splitTree hadj).connected (some r₀) (some x)
    exact hWalk w.toPath.1 w.toPath.2 r₀ x rfl rfl
  exact fun x y ↦ (hReach x).symm.trans (hReach y)

/-- **Recursive characterization of `𝒮`**: on finite vertex types,
`InClassSRec F X ↔ InClassS F X`. -/
theorem inClassSRec_iff_inClassS {W : Type u} [Finite W] {F : SimpleGraph W} {X : Set W} :
    InClassSRec F X ↔ InClassS F X := by
  classical
  refine ⟨InClassSRec.inClassS, fun hInS ↦ ?_⟩
  suffices hTree : ∀ n : ℕ, ∀ {U : Type u} [Fintype U] {T : SimpleGraph U},
      Fintype.card U = n → T.IsTree → InClassSRec (subdivideGraph T) (subdivideBlackSet T) by
    obtain ⟨T, e, hT, hX⟩ := inClassS_iff.mp hInS
    have : Fintype X := Fintype.ofFinite X
    exact hX ▸ InClassSRec.iso (hTree (Fintype.card X) rfl hT) e
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro U _ T hCard hT; by_cases hOne : Fintype.card U ≤ 1
  · have hSub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp hOne
    obtain ⟨u₀⟩ := hT.connected.nonempty
    let e₀ : (⊥ : SimpleGraph PUnit.{u + 1}) ≃g T :=
      { toFun := fun _ ↦ u₀, invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ rfl,
        right_inv := fun u ↦ Subsingleton.elim u₀ u,
        map_rel_iff' := fun {a b} ↦ by
          simp only [SimpleGraph.bot_adj]
          exact ⟨fun h ↦ False.elim (T.ne_of_adj h (Subsingleton.elim _ _)), False.elim⟩ }
    let iso := e₀.trans (subdivideGraphBotIsoOfSubsingleton T).symm
    have hImg : iso '' Set.univ = subdivideBlackSet T := by
      ext z; rcases z with w | ⟨e, he⟩
      · simp only [Set.mem_image, Set.mem_univ, true_and, mem_subdivideBlackSet_inl, iff_true]
        refine ⟨.unit, (subdivideGraphBotIsoOfSubsingleton T).injective ?_⟩
        rw [subdivideGraphBotIsoOfSubsingleton_apply_inl]
        exact (RelIso.apply_symm_apply _ _).trans (Subsingleton.elim _ _)
      · induction e using Sym2.ind with | _ a b =>
          exact False.elim (T.ne_of_adj (T.mem_edgeSet.mp he) (Subsingleton.elim a b))
    exact hImg ▸ InClassSRec.iso InClassSRec.unit iso
  · have hNontriv : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, b, hab⟩ := exists_pair_ne U; obtain ⟨p⟩ := hT.connected a b
    let u₁ : U := a; let u₂ : U := p.snd
    have hadj : T.Adj u₁ u₂ := p.adj_snd (Walk.not_nil_of_ne hab)
    let S₁ := hT.splitSide u₁ u₂; let S₂ := hT.splitSide u₂ u₁
    let T₁ := T.induce S₁; let T₂ := T.induce S₂
    let r₁ : S₁ := ⟨u₁, hT.self_mem_splitSide u₁ u₂⟩
    let r₂ : S₂ := ⟨u₂, hT.self_mem_splitSide u₂ u₁⟩
    have hCard₁ : Fintype.card S₁ < n := hCard ▸
      Fintype.card_subtype_lt (p := fun w ↦ w ∈ S₁) (hT.notMem_splitSide_of_adj hadj)
    have hCard₂ : Fintype.card S₂ < n := hCard ▸
      Fintype.card_subtype_lt (p := fun w ↦ w ∈ S₂) (hT.notMem_splitSide_of_adj hadj.symm)
    have hRecJoin := InClassSRec.join (ih _ hCard₁ rfl (isTree_induce_splitSide hT hadj))
      (mem_subdivideBlackSet_inl T₁ r₁) (ih _ hCard₂ rfl (isTree_induce_splitSide hT hadj.symm))
      (mem_subdivideBlackSet_inl T₂ r₂)
    let eSplit : joinTree T₁ r₁ T₂ r₂ ≃g T :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun w ↦ if hw : w ∈ S₁ then .inl ⟨w, hw⟩ else
          .inr ⟨w, by change w ∈ hT.splitSide u₂ u₁; rwa [← hT.compl_splitSide hadj]⟩
        left_inv := fun
          | .inl x => by simp [x.2]
          | .inr y => by
            have hy : y.1 ∉ S₁ := Set.disjoint_left.mp (hT.disjoint_splitSide hadj).symm y.2
            simp [hy]
        right_inv := fun w ↦ by by_cases hw : w ∈ S₁ <;> simp [hw]
        map_rel_iff' := fun {c d} ↦ by
          rcases c with x | x <;> rcases d with y | y <;> dsimp [Sum.elim]
          · rfl
          · exact ⟨fun hxy ↦ let h := hT.eq_endpoints_of_adj_of_mem_splitSide hadj hxy x.2 y.2
              ⟨Subtype.ext h.1, Subtype.ext h.2⟩,
              fun ⟨hx, hy⟩ ↦ by cases hx; cases hy; exact hadj⟩
          · exact ⟨fun hxy ↦
              let h := hT.eq_endpoints_of_adj_of_mem_splitSide hadj.symm hxy x.2 y.2
              ⟨Subtype.ext h.1, Subtype.ext h.2⟩,
              fun ⟨hx, hy⟩ ↦ by cases hx; cases hy; exact hadj.symm⟩
          · rfl }
    let jIso := subdivideGraphJoinTreeIso T₁ r₁ T₂ r₂
    let iso := jIso.symm.trans (subdivideGraphIsoOfIso eSplit)
    have hPre : ⇑jIso.symm '' graphVertexJoinBlack (subdivideBlackSet T₁) (subdivideBlackSet T₂) =
        subdivideBlackSet (joinTree T₁ r₁ T₂ r₂) := by
      rw [← image_subdivideBlackSet_subdivideGraphJoinTreeIso T₁ r₁ T₂ r₂]
      exact (RelIso.toEquiv jIso).symm_image_image _
    have hImg : ⇑iso '' graphVertexJoinBlack (subdivideBlackSet T₁) (subdivideBlackSet T₂) =
        subdivideBlackSet T := by
      rw [show (⇑iso : _ → _) = ⇑(subdivideGraphIsoOfIso eSplit) ∘ ⇑jIso.symm from rfl,
        Set.image_comp, hPre, image_subdivideBlackSet_subdivideGraphIsoOfIso]
    exact hImg ▸ InClassSRec.iso hRecJoin iso

end RecursiveClassS

/-! ### 2. Hypergraph Join `(ℋ₁, e₁) + (ℋ₂, e₂)` and Family `ℒ` (Definition 6.7, `def:cL`) -/

section RecursiveClassL
universe u

/-- The hypergraph join `(H₁, e₁) + (H₂, e₂)` on `V₁ ⊕ V₂ ⊕ PUnit.{u + 1}` (`main.tex:1225-1228`),
adding a fresh vertex `.inr (.inr .unit)` into both distinguished edges `e₁` and `e₂`. -/
def hypergraphEdgeJoin {V₁ V₂ : Type u} (H₁ : Hypergraph V₁) (e₁ : Set V₁)
    (H₂ : Hypergraph V₂) (e₂ : Set V₂) : Hypergraph (V₁ ⊕ V₂ ⊕ PUnit.{u + 1}) where
  vertexSet := (Sum.inl '' V(H₁)) ∪ ((Sum.inr ∘ Sum.inl) '' V(H₂)) ∪ {.inr (.inr PUnit.unit)}
  edgeSet := (Set.image Sum.inl '' (E(H₁) \ {e₁})) ∪
    (Set.image (Sum.inr ∘ Sum.inl) '' (E(H₂) \ {e₂})) ∪
    {insert (.inr (.inr PUnit.unit)) (Sum.inl '' (e₁ ∩ V(H₁))),
     insert (.inr (.inr PUnit.unit)) ((Sum.inr ∘ Sum.inl) '' (e₂ ∩ V(H₂)))}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ((⟨a, ⟨ha, _⟩, rfl⟩ | ⟨b, ⟨hb, _⟩, rfl⟩) | (rfl | rfl))
    · exact (Set.image_mono (H₁.subset_vertexSet_of_mem_edgeSet ha)).trans
        (Set.subset_union_left.trans Set.subset_union_left)
    · exact (Set.image_mono (H₂.subset_vertexSet_of_mem_edgeSet hb)).trans
        (Set.subset_union_right.trans Set.subset_union_left)
    · exact Set.insert_subset (Set.mem_union_right _ (Set.mem_singleton _))
        ((Set.image_mono Set.inter_subset_right).trans
          (Set.subset_union_left.trans Set.subset_union_left))
    · exact Set.insert_subset (Set.mem_union_right _ (Set.mem_singleton _))
        ((Set.image_mono Set.inter_subset_right).trans
          (Set.subset_union_right.trans Set.subset_union_left))

@[simp] theorem hypergraphEdgeJoin_vertexSet {V₁ V₂ : Type u} (H₁ : Hypergraph V₁) (e₁ : Set V₁)
    (H₂ : Hypergraph V₂) (e₂ : Set V₂) :
    V(hypergraphEdgeJoin H₁ e₁ H₂ e₂) =
      (Sum.inl '' V(H₁)) ∪ ((Sum.inr ∘ Sum.inl) '' V(H₂)) ∪ {.inr (.inr PUnit.unit)} := by rfl

theorem mem_hypergraphEdgeJoin_edgeSet_iff {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {e₁ : Set V₁}
    {H₂ : Hypergraph V₂} {e₂ : Set V₂} (he₁ : e₁ ⊆ V(H₁)) (he₂ : e₂ ⊆ V(H₂))
    {e : Set (V₁ ⊕ V₂ ⊕ PUnit.{u + 1})} :
    e ∈ E(hypergraphEdgeJoin H₁ e₁ H₂ e₂) ↔
      (∃ a ∈ E(H₁) \ {e₁}, Sum.inl '' a = e) ∨
      (∃ b ∈ E(H₂) \ {e₂}, (Sum.inr ∘ Sum.inl) '' b = e) ∨
      e = insert (.inr (.inr PUnit.unit)) (Sum.inl '' e₁) ∨
      e = insert (.inr (.inr PUnit.unit)) ((Sum.inr ∘ Sum.inl) '' e₂) := by
  simp only [hypergraphEdgeJoin, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.inter_eq_left.mpr he₁, Set.inter_eq_left.mpr he₂, or_assoc]

/-- The `1`-uniform singleton hypergraph `ℋ¹` on `PUnit.{u + 1}` (`main.tex:1230`). -/
def oneUniformSingletonHypergraph : Hypergraph PUnit.{u + 1} where
  vertexSet := Set.univ; edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp] theorem oneUniformSingletonHypergraph_vertexSet :
    V(oneUniformSingletonHypergraph.{u}) = Set.univ := by rfl
@[simp] theorem oneUniformSingletonHypergraph_edgeSet :
    E(oneUniformSingletonHypergraph.{u}) = {Set.univ} := by rfl

/-- The recursive hypergraph family `ℒ` (Definition 6.7 `\label{def:cL}`, `main.tex:1232-1239`),
closed under injective vertex relabelings. -/
inductive InClassL : ∀ {W : Type u}, Hypergraph W → Prop where
  | unit : InClassL oneUniformSingletonHypergraph
  | image {W W' : Type u} {H : Hypergraph W} (h : InClassL H) (f : W → W')
      (hf : Set.InjOn f V(H)) : InClassL (H.image f)
  | join {V₁ V₂ : Type u} {H₁ : Hypergraph V₁} {H₂ : Hypergraph V₂}
      (h₁ : InClassL H₁) {e₁ : Set V₁} (he₁ : e₁ ∈ E(H₁))
      (h₂ : InClassL H₂) {e₂ : Set V₂} (he₂ : e₂ ∈ E(H₂)) :
      InClassL (hypergraphEdgeJoin H₁ e₁ H₂ e₂)

end RecursiveClassL

/-! ### 3. Correspondence `ℒ = {𝒩(S, V(S) \ X(S)) : S ∈ 𝒮}` and Proposition 6.8 (`prop:cL`) -/

section ClassLCorrespondence
universe u

private lemma graphVertexJoin_closedNeighborSet_inl {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁)
    (x₁ : V₁) (G₂ : SimpleGraph V₂) (x₂ : V₂) (u : V₁) [DecidableEq V₁] :
    (graphVertexJoin G₁ x₁ G₂ x₂).closedNeighborSet (.inl u) =
      if u = x₁ then insert (.inr (.inr PUnit.unit)) (Sum.inl '' G₁.closedNeighborSet u)
      else Sum.inl '' G₁.closedNeighborSet u := by
  ext z; rcases z with w | (w | ⟨⟩) <;> split_ifs with hu <;>
    simp [SimpleGraph.mem_closedNeighborSet, hu, eq_comm]

private lemma graphVertexJoin_closedNeighborSet_inr_inl {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁)
    (x₁ : V₁) (G₂ : SimpleGraph V₂) (x₂ : V₂) (v : V₂) [DecidableEq V₂] :
    (graphVertexJoin G₁ x₁ G₂ x₂).closedNeighborSet (.inr (.inl v)) =
      if v = x₂ then
        insert (.inr (.inr PUnit.unit)) ((Sum.inr ∘ Sum.inl) '' G₂.closedNeighborSet v)
      else (Sum.inr ∘ Sum.inl) '' G₂.closedNeighborSet v := by
  ext z; rcases z with w | (w | ⟨⟩) <;> split_ifs with hv <;>
    simp [SimpleGraph.mem_closedNeighborSet, hv, eq_comm]

private lemma closedNeighborHypergraph_graphVertexJoin {V₁ V₂ : Type u} [Finite V₁] [Finite V₂]
    {S₁ : SimpleGraph V₁} {X₁ : Set V₁} (hS₁ : InClassS S₁ X₁) {z₁ : V₁} (hz₁ : z₁ ∈ X₁)
    {S₂ : SimpleGraph V₂} {X₂ : Set V₂} (hS₂ : InClassS S₂ X₂) {z₂ : V₂} (hz₂ : z₂ ∈ X₂) :
    closedNeighborHypergraph (graphVertexJoin S₁ z₁ S₂ z₂) (graphVertexJoinBlack X₁ X₂)ᶜ =
      hypergraphEdgeJoin (closedNeighborHypergraph S₁ X₁ᶜ) (S₁.closedNeighborSet z₁)
        (closedNeighborHypergraph S₂ X₂ᶜ) (S₂.closedNeighborSet z₂) := by
  classical
  have hInj₁ : Set.InjOn S₁.closedNeighborSet X₁ := by
    have hA := (isAtomicMBDCritical_tree_iff hS₁.isTree).mpr ⟨X₁, hS₁, rfl⟩
    simpa using (isAtomicMBDCritical_iff.mp hA).1.injOn_closedNeighborSet_compl
  have hInj₂ : Set.InjOn S₂.closedNeighborSet X₂ := by
    have hA := (isAtomicMBDCritical_tree_iff hS₂.isTree).mpr ⟨X₂, hS₂, rfl⟩
    simpa using (isAtomicMBDCritical_iff.mp hA).1.injOn_closedNeighborSet_compl
  ext e
  · rcases e with _ | (_ | ⟨⟩) <;> simp
  · rw [mem_closedNeighborHypergraph_edgeSet_iff, mem_hypergraphEdgeJoin_edgeSet_iff
      (by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _)
      (by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _)]
    simp only [Set.mem_compl_iff, not_not, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_closedNeighborHypergraph_edgeSet_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩; rcases v with u | (u | ⟨⟩)
      · rw [mem_graphVertexJoinBlack_inl] at hv; rw [graphVertexJoin_closedNeighborSet_inl]
        by_cases hu : u = z₁
        · subst hu; simp
        · simp only [hu, ↓reduceIte]
          exact Or.inl ⟨S₁.closedNeighborSet u,
            ⟨⟨u, hv, rfl⟩, fun hEq ↦ hu (hInj₁ hv hz₁ hEq)⟩, rfl⟩
      · rw [mem_graphVertexJoinBlack_inr_inl] at hv
        rw [graphVertexJoin_closedNeighborSet_inr_inl]
        by_cases hu : u = z₂
        · subst hu; simp
        · simp only [hu, ↓reduceIte]
          exact Or.inr (Or.inl ⟨S₂.closedNeighborSet u,
            ⟨⟨u, hv, rfl⟩, fun hEq ↦ hu (hInj₂ hv hz₂ hEq)⟩, rfl⟩)
      · exact (notMem_graphVertexJoinBlack_inr_inr hv).elim
    · rintro (⟨a, ⟨⟨u, hu, rfl⟩, hne⟩, rfl⟩ | ⟨b, ⟨⟨u, hu, rfl⟩, hne⟩, rfl⟩ | rfl | rfl)
      · exact ⟨.inl u, mem_graphVertexJoinBlack_inl.mpr hu, by
          simp [graphVertexJoin_closedNeighborSet_inl,
            show u ≠ z₁ from fun h ↦ hne (congrArg _ h)]⟩
      · exact ⟨.inr (.inl u), mem_graphVertexJoinBlack_inr_inl.mpr hu, by
          simp [graphVertexJoin_closedNeighborSet_inr_inl,
            show u ≠ z₂ from fun h ↦ hne (congrArg _ h)]⟩
      · exact ⟨.inl z₁, mem_graphVertexJoinBlack_inl.mpr hz₁,
          by simp [graphVertexJoin_closedNeighborSet_inl]⟩
      · exact ⟨.inr (.inl z₂), mem_graphVertexJoinBlack_inr_inl.mpr hz₂,
          by simp [graphVertexJoin_closedNeighborSet_inr_inl]⟩

private lemma image_hypergraphEdgeJoin {U₁ U₂ V₁ V₂ : Type u}
    {H₁ : Hypergraph U₁} {e₁ : Set U₁} (he₁ : e₁ ⊆ V(H₁))
    {H₂ : Hypergraph U₂} {e₂ : Set U₂} (he₂ : e₂ ⊆ V(H₂))
    {f₁ : U₁ → V₁} (hf₁ : Set.InjOn f₁ V(H₁)) {f₂ : U₂ → V₂} (hf₂ : Set.InjOn f₂ V(H₂)) :
    (hypergraphEdgeJoin H₁ e₁ H₂ e₂).image (Sum.map f₁ (Sum.map f₂ id)) =
      hypergraphEdgeJoin (H₁.image f₁) (f₁ '' e₁) (H₂.image f₂) (f₂ '' e₂) := by
  ext x
  · rcases x with w | (w | ⟨⟩) <;> simp
  · rw [mem_edgeSet_image,
      mem_hypergraphEdgeJoin_edgeSet_iff (Set.image_mono he₁) (Set.image_mono he₂)]
    simp only [mem_hypergraphEdgeJoin_edgeSet_iff he₁ he₂]
    constructor
    · rintro ⟨e, (⟨a, ⟨ha, hne⟩, rfl⟩ | ⟨b, ⟨hb, hne⟩, rfl⟩ | rfl | rfl), rfl⟩
      · exact Or.inl ⟨f₁ '' a, ⟨⟨a, ha, rfl⟩, fun hEq ↦ hne
          ((hf₁.image_eq_image_iff (H₁.subset_vertexSet_of_mem_edgeSet ha) he₁).mp hEq)⟩,
          by ext; simp⟩
      · exact Or.inr (Or.inl ⟨f₂ '' b, ⟨⟨b, hb, rfl⟩, fun hEq ↦ hne
          ((hf₂.image_eq_image_iff (H₂.subset_vertexSet_of_mem_edgeSet hb) he₂).mp hEq)⟩,
          by ext; simp⟩)
      · exact Or.inr (Or.inr (Or.inl (by ext z; rcases z with w | (w | ⟨⟩) <;> simp)))
      · exact Or.inr (Or.inr (Or.inr (by ext z; rcases z with w | (w | ⟨⟩) <;> simp)))
    · rintro (⟨a', ⟨⟨a, ha, rfl⟩, hne⟩, rfl⟩ | ⟨b', ⟨⟨b, hb, rfl⟩, hne⟩, rfl⟩ | rfl | rfl)
      · exact ⟨Sum.inl '' a, Or.inl ⟨a, ⟨ha, fun h ↦ hne (congrArg _ h)⟩, rfl⟩, by ext; simp⟩
      · exact ⟨(Sum.inr ∘ Sum.inl) '' b,
          Or.inr (Or.inl ⟨b, ⟨hb, fun h ↦ hne (congrArg _ h)⟩, rfl⟩), by ext; simp⟩
      · exact ⟨insert (.inr (.inr PUnit.unit)) (Sum.inl '' e₁), Or.inr (Or.inr (Or.inl rfl)),
          by ext z; rcases z with w | (w | ⟨⟩) <;> simp⟩
      · exact ⟨insert (.inr (.inr PUnit.unit)) ((Sum.inr ∘ Sum.inl) '' e₂),
          Or.inr (Or.inr (Or.inr rfl)), by ext z; rcases z with w | (w | ⟨⟩) <;> simp⟩

private lemma closedNeighborHypergraph_bot_compl_univ :
    closedNeighborHypergraph (⊥ : SimpleGraph PUnit.{u + 1}) (Set.univ)ᶜ =
      oneUniformSingletonHypergraph := by
  ext e
  · simp
  · simp only [mem_closedNeighborHypergraph_edgeSet_iff, Set.mem_compl_iff, not_not,
      oneUniformSingletonHypergraph_edgeSet, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨⟨⟩, _, rfl⟩; ext ⟨⟩; simp, fun h ↦ ⟨.unit, trivial, by ext ⟨⟩; simp [h]⟩⟩

/-- Every hypergraph `H ∈ ℒ` is isomorphic (under an injective vertex map) to
`closedNeighborHypergraph S Xᶜ` for some finite `(S, X) ∈ 𝒮`. -/
theorem InClassL.exists_inClassSRec {W : Type u} {H : Hypergraph W} (hL : InClassL H) :
    ∃ (U : Type u) (_ : Finite U) (S : SimpleGraph U) (X : Set U) (f : U → W),
      InClassSRec S X ∧ Function.Injective f ∧ H = (closedNeighborHypergraph S Xᶜ).image f := by
  induction hL with
  | unit =>
    refine ⟨PUnit.{u + 1}, inferInstance, ⊥, Set.univ, id, InClassSRec.unit,
      Function.injective_id, ?_⟩
    rw [closedNeighborHypergraph_bot_compl_univ]; ext <;> simp
  | image _ g hg ih =>
    obtain ⟨U, hFin, S, X, f, hRec, hfInj, rfl⟩ := ih
    exact ⟨U, hFin, S, X, g ∘ f, hRec,
      fun _ _ hEq ↦ hfInj (hg (by simp) (by simp) hEq), Hypergraph.image_image _⟩
  | join _ he₁ _ he₂ ih₁ ih₂ =>
    obtain ⟨U₁, hFin₁, S₁, X₁, f₁, hRec₁, hf₁, rfl⟩ := ih₁
    obtain ⟨U₂, hFin₂, S₂, X₂, f₂, hRec₂, hf₂, rfl⟩ := ih₂
    rw [mem_edgeSet_image] at he₁ he₂
    obtain ⟨e₁', he₁', rfl⟩ := he₁; obtain ⟨e₂', he₂', rfl⟩ := he₂
    rw [mem_closedNeighborHypergraph_edgeSet_iff] at he₁' he₂'
    obtain ⟨z₁, hz₁, rfl⟩ := he₁'; obtain ⟨z₂, hz₂, rfl⟩ := he₂'
    have hz₁' : z₁ ∈ X₁ := not_not.mp hz₁; have hz₂' : z₂ ∈ X₂ := not_not.mp hz₂
    have : Finite U₁ := hFin₁; have : Finite U₂ := hFin₂
    refine ⟨U₁ ⊕ U₂ ⊕ PUnit.{u + 1}, inferInstance, graphVertexJoin S₁ z₁ S₂ z₂,
      graphVertexJoinBlack X₁ X₂, Sum.map f₁ (Sum.map f₂ id),
      InClassSRec.join hRec₁ hz₁' hRec₂ hz₂', hf₁.sumMap (hf₂.sumMap Function.injective_id), ?_⟩
    rw [closedNeighborHypergraph_graphVertexJoin hRec₁.inClassS hz₁' hRec₂.inClassS hz₂',
      image_hypergraphEdgeJoin
        (by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _)
        (by rw [closedNeighborHypergraph_vertexSet]; exact Set.subset_univ _) hf₁.injOn hf₂.injOn]

/-- Conversely, for every `(S, X) ∈ 𝒮`, `closedNeighborHypergraph S Xᶜ ∈ ℒ`. -/
theorem InClassSRec.inClassL_closedNeighborHypergraph {W : Type u} {S : SimpleGraph W}
    {X : Set W} (h : InClassSRec S X) : InClassL (closedNeighborHypergraph S Xᶜ) := by
  induction h with
  | unit => exact closedNeighborHypergraph_bot_compl_univ.symm ▸ InClassL.unit
  | @iso W W' S S' X h e ih =>
    have hCompl : e '' Xᶜ = (e '' X)ᶜ := e.toEquiv.image_compl X
    have hImg : (closedNeighborHypergraph S Xᶜ).image e =
        closedNeighborHypergraph S' (e '' X)ᶜ := by
      rw [image_closedNeighborHypergraph_iso e Xᶜ, hCompl]
    exact hImg ▸ InClassL.image ih e e.injective.injOn
  | @join V₁ V₂ S₁ S₂ X₁ X₂ h₁ z₁ hz₁ h₂ z₂ hz₂ ih₁ ih₂ =>
    have := h₁.finite; have := h₂.finite
    rw [closedNeighborHypergraph_graphVertexJoin h₁.inClassS hz₁ h₂.inClassS hz₂]
    exact InClassL.join ih₁ (closedNeighborSet_mem_closedNeighborHypergraph (not_not.mpr hz₁))
      ih₂ (closedNeighborSet_mem_closedNeighborHypergraph (not_not.mpr hz₂))

/-- **Proposition 6.8 (`prop:cL`)**: Every hypergraph `H ∈ ℒ` is atomic Maker–Breaker critical. -/
theorem isAtomicMakerBreakerCritical_of_inClassL {W : Type u} {H : Hypergraph W}
    (hL : InClassL H) : IsAtomicMakerBreakerCritical H := by
  obtain ⟨U, hFin, S, X, f, hRec, hfInj, rfl⟩ := hL.exists_inClassSRec
  have := hFin
  have hAtom : IsAtomicMBDCritical S Xᶜ :=
    (isAtomicMBDCritical_tree_iff hRec.inClassS.isTree).mpr ⟨X, hRec.inClassS, rfl⟩
  rw [isAtomicMakerBreakerCritical_image_iff_of_injOn hfInj.injOn]
  exact hAtom.isAtomicMakerBreakerCritical_closedNeighborHypergraph

/-- Equivalence between `ℒ` and finite-vertex `ℱ`: on finite vertex sets,
`InClassL H ↔ InClassF H`. -/
theorem inClassL_iff_inClassF {W : Type u} {H : Hypergraph W} (hV : V(H).Finite) :
    InClassL H ↔ InClassF H := by
  refine ⟨fun hL ↦ ?_, fun hF ↦ ?_⟩
  · obtain ⟨U, _, S, X, f, hRec, hfInj, rfl⟩ := hL.exists_inClassSRec
    let V' := V((closedNeighborHypergraph S Xᶜ).image f)
    let φ : U ≃ V' := Equiv.ofBijective (fun u ↦ ⟨f u, by simp [V']⟩)
      ⟨fun _ _ h ↦ hfInj (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by simpa [V'] using hw⟩
    let S' : SimpleGraph V' := S.comap φ.symm
    let eS : S ≃g S' := { toEquiv := φ, map_rel_iff' := by intro a b; simp [S'] }
    rw [inClassF_iff]
    refine ⟨S', eS '' X, (inClassS_iso_iff eS X).mpr hRec.inClassS, ?_⟩
    have hCompl : eS '' Xᶜ = (eS '' X)ᶜ := eS.toEquiv.image_compl X
    rw [← hCompl, ← image_closedNeighborHypergraph_iso eS Xᶜ, Hypergraph.image_image]; rfl
  · obtain ⟨S, X, hInS, hEq⟩ := inClassF_iff.mp hF
    have : Finite V(H) := hV.to_subtype
    exact hEq ▸ InClassL.image
      (inClassSRec_iff_inClassS.mpr hInS).inClassL_closedNeighborHypergraph
      Subtype.val Subtype.val_injective.injOn

/-- Concrete witness: `𝒩(P_3, {1})` belongs to `ℒ` and is atomic Maker–Breaker critical. -/
theorem inClassL_closedNeighborHypergraph_pathGraph_three :
    InClassL (closedNeighborHypergraph (pathGraph 3) ({(1 : Fin 3)} : Set (Fin 3))) := by
  obtain ⟨X, hInS, hEq⟩ :=
    (isAtomicMBDCritical_tree_iff (isTree_pathGraph.mpr (by simp))).mp
      isAtomicMBDCritical_pathGraph_three
  exact hEq ▸ (inClassSRec_iff_inClassS.mpr hInS).inClassL_closedNeighborHypergraph

end ClassLCorrespondence

end Papers.arxiv_2503_11907
