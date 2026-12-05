module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. Z. Q. Chen, S. Kitaev, X. Lang, A.
   Pyatkin, R. Tang, "Efficient k-mer Dataset Compression Using Eulerian Covers of de Bruijn
   Graphs and BWT", arXiv:2510.22404, https://arxiv.org/abs/2510.22404v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Eulerian
public import TauCeti.Combinatorics.Network.Decomposition

import Mathlib.Data.Fintype.BigOperators

/-!
# Directed Multigraphs, Degree Balance, and Local Eulerian Covers

This module develops directed multigraphs as finite arrow families `Q : V → V → Type*` on top of
`TauCeti.ArrowWalk`, `TauCeti.Assignment`, `TauCeti.excessAt`, and
`PaperLib.Combinatorics.Digraph.Eulerian`:

1. **Degrees, imbalance, and trails**: `outDegree`, `inDegree`, `arcCount`, `imbalance`
   (`d⁻(v) - d⁺(v)`, matching `TauCeti.excessAt`), `outMinusInImbalance` (`d⁺(v) - d⁻(v)`),
   `IsBalanced` (`IsCirculation (1 : Assignment Q ℤ)`), directed trails, and Eulerian covers.
2. **Eulerian circuits and local Eulerian characterization**: via bipartite edge subdivision
   (`subdivDigraph`) reducing directly to `Digraph.exists_closed_isEulerianTrail_iff`, we prove
   that a finite connected directed multigraph has an Eulerian circuit iff it is balanced, and
   that a finite directed multigraph is local Eulerian iff it is balanced.
3. **Minimum Eulerian covers**: for a local Eulerian multigraph, the minimum size of a nonempty
   Eulerian cover equals the number of active weakly connected components (and equals the total
   number of weakly connected components when there are no isolated vertices).

## Main declarations

- `Papers.arxiv_2510_22404.outDegree`, `Papers.arxiv_2510_22404.inDegree`,
  `Papers.arxiv_2510_22404.arcCount`, `Papers.arxiv_2510_22404.imbalance`,
  `Papers.arxiv_2510_22404.IsBalanced`
- `Papers.arxiv_2510_22404.DirectedTrail`, `Papers.arxiv_2510_22404.IsEulerianTrail`,
  `Papers.arxiv_2510_22404.IsEulerian`, `Papers.arxiv_2510_22404.IsLocalEulerian`,
  `Papers.arxiv_2510_22404.IsEulerianCover`
- `Papers.arxiv_2510_22404.exists_closed_isEulerianTrail_of_isBalanced_of_wcc`,
  `Papers.arxiv_2510_22404.isLocalEulerian_iff_isBalanced`,
  `Papers.arxiv_2510_22404.exists_eulerianCover_of_isBalanced`,
  `Papers.arxiv_2510_22404.exists_eulerianCover_of_isBalanced_of_no_isolated`,
  `Papers.arxiv_2510_22404.exists_eulerianCover_of_isLocalEulerian`,
  `Papers.arxiv_2510_22404.exists_eulerianCover_of_isLocalEulerian_of_no_isolated`,
  `Papers.arxiv_2510_22404.exists_eulerianCover_of_isLocalEulerian_witness`,
  `Papers.arxiv_2510_22404.isolatedVertex_activeComponentCount_lt_wcc`,
  `Papers.arxiv_2510_22404.card_activeComponents_le_length_eulerianCover`

## Source correspondence

- `compression-final.tex` (`arXiv:2510.22404`):
  - Section 2.2 (Basic Graph Definitions): `outDegree`, `inDegree`, `outMinusInImbalance`,
    `imbalance`, `IsBalanced`.
  - Section 2.3 (Trails and Eulerian Covers), :
    `DirectedTrail`, `IsEulerianTrail`, `IsEulerian`, `IsLocalEulerian`, `IsEulerianCover`,
    `isLocalEulerian_iff_isBalanced`, `exists_eulerianCover_of_isBalanced`,
    `exists_eulerianCover_of_isBalanced_of_no_isolated`,
    `exists_eulerianCover_of_isLocalEulerian`,
    `exists_eulerianCover_of_isLocalEulerian_of_no_isolated`,
    `exists_eulerianCover_of_isLocalEulerian_witness`,
    `isolatedVertex_activeComponentCount_lt_wcc`,
    `card_activeComponents_le_length_eulerianCover`.

## Source notes

- Section 2.2 defines vertex imbalance as `d⁺(v) - d⁻(v)`, whereas Algorithm 2 and Lemma 1 define
  `δ(v) = d⁻(v) - d⁺(v)`; both `imbalance` (`d⁻ - d⁺`) and `outMinusInImbalance` (`d⁺ - d⁻`) are
  recorded here with their exact sign relation.
- Section 2.3 states that the minimum trail-cover size of a local Eulerian graph equals its number
  of connected components; for graphs with isolated vertices, an Eulerian cover only covers edges so
  the exact count is the number of active (edge-containing) components (agreeing with total
  component count when there are no isolated vertices, as in de Bruijn graphs).
-/

@[expose] public section

namespace Papers.arxiv_2510_22404

open Finset TauCeti Relation

section DegreesAndImbalance

variable {V : Type*} (Q : V → V → Type*)

/-- Out-degree `d⁺(v)` of a vertex `v` in a finite directed multigraph `Q`. -/
def outDegree [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) : ℕ :=
  ∑ w : V, Fintype.card (Q v w)

lemma outDegree_def [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) :
    outDegree Q v = ∑ w : V, Fintype.card (Q v w) := rfl

/-- In-degree `d⁻(v)` of a vertex `v` in a finite directed multigraph `Q`. -/
def inDegree [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) : ℕ :=
  ∑ w : V, Fintype.card (Q w v)

lemma inDegree_def [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) :
    inDegree Q v = ∑ w : V, Fintype.card (Q w v) := rfl

/-- Total number of directed edges `|E|` in a finite directed multigraph `Q`. -/
def arcCount [Fintype V] [∀ x y, Fintype (Q x y)] : ℕ :=
  Fintype.card (Σ x y, Q x y)

lemma arcCount_def [Fintype V] [∀ x y, Fintype (Q x y)] :
    arcCount Q = Fintype.card (Σ x y, Q x y) := rfl

/-- Sum of out-degrees equals total arc count. -/
theorem sum_outDegree_eq_arcCount [Fintype V] [∀ x y, Fintype (Q x y)] :
    ∑ v : V, outDegree Q v = arcCount Q := by
  simp only [outDegree_def, arcCount_def, Fintype.card_sigma]

/-- Sum of in-degrees equals total arc count. -/
theorem sum_inDegree_eq_arcCount [Fintype V] [∀ x y, Fintype (Q x y)] :
    ∑ v : V, inDegree Q v = arcCount Q := by
  simp only [inDegree_def, arcCount_def, Fintype.card_sigma]
  rw [Finset.sum_comm]

/-- Handshaking identity: sum of out-degrees equals sum of in-degrees. -/
theorem sum_outDegree_eq_sum_inDegree [Fintype V] [∀ x y, Fintype (Q x y)] :
    ∑ v : V, outDegree Q v = ∑ v : V, inDegree Q v :=
  (sum_outDegree_eq_arcCount Q).trans (sum_inDegree_eq_arcCount Q).symm

/-- Vertex imbalance `δ(v) = d⁻(v) - d⁺(v)` (matching Algorithm 2 and `TauCeti.excessAt`). -/
def imbalance [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) : ℤ :=
  (inDegree Q v : ℤ) - (outDegree Q v : ℤ)

lemma imbalance_def [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) :
    imbalance Q v = (inDegree Q v : ℤ) - (outDegree Q v : ℤ) := rfl

/-- Signed out-minus-in imbalance `d⁺(v) - d⁻(v)` as written in Section 2.2. -/
def outMinusInImbalance [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) : ℤ :=
  (outDegree Q v : ℤ) - (inDegree Q v : ℤ)

lemma outMinusInImbalance_def [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) :
    outMinusInImbalance Q v = (outDegree Q v : ℤ) - (inDegree Q v : ℤ) := rfl

/-- `outMinusInImbalance` is the negation of `imbalance`. -/
@[simp] theorem outMinusInImbalance_eq_neg [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) :
    outMinusInImbalance Q v = -imbalance Q v := by
  simp [outMinusInImbalance, imbalance]

/-- `imbalance Q v` coincides with `TauCeti.excessAt` of the unit arrow assignment `1`. -/
theorem imbalance_eq_excessAt [Fintype V] [∀ x y, Fintype (Q x y)] (v : V) :
    imbalance Q v = TauCeti.excessAt (1 : TauCeti.Assignment Q ℤ) v := by
  simp [imbalance_def, inDegree_def, outDegree_def, TauCeti.excessAt_def]

/-- Total vertex imbalance across all vertices vanishes. -/
@[simp] theorem sum_imbalance_eq_zero [Fintype V] [∀ x y, Fintype (Q x y)] :
    ∑ v : V, imbalance Q v = 0 := by
  simp_rw [imbalance_eq_excessAt]
  exact TauCeti.sum_excessAt (1 : TauCeti.Assignment Q ℤ)

/-- A finite directed multigraph is balanced if `d⁻(v) = d⁺(v)` at every vertex. -/
def IsBalanced [Fintype V] [∀ x y, Fintype (Q x y)] : Prop :=
  ∀ v : V, inDegree Q v = outDegree Q v

lemma isBalanced_def [Fintype V] [∀ x y, Fintype (Q x y)] :
    IsBalanced Q = ∀ v : V, inDegree Q v = outDegree Q v := rfl

@[grind =] theorem isBalanced_iff [Fintype V] [∀ x y, Fintype (Q x y)] :
    IsBalanced Q ↔ ∀ v : V, inDegree Q v = outDegree Q v := .rfl

/-- A multigraph is balanced iff every vertex has zero imbalance. -/
theorem isBalanced_iff_imbalance_eq_zero [Fintype V] [∀ x y, Fintype (Q x y)] :
    IsBalanced Q ↔ ∀ v : V, imbalance Q v = 0 := by
  simp [isBalanced_iff, imbalance_def, sub_eq_zero]

/-- A multigraph is balanced iff the unit arrow assignment is a `TauCeti.IsCirculation`. -/
theorem isBalanced_iff_isCirculation [Fintype V] [∀ x y, Fintype (Q x y)] :
    IsBalanced Q ↔ TauCeti.IsCirculation (1 : TauCeti.Assignment Q ℤ) := by
  rw [isBalanced_iff_imbalance_eq_zero, TauCeti.isCirculation_iff]
  refine forall_congr' fun v ↦ ?_
  rw [imbalance_eq_excessAt]

end DegreesAndImbalance

section TrailsAndEulerian

variable {V : Type*} (Q : V → V → Type*)

/-- A directed trail (with endpoints) in `Q`: an `ArrowWalk` repeating no arrow. -/
structure DirectedTrail where
  /-- Starting vertex of the trail. -/
  start : V
  /-- Ending vertex of the trail. -/
  finish : V
  /-- Underlying directed walk along `Q`. -/
  walk : TauCeti.ArrowWalk Q start finish
  /-- All traversed arrows are distinct. -/
  nodup_arrows : walk.arrows.Nodup

/-- A walk `p : ArrowWalk Q s t` is an Eulerian trail of `Q` if its arrow list is
duplicate-free and contains every arrow of `Q`. -/
def IsEulerianTrail {s t : V} (p : TauCeti.ArrowWalk Q s t) : Prop :=
  p.arrows.Nodup ∧ ∀ a : Σ x y, Q x y, a ∈ p.arrows

lemma isEulerianTrail_def {s t : V} (p : TauCeti.ArrowWalk Q s t) :
    IsEulerianTrail Q p = (p.arrows.Nodup ∧ ∀ a : Σ x y, Q x y, a ∈ p.arrows) := rfl

@[grind =] theorem isEulerianTrail_iff {s t : V} {p : TauCeti.ArrowWalk Q s t} :
    IsEulerianTrail Q p ↔ p.arrows.Nodup ∧ ∀ a : Σ x y, Q x y, a ∈ p.arrows := .rfl

/-- Length of an Eulerian trail equals `arcCount Q`. -/
theorem IsEulerianTrail.length_eq_arcCount [Fintype V] [∀ x y, Fintype (Q x y)] {s t : V}
    {p : TauCeti.ArrowWalk Q s t} (h : IsEulerianTrail Q p) : p.length = arcCount Q := by
  classical
  have huniv : p.arrows.toFinset = (Finset.univ : Finset (Σ x y, Q x y)) := by
    ext a; simp [h.2 a]
  rw [arcCount_def, ← Finset.card_univ, ← huniv, List.toFinset_card_of_nodup h.1,
    TauCeti.ArrowWalk.length_arrows]

/-- A directed multigraph `Q` is Eulerian if it admits a closed Eulerian trail (circuit). -/
def IsEulerian : Prop :=
  ∃ (v : V) (p : TauCeti.ArrowWalk Q v v), IsEulerianTrail Q p

lemma isEulerian_def :
    IsEulerian Q = ∃ (v : V) (p : TauCeti.ArrowWalk Q v v), IsEulerianTrail Q p := rfl

/-- A directed multigraph `Q` is local Eulerian if each of its weakly connected components is
Eulerian. -/
def IsLocalEulerian : Prop :=
  ∀ C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩,
    IsEulerian (TauCeti.Quiver.ComponentHom Q C)

lemma isLocalEulerian_def :
    IsLocalEulerian Q =
      ∀ C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩,
        IsEulerian (TauCeti.Quiver.ComponentHom Q C) := rfl

/-- A finite list of directed trails forms an Eulerian cover of `Q` if every trail is nonempty,
no two trails share an arrow, and every arrow of `Q` lies in some trail. -/
def IsEulerianCover (T : List (DirectedTrail Q)) : Prop :=
  (∀ t ∈ T, 0 < t.walk.length) ∧
    (T.flatMap fun t ↦ t.walk.arrows).Nodup ∧
    ∀ a : Σ x y, Q x y, a ∈ T.flatMap fun t ↦ t.walk.arrows

lemma isEulerianCover_def (T : List (DirectedTrail Q)) :
    IsEulerianCover Q T =
      ((∀ t ∈ T, 0 < t.walk.length) ∧
        (T.flatMap fun t ↦ t.walk.arrows).Nodup ∧
        ∀ a : Σ x y, Q x y, a ∈ T.flatMap fun t ↦ t.walk.arrows) := rfl

/-- Every Eulerian cover has pairwise distinct trails. -/
theorem IsEulerianCover.nodup {T : List (DirectedTrail Q)}
    (hT : IsEulerianCover Q T) : T.Nodup := by
  suffices h : ∀ L : List (DirectedTrail Q),
      (∀ t ∈ L, 0 < t.walk.length) →
      (L.flatMap fun t ↦ t.walk.arrows).Nodup → L.Nodup from
    h T hT.1 hT.2.1
  intro L hpos hflat
  induction L with
  | nil => exact List.nodup_nil
  | cons t ts ih =>
    rw [List.flatMap_cons, List.nodup_append] at hflat
    rw [List.nodup_cons]
    refine ⟨fun ht ↦ ?_, ih (fun s hs ↦ hpos s (List.mem_cons_of_mem t hs)) hflat.2.1⟩
    have hlen : 0 < t.walk.arrows.length := by
      rw [TauCeti.ArrowWalk.length_arrows]
      exact hpos t (List.mem_cons_self ..)
    cases harr : t.walk.arrows with
    | nil => simp [harr] at hlen
    | cons a _ =>
      have ha : a ∈ t.walk.arrows := harr ▸ List.mem_cons_self ..
      exact hflat.2.2 a ha a (List.mem_flatMap.mpr ⟨t, ht, ha⟩) rfl

end TrailsAndEulerian

section SubdivReduction

section SubdivBasic

variable {V : Type*} (Q : V → V → Type*)

private abbrev SubdivV (V : Type*) (Q : V → V → Type*) := V ⊕ Σ x y, Q x y

private def subdivDigraph : Digraph (SubdivV V Q) where
  Adj x y := match x, y with
    | .inl u, .inr a => a.1 = u
    | .inr a, .inl v => a.2.1 = v
    | _, _ => False

@[simp] private lemma subdivDigraph_adj_inl_inr (u : V) (a : Σ x y, Q x y) :
    (subdivDigraph Q).Adj (.inl u) (.inr a) ↔ a.1 = u := .rfl

@[simp] private lemma subdivDigraph_adj_inr_inl (a : Σ x y, Q x y) (v : V) :
    (subdivDigraph Q).Adj (.inr a) (.inl v) ↔ a.2.1 = v := .rfl

@[simp] private lemma subdivDigraph_adj_inl_inl (u v : V) :
    ¬ (subdivDigraph Q).Adj (.inl u) (.inl v) := id

@[simp] private lemma subdivDigraph_adj_inr_inr (a b : Σ x y, Q x y) :
    ¬ (subdivDigraph Q).Adj (.inr a) (.inr b) := id

private lemma subdivDigraph_reachable_inl_of_hom {u v : V} (e : Q u v) :
    (subdivDigraph Q).toSimpleGraphInclusive.Reachable (.inl u) (.inl v) := by
  let a : Σ x y, Q x y := ⟨u, v, e⟩
  have h1 : (subdivDigraph Q).toSimpleGraphInclusive.Adj (.inl u) (.inr a) :=
    ⟨by simp, Or.inl rfl⟩
  have h2 : (subdivDigraph Q).toSimpleGraphInclusive.Adj (.inr a) (.inl v) :=
    ⟨by simp, Or.inl rfl⟩
  exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)

private lemma subdivDigraph_reachable_inl_of_wcc {u v : V}
    (h : @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ u =
      @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ v) :
    (subdivDigraph Q).toSimpleGraphInclusive.Reachable (.inl u) (.inl v) := by
  obtain ⟨p⟩ := (@Quiver.WeaklyConnectedComponent.eq V ⟨Q⟩ u v).mp h
  clear h
  induction p with
  | nil => exact .refl _
  | @cons y z _ e ih =>
    rcases e with eyz | ezy
    · exact SimpleGraph.Reachable.trans ih (subdivDigraph_reachable_inl_of_hom Q eyz)
    · exact SimpleGraph.Reachable.trans ih (subdivDigraph_reachable_inl_of_hom Q ezy).symm

private lemma subdivDigraph_reachable_of_isActive
    (hwcc : ∀ u v : V, @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ u =
      @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ v)
    (v₀ : V) (x : SubdivV V Q) (_hx : (subdivDigraph Q).IsActive x) :
    (subdivDigraph Q).toSimpleGraphInclusive.Reachable (.inl v₀) x := by
  cases x with
  | inl u => exact subdivDigraph_reachable_inl_of_wcc Q (hwcc v₀ u)
  | inr a =>
    have ha : (subdivDigraph Q).toSimpleGraphInclusive.Adj (.inl a.1) (.inr a) :=
      ⟨by simp, Or.inl rfl⟩
    exact (subdivDigraph_reachable_inl_of_wcc Q (hwcc v₀ a.1)).trans (SimpleGraph.Adj.reachable ha)

private def subdivArrowProj :
    (Σ x y : SubdivV V Q, (subdivDigraph Q).AdjHom x y) → Option (Σ x y, Q x y)
  | ⟨.inr a, .inl _, _⟩ => some a
  | _ => none

private def subdivProjectAux {u : V} {y : SubdivV V Q}
    (q : TauCeti.ArrowWalk (subdivDigraph Q).AdjHom (.inl u) y) :
    match y with
    | .inl v =>
      { p : TauCeti.ArrowWalk Q u v // p.arrows = q.arrows.filterMap (subdivArrowProj Q) }
    | .inr a =>
      { p : TauCeti.ArrowWalk Q u a.1 // p.arrows = q.arrows.filterMap (subdivArrowProj Q) } := by
  induction q with
  | nil => exact ⟨@Quiver.Path.nil _ ⟨_⟩ _, by simp⟩
  | @cons x z q e ih =>
    rcases z with v | a
    · rcases x with w | a'
      · exact e.down.elim
      · have hv : a'.2.1 = v := e.down
        obtain ⟨p, hp⟩ := ih
        rcases a' with ⟨ax, ay, ae⟩
        dsimp only at hv
        subst hv
        refine ⟨@Quiver.Path.cons V ⟨Q⟩ u ax ay p ae, ?_⟩
        rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons, List.filterMap_append]
        simp [subdivArrowProj, hp]
    · rcases x with w | b
      · have hw : a.1 = w := e.down
        obtain ⟨p, hp⟩ := ih
        subst hw
        refine ⟨p, ?_⟩
        rw [TauCeti.ArrowWalk.arrows_cons, List.filterMap_append]
        simp [subdivArrowProj, hp]
      · exact e.down.elim

private lemma subdivArrowProj_eq_some_inj
    {b₁ b₂ : Σ x y : SubdivV V Q, (subdivDigraph Q).AdjHom x y} {a : Σ x y, Q x y}
    (h₁ : subdivArrowProj Q b₁ = some a) (h₂ : subdivArrowProj Q b₂ = some a) :
    b₁ = b₂ := by
  rcases b₁ with ⟨x₁, y₁, e₁⟩
  rcases b₂ with ⟨x₂, y₂, e₂⟩
  rcases x₁ with u₁ | a₁ <;> rcases y₁ with v₁ | w₁ <;>
    simp only [subdivArrowProj, Option.some.injEq, reduceCtorEq] at h₁
  rcases x₂ with u₂ | a₂ <;> rcases y₂ with v₂ | w₂ <;>
    simp only [subdivArrowProj, Option.some.injEq, reduceCtorEq] at h₂
  cases h₁; cases h₂
  obtain hv₁ : a.2.1 = v₁ := e₁.down
  obtain hv₂ : a.2.1 = v₂ := e₂.down
  subst hv₁; subst hv₂
  simp [Subsingleton.elim e₁ e₂]

private lemma nodup_filterMap_subdivArrowProj
    {l : List (Σ x y : SubdivV V Q, (subdivDigraph Q).AdjHom x y)} (hl : l.Nodup) :
    (l.filterMap (subdivArrowProj Q)).Nodup := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    rw [List.filterMap_cons]
    cases h : subdivArrowProj Q b with
    | none => exact ih hl.2
    | some a =>
      rw [List.nodup_cons]
      refine ⟨fun ha ↦ ?_, ih hl.2⟩
      obtain ⟨b', hb', h'⟩ := List.mem_filterMap.mp ha
      exact hl.1 ((subdivArrowProj_eq_some_inj Q h h') ▸ hb')

end SubdivBasic

section SubdivFinite

variable {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ x y, Fintype (Q x y)]

private lemma subdivDigraph_outDegree_inr (a : Σ x y, Q x y) :
    (subdivDigraph Q).outDegree (.inr a) = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨.inl a.2.1, ?_⟩
  ext x; cases x <;> simp [eq_comm]

private lemma subdivDigraph_inDegree_inr (a : Σ x y, Q x y) :
    (subdivDigraph Q).inDegree (.inr a) = 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨.inl a.1, ?_⟩
  ext x; cases x <;> simp [eq_comm]

private lemma subdivDigraph_outDegree_inl (u : V) :
    (subdivDigraph Q).outDegree (.inl u) = outDegree Q u := by
  classical
  rw [Digraph.outDegree_eq_card_filter, outDegree_def]
  have h1 : #{x : SubdivV V Q | (subdivDigraph Q).Adj (.inl u) x} =
      #{a : Σ x y, Q x y | a.1 = u} := by
    refine Finset.card_bij (fun x hx ↦ match x with
      | .inl _ => False.elim (by simp at hx)
      | .inr a => a) ?_ ?_ ?_
    · intro x hx; cases x with
      | inl _ => simp at hx
      | inr a => simpa using hx
    · intro x₁ hx₁ x₂ hx₂ h
      cases x₁ <;> cases x₂ <;> simp at hx₁ hx₂
      dsimp only at h
      exact congrArg Sum.inr h
    · intro a ha; exact ⟨.inr a, by simpa using ha, rfl⟩
  rw [h1]
  have h2 : #{a : Σ x y, Q x y | a.1 = u} = ∑ w : V, Fintype.card (Q u w) := by
    rw [← Fintype.card_sigma]
    refine Finset.card_bij (fun a ha ↦ ⟨a.2.1,
        (by simpa using ha : a.1 = u) ▸ a.2.2⟩) ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · rintro ⟨x₁, y₁, e₁⟩ h₁ ⟨x₂, y₂, e₂⟩ h₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      subst h₁; subst h₂
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.mp h
      cases eq_of_heq heq
      rfl
    · rintro ⟨w, e⟩ _; exact ⟨⟨u, w, e⟩, by simp, rfl⟩
  exact h2

private lemma subdivDigraph_inDegree_inl (v : V) :
    (subdivDigraph Q).inDegree (.inl v) = inDegree Q v := by
  classical
  rw [Digraph.inDegree_eq_card_filter, inDegree_def]
  have h1 : #{x : SubdivV V Q | (subdivDigraph Q).Adj x (.inl v)} =
      #{a : Σ x y, Q x y | a.2.1 = v} := by
    refine Finset.card_bij (fun x hx ↦ match x with
      | .inl _ => False.elim (by simp at hx)
      | .inr a => a) ?_ ?_ ?_
    · intro x hx; cases x with
      | inl _ => simp at hx
      | inr a => simpa using hx
    · intro x₁ hx₁ x₂ hx₂ h
      cases x₁ <;> cases x₂ <;> simp at hx₁ hx₂
      dsimp only at h
      exact congrArg Sum.inr h
    · intro a ha; exact ⟨.inr a, by simpa using ha, rfl⟩
  rw [h1]
  have h2 : #{a : Σ x y, Q x y | a.2.1 = v} = ∑ w : V, Fintype.card (Q w v) := by
    rw [← Fintype.card_sigma]
    refine Finset.card_bij (fun a ha ↦ ⟨a.1,
        (by simpa using ha : a.2.1 = v) ▸ a.2.2⟩) ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · rintro ⟨x₁, y₁, e₁⟩ h₁ ⟨x₂, y₂, e₂⟩ h₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      subst h₁; subst h₂
      obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.mp h
      cases eq_of_heq heq
      rfl
    · rintro ⟨w, e⟩ _; exact ⟨⟨w, v, e⟩, by simp, rfl⟩
  exact h2

private lemma subdivDigraph_isBalanced_iff :
    (subdivDigraph Q).IsBalanced ↔ IsBalanced Q := by
  rw [Digraph.isBalanced_iff, isBalanced_iff]
  constructor
  · intro h v; have hv := h (.inl v)
    rwa [subdivDigraph_inDegree_inl, subdivDigraph_outDegree_inl] at hv
  · intro h x; cases x with
    | inl v => rw [subdivDigraph_inDegree_inl, subdivDigraph_outDegree_inl]; exact h v
    | inr a => rw [subdivDigraph_inDegree_inr, subdivDigraph_outDegree_inr]

/-- **Directed multigraph Euler circuit theorem**: a balanced finite directed multigraph `Q` whose
vertices lie in a single weakly connected component admits a closed Eulerian trail based at any
vertex `v₀`. -/
theorem exists_closed_isEulerianTrail_of_isBalanced_of_wcc
    (hbal : IsBalanced Q)
    (hwcc : ∀ u v : V, @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ u =
      @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ v)
    (v₀ : V) :
    ∃ p : TauCeti.ArrowWalk Q v₀ v₀, IsEulerianTrail Q p := by
  have hsub_bal : (subdivDigraph Q).IsBalanced := (subdivDigraph_isBalanced_iff Q).mpr hbal
  have hsub_reach : ∀ x : SubdivV V Q, (subdivDigraph Q).IsActive x →
      (subdivDigraph Q).toSimpleGraphInclusive.Reachable (.inl v₀) x :=
    subdivDigraph_reachable_of_isActive Q hwcc v₀
  obtain ⟨P, hP⟩ := (Digraph.exists_closed_isEulerianTrail_iff (subdivDigraph Q) (.inl v₀)).mpr
    ⟨hsub_bal, hsub_reach⟩
  obtain ⟨p, hp_arrows⟩ := subdivProjectAux Q P
  refine ⟨p, ?_, ?_⟩
  · rw [hp_arrows]
    exact nodup_filterMap_subdivArrowProj Q hP.nodup_arrows
  · intro a
    rw [hp_arrows, List.mem_filterMap]
    exact ⟨⟨.inr a, .inl a.2.1, ⟨rfl⟩⟩, hP.mem_arrows _, rfl⟩

/-- Every closed Eulerian trail of `Q` induces degree balance (`IsBalanced Q`). -/
theorem isBalanced_of_isEulerianTrail {s : V} {p : TauCeti.ArrowWalk Q s s}
    (hp : IsEulerianTrail Q p) : IsBalanced Q := by
  classical
  have hass : TauCeti.walkAssignment p (1 : ℤ) = (1 : TauCeti.Assignment Q ℤ) := by
    funext x y e
    rw [TauCeti.walkAssignment_apply, Pi.one_apply, nsmul_eq_mul, mul_one]
    have hcnt : p.arrows.count ⟨x, y, e⟩ = 1 :=
      List.count_eq_one_of_mem hp.1 (hp.2 ⟨x, y, e⟩)
    simp [hcnt]
  have hcirc : TauCeti.IsCirculation (1 : TauCeti.Assignment Q ℤ) := by
    rw [← hass]
    exact TauCeti.isCirculation_walkAssignment p (1 : ℤ)
  exact (isBalanced_iff_isCirculation Q).mpr hcirc

private lemma inDegree_componentHom (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩)
    (v : TauCeti.Quiver.ComponentVertex Q C) :
    inDegree (TauCeti.Quiver.ComponentHom Q C) v = inDegree Q v.1 := by
  classical
  rw [inDegree_def, inDegree_def]
  rw [← Finset.sum_subset (Finset.filter_subset (fun w : V ↦
    @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ w = C) Finset.univ)]
  · refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      rfl
  · intro w _ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e ↦ hw ((TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e).trans v.2)⟩

private lemma outDegree_componentHom (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩)
    (v : TauCeti.Quiver.ComponentVertex Q C) :
    outDegree (TauCeti.Quiver.ComponentHom Q C) v = outDegree Q v.1 := by
  classical
  rw [outDegree_def, outDegree_def]
  rw [← Finset.sum_subset (Finset.filter_subset (fun w : V ↦
    @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ w = C) Finset.univ)]
  · refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
    · intro x₁ _ x₂ _ h
      exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      rfl
  · intro w _ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun e ↦ hw ((TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e).symm.trans v.2)⟩

/-- **Theorem 1 (`thm:eulerian`)**: A finite directed multigraph `Q` is local Eulerian if and only
if it is balanced (`d⁻(v) = d⁺(v)` for all `v`). -/
theorem isLocalEulerian_iff_isBalanced : IsLocalEulerian Q ↔ IsBalanced Q := by
  constructor
  · intro hloc v
    let C := @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ v
    obtain ⟨x₀, p, hp⟩ := hloc C
    have hbalC : IsBalanced (TauCeti.Quiver.ComponentHom Q C) :=
      isBalanced_of_isEulerianTrail (TauCeti.Quiver.ComponentHom Q C) hp
    have h1 := hbalC ⟨v, rfl⟩
    rwa [inDegree_componentHom Q C ⟨v, rfl⟩, outDegree_componentHom Q C ⟨v, rfl⟩] at h1
  · intro hbal C
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep C
    let QC := TauCeti.Quiver.ComponentHom Q C
    have hbalC : IsBalanced QC := fun x ↦ by
      rw [inDegree_componentHom Q C x, outDegree_componentHom Q C x]
      exact hbal x.1
    have hwccC : ∀ x y : TauCeti.Quiver.ComponentVertex Q C,
        @Quiver.WeaklyConnectedComponent.mk (TauCeti.Quiver.ComponentVertex Q C) ⟨QC⟩ x =
          @Quiver.WeaklyConnectedComponent.mk (TauCeti.Quiver.ComponentVertex Q C) ⟨QC⟩ y := by
      intro x y
      have heq : @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ x.1 =
          @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ y.1 := x.2.trans y.2.symm
      obtain ⟨p⟩ := (@Quiver.WeaklyConnectedComponent.eq V ⟨Q⟩ x.1 y.1).mp heq
      rw [@Quiver.WeaklyConnectedComponent.eq (TauCeti.Quiver.ComponentVertex Q C) ⟨QC⟩ x y]
      suffices h : ∀ (z : V) (q : @Quiver.Path (@Quiver.Symmetrify V)
          (@Quiver.symmetrifyQuiver V ⟨Q⟩) x.1 z)
          (hz : @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ z = C),
          Nonempty (@Quiver.Path (@Quiver.Symmetrify (TauCeti.Quiver.ComponentVertex Q C))
            (@Quiver.symmetrifyQuiver (TauCeti.Quiver.ComponentVertex Q C) ⟨QC⟩)
            x ⟨z, hz⟩) from
        h y.1 p y.2
      intro z q hz
      induction q with
      | nil =>
        have hx_eq : x = ⟨x.1, hz⟩ := Subtype.ext rfl
        rw [← hx_eq]
        exact ⟨@Quiver.Path.nil _ (@Quiver.symmetrifyQuiver _ ⟨QC⟩) x⟩
      | @cons w z' q' e ih =>
        have hwC : @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ w = C := by
          rcases e with ewz | ezw
          · exact (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom ewz).trans hz
          · exact (TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom ezw).symm.trans hz
        obtain ⟨r⟩ := ih hwC
        rcases e with ewz | ezw
        · exact ⟨@Quiver.Path.cons _ (@Quiver.symmetrifyQuiver _ ⟨QC⟩)
            x ⟨w, hwC⟩ ⟨z', hz⟩ r (Sum.inl ewz)⟩
        · exact ⟨@Quiver.Path.cons _ (@Quiver.symmetrifyQuiver _ ⟨QC⟩)
            x ⟨w, hwC⟩ ⟨z', hz⟩ r (Sum.inr ezw)⟩
    obtain ⟨p, hp⟩ := exists_closed_isEulerianTrail_of_isBalanced_of_wcc QC hbalC hwccC ⟨v₀, hv₀⟩
    exact ⟨⟨v₀, hv₀⟩, p, hp⟩

end SubdivFinite

end SubdivReduction

section ActiveComponentsAndCovers

section ActiveDefs

variable {V : Type*} (Q : V → V → Type*)

/-- A weakly connected component `C` is active if it contains at least one directed arrow. -/
def IsActiveComponent (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩) : Prop :=
  Nonempty (Σ x y, TauCeti.Quiver.ComponentHom Q C x y)

lemma isActiveComponent_def (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩) :
    IsActiveComponent Q C = Nonempty (Σ x y, TauCeti.Quiver.ComponentHom Q C x y) := rfl

private def liftComponentWalk (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩) :
    ∀ {x y : TauCeti.Quiver.ComponentVertex Q C},
      TauCeti.ArrowWalk (TauCeti.Quiver.ComponentHom Q C) x y →
        TauCeti.ArrowWalk Q x.1 y.1
  | _, _, .nil _ => @Quiver.Path.nil _ ⟨_⟩ _
  | _, _, .cons p e => (liftComponentWalk C p).cons e

private lemma liftComponentWalk_arrows (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩)
    {x y : TauCeti.Quiver.ComponentVertex Q C}
    (p : TauCeti.ArrowWalk (TauCeti.Quiver.ComponentHom Q C) x y) :
    (liftComponentWalk Q C p).arrows =
      p.arrows.map (fun a ↦ ⟨a.1.1, a.2.1.1, a.2.2⟩) := by
  induction p with
  | nil => simp [liftComponentWalk]
  | cons p e ih =>
    simp [liftComponentWalk, TauCeti.ArrowWalk.arrows_cons, ih]

private lemma liftComponentWalk_length (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩)
    {x y : TauCeti.Quiver.ComponentVertex Q C}
    (p : TauCeti.ArrowWalk (TauCeti.Quiver.ComponentHom Q C) x y) :
    (liftComponentWalk Q C p).length = p.length := by
  rw [← TauCeti.ArrowWalk.length_arrows, ← TauCeti.ArrowWalk.length_arrows,
    liftComponentWalk_arrows, List.length_map]

private lemma arrow_component_eq {x y : V} (e : Q x y) :
    @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ x =
      @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ y :=
  TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom e

private lemma arrows_component_const :
    ∀ {s t : V} (p : TauCeti.ArrowWalk Q s t),
      ∀ a ∈ p.arrows,
        @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ a.1 =
          @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ s
  | _, _, .nil _ => by simp
  | s, _, .cons p e => by
    intro a ha
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact arrows_component_const p a ha
    · dsimp only
      clear e
      induction p with
      | nil => rfl
      | cons q e' ih => exact (arrow_component_eq Q e').symm.trans ih

/-- Number of active (edge-containing) weakly connected components of `Q`. -/
noncomputable def activeComponentCount : ℕ :=
  Nat.card { C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩ // IsActiveComponent Q C }

lemma activeComponentCount_def :
    activeComponentCount Q =
      Nat.card { C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩ // IsActiveComponent Q C } := rfl

end ActiveDefs

section ActiveFinite

variable {V : Type*} [Finite V] (Q : V → V → Type*)

private lemma activeComponentCount_eq_card_filter :
    ∃ (inst : Fintype (@Quiver.WeaklyConnectedComponent V ⟨Q⟩)),
      activeComponentCount Q =
        (@Finset.filter (@Quiver.WeaklyConnectedComponent V ⟨Q⟩)
          (IsActiveComponent Q) (Classical.decPred _) (@Finset.univ _ inst)).card := by
  classical
  have hfin : Finite (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) := Quotient.finite _
  let inst : Fintype (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) := Fintype.ofFinite _
  refine ⟨inst, ?_⟩
  rw [activeComponentCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

end ActiveFinite

section ActiveFintype

variable {V : Type*} [Fintype V] (Q : V → V → Type*) [∀ x y, Fintype (Q x y)]

/-- Every balanced directed multigraph has an Eulerian cover whose trail count equals the number of
active weakly connected components. -/
theorem exists_eulerianCover_of_isBalanced
    (hbal : IsBalanced Q) :
    ∃ T : List (DirectedTrail Q),
      IsEulerianCover Q T ∧ T.length = activeComponentCount Q := by
  classical
  obtain ⟨inst, hcnt⟩ := activeComponentCount_eq_card_filter Q
  let activeFin : Finset (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) :=
    @Finset.filter _ (IsActiveComponent Q) (Classical.decPred _) (@Finset.univ _ inst)
  have hloc := (isLocalEulerian_iff_isBalanced Q).mpr hbal
  choose vC pC hpC using fun C ↦ hloc C
  let mkTrail (C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩) : DirectedTrail Q :=
    { start := (vC C).1
      finish := (vC C).1
      walk := liftComponentWalk Q C (pC C)
      nodup_arrows := by
        rw [liftComponentWalk_arrows]
        refine (hpC C).1.map ?_
        rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩, e₁⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩, e₂⟩ h
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
        obtain ⟨rfl, heq⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h')
        cases heq
        rfl }
  let L := activeFin.toList
  let T := L.map mkTrail
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp ht
    have hact : IsActiveComponent Q C := (Finset.mem_filter.mp (Finset.mem_toList.mp hC)).2
    obtain ⟨a⟩ := hact
    have hmem : a ∈ (pC C).arrows := (hpC C).2 a
    have hpos : 0 < (pC C).arrows.length := List.length_pos_of_mem hmem
    simpa [mkTrail, liftComponentWalk_length, TauCeti.ArrowWalk.length_arrows] using hpos
  · rw [List.flatMap_map]
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro C _
      exact (mkTrail C).nodup_arrows
    · refine activeFin.nodup_toList.imp ?_
      intro C₁ C₂ hne a ha₁ ha₂
      simp only [mkTrail, liftComponentWalk_arrows, List.mem_map] at ha₁ ha₂
      obtain ⟨a₁, _, rfl⟩ := ha₁
      obtain ⟨a₂, _, h2⟩ := ha₂
      have hc1 : @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ a₁.1.1 = C₁ := a₁.1.2
      have hc2 : @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ a₂.1.1 = C₂ := a₂.1.2
      have hfst : a₁.1.1 = a₂.1.1 := (congrArg Sigma.fst h2).symm
      exact hne (hc1.symm.trans (hfst ▸ hc2))
  · intro ⟨x, y, e⟩
    let C := @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ x
    have hact : IsActiveComponent Q C := ⟨⟨⟨x, rfl⟩, ⟨y, (arrow_component_eq Q e).symm⟩, e⟩⟩
    have hmemC : C ∈ L := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hact⟩)
    rw [List.mem_flatMap]
    refine ⟨mkTrail C, List.mem_map_of_mem hmemC, ?_⟩
    simp only [mkTrail, liftComponentWalk_arrows, List.mem_map]
    exact ⟨⟨⟨x, rfl⟩, ⟨y, (arrow_component_eq Q e).symm⟩, e⟩, (hpC C).2 _, rfl⟩
  · simp [T, L, hcnt, activeFin]

end ActiveFintype

section ActiveComponentBound

variable {V : Type*} [Finite V] (Q : V → V → Type*)

/-- **Component lower bound**: any Eulerian cover of a directed multigraph has at least as many
trails as the number of active weakly connected components. -/
theorem card_activeComponents_le_length_eulerianCover {T : List (DirectedTrail Q)}
    (hT : IsEulerianCover Q T) :
    activeComponentCount Q ≤ T.length := by
  classical
  obtain ⟨inst, hcnt⟩ := activeComponentCount_eq_card_filter Q
  let activeFin : Finset (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) :=
    @Finset.filter _ (IsActiveComponent Q) (Classical.decPred _) (@Finset.univ _ inst)
  rw [hcnt]
  change activeFin.card ≤ T.length
  by_cases hempty : activeFin = ∅
  · simp [hempty]
  · obtain ⟨C₀, hC₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hmap : ∀ C ∈ activeFin, ∃ t ∈ T,
        @Quiver.WeaklyConnectedComponent.mk V ⟨Q⟩ t.start = C := by
      intro C hC
      obtain ⟨⟨x, y, e⟩⟩ := (Finset.mem_filter.mp hC).2
      have ha := hT.2.2 ⟨x.1, y.1, e⟩
      rw [List.mem_flatMap] at ha
      obtain ⟨t, ht, hat⟩ := ha
      refine ⟨t, ht, ?_⟩
      have hconst := arrows_component_const Q t.walk ⟨x.1, y.1, e⟩ hat
      exact hconst.symm.trans x.2
    choose f hfT hfC using hmap
    have hinj : ∀ C₁ ∈ activeFin, ∀ C₂ ∈ activeFin,
        ∀ (h₁ : C₁ ∈ activeFin) (h₂ : C₂ ∈ activeFin), f C₁ h₁ = f C₂ h₂ → C₁ = C₂ := by
      intro C₁ _ C₂ _ h₁ h₂ hfeq
      have h1 := hfC C₁ h₁
      have h2 := hfC C₂ h₂
      rw [hfeq] at h1
      exact h1.symm.trans h2
    have hle : activeFin.card ≤ T.toFinset.card := by
      refine Finset.card_le_card_of_injOn
        (fun C ↦ if h : C ∈ activeFin then f C h else f C₀ hC₀) ?_ ?_
      · intro C hC
        simp only [Finset.mem_coe] at hC
        simp only [hC, ↓reduceDIte]
        exact List.mem_toFinset.mpr (hfT C hC)
      · intro C₁ h₁ C₂ h₂ heq
        simp only [Finset.mem_coe] at h₁ h₂
        simp only [h₁, ↓reduceDIte, h₂] at heq
        exact hinj C₁ h₁ C₂ h₂ h₁ h₂ heq
    exact hle.trans (List.toFinset_card_le T)

omit [Finite V] in
/-- When every vertex is incident to at least one edge, every weakly connected component is
active, so `activeComponentCount Q` equals the total number of weakly connected components. -/
theorem activeComponentCount_eq_card_wcc_of_no_isolated
    (hno : ∀ v : V, ∃ w : V, Nonempty (Q v w) ∨ Nonempty (Q w v)) :
    activeComponentCount Q = Nat.card (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) := by
  have hall : ∀ C : @Quiver.WeaklyConnectedComponent V ⟨Q⟩, IsActiveComponent Q C := by
    intro C
    obtain ⟨v, rfl⟩ := Quotient.exists_rep C
    obtain ⟨w, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩ := hno v
    · exact ⟨⟨⟨v, rfl⟩, ⟨w, (arrow_component_eq Q e).symm⟩, e⟩⟩
    · exact ⟨⟨⟨w, arrow_component_eq Q e⟩, ⟨v, rfl⟩, e⟩⟩
  rw [activeComponentCount_def]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv hall)

omit [Finite V] in
/-- **Section 2.3 minimum trail-cover theorem**: for a balanced finite directed multigraph
without isolated vertices, the minimum number of trails in an Eulerian cover equals the number of
weakly connected components. -/
theorem exists_eulerianCover_of_isBalanced_of_no_isolated
    [Fintype V] [∀ x y, Fintype (Q x y)]
    (hbal : IsBalanced Q)
    (hno : ∀ v : V, ∃ w : V, Nonempty (Q v w) ∨ Nonempty (Q w v)) :
    ∃ T : List (DirectedTrail Q),
      IsEulerianCover Q T ∧
        T.length = Nat.card (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) ∧
        ∀ T' : List (DirectedTrail Q), IsEulerianCover Q T' →
          Nat.card (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) ≤ T'.length := by
  obtain ⟨T, hcov, hlen⟩ := exists_eulerianCover_of_isBalanced Q hbal
  have hcnt := activeComponentCount_eq_card_wcc_of_no_isolated Q hno
  exact ⟨T, hcov, hlen.trans hcnt,
    fun T' hcov' ↦ hcnt ▸ card_activeComponents_le_length_eulerianCover Q hcov'⟩

omit [Finite V] in
/-- Every local Eulerian finite directed multigraph has an Eulerian cover whose trail count
equals the number of active weakly connected components. -/
theorem exists_eulerianCover_of_isLocalEulerian
    [Finite V] [∀ x y, Finite (Q x y)]
    (hloc : IsLocalEulerian Q) :
    ∃ T : List (DirectedTrail Q),
      IsEulerianCover Q T ∧ T.length = activeComponentCount Q := by
  have := Fintype.ofFinite V
  have := fun x y ↦ Fintype.ofFinite (Q x y)
  exact exists_eulerianCover_of_isBalanced Q ((isLocalEulerian_iff_isBalanced Q).mp hloc)

omit [Finite V] in
/-- **Section 2.3 minimum trail-cover theorem (local Eulerian formulation)**: for a local
Eulerian finite directed multigraph without isolated vertices, the minimum number of trails in an
Eulerian cover equals the number of weakly connected components. -/
theorem exists_eulerianCover_of_isLocalEulerian_of_no_isolated
    [Finite V] [∀ x y, Finite (Q x y)]
    (hloc : IsLocalEulerian Q)
    (hno : ∀ v : V, ∃ w : V, Nonempty (Q v w) ∨ Nonempty (Q w v)) :
    ∃ T : List (DirectedTrail Q),
      IsEulerianCover Q T ∧
        T.length = Nat.card (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) ∧
        ∀ T' : List (DirectedTrail Q), IsEulerianCover Q T' →
          Nat.card (@Quiver.WeaklyConnectedComponent V ⟨Q⟩) ≤ T'.length := by
  have := Fintype.ofFinite V
  have := fun x y ↦ Fintype.ofFinite (Q x y)
  exact exists_eulerianCover_of_isBalanced_of_no_isolated Q
    ((isLocalEulerian_iff_isBalanced Q).mp hloc) hno

private abbrev twoCycleEdge (x y : Fin 4) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)

private abbrev twoCycleQuiver (x y : Fin 4) : Type :=
  PLift (twoCycleEdge x y)

private instance instDecidableNonemptyTwoCycle (x y : Fin 4) :
    Decidable (Nonempty (twoCycleQuiver x y)) :=
  decidable_of_iff (twoCycleEdge x y) ⟨fun h ↦ ⟨⟨h⟩⟩, fun ⟨⟨h⟩⟩ ↦ h⟩

omit [Finite V] in
/-- Concrete non-vacuity witness on `Fin 4` consisting of two disjoint directed 2-cycles
(`0 ↔ 1` and `2 ↔ 3`), satisfying `IsLocalEulerian`, having no isolated vertices, having
`2` weakly connected components, and admitting an Eulerian cover of length `2`. -/
theorem exists_eulerianCover_of_isLocalEulerian_witness :
    ∃ Q2 : Fin 4 → Fin 4 → Type,
      IsLocalEulerian Q2 ∧
      (∀ v : Fin 4, ∃ w : Fin 4, Nonempty (Q2 v w) ∨ Nonempty (Q2 w v)) ∧
      Nat.card (@Quiver.WeaklyConnectedComponent (Fin 4) ⟨Q2⟩) = 2 ∧
      ∃ T : List (DirectedTrail Q2), IsEulerianCover Q2 T ∧ T.length = 2 := by
  have hloc : IsLocalEulerian twoCycleQuiver :=
    (isLocalEulerian_iff_isBalanced twoCycleQuiver).mpr (fun v ↦ by fin_cases v <;> decide)
  have hno : ∀ v : Fin 4,
      ∃ w : Fin 4, Nonempty (twoCycleQuiver v w) ∨ Nonempty (twoCycleQuiver w v) := by
    decide
  let equivWcc : @Quiver.WeaklyConnectedComponent (Fin 4) ⟨twoCycleQuiver⟩ ≃ Fin 2 :=
    { toFun := Quotient.lift (fun v : Fin 4 ↦ if v.val < 2 then (0 : Fin 2) else 1) (by
        intro a b ⟨p⟩
        induction p with
        | nil => rfl
        | @cons y z _ e ih =>
          refine ih.trans ?_
          rcases e with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ <;>
            fin_cases y <;> fin_cases z <;> simp [twoCycleEdge] at h ⊢)
      invFun := fun i ↦
        if i = 0 then @Quiver.WeaklyConnectedComponent.mk _ ⟨twoCycleQuiver⟩ 0
        else @Quiver.WeaklyConnectedComponent.mk _ ⟨twoCycleQuiver⟩ 2
      left_inv := fun c ↦ Quotient.inductionOn c fun v ↦ by
        fin_cases v
        · rfl
        · exact TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom ⟨by decide⟩
        · rfl
        · exact TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom ⟨by decide⟩
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcard : Nat.card (@Quiver.WeaklyConnectedComponent (Fin 4) ⟨twoCycleQuiver⟩) = 2 := by
    rw [Nat.card_congr equivWcc, Nat.card_fin]
  obtain ⟨T, hcov, hlen, _⟩ :=
    exists_eulerianCover_of_isLocalEulerian_of_no_isolated twoCycleQuiver hloc hno
  exact ⟨twoCycleQuiver, hloc, hno, hcard, T, hcov, hlen.trans hcard⟩

private abbrev isoCycleEdge (x y : Fin 3) : Prop :=
  (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)

private abbrev isoCycleQuiver (x y : Fin 3) : Type :=
  PLift (isoCycleEdge x y)

private instance instDecidableNonemptyIsoCycle (x y : Fin 3) :
    Decidable (Nonempty (isoCycleQuiver x y)) :=
  decidable_of_iff (isoCycleEdge x y) ⟨fun h ↦ ⟨⟨h⟩⟩, fun ⟨⟨h⟩⟩ ↦ h⟩

omit [Finite V] in
/-- Concrete isolated-vertex witness (`compression-final.tex:190`): on `Fin 3` with a directed
`2`-cycle `0 ↔ 1` and isolated vertex `2`, `isoCycleQuiver` is local Eulerian, has `2` weakly
connected components, has `1` active component, and admits an `IsEulerianCover` of length `1 < 2`.
-/
theorem isolatedVertex_activeComponentCount_lt_wcc :
    ∃ Q : Fin 3 → Fin 3 → Type,
      IsLocalEulerian Q ∧
      activeComponentCount Q = 1 ∧
      Nat.card (@Quiver.WeaklyConnectedComponent (Fin 3) ⟨Q⟩) = 2 ∧
      ∃ T : List (DirectedTrail Q),
        IsEulerianCover Q T ∧
        T.length = 1 ∧
        T.length < Nat.card (@Quiver.WeaklyConnectedComponent (Fin 3) ⟨Q⟩) := by
  have hloc : IsLocalEulerian isoCycleQuiver :=
    (isLocalEulerian_iff_isBalanced isoCycleQuiver).mpr (fun v ↦ by fin_cases v <;> decide)
  let equivWcc : @Quiver.WeaklyConnectedComponent (Fin 3) ⟨isoCycleQuiver⟩ ≃ Fin 2 :=
    { toFun := Quotient.lift (fun v : Fin 3 ↦ if v.val < 2 then (0 : Fin 2) else 1) (by
        intro a b ⟨p⟩
        induction p with
        | nil => rfl
        | @cons y z _ e ih =>
          refine ih.trans ?_
          rcases e with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ <;>
            fin_cases y <;> fin_cases z <;> simp [isoCycleEdge] at h ⊢)
      invFun := fun i ↦
        if i = 0 then @Quiver.WeaklyConnectedComponent.mk _ ⟨isoCycleQuiver⟩ 0
        else @Quiver.WeaklyConnectedComponent.mk _ ⟨isoCycleQuiver⟩ 2
      left_inv := fun c ↦ Quotient.inductionOn c fun v ↦ by
        fin_cases v
        · rfl
        · exact TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom ⟨by decide⟩
        · rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcard : Nat.card (@Quiver.WeaklyConnectedComponent (Fin 3) ⟨isoCycleQuiver⟩) = 2 := by
    rw [Nat.card_congr equivWcc, Nat.card_fin]
  have h01 : @Quiver.WeaklyConnectedComponent.mk (Fin 3) ⟨isoCycleQuiver⟩ 0 =
      @Quiver.WeaklyConnectedComponent.mk (Fin 3) ⟨isoCycleQuiver⟩ 1 :=
    TauCeti.Quiver.weaklyConnectedComponent_mk_eq_of_hom ⟨by decide⟩
  let c0 : @Quiver.WeaklyConnectedComponent (Fin 3) ⟨isoCycleQuiver⟩ :=
    @Quiver.WeaklyConnectedComponent.mk _ ⟨isoCycleQuiver⟩ 0
  have hc0 : IsActiveComponent isoCycleQuiver c0 :=
    ⟨⟨⟨0, rfl⟩, ⟨1, h01.symm⟩, ⟨Or.inl ⟨rfl, rfl⟩⟩⟩⟩
  let equivAct :
      { C : @Quiver.WeaklyConnectedComponent (Fin 3) ⟨isoCycleQuiver⟩ //
        IsActiveComponent isoCycleQuiver C } ≃ Fin 1 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨c0, hc0⟩
      left_inv := fun ⟨C, hC⟩ ↦ Subtype.ext <| by
        obtain ⟨⟨x, y, e⟩⟩ := hC
        have hx2 : @Quiver.WeaklyConnectedComponent.mk (Fin 3) ⟨isoCycleQuiver⟩ x.1 = C := x.2
        rcases e with ⟨⟨hx, _⟩ | ⟨hx, _⟩⟩
        · rw [hx] at hx2; exact hx2
        · rw [hx] at hx2; exact h01.trans hx2
      right_inv := fun i ↦ by fin_cases i; rfl }
  have hact : activeComponentCount isoCycleQuiver = 1 := by
    rw [activeComponentCount_def, Nat.card_congr equivAct, Nat.card_fin]
  obtain ⟨T, hcov, hlen⟩ := exists_eulerianCover_of_isLocalEulerian isoCycleQuiver hloc
  have hlen1 : T.length = 1 := hlen.trans hact
  exact ⟨isoCycleQuiver, hloc, hact, hcard, ⟨T, hcov, hlen1, by omega⟩⟩

end ActiveComponentBound

end ActiveComponentsAndCovers

end Papers.arxiv_2510_22404
