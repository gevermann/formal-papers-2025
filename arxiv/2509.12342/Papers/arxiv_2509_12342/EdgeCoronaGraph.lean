module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Mukherjee, Suvra Kanti
   Chakraborty, Arpita Das, "Spectra of T-vertex and T-edge neighbourhood corona of Two Graphs",
   arXiv:2509.12342, https://arxiv.org/abs/2509.12342. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12342.CoronaGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.Ring

/-!
# T-Edge Neighbourhood Corona and Path-Graph Benchmark

This module formalizes the *T-edge neighbourhood corona* `tEdgeNbrCorona G₁ G₂`
($G_1 \boxminus_T G_2$) from Mukherjee, Chakraborty, and Das (`arXiv:2509.12342v1`), its
structural invariants, a comparison with the literal total-neighborhood variant
`tEdgeTotalNbrCorona`, and Example 1.1 on `P₃` and `P₂`.

## Main declarations

- **T-edge neighbourhood corona**: `tEdgeNbrCorona`, `tEdgeNbrCorona_def`,
  `tEdgeNbrCorona_adj_*`, `instDecidableRelTEdgeNbrCoronaAdj`, `card_tEdgeNbrCorona`,
  `tEdgeNbrCoronaTotalEmb`, `tEdgeNbrCoronaFiberEmb`, `isoTEdgeNbrCorona`,
  `connected_tEdgeNbrCorona`, `degree_tEdgeNbrCorona_inl_inl`,
  `degree_tEdgeNbrCorona_inl_inl_of_regular`, `degree_tEdgeNbrCorona_inl_inr`,
  `degree_tEdgeNbrCorona_inl_inr_of_regular`, `degree_tEdgeNbrCorona_inr`,
  `card_edgeFinset_tEdgeNbrCorona`.
- **Total-neighborhood comparison**: `tEdgeTotalNbrCorona`, `tEdgeTotalNbrCorona_def`,
  `tEdgeTotalNbrCorona_adj_*`, `instDecidableRelTEdgeTotalNbrCoronaAdj`,
  `tEdgeTotalNbrCorona_eq_tEdgeNbrCorona_iff`.
- **Example 1.1 (`P₃` and `P₂`)**: `card_tVertexNbrCorona_pathGraph_three_two`,
  `card_edgeFinset_tVertexNbrCorona_pathGraph_three_two`,
  `card_tEdgeNbrCorona_pathGraph_three_two`, `card_edgeFinset_tEdgeNbrCorona_pathGraph_three_two`,
  `connected_tVertexNbrCorona_pathGraph_three_two`,
  `connected_tEdgeNbrCorona_pathGraph_three_two`,
  `not_isRegular_tVertexNbrCorona_pathGraph_three_two`,
  `not_isRegular_tEdgeNbrCorona_pathGraph_three_two`,
  `tEdgeTotalNbrCorona_pathGraph_three_two_ne`.

## Source correspondence

- `main__2_.tex` (`arXiv:2509.12342v1`): Section 1 (lines 48,
  51–53: Def 1.1(ii), Ex 1.1, Fig 1 `INDRA_IMAGE1.jpg`/`indra_image112.jpg`) and Section 2
  (lines 103–104, 270–279, 396–405: partition and block adjacency/Laplacian structure).

## Formalization notes

- **Edge-neighborhood corona convention (`main__2_.tex`, line 48 vs lines 273–278, 399–404)**:
  Section 1 describes $G_1 \boxminus_T G_2$ as joining all $T(G_1)$-neighbors of $e_i \in I(G_1)$
  to the $i$-th copy of $G_2$, whereas Section 2.2 has $(2,3)$ block $O_{m_1 \times m_1 n_2}$ and
  Figure 1 (`INDRA_IMAGE1.jpg`) joins each copy of $G_2$ only to the two $V(G_1)$-endpoints of
  $e_i$. Here `tEdgeNbrCorona` models Section 2.2's endpoint-joining operation while
  `tEdgeTotalNbrCorona` and `tEdgeTotalNbrCorona_eq_tEdgeNbrCorona_iff` capture the Section 1
  wording and characterize when they coincide.
-/

public section

namespace Papers.arxiv_2509_12342

open Finset SimpleGraph
open scoped Papers.arxiv_2509_12342

/-! ### T-edge neighbourhood corona -/

section TEdgeNbrCorona

variable {V₁ V₂ V₁' V₂' : Type*}

/-- The *T-edge neighbourhood corona* `tEdgeNbrCorona G₁ G₂` ($G_1 \boxminus_T G_2$) on
`(V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)`: take `G₁.totalGraph` together with `G₁.edgeSet`-indexed
disjoint copies of `G₂`, joining every vertex in the `e`-th copy of `G₂` to the two original
endpoint vertices `Sum.inl v` (`v ∈ (e : Sym2 V₁)`) of `e` in `G₁`. -/
def tEdgeNbrCorona (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) where
  Adj
    | Sum.inl x, Sum.inl y => G₁.totalGraph.Adj x y
    | Sum.inl (Sum.inl v), Sum.inr p => v ∈ (p.1 : Sym2 V₁)
    | Sum.inl (Sum.inr _), Sum.inr _ => False
    | Sum.inr p, Sum.inl (Sum.inl v) => v ∈ (p.1 : Sym2 V₁)
    | Sum.inr _, Sum.inl (Sum.inr _) => False
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2
  symm := ⟨fun a b h ↦ by
    rcases a with (v | e) | p <;> rcases b with (w | f) | q <;>
      first | exact h.symm | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun z h ↦ by
    cases z with
    | inl x => exact G₁.totalGraph.loopless.irrefl x h
    | inr p => exact G₂.loopless.irrefl p.2 h.2⟩

/-- Definitional expansion of adjacency in `tEdgeNbrCorona`. -/
theorem tEdgeNbrCorona_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a b : (V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) :
    (tEdgeNbrCorona G₁ G₂).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G₁.totalGraph.Adj x y
      | Sum.inl (Sum.inl v), Sum.inr p => v ∈ (p.1 : Sym2 V₁)
      | Sum.inl (Sum.inr _), Sum.inr _ => False
      | Sum.inr p, Sum.inl (Sum.inl v) => v ∈ (p.1 : Sym2 V₁)
      | Sum.inr _, Sum.inl (Sum.inr _) => False
      | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2 := Iff.rfl

@[simp, grind =]
theorem tEdgeNbrCorona_adj_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ ⊕ G₁.edgeSet} :
    (tEdgeNbrCorona G₁ G₂).Adj (Sum.inl x) (Sum.inl y) ↔ G₁.totalGraph.Adj x y := Iff.rfl

@[simp, grind =]
theorem tEdgeNbrCorona_adj_inl_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {v : V₁} {p : G₁.edgeSet × V₂} :
    (tEdgeNbrCorona G₁ G₂).Adj (Sum.inl (Sum.inl v)) (Sum.inr p) ↔
      v ∈ (p.1 : Sym2 V₁) := Iff.rfl

@[simp, grind =]
theorem tEdgeNbrCorona_adj_inl_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {e : G₁.edgeSet} {p : G₁.edgeSet × V₂} :
    (tEdgeNbrCorona G₁ G₂).Adj (Sum.inl (Sum.inr e)) (Sum.inr p) ↔ False := Iff.rfl

@[simp, grind =]
theorem tEdgeNbrCorona_adj_inr_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p : G₁.edgeSet × V₂} {v : V₁} :
    (tEdgeNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inl (Sum.inl v)) ↔
      v ∈ (p.1 : Sym2 V₁) := Iff.rfl

@[simp, grind =]
theorem tEdgeNbrCorona_adj_inr_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p : G₁.edgeSet × V₂} {e : G₁.edgeSet} :
    (tEdgeNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inl (Sum.inr e)) ↔ False := Iff.rfl

@[simp, grind =]
theorem tEdgeNbrCorona_adj_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p q : G₁.edgeSet × V₂} :
    (tEdgeNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inr q) ↔
      p.1 = q.1 ∧ G₂.Adj p.2 q.2 := Iff.rfl

/-- Decidable adjacency on `tEdgeNbrCorona G₁ G₂`. -/
instance instDecidableRelTEdgeNbrCoronaAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (tEdgeNbrCorona G₁ G₂).Adj
  | Sum.inl x, Sum.inl y =>
    decidable_of_iff (G₁.totalGraph.Adj x y) tEdgeNbrCorona_adj_inl_inl.symm
  | Sum.inl (Sum.inl v), Sum.inr p =>
    decidable_of_iff (v ∈ (p.1 : Sym2 V₁)) tEdgeNbrCorona_adj_inl_inl_inr.symm
  | Sum.inl (Sum.inr _), Sum.inr _ => decidable_of_iff False tEdgeNbrCorona_adj_inl_inr_inr.symm
  | Sum.inr p, Sum.inl (Sum.inl v) =>
    decidable_of_iff (v ∈ (p.1 : Sym2 V₁)) tEdgeNbrCorona_adj_inr_inl_inl.symm
  | Sum.inr _, Sum.inl (Sum.inr _) => decidable_of_iff False tEdgeNbrCorona_adj_inr_inl_inr.symm
  | Sum.inr p, Sum.inr q =>
    let _ : Decidable (p.1 = q.1) := decidable_of_iff (p.1.1 = q.1.1) Subtype.ext_iff.symm
    decidable_of_iff (p.1 = q.1 ∧ G₂.Adj p.2 q.2) tEdgeNbrCorona_adj_inr_inr.symm

/-- The vertex count of `tEdgeNbrCorona G₁ G₂` is `m₁ * (1 + n₂) + n₁`. -/
theorem card_tEdgeNbrCorona {V₁ : Type*} (G₁ : SimpleGraph V₁) (V₂ : Type*)
    [Fintype V₁] [Fintype V₂] [Fintype G₁.edgeSet] :
    Fintype.card ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) =
      Fintype.card G₁.edgeSet * (1 + Fintype.card V₂) + Fintype.card V₁ := by
  simp only [Fintype.card_sum, Fintype.card_prod]; ring

/-- The canonical induced embedding of `G₁.totalGraph` into `tEdgeNbrCorona G₁ G₂`. -/
def tEdgeNbrCoronaTotalEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.totalGraph ↪g tEdgeNbrCorona G₁ G₂ where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem tEdgeNbrCoronaTotalEmb_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x : V₁ ⊕ G₁.edgeSet) :
    tEdgeNbrCoronaTotalEmb G₁ G₂ x = Sum.inl x := by exact (rfl : Sum.inl x = Sum.inl x)

/-- The canonical induced embedding of the `e`-th copy of `G₂` into `tEdgeNbrCorona G₁ G₂`. -/
def tEdgeNbrCoronaFiberEmb (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (e : G₁.edgeSet) :
    G₂ ↪g tEdgeNbrCorona G₁ G₂ where
  toFun u := Sum.inr (e, u)
  inj' _ _ h := (Prod.ext_iff.1 (Sum.inr.inj h)).2
  map_rel_iff' := by intro _ _; exact and_iff_right rfl

@[simp, grind =]
theorem tEdgeNbrCoronaFiberEmb_apply (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (e : G₁.edgeSet) (u : V₂) :
    tEdgeNbrCoronaFiberEmb G₁ G₂ e u = Sum.inr (e, u) := by
  exact (rfl : Sum.inr (e, u) = Sum.inr (e, u))

/-- Graph isomorphism congruence for `tEdgeNbrCorona`. -/
def isoTEdgeNbrCorona {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂') :
    tEdgeNbrCorona G₁ G₂ ≃g tEdgeNbrCorona G₁' G₂' where
  toEquiv :=
    Equiv.sumCongr e₁.totalGraph.toEquiv (Equiv.prodCongr e₁.lineGraph.toEquiv e₂.toEquiv)
  map_rel_iff' := by
    have hmem (v : V₁) (e : G₁.edgeSet) :
        e₁ v ∈ (Sym2.map e₁ (e : Sym2 V₁)) ↔ v ∈ (e : Sym2 V₁) := by
      rw [Sym2.mem_map]
      exact ⟨fun ⟨w, hw, hwe⟩ ↦ e₁.injective hwe ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
    rintro ((v | e) | p) ((w | f) | q)
    · exact e₁.totalGraph.map_rel_iff (a := Sum.inl v) (b := Sum.inl w)
    · exact e₁.totalGraph.map_rel_iff (a := Sum.inl v) (b := Sum.inr f)
    · exact hmem v q.1
    · exact e₁.totalGraph.map_rel_iff (a := Sum.inr e) (b := Sum.inl w)
    · exact e₁.totalGraph.map_rel_iff (a := Sum.inr e) (b := Sum.inr f)
    · rfl
    · exact hmem w p.1
    · rfl
    · simp [e₁.lineGraph.injective.eq_iff, e₂.map_rel_iff]

@[simp, grind =]
theorem isoTEdgeNbrCorona_apply_inl {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (x : V₁ ⊕ G₁.edgeSet) :
    isoTEdgeNbrCorona e₁ e₂ (Sum.inl x) = Sum.inl (e₁.totalGraph x) := by
  exact (rfl : Sum.inl (e₁.totalGraph x) = Sum.inl (e₁.totalGraph x))

@[simp, grind =]
theorem isoTEdgeNbrCorona_apply_inr {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (p : G₁.edgeSet × V₂) :
    isoTEdgeNbrCorona e₁ e₂ (Sum.inr p) = Sum.inr (e₁.lineGraph p.1, e₂ p.2) := by
  exact (rfl : Sum.inr (e₁.lineGraph p.1, e₂ p.2) = Sum.inr (e₁.lineGraph p.1, e₂ p.2))

@[simp, grind =]
theorem isoTEdgeNbrCorona_symm_apply_inl {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (x : V₁' ⊕ G₁'.edgeSet) :
    (isoTEdgeNbrCorona e₁ e₂).symm (Sum.inl x) = Sum.inl (e₁.totalGraph.symm x) := by
  exact (rfl : Sum.inl (e₁.totalGraph.symm x) = Sum.inl (e₁.totalGraph.symm x))

@[simp, grind =]
theorem isoTEdgeNbrCorona_symm_apply_inr {G₁ : SimpleGraph V₁} {G₁' : SimpleGraph V₁'}
    {G₂ : SimpleGraph V₂} {G₂' : SimpleGraph V₂'} (e₁ : G₁ ≃g G₁') (e₂ : G₂ ≃g G₂')
    (p : G₁'.edgeSet × V₂') :
    (isoTEdgeNbrCorona e₁ e₂).symm (Sum.inr p) =
      Sum.inr (e₁.lineGraph.symm p.1, e₂.symm p.2) := by
  exact (rfl : Sum.inr (e₁.lineGraph.symm p.1, e₂.symm p.2) =
    Sum.inr (e₁.lineGraph.symm p.1, e₂.symm p.2))

/-- If `G₁` is connected, then `tEdgeNbrCorona G₁ G₂` is connected (for any `G₂`). -/
theorem connected_tEdgeNbrCorona {G₁ : SimpleGraph V₁} (hG₁ : G₁.Connected)
    (G₂ : SimpleGraph V₂) : (tEdgeNbrCorona G₁ G₂).Connected := by
  have hne : Nonempty ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) :=
    ⟨Sum.inl (Sum.inl hG₁.nonempty.some)⟩
  refine ⟨fun a b ↦ ?_⟩
  have reach_inl : ∀ x y : V₁ ⊕ G₁.edgeSet,
      (tEdgeNbrCorona G₁ G₂).Reachable (Sum.inl x) (Sum.inl y) := fun x y ↦
    (reachable_totalGraph_of_connected hG₁ x y).map (tEdgeNbrCoronaTotalEmb G₁ G₂).toHom
  have reach_to_inl : ∀ z : (V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂),
      ∃ x : V₁ ⊕ G₁.edgeSet, (tEdgeNbrCorona G₁ G₂).Reachable z (Sum.inl x) := by
    rintro (x | ⟨⟨e, _⟩, _⟩)
    · exact ⟨x, Reachable.rfl⟩
    · induction e using Sym2.ind with | _ v w =>
      exact ⟨Sum.inl v, Adj.reachable (Sym2.mem_mk_left v w)⟩
  obtain ⟨xa, ha⟩ := reach_to_inl a
  obtain ⟨xb, hb⟩ := reach_to_inl b
  exact ha.trans ((reach_inl xa xb).trans hb.symm)

/-- Degree of an original vertex `Sum.inl (Sum.inl v)` in `tEdgeNbrCorona G₁ G₂`. -/
theorem degree_tEdgeNbrCorona_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (v : V₁) :
    (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) =
      2 * G₁.degree v + G₁.degree v * Fintype.card V₂ := by
  classical
  rw [← card_neighborSet_eq_degree]
  let eEquiv :
      (tEdgeNbrCorona G₁ G₂).neighborSet (Sum.inl (Sum.inl v)) ≃
        G₁.totalGraph.neighborSet (Sum.inl v) ⊕ (G₁.incidenceSet v × V₂) :=
    { toFun := fun
        | ⟨Sum.inl y, h⟩ =>
          Sum.inl ⟨y, tEdgeNbrCorona_adj_inl_inl.1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inr p, h⟩ =>
          Sum.inr (⟨p.1.1, G₁.edge_mem_incidenceSet_iff.2
            (tEdgeNbrCorona_adj_inl_inl_inr.1 ((mem_neighborSet _ _ _).1 h))⟩, p.2)
      invFun := fun
        | Sum.inl y => ⟨Sum.inl y.1, y.2⟩
        | Sum.inr (e, u) => ⟨Sum.inr (⟨e.1, G₁.incidenceSet_subset v e.2⟩, u), e.2.2⟩
      left_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Fintype.card_congr eEquiv, Fintype.card_sum, Fintype.card_prod,
    card_neighborSet_eq_degree, degree_totalGraph_inl G₁ v, card_incidenceSet_eq_degree]

/-- Degree of `Sum.inl (Sum.inl v)` in `tEdgeNbrCorona G₁ G₂` when `G₁` is `r₁`-regular. -/
theorem degree_tEdgeNbrCorona_inl_inl_of_regular {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    (v : V₁) :
    (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl v)) =
      G₁.degree v + r₁ * (1 + Fintype.card V₂) := by
  rw [degree_tEdgeNbrCorona_inl_inl G₁ G₂ v, hG₁ v, mul_add, mul_one, two_mul, add_assoc]

/-- Degree of an edge vertex `Sum.inl (Sum.inr e)` in `tEdgeNbrCorona G₁ G₂`. -/
theorem degree_tEdgeNbrCorona_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁.edgeSet) :
    (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) = G₁.lineGraph.degree e + 2 := by
  classical
  rw [← card_neighborSet_eq_degree]
  let eEquiv :
      (tEdgeNbrCorona G₁ G₂).neighborSet (Sum.inl (Sum.inr e)) ≃
        G₁.totalGraph.neighborSet (Sum.inr e) :=
    { toFun := fun
        | ⟨Sum.inl y, h⟩ => ⟨y, tEdgeNbrCorona_adj_inl_inl.1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inr _, h⟩ =>
          False.elim (tEdgeNbrCorona_adj_inl_inr_inr.1 ((mem_neighborSet _ _ _).1 h))
      invFun := fun y ↦ ⟨Sum.inl y.1, y.2⟩
      left_inv := fun | ⟨Sum.inl _, _⟩ => rfl | ⟨Sum.inr _, h⟩ => False.elim (by simp at h)
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr eEquiv, card_neighborSet_eq_degree, degree_totalGraph_inr G₁ e]

/-- Degree of `Sum.inl (Sum.inr e)` in `tEdgeNbrCorona G₁ G₂` when `G₁` is `r₁`-regular. -/
theorem degree_tEdgeNbrCorona_inl_inr_of_regular {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ : ℕ} (hG₁ : G₁.IsRegularOfDegree r₁)
    (e : G₁.edgeSet) :
    (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr e)) = 2 * r₁ := by
  rw [degree_tEdgeNbrCorona_inl_inr G₁ G₂ e, lineGraph_degree_add_two G₁ hG₁ e]

/-- Degree of a copy vertex `Sum.inr p` in `tEdgeNbrCorona G₁ G₂`. -/
theorem degree_tEdgeNbrCorona_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (p : G₁.edgeSet × V₂) :
    (tEdgeNbrCorona G₁ G₂).degree (Sum.inr p) = G₂.degree p.2 + 2 := by
  classical
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  let eEquiv :
      (tEdgeNbrCorona G₁ G₂).neighborSet (Sum.inr p) ≃
        G₂.neighborSet p.2 ⊕ {v : V₁ // v ∈ (p.1 : Sym2 V₁)} :=
    { toFun := fun
        | ⟨Sum.inl (Sum.inl v), h⟩ =>
          Sum.inr ⟨v, tEdgeNbrCorona_adj_inr_inl_inl.1 ((mem_neighborSet _ _ _).1 h)⟩
        | ⟨Sum.inl (Sum.inr _), h⟩ =>
          False.elim (tEdgeNbrCorona_adj_inr_inl_inr.1 ((mem_neighborSet _ _ _).1 h))
        | ⟨Sum.inr q, h⟩ =>
          Sum.inl ⟨q.2, (tEdgeNbrCorona_adj_inr_inr.1 ((mem_neighborSet _ _ _).1 h)).2⟩
      invFun := fun
        | Sum.inl u => ⟨Sum.inr (p.1, u.1), ⟨rfl, u.2⟩⟩
        | Sum.inr v => ⟨Sum.inl (Sum.inl v.1), v.2⟩
      left_inv := fun
        | ⟨Sum.inl (Sum.inl _), _⟩ => rfl
        | ⟨Sum.inl (Sum.inr _), h⟩ => False.elim (by simp at h)
        | ⟨Sum.inr ⟨q1, q2⟩, h⟩ => by
          obtain rfl : q1 = p.1 :=
            (tEdgeNbrCorona_adj_inr_inr.1 ((mem_neighborSet _ _ _).1 h)).1.symm
          rfl
      right_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl }
  rw [Nat.card_congr eEquiv, Nat.card_sum, Nat.card_eq_fintype_card,
    card_neighborSet_eq_degree, incidence_pair_ncard G₁ p.1]

/-- Exact edge count of `tEdgeNbrCorona G₁ G₂`:
`2 * m(tEdgeNbrCorona G₁ G₂)` equals
`(∑ v, 2 * deg(v)) + (∑ e, (deg_L(e) + 2)) + 4 * m₁ * n₂ + 2 * m₁ * m₂`. -/
theorem card_edgeFinset_tEdgeNbrCorona (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    2 * #(tEdgeNbrCorona G₁ G₂).edgeFinset =
      (∑ v : V₁, 2 * G₁.degree v) + (∑ e : G₁.edgeSet, (G₁.lineGraph.degree e + 2)) +
        4 * Fintype.card G₁.edgeSet * Fintype.card V₂ +
        2 * Fintype.card G₁.edgeSet * #G₂.edgeFinset := by
  classical
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hL :
      ∑ a₁ : V₁, (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inl a₁)) +
          ∑ a₂ : G₁.edgeSet, (tEdgeNbrCorona G₁ G₂).degree (Sum.inl (Sum.inr a₂)) =
        (∑ v : V₁, (2 * G₁.degree v + G₁.degree v * Fintype.card V₂)) +
          ∑ e : G₁.edgeSet, (G₁.lineGraph.degree e + 2) := by
    congr 1
    · exact Finset.sum_congr rfl fun v _ ↦ degree_tEdgeNbrCorona_inl_inl G₁ G₂ v
    · exact Finset.sum_congr rfl fun e _ ↦ degree_tEdgeNbrCorona_inl_inr G₁ G₂ e
  have hR :
      ∑ p : G₁.edgeSet × V₂, (tEdgeNbrCorona G₁ G₂).degree (Sum.inr p) =
        ∑ _ : G₁.edgeSet, ∑ u : V₂, (G₂.degree u + 2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun u _ ↦
      degree_tEdgeNbrCorona_inr G₁ G₂ (e, u)
  have hdegV₁ : ∑ v : V₁, G₁.degree v = 2 * Fintype.card G₁.edgeSet := by
    rw [sum_degrees_eq_twice_card_edges, edgeFinset_card]
  have hdegV₂ : ∑ u : V₂, G₂.degree u = 2 * #G₂.edgeFinset := G₂.sum_degrees_eq_twice_card_edges
  rw [hL, hR]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.sum_mul, hdegV₁, hdegV₂]
  ring

end TEdgeNbrCorona

/-! ### Total-neighborhood edge corona comparison -/

section TEdgeTotalNbrCorona

variable {V₁ V₂ : Type*}

/-- Literal total-neighborhood variant of the T-edge neighbourhood corona joining every vertex in
the `e`-th copy of `G₂` to *all* neighbors of `Sum.inr e` in `G₁.totalGraph`. -/
def tEdgeTotalNbrCorona (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph ((V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) where
  Adj
    | Sum.inl x, Sum.inl y => G₁.totalGraph.Adj x y
    | Sum.inl x, Sum.inr p => G₁.totalGraph.Adj x (Sum.inr p.1)
    | Sum.inr p, Sum.inl y => G₁.totalGraph.Adj (Sum.inr p.1) y
    | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2
  symm := ⟨fun a b h ↦ by
    rcases a with x | p <;> rcases b with y | q <;>
      first | exact h.symm | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun z h ↦ by
    cases z with
    | inl x => exact G₁.totalGraph.loopless.irrefl x h
    | inr p => exact G₂.loopless.irrefl p.2 h.2⟩

/-- Definitional expansion of adjacency in `tEdgeTotalNbrCorona`. -/
theorem tEdgeTotalNbrCorona_def (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a b : (V₁ ⊕ G₁.edgeSet) ⊕ (G₁.edgeSet × V₂)) :
    (tEdgeTotalNbrCorona G₁ G₂).Adj a b ↔
      match a, b with
      | Sum.inl x, Sum.inl y => G₁.totalGraph.Adj x y
      | Sum.inl x, Sum.inr p => G₁.totalGraph.Adj x (Sum.inr p.1)
      | Sum.inr p, Sum.inl y => G₁.totalGraph.Adj (Sum.inr p.1) y
      | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ G₂.Adj p.2 q.2 := Iff.rfl

@[simp, grind =]
theorem tEdgeTotalNbrCorona_adj_inl_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x y : V₁ ⊕ G₁.edgeSet} :
    (tEdgeTotalNbrCorona G₁ G₂).Adj (Sum.inl x) (Sum.inl y) ↔
      G₁.totalGraph.Adj x y := Iff.rfl

@[simp, grind =]
theorem tEdgeTotalNbrCorona_adj_inl_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {x : V₁ ⊕ G₁.edgeSet} {p : G₁.edgeSet × V₂} :
    (tEdgeTotalNbrCorona G₁ G₂).Adj (Sum.inl x) (Sum.inr p) ↔
      G₁.totalGraph.Adj x (Sum.inr p.1) := Iff.rfl

@[simp, grind =]
theorem tEdgeTotalNbrCorona_adj_inr_inl {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p : G₁.edgeSet × V₂} {y : V₁ ⊕ G₁.edgeSet} :
    (tEdgeTotalNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inl y) ↔
      G₁.totalGraph.Adj (Sum.inr p.1) y := Iff.rfl

@[simp, grind =]
theorem tEdgeTotalNbrCorona_adj_inr_inr {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {p q : G₁.edgeSet × V₂} :
    (tEdgeTotalNbrCorona G₁ G₂).Adj (Sum.inr p) (Sum.inr q) ↔
      p.1 = q.1 ∧ G₂.Adj p.2 q.2 := Iff.rfl

/-- Decidable adjacency on `tEdgeTotalNbrCorona G₁ G₂`. -/
instance instDecidableRelTEdgeTotalNbrCoronaAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableEq V₁] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    DecidableRel (tEdgeTotalNbrCorona G₁ G₂).Adj
  | Sum.inl x, Sum.inl y =>
    decidable_of_iff (G₁.totalGraph.Adj x y) tEdgeTotalNbrCorona_adj_inl_inl.symm
  | Sum.inl x, Sum.inr p =>
    decidable_of_iff (G₁.totalGraph.Adj x (Sum.inr p.1)) tEdgeTotalNbrCorona_adj_inl_inr.symm
  | Sum.inr p, Sum.inl y =>
    decidable_of_iff (G₁.totalGraph.Adj (Sum.inr p.1) y) tEdgeTotalNbrCorona_adj_inr_inl.symm
  | Sum.inr p, Sum.inr q =>
    let _ : Decidable (p.1 = q.1) := decidable_of_iff (p.1.1 = q.1.1) Subtype.ext_iff.symm
    decidable_of_iff (p.1 = q.1 ∧ G₂.Adj p.2 q.2) tEdgeTotalNbrCorona_adj_inr_inr.symm

/-- Exact criterion for `tEdgeTotalNbrCorona G₁ G₂` to coincide with `tEdgeNbrCorona G₁ G₂`:
this holds if and only if `V₂` is empty or `G₁.lineGraph` is edgeless (`⊥`, i.e., `G₁` is a
matching). -/
theorem tEdgeTotalNbrCorona_eq_tEdgeNbrCorona_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    tEdgeTotalNbrCorona G₁ G₂ = tEdgeNbrCorona G₁ G₂ ↔ IsEmpty V₂ ∨ G₁.lineGraph = ⊥ := by
  constructor
  · intro heq
    by_cases hV₂ : IsEmpty V₂
    · exact Or.inl hV₂
    · obtain ⟨u₀⟩ := not_isEmpty_iff.1 hV₂
      refine Or.inr (eq_bot_iff_forall_not_adj.2 fun e f hadj ↦ ?_)
      have h1 : (tEdgeTotalNbrCorona G₁ G₂).Adj (Sum.inl (Sum.inr e)) (Sum.inr (f, u₀)) :=
        totalGraph_adj_inr_inr_iff_lineGraph.2 hadj
      rw [heq, tEdgeNbrCorona_adj_inl_inr_inr] at h1
      exact h1
  · intro h
    ext a b
    rcases a with (v | e) | p <;> rcases b with (w | f) | q <;> try rfl
    · simp only [tEdgeTotalNbrCorona_adj_inl_inr, totalGraph_adj_inr_inr,
        tEdgeNbrCorona_adj_inl_inr_inr, iff_false]
      rcases h with hV₂ | hL
      · exact isEmptyElim q.2
      · rintro ⟨hne, v, hv1, hv2⟩
        have hadj : G₁.lineGraph.Adj e q.1 := lineGraph_adj_iff_exists.2 ⟨hne, v, hv1, hv2⟩
        rw [hL] at hadj; exact hadj
    · simp only [tEdgeTotalNbrCorona_adj_inr_inl, totalGraph_adj_inr_inr,
        tEdgeNbrCorona_adj_inr_inl_inr, iff_false]
      rcases h with hV₂ | hL
      · exact isEmptyElim p.2
      · rintro ⟨hne, v, hv1, hv2⟩
        have hadj : G₁.lineGraph.Adj p.1 f := lineGraph_adj_iff_exists.2 ⟨hne, v, hv1, hv2⟩
        rw [hL] at hadj; exact hadj

end TEdgeTotalNbrCorona

/-! ### Example 1.1 on `P₃` and `P₂` -/

section PathExample

private lemma card_edgeSet_pathGraph_three : Fintype.card (pathGraph 3).edgeSet = 2 := by
  rw [card_edgeSet]; decide

private lemma card_edgeSet_pathGraph_two : Fintype.card (pathGraph 2).edgeSet = 1 := by
  rw [card_edgeSet]; decide

private lemma pathGraph_three_deg_zero : (pathGraph 3).degree 0 = 1 := by decide
private lemma pathGraph_three_deg_one : (pathGraph 3).degree 1 = 2 := by decide

private lemma pathGraph_three_edgeSet_cases (e : (pathGraph 3).edgeSet) :
    e = ⟨s(0, 1), pathGraph_adj.2 (Or.inl rfl)⟩ ∨
      e = ⟨s(1, 2), pathGraph_adj.2 (Or.inl rfl)⟩ := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hadj : (pathGraph 3).Adj a b := hs
  fin_cases a <;> fin_cases b
  all_goals try exact absurd hadj (by decide)
  · exact Or.inl (Subtype.ext rfl)
  · exact Or.inl (Subtype.ext Sym2.eq_swap)
  · exact Or.inr (Subtype.ext rfl)
  · exact Or.inr (Subtype.ext Sym2.eq_swap)

private lemma pathGraph_three_lineGraph_deg (e : (pathGraph 3).edgeSet) :
    (pathGraph 3).lineGraph.degree e = 1 := by
  let e₀₁ : (pathGraph 3).edgeSet := ⟨s(0, 1), pathGraph_adj.2 (Or.inl rfl)⟩
  let e₁₂ : (pathGraph 3).edgeSet := ⟨s(1, 2), pathGraph_adj.2 (Or.inl rfl)⟩
  have hne : e₀₁ ≠ e₁₂ := fun h ↦ by
    have hs := congrArg Subtype.val h; simp only [e₀₁, e₁₂, Sym2.eq_iff] at hs; omega
  have hadj : (pathGraph 3).lineGraph.Adj e₀₁ e₁₂ :=
    lineGraph_adj_iff_exists.2 ⟨hne, 1, Sym2.mem_mk_right 0 1, Sym2.mem_mk_left 1 2⟩
  rw [← card_neighborSet_eq_degree, Fintype.card_eq_one_iff]
  rcases pathGraph_three_edgeSet_cases e with rfl | rfl
  · refine ⟨⟨e₁₂, hadj⟩, fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
    rcases pathGraph_three_edgeSet_cases x with rfl | rfl
    · exact False.elim ((pathGraph 3).lineGraph.loopless.irrefl e₀₁ hx)
    · rfl
  · refine ⟨⟨e₀₁, hadj.symm⟩, fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
    rcases pathGraph_three_edgeSet_cases x with rfl | rfl
    · rfl
    · exact False.elim ((pathGraph 3).lineGraph.loopless.irrefl e₁₂ hx)

private lemma sum_two_mul_deg_pathGraph_three :
    ∑ v : Fin 3, 2 * (pathGraph 3).degree v = 8 := by
  have hdeg3 : ∑ v : Fin 3, (pathGraph 3).degree v = 4 := by
    rw [sum_degrees_eq_twice_card_edges, ← card_edgeSet, card_edgeSet_pathGraph_three]
  rw [← Finset.mul_sum, hdeg3]; rfl

private lemma sum_lineGraph_deg_pathGraph_three :
    ∑ e : (pathGraph 3).edgeSet, ((pathGraph 3).lineGraph.degree e + 2) = 6 := by
  have hcon : ∑ e : (pathGraph 3).edgeSet, ((pathGraph 3).lineGraph.degree e + 2) =
      ∑ _ : (pathGraph 3).edgeSet, 3 :=
    Finset.sum_congr rfl fun e _ ↦ by rw [pathGraph_three_lineGraph_deg e]
  rw [hcon, Finset.sum_const, Finset.card_univ, card_edgeSet_pathGraph_three, smul_eq_mul]

/-- The T-vertex neighbourhood corona `P₃ ⊡_T P₂` has `11` vertices. -/
theorem card_tVertexNbrCorona_pathGraph_three_two :
    Fintype.card ((Fin 3 ⊕ (pathGraph 3).edgeSet) ⊕ (Fin 3 × Fin 2)) = 11 := by
  rw [card_tVertexNbrCorona (pathGraph 3) (Fin 2),
    Fintype.card_fin, Fintype.card_fin, card_edgeSet_pathGraph_three]

/-- The T-vertex neighbourhood corona `P₃ ⊡_T P₂` has `26` edges. -/
theorem card_edgeFinset_tVertexNbrCorona_pathGraph_three_two :
    #(tVertexNbrCorona (pathGraph 3) (pathGraph 2)).edgeFinset = 26 := by
  have h := card_edgeFinset_tVertexNbrCorona (pathGraph 3) (pathGraph 2)
  have he2 : #(pathGraph 2).edgeFinset = 1 := by
    rw [edgeFinset_card, card_edgeSet_pathGraph_two]
  rw [sum_two_mul_deg_pathGraph_three, sum_lineGraph_deg_pathGraph_three,
    card_edgeSet_pathGraph_three, he2, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- The T-edge neighbourhood corona `P₃ ⊟_T P₂` has `9` vertices. -/
theorem card_tEdgeNbrCorona_pathGraph_three_two :
    Fintype.card ((Fin 3 ⊕ (pathGraph 3).edgeSet) ⊕ ((pathGraph 3).edgeSet × Fin 2)) = 9 := by
  rw [card_tEdgeNbrCorona (pathGraph 3) (Fin 2),
    Fintype.card_fin, Fintype.card_fin, card_edgeSet_pathGraph_three]

/-- The T-edge neighbourhood corona `P₃ ⊟_T P₂` has `17` edges. -/
theorem card_edgeFinset_tEdgeNbrCorona_pathGraph_three_two :
    #(tEdgeNbrCorona (pathGraph 3) (pathGraph 2)).edgeFinset = 17 := by
  have h := card_edgeFinset_tEdgeNbrCorona (pathGraph 3) (pathGraph 2)
  have he2 : #(pathGraph 2).edgeFinset = 1 := by
    rw [edgeFinset_card, card_edgeSet_pathGraph_two]
  rw [sum_two_mul_deg_pathGraph_three, sum_lineGraph_deg_pathGraph_three,
    card_edgeSet_pathGraph_three, he2, Fintype.card_fin] at h
  omega

/-- The T-vertex neighbourhood corona `P₃ ⊡_T P₂` is connected. -/
theorem connected_tVertexNbrCorona_pathGraph_three_two :
    (tVertexNbrCorona (pathGraph 3) (pathGraph 2)).Connected :=
  connected_tVertexNbrCorona (connected_pathGraph_add_one 2) (pathGraph 2)

/-- The T-edge neighbourhood corona `P₃ ⊟_T P₂` is connected. -/
theorem connected_tEdgeNbrCorona_pathGraph_three_two :
    (tEdgeNbrCorona (pathGraph 3) (pathGraph 2)).Connected :=
  connected_tEdgeNbrCorona (connected_pathGraph_add_one 2) (pathGraph 2)

/-- The T-vertex neighbourhood corona `P₃ ⊡_T P₂` is not regular of any degree. -/
theorem not_isRegular_tVertexNbrCorona_pathGraph_three_two :
    ¬ ∃ r, (tVertexNbrCorona (pathGraph 3) (pathGraph 2)).IsRegularOfDegree r := by
  rintro ⟨r, hr⟩
  have h0 := hr (Sum.inl (Sum.inl 0))
  have h1 := hr (Sum.inl (Sum.inl 1))
  rw [degree_tVertexNbrCorona_inl_inl (pathGraph 3) (pathGraph 2) 0,
    pathGraph_three_deg_zero, Fintype.card_fin] at h0
  rw [degree_tVertexNbrCorona_inl_inl (pathGraph 3) (pathGraph 2) 1,
    pathGraph_three_deg_one, Fintype.card_fin] at h1
  omega

/-- The T-edge neighbourhood corona `P₃ ⊟_T P₂` is not regular of any degree. -/
theorem not_isRegular_tEdgeNbrCorona_pathGraph_three_two :
    ¬ ∃ r, (tEdgeNbrCorona (pathGraph 3) (pathGraph 2)).IsRegularOfDegree r := by
  rintro ⟨r, hr⟩
  have h0 := hr (Sum.inl (Sum.inl 0))
  have h1 := hr (Sum.inl (Sum.inl 1))
  rw [degree_tEdgeNbrCorona_inl_inl (pathGraph 3) (pathGraph 2) 0,
    pathGraph_three_deg_zero, Fintype.card_fin] at h0
  rw [degree_tEdgeNbrCorona_inl_inl (pathGraph 3) (pathGraph 2) 1,
    pathGraph_three_deg_one, Fintype.card_fin] at h1
  omega

/-- On `P₃` and `P₂`, `tEdgeTotalNbrCorona` strictly differs from `tEdgeNbrCorona` because
`P₃.lineGraph` has adjacent edges (`s(0, 1)` and `s(1, 2)`). -/
theorem tEdgeTotalNbrCorona_pathGraph_three_two_ne :
    tEdgeTotalNbrCorona (pathGraph 3) (pathGraph 2) ≠
      tEdgeNbrCorona (pathGraph 3) (pathGraph 2) := by
  rw [ne_eq, tEdgeTotalNbrCorona_eq_tEdgeNbrCorona_iff]
  rintro (h | h)
  · exact h.false 0
  · have hadj : (pathGraph 3).lineGraph.Adj
        ⟨s(0, 1), pathGraph_adj.2 (Or.inl rfl)⟩
        ⟨s(1, 2), pathGraph_adj.2 (Or.inl rfl)⟩ := by
      refine lineGraph_adj_iff_exists.2 ⟨?_, 1, Sym2.mem_mk_right 0 1, Sym2.mem_mk_left 1 2⟩
      intro heq
      have hs := congrArg Subtype.val heq; simp only [Sym2.eq_iff] at hs; omega
    rw [h] at hadj
    exact hadj

end PathExample

end Papers.arxiv_2509_12342
