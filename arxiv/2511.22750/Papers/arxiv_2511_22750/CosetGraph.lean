module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haran Mouli, "The Index Problem for
   Subgroup Intersections", arXiv:2511.22750, https://arxiv.org/abs/2511.22750. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22750.Defs
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Transitive

/-!
# The Coset Intersection Graph and Graph-Theoretic Equivalence

This module formalizes Section 3 ("Coset Intersection Graph") of `arXiv:2511.22750` up to
Theorem `thm: Groups to Graphs`, together with vertex-transitivity and degree-counting helpers
for bipartite graph automorphisms.

## Main declarations

- `Papers.arxiv_2511_22750.cosetIntersectionGraph`: the bipartite graph on `(G ⧸ H) ⊕ (G ⧸ K)`
  whose edges join intersecting left cosets `yH` and `zK`.
- `Papers.arxiv_2511_22750.cosetIntersectionGraphEdgeEquiv`: the canonical bijection between
  `G ⧸ (H ⊓ K)` and `(cosetIntersectionGraph H K).edgeSet`.
- `Papers.arxiv_2511_22750.ncard_neighborSet_cosetIntersectionGraph_inl` and `_inr`: the
  degrees `[H : H ∩ K]` and `[K : H ∩ K]` of vertices in the coset intersection graph.
- `Papers.arxiv_2511_22750.bipartiteAut`: the group of automorphisms of a graph on `η ⊕ κ`
  stabilizing the bipartition parts set-wise, with projection homomorphisms
  `bipartiteAutLeftHom`, `bipartiteAutRightHom`, and `bipartiteAutEdgeHom`.
- `Papers.arxiv_2511_22750.indexRealizable_iff_exists_bipartiteGraph`: characterization of
  index-realizable triples `(a, b, c)` via edge-transitive bipartite graphs without isolated
  vertices.

## Source correspondence

- `main.tex` (`arXiv:2511.22750`, Section 3):
  - Definition (lines 221-227): `cosetIntersectionGraph`, `cosetIntersectionGraph_isBipartiteWith`.
  - Proposition (lines 229-237): `cosetIntersectionGraphEdgeEquiv`.
  - Degree observation (line 239): `cosetIntersectionGraph_not_isIsolated`,
    `ncard_neighborSet_cosetIntersectionGraph_inl`, `ncard_neighborSet_cosetIntersectionGraph_inr`,
    `degree_cosetIntersectionGraph_inl`, `degree_cosetIntersectionGraph_inr`.
  - Definition (lines 241-243): `bipartiteAut`.
  - `\label{thm: Groups to Graphs}` (lines 247-260): `indexRealizable_of_bipartiteGraph`,
    `bipartiteGraph_of_indexRealizable`, `indexRealizable_iff_exists_bipartiteGraph`.

## Formalization Notes

None in the statements formalized here; in the proof of `\label{thm: Groups to Graphs}` (line
259), picking an arbitrary pair `(h, k) ∈ η × κ` only gives `Stab(h) ∩ Stab(k) = Stab(hk)` when
`hk` is an edge, so the formalization selects an incident pair `(h₀, k₀)` from a non-empty edge.
-/

public section

namespace Papers.arxiv_2511_22750

open Subgroup
open scoped Pointwise

section CosetIntersectionGraph

/-- The coset intersection graph for `(G, H, K)` on the disjoint union `(G ⧸ H) ⊕ (G ⧸ K)`,
where `yH` and `zK` are adjacent iff `yH ∩ zK` is nonempty. -/
def cosetIntersectionGraph {G : Type*} [Group G] (H K : Subgroup G) :
    SimpleGraph ((G ⧸ H) ⊕ (G ⧸ K)) where
  Adj
    | .inl y, .inr z => ∃ x : G, (x : G ⧸ H) = y ∧ (x : G ⧸ K) = z
    | .inr z, .inl y => ∃ x : G, (x : G ⧸ H) = y ∧ (x : G ⧸ K) = z
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp]
theorem cosetIntersectionGraph_adj_inl_inr {G : Type*} [Group G] (H K : Subgroup G)
    (y : G ⧸ H) (z : G ⧸ K) :
    (cosetIntersectionGraph H K).Adj (Sum.inl y) (Sum.inr z) ↔
      ∃ x : G, (x : G ⧸ H) = y ∧ (x : G ⧸ K) = z := by
  rfl

@[simp]
theorem cosetIntersectionGraph_adj_inr_inl {G : Type*} [Group G] (H K : Subgroup G)
    (z : G ⧸ K) (y : G ⧸ H) :
    (cosetIntersectionGraph H K).Adj (Sum.inr z) (Sum.inl y) ↔
      ∃ x : G, (x : G ⧸ H) = y ∧ (x : G ⧸ K) = z := by
  rfl

@[simp]
theorem cosetIntersectionGraph_adj_inl_inl {G : Type*} [Group G] (H K : Subgroup G)
    (y₁ y₂ : G ⧸ H) :
    ¬ (cosetIntersectionGraph H K).Adj (Sum.inl y₁) (Sum.inl y₂) := by
  exact id

@[simp]
theorem cosetIntersectionGraph_adj_inr_inr {G : Type*} [Group G] (H K : Subgroup G)
    (z₁ z₂ : G ⧸ K) :
    ¬ (cosetIntersectionGraph H K).Adj (Sum.inr z₁) (Sum.inr z₂) := by
  exact id

/-- General characterization of adjacency in `cosetIntersectionGraph`. -/
theorem cosetIntersectionGraph_adj_iff {G : Type*} [Group G] (H K : Subgroup G)
    (u v : (G ⧸ H) ⊕ (G ⧸ K)) :
    (cosetIntersectionGraph H K).Adj u v ↔
      (∃ y z, u = Sum.inl y ∧ v = Sum.inr z ∧
          ∃ x : G, (x : G ⧸ H) = y ∧ (x : G ⧸ K) = z) ∨
        (∃ z y, u = Sum.inr z ∧ v = Sum.inl y ∧
          ∃ x : G, (x : G ⧸ H) = y ∧ (x : G ⧸ K) = z) := by
  constructor
  · intro huv
    rcases u with y | z <;> rcases v with y' | z'
    · exact False.elim (cosetIntersectionGraph_adj_inl_inl H K y y' huv)
    · exact Or.inl ⟨y, z', rfl, rfl, (cosetIntersectionGraph_adj_inl_inr H K y z').mp huv⟩
    · exact Or.inr ⟨z, y', rfl, rfl, (cosetIntersectionGraph_adj_inr_inl H K z y').mp huv⟩
    · exact False.elim (cosetIntersectionGraph_adj_inr_inr H K z z' huv)
  · rintro (⟨y, z, rfl, rfl, h⟩ | ⟨z, y, rfl, rfl, h⟩)
    · exact (cosetIntersectionGraph_adj_inl_inr H K y z).mpr h
    · exact (cosetIntersectionGraph_adj_inr_inl H K z y).mpr h

/-- Adjacency between `Sum.inl y` and `Sum.inr z` in `cosetIntersectionGraph H K` is equivalent
to nonemptiness of the intersection of the left cosets `yH` and `zK`. -/
theorem cosetIntersectionGraph_adj_inl_inr_coset {G : Type*} [Group G] (H K : Subgroup G)
    (y : G ⧸ H) (z : G ⧸ K) :
    (cosetIntersectionGraph H K).Adj (Sum.inl y) (Sum.inr z) ↔
      (Quotient.out y • (H : Set G) ∩ Quotient.out z • (K : Set G)).Nonempty := by
  rw [cosetIntersectionGraph_adj_inl_inr]
  constructor
  · rintro ⟨x, hxH, hxK⟩
    refine ⟨x, ?_, ?_⟩
    · rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq']
      exact hxH.symm
    · rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq']
      exact hxK.symm
  · rintro ⟨x, hxH, hxK⟩
    rw [mem_leftCoset_iff, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq'] at hxH hxK
    exact ⟨x, hxH.symm, hxK.symm⟩

/-- `cosetIntersectionGraph H K` is bipartite with parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem cosetIntersectionGraph_isBipartiteWith {G : Type*} [Group G] (H K : Subgroup G) :
    (cosetIntersectionGraph H K).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by simp [Set.disjoint_left]
  mem_of_adj u v huv := by
    cases u <;> cases v
    · exact False.elim (cosetIntersectionGraph_adj_inl_inl H K _ _ huv)
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim (cosetIntersectionGraph_adj_inr_inr H K _ _ huv)

private def cosetIntersectionGraphEdgeMap {G : Type*} [Group G] (H K : Subgroup G) :
    G ⧸ (H ⊓ K) → (cosetIntersectionGraph H K).edgeSet :=
  Quotient.lift
    (fun x : G ↦
      ⟨s(Sum.inl (x : G ⧸ H), Sum.inr (x : G ⧸ K)),
        (cosetIntersectionGraph_adj_inl_inr H K _ _).mpr ⟨x, rfl, rfl⟩⟩)
    (fun x₁ x₂ hx ↦ by
      change (QuotientGroup.leftRel (H ⊓ K)).r x₁ x₂ at hx
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_inf] at hx
      have hH : (x₁ : G ⧸ H) = (x₂ : G ⧸ H) := QuotientGroup.eq.mpr hx.1
      have hK : (x₁ : G ⧸ K) = (x₂ : G ⧸ K) := QuotientGroup.eq.mpr hx.2
      simp only [hH, hK])

private theorem cosetIntersectionGraphEdgeMap_bijective {G : Type*} [Group G] (H K : Subgroup G) :
    Function.Bijective (cosetIntersectionGraphEdgeMap H K) := by
  constructor
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn' with | h x₁ =>
    induction q₂ using Quotient.inductionOn' with | h x₂ =>
    have hsym : s(Sum.inl (x₁ : G ⧸ H), Sum.inr (x₁ : G ⧸ K)) =
        s(Sum.inl (x₂ : G ⧸ H), Sum.inr (x₂ : G ⧸ K)) := congrArg Subtype.val hq
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨hH, hK⟩ | ⟨hbad, _⟩
    · exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp (Sum.inl.inj hH),
        QuotientGroup.eq.mp (Sum.inr.inj hK)⟩
    · cases hbad
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with y | z <;> rcases v with y' | z'
    · exact False.elim (cosetIntersectionGraph_adj_inl_inl H K _ _ he)
    · obtain ⟨x, hxH, hxK⟩ := (cosetIntersectionGraph_adj_inl_inr H K y z').mp he
      refine ⟨(x : G ⧸ (H ⊓ K)), Subtype.ext ?_⟩
      change s(Sum.inl (x : G ⧸ H), Sum.inr (x : G ⧸ K)) = s(Sum.inl y, Sum.inr z')
      rw [hxH, hxK]
    · obtain ⟨x, hxH, hxK⟩ := (cosetIntersectionGraph_adj_inr_inl H K z y').mp he
      refine ⟨(x : G ⧸ (H ⊓ K)), Subtype.ext ?_⟩
      change s(Sum.inl (x : G ⧸ H), Sum.inr (x : G ⧸ K)) = s(Sum.inr z, Sum.inl y')
      rw [hxH, hxK, Sym2.eq_swap]
    · exact False.elim (cosetIntersectionGraph_adj_inr_inr H K _ _ he)

/-- Canonical bijection `G ⧸ (H ⊓ K) ≃ (cosetIntersectionGraph H K).edgeSet` sending
`x(H ∩ K)` to `{xH, xK}`. -/
noncomputable def cosetIntersectionGraphEdgeEquiv {G : Type*} [Group G] (H K : Subgroup G) :
    (G ⧸ (H ⊓ K)) ≃ (cosetIntersectionGraph H K).edgeSet :=
  Equiv.ofBijective (cosetIntersectionGraphEdgeMap H K)
    (cosetIntersectionGraphEdgeMap_bijective H K)

@[simp]
theorem cosetIntersectionGraphEdgeEquiv_mk {G : Type*} [Group G] (H K : Subgroup G) (x : G) :
    cosetIntersectionGraphEdgeEquiv H K (x : G ⧸ (H ⊓ K)) =
      ⟨s(Sum.inl (x : G ⧸ H), Sum.inr (x : G ⧸ K)),
        (cosetIntersectionGraph_adj_inl_inr H K _ _).mpr ⟨x, rfl, rfl⟩⟩ := by
  rfl

@[simp]
theorem cosetIntersectionGraphEdgeEquiv_symm_mk {G : Type*} [Group G] (H K : Subgroup G) (x : G)
    (hx : s(Sum.inl (x : G ⧸ H), Sum.inr (x : G ⧸ K)) ∈ (cosetIntersectionGraph H K).edgeSet) :
    (cosetIntersectionGraphEdgeEquiv H K).symm
        ⟨s(Sum.inl (x : G ⧸ H), Sum.inr (x : G ⧸ K)), hx⟩ =
      (x : G ⧸ (H ⊓ K)) :=
  (cosetIntersectionGraphEdgeEquiv H K).symm_apply_eq.mpr
    ((cosetIntersectionGraphEdgeEquiv_mk H K x).symm)

/-- No vertex of `cosetIntersectionGraph H K` is isolated. -/
theorem cosetIntersectionGraph_not_isIsolated {G : Type*} [Group G] (H K : Subgroup G)
    (v : (G ⧸ H) ⊕ (G ⧸ K)) : ¬ (cosetIntersectionGraph H K).IsIsolated v := by
  intro hv
  rcases v with y | z
  · refine hv (Sum.inr ((y.out : G) : G ⧸ K)) ?_
    exact (cosetIntersectionGraph_adj_inl_inr H K y _).mpr
      ⟨y.out, QuotientGroup.out_eq' y, rfl⟩
  · refine hv (Sum.inl ((z.out : G) : G ⧸ H)) ?_
    exact (cosetIntersectionGraph_adj_inr_inl H K z _).mpr
      ⟨z.out, rfl, QuotientGroup.out_eq' z⟩

private noncomputable def neighborLeftMap {G : Type*} [Group G] (H K : Subgroup G)
    (y : G ⧸ H) :
    H ⧸ (H ⊓ K).subgroupOf H → (cosetIntersectionGraph H K).neighborSet (Sum.inl y) :=
  Quotient.lift
    (fun h : H ↦
      ⟨Sum.inr ((y.out * (h : G) : G) : G ⧸ K), by
        rw [SimpleGraph.mem_neighborSet, cosetIntersectionGraph_adj_inl_inr]
        refine ⟨y.out * (h : G), ?_, rfl⟩
        rw [← QuotientGroup.out_eq' y, QuotientGroup.eq]
        simp [mul_assoc, h.2]⟩)
    (fun h₁ h₂ hh ↦ by
      change (QuotientGroup.leftRel ((H ⊓ K).subgroupOf H)).r h₁ h₂ at hh
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hh
      have hK : ((y.out * (h₁ : G) : G) : G ⧸ K) = ((y.out * (h₂ : G) : G) : G ⧸ K) := by
        rw [QuotientGroup.eq]
        simpa [mul_inv_rev, mul_assoc] using hh.2
      exact Subtype.ext (congrArg Sum.inr hK))

private theorem neighborLeftMap_bijective {G : Type*} [Group G] (H K : Subgroup G)
    (y : G ⧸ H) :
    Function.Bijective (neighborLeftMap H K y) := by
  constructor
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn' with | h h₁ =>
    induction q₂ using Quotient.inductionOn' with | h h₂ =>
    have hz : ((y.out * (h₁ : G) : G) : G ⧸ K) = ((y.out * (h₂ : G) : G) : G ⧸ K) :=
      Sum.inr.inj (congrArg Subtype.val hq)
    rw [QuotientGroup.eq] at hz
    have hmemK : (h₁ : G)⁻¹ * (h₂ : G) ∈ K := by simpa [mul_inv_rev, mul_assoc] using hz
    exact QuotientGroup.eq.mpr ⟨H.mul_mem (H.inv_mem h₁.2) h₂.2, hmemK⟩
  · rintro ⟨w, hw⟩
    rw [SimpleGraph.mem_neighborSet] at hw
    rcases w with y' | z
    · exact False.elim (cosetIntersectionGraph_adj_inl_inl H K _ _ hw)
    · obtain ⟨x, hxH, hxK⟩ := (cosetIntersectionGraph_adj_inl_inr H K y z).mp hw
      have hmemH : y.out⁻¹ * x ∈ H := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        exact hxH.symm
      refine ⟨((⟨y.out⁻¹ * x, hmemH⟩ : H) : H ⧸ (H ⊓ K).subgroupOf H), Subtype.ext ?_⟩
      change Sum.inr ((y.out * (y.out⁻¹ * x) : G) : G ⧸ K) = Sum.inr z
      simp [mul_inv_cancel_left, hxK]

/-- Canonical equivalence between the neighbor set of `Sum.inl y` in `cosetIntersectionGraph H K`
and the coset space `H ⧸ (H ⊓ K).subgroupOf H`. -/
noncomputable def cosetIntersectionGraphNeighborSetLeftEquiv {G : Type*} [Group G]
    (H K : Subgroup G) (y : G ⧸ H) :
    (cosetIntersectionGraph H K).neighborSet (Sum.inl y) ≃ H ⧸ (H ⊓ K).subgroupOf H :=
  (Equiv.ofBijective (neighborLeftMap H K y) (neighborLeftMap_bijective H K y)).symm

private noncomputable def neighborRightMap {G : Type*} [Group G] (H K : Subgroup G)
    (z : G ⧸ K) :
    K ⧸ (H ⊓ K).subgroupOf K → (cosetIntersectionGraph H K).neighborSet (Sum.inr z) :=
  Quotient.lift
    (fun k : K ↦
      ⟨Sum.inl ((z.out * (k : G) : G) : G ⧸ H), by
        rw [SimpleGraph.mem_neighborSet, cosetIntersectionGraph_adj_inr_inl]
        refine ⟨z.out * (k : G), rfl, ?_⟩
        rw [← QuotientGroup.out_eq' z, QuotientGroup.eq]
        simp [mul_assoc, k.2]⟩)
    (fun k₁ k₂ hk ↦ by
      change (QuotientGroup.leftRel ((H ⊓ K).subgroupOf K)).r k₁ k₂ at hk
      rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, Subgroup.mem_inf] at hk
      have hH : ((z.out * (k₁ : G) : G) : G ⧸ H) = ((z.out * (k₂ : G) : G) : G ⧸ H) := by
        rw [QuotientGroup.eq]
        simpa [mul_inv_rev, mul_assoc] using hk.1
      exact Subtype.ext (congrArg Sum.inl hH))

private theorem neighborRightMap_bijective {G : Type*} [Group G] (H K : Subgroup G)
    (z : G ⧸ K) :
    Function.Bijective (neighborRightMap H K z) := by
  constructor
  · intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn' with | h k₁ =>
    induction q₂ using Quotient.inductionOn' with | h k₂ =>
    have hy : ((z.out * (k₁ : G) : G) : G ⧸ H) = ((z.out * (k₂ : G) : G) : G ⧸ H) :=
      Sum.inl.inj (congrArg Subtype.val hq)
    rw [QuotientGroup.eq] at hy
    have hmemH : (k₁ : G)⁻¹ * (k₂ : G) ∈ H := by simpa [mul_inv_rev, mul_assoc] using hy
    exact QuotientGroup.eq.mpr ⟨hmemH, K.mul_mem (K.inv_mem k₁.2) k₂.2⟩
  · rintro ⟨w, hw⟩
    rw [SimpleGraph.mem_neighborSet] at hw
    rcases w with y | z'
    · obtain ⟨x, hxH, hxK⟩ := (cosetIntersectionGraph_adj_inr_inl H K z y).mp hw
      have hmemK : z.out⁻¹ * x ∈ K := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
        exact hxK.symm
      refine ⟨((⟨z.out⁻¹ * x, hmemK⟩ : K) : K ⧸ (H ⊓ K).subgroupOf K), Subtype.ext ?_⟩
      change Sum.inl ((z.out * (z.out⁻¹ * x) : G) : G ⧸ H) = Sum.inl y
      simp [mul_inv_cancel_left, hxH]
    · exact False.elim (cosetIntersectionGraph_adj_inr_inr H K _ _ hw)

/-- Canonical equivalence between the neighbor set of `Sum.inr z` in `cosetIntersectionGraph H K`
and the coset space `K ⧸ (H ⊓ K).subgroupOf K`. -/
noncomputable def cosetIntersectionGraphNeighborSetRightEquiv {G : Type*} [Group G]
    (H K : Subgroup G) (z : G ⧸ K) :
    (cosetIntersectionGraph H K).neighborSet (Sum.inr z) ≃ K ⧸ (H ⊓ K).subgroupOf K :=
  (Equiv.ofBijective (neighborRightMap H K z) (neighborRightMap_bijective H K z)).symm

/-- Every vertex `Sum.inl y` in `cosetIntersectionGraph H K` has neighborhood cardinality
`[H : H ∩ K]`. -/
theorem ncard_neighborSet_cosetIntersectionGraph_inl {G : Type*} [Group G] (H K : Subgroup G)
    (y : G ⧸ H) :
    ((cosetIntersectionGraph H K).neighborSet (Sum.inl y)).ncard = (H ⊓ K).relIndex H := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (cosetIntersectionGraphNeighborSetLeftEquiv H K y),
    ← Subgroup.index_eq_card, Subgroup.relIndex]

/-- Every vertex `Sum.inr z` in `cosetIntersectionGraph H K` has neighborhood cardinality
`[K : H ∩ K]`. -/
theorem ncard_neighborSet_cosetIntersectionGraph_inr {G : Type*} [Group G] (H K : Subgroup G)
    (z : G ⧸ K) :
    ((cosetIntersectionGraph H K).neighborSet (Sum.inr z)).ncard = (H ⊓ K).relIndex K := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (cosetIntersectionGraphNeighborSetRightEquiv H K z),
    ← Subgroup.index_eq_card, Subgroup.relIndex]

/-- Every vertex `Sum.inl y` in `cosetIntersectionGraph H K` has degree `[H : H ∩ K]`. -/
theorem degree_cosetIntersectionGraph_inl {G : Type*} [Group G] (H K : Subgroup G)
    (y : G ⧸ H) [Fintype ((cosetIntersectionGraph H K).neighborSet (Sum.inl y))] :
    (cosetIntersectionGraph H K).degree (Sum.inl y) = (H ⊓ K).relIndex H := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_cosetIntersectionGraph_inl]

/-- Every vertex `Sum.inr z` in `cosetIntersectionGraph H K` has degree `[K : H ∩ K]`. -/
theorem degree_cosetIntersectionGraph_inr {G : Type*} [Group G] (H K : Subgroup G)
    (z : G ⧸ K) [Fintype ((cosetIntersectionGraph H K).neighborSet (Sum.inr z))] :
    (cosetIntersectionGraph H K).degree (Sum.inr z) = (H ⊓ K).relIndex K := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_cosetIntersectionGraph_inr]

end CosetIntersectionGraph

section BipartiteAut

/-- The group of bipartite automorphisms of a graph `Γ` on `η ⊕ κ`, defined as the subgroup
of `Γ ≃g Γ` stabilizing `Set.range Sum.inl` (and equivalently `Set.range Sum.inr`) set-wise. -/
def bipartiteAut {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ)) : Subgroup (Γ ≃g Γ) :=
  MulAction.stabilizer (Γ ≃g Γ) (Set.range (Sum.inl : η → η ⊕ κ))

/-- Definitional characterization of `bipartiteAut`. -/
theorem bipartiteAut_def {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ)) :
    bipartiteAut Γ = MulAction.stabilizer (Γ ≃g Γ) (Set.range (Sum.inl : η → η ⊕ κ)) := by
  rfl

/-- An automorphism `φ : Γ ≃g Γ` belongs to `bipartiteAut Γ` iff it maps `Set.range Sum.inl`
into `Set.range Sum.inl` and `Set.range Sum.inr` into `Set.range Sum.inr`. -/
theorem mem_bipartiteAut_iff {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)} (φ : Γ ≃g Γ) :
    φ ∈ bipartiteAut Γ ↔
      (∀ h : η, ∃ h' : η, φ (Sum.inl h) = Sum.inl h') ∧
        (∀ k : κ, ∃ k' : κ, φ (Sum.inr k) = Sum.inr k') := by
  rw [bipartiteAut_def, MulAction.mem_stabilizer_iff]
  change φ '' Set.range Sum.inl = Set.range Sum.inl ↔ _
  constructor
  · intro hstab
    refine ⟨fun h ↦ ?_, fun k ↦ ?_⟩
    · have hmem : φ (Sum.inl h) ∈ Set.range (Sum.inl : η → η ⊕ κ) :=
        hstab ▸ ⟨Sum.inl h, ⟨h, rfl⟩, rfl⟩
      rcases hmem with ⟨h', hh'⟩
      exact ⟨h', hh'.symm⟩
    · cases hval : φ (Sum.inr k) with
      | inr k' => exact ⟨k', rfl⟩
      | inl h' =>
        have hmem : Sum.inl h' ∈ φ '' Set.range (Sum.inl : η → η ⊕ κ) := hstab.symm ▸ ⟨h', rfl⟩
        rcases hmem with ⟨_, ⟨h, rfl⟩, hh⟩
        have hbad : Sum.inl h = Sum.inr k := φ.injective (hh.trans hval.symm)
        cases hbad
  · rintro ⟨hinl, hinr⟩
    ext v
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
      obtain ⟨h', hh'⟩ := hinl h
      exact ⟨h', hh'.symm⟩
    · rintro ⟨h', rfl⟩
      obtain ⟨w, hw⟩ := φ.surjective (Sum.inl h')
      rcases w with h | k
      · exact ⟨Sum.inl h, ⟨h, rfl⟩, hw⟩
      · obtain ⟨k', hk'⟩ := hinr k
        have hbad : Sum.inr k' = Sum.inl h' := hk'.symm.trans hw
        cases hbad

/-- Membership in `bipartiteAut Γ` is equivalent to stabilizing `Set.range Sum.inr`. -/
theorem mem_bipartiteAut_iff_stabilizer_inr {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : Γ ≃g Γ) :
    φ ∈ bipartiteAut Γ ↔ φ ∈ MulAction.stabilizer (Γ ≃g Γ) (Set.range (Sum.inr : κ → η ⊕ κ)) := by
  rw [mem_bipartiteAut_iff, MulAction.mem_stabilizer_iff]
  change _ ↔ φ '' Set.range Sum.inr = Set.range Sum.inr
  constructor
  · rintro ⟨hinl, hinr⟩
    ext v
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      obtain ⟨k', hk'⟩ := hinr k
      exact ⟨k', hk'.symm⟩
    · rintro ⟨k', rfl⟩
      obtain ⟨w, hw⟩ := φ.surjective (Sum.inr k')
      rcases w with h | k
      · obtain ⟨h', hh'⟩ := hinl h
        have hbad : Sum.inl h' = Sum.inr k' := hh'.symm.trans hw
        cases hbad
      · exact ⟨Sum.inr k, ⟨k, rfl⟩, hw⟩
  · intro hstab
    refine ⟨fun h ↦ ?_, fun k ↦ ?_⟩
    · cases hval : φ (Sum.inl h) with
      | inl h' => exact ⟨h', rfl⟩
      | inr k' =>
        have hmem : Sum.inr k' ∈ φ '' Set.range (Sum.inr : κ → η ⊕ κ) := hstab.symm ▸ ⟨k', rfl⟩
        rcases hmem with ⟨_, ⟨k, rfl⟩, hk⟩
        have hbad : Sum.inr k = Sum.inl h := φ.injective (hk.trans hval.symm)
        cases hbad
    · have hmem : φ (Sum.inr k) ∈ Set.range (Sum.inr : κ → η ⊕ κ) :=
        hstab ▸ ⟨Sum.inr k, ⟨k, rfl⟩, rfl⟩
      rcases hmem with ⟨k', hk'⟩
      exact ⟨k', hk'.symm⟩

private def extractLeft {η κ : Type*} (f : η ⊕ κ → η ⊕ κ) (h : η) : η :=
  match f (Sum.inl h) with
  | .inl h' => h'
  | .inr _ => h

private def extractRight {η κ : Type*} (f : η ⊕ κ → η ⊕ κ) (k : κ) : κ :=
  match f (Sum.inr k) with
  | .inr k' => k'
  | .inl _ => k

private theorem inl_extractLeft {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (h : η) :
    Sum.inl (extractLeft φ.1 h) = φ.1 (Sum.inl h) := by
  obtain ⟨h', hh'⟩ := ((mem_bipartiteAut_iff φ.1).mp φ.2).1 h
  simp [extractLeft, hh']

private theorem inr_extractRight {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (k : κ) :
    Sum.inr (extractRight φ.1 k) = φ.1 (Sum.inr k) := by
  obtain ⟨k', hk'⟩ := ((mem_bipartiteAut_iff φ.1).mp φ.2).2 k
  simp [extractRight, hk']

/-- Restriction of a bipartite automorphism `φ : bipartiteAut Γ` to the left part `η`. -/
def bipartiteAutLeft {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)} (φ : bipartiteAut Γ) :
    Equiv.Perm η where
  toFun := extractLeft φ.1
  invFun := extractLeft (φ⁻¹).1
  left_inv h := Sum.inl.inj (by
    calc
      Sum.inl (extractLeft (φ⁻¹).1 (extractLeft φ.1 h))
          = (φ⁻¹).1 (Sum.inl (extractLeft φ.1 h)) := inl_extractLeft φ⁻¹ _
      _ = φ.1.symm (φ.1 (Sum.inl h)) := by rw [inl_extractLeft φ h]; rfl
      _ = Sum.inl h := φ.1.symm_apply_apply (Sum.inl h))
  right_inv h := Sum.inl.inj (by
    calc
      Sum.inl (extractLeft φ.1 (extractLeft (φ⁻¹).1 h))
          = φ.1 (Sum.inl (extractLeft (φ⁻¹).1 h)) := inl_extractLeft φ _
      _ = φ.1 (φ.1.symm (Sum.inl h)) := by rw [inl_extractLeft φ⁻¹ h]; rfl
      _ = Sum.inl h := φ.1.apply_symm_apply (Sum.inl h))

/-- Restriction of a bipartite automorphism `φ : bipartiteAut Γ` to the right part `κ`. -/
def bipartiteAutRight {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)} (φ : bipartiteAut Γ) :
    Equiv.Perm κ where
  toFun := extractRight φ.1
  invFun := extractRight (φ⁻¹).1
  left_inv k := Sum.inr.inj (by
    calc
      Sum.inr (extractRight (φ⁻¹).1 (extractRight φ.1 k))
          = (φ⁻¹).1 (Sum.inr (extractRight φ.1 k)) := inr_extractRight φ⁻¹ _
      _ = φ.1.symm (φ.1 (Sum.inr k)) := by rw [inr_extractRight φ k]; rfl
      _ = Sum.inr k := φ.1.symm_apply_apply (Sum.inr k))
  right_inv k := Sum.inr.inj (by
    calc
      Sum.inr (extractRight φ.1 (extractRight (φ⁻¹).1 k))
          = φ.1 (Sum.inr (extractRight (φ⁻¹).1 k)) := inr_extractRight φ _
      _ = φ.1 (φ.1.symm (Sum.inr k)) := by rw [inr_extractRight φ⁻¹ k]; rfl
      _ = Sum.inr k := φ.1.apply_symm_apply (Sum.inr k))

theorem inl_bipartiteAutLeft {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (h : η) :
    Sum.inl (bipartiteAutLeft φ h) = φ.1 (Sum.inl h) :=
  inl_extractLeft φ h

theorem inr_bipartiteAutRight {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (k : κ) :
    Sum.inr (bipartiteAutRight φ k) = φ.1 (Sum.inr k) :=
  inr_extractRight φ k

@[simp]
theorem bipartiteAut_apply_inl {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (h : η) :
    φ.1 (Sum.inl h) = Sum.inl (bipartiteAutLeft φ h) :=
  (inl_bipartiteAutLeft φ h).symm

@[simp]
theorem bipartiteAut_apply_inr {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (k : κ) :
    φ.1 (Sum.inr k) = Sum.inr (bipartiteAutRight φ k) :=
  (inr_bipartiteAutRight φ k).symm

@[simp]
theorem bipartiteAutLeft_one {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)} :
    bipartiteAutLeft (1 : bipartiteAut Γ) = 1 := by
  ext h
  have hs : (Sum.inl (bipartiteAutLeft (1 : bipartiteAut Γ) h) : η ⊕ κ) = Sum.inl h := by
    rw [inl_bipartiteAutLeft]
    rfl
  exact Sum.inl.inj hs

@[simp]
theorem bipartiteAutLeft_mul {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ ψ : bipartiteAut Γ) :
    bipartiteAutLeft (φ * ψ) = bipartiteAutLeft φ * bipartiteAutLeft ψ := by
  ext h
  have hs : (Sum.inl (bipartiteAutLeft (φ * ψ) h) : η ⊕ κ) =
      Sum.inl ((bipartiteAutLeft φ * bipartiteAutLeft ψ) h) := by
    rw [inl_bipartiteAutLeft, Subgroup.coe_mul, RelIso.mul_apply, bipartiteAut_apply_inl,
      bipartiteAut_apply_inl]
    rfl
  exact Sum.inl.inj hs

@[simp]
theorem bipartiteAutLeft_inv {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) :
    bipartiteAutLeft φ⁻¹ = (bipartiteAutLeft φ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← bipartiteAutLeft_mul, mul_inv_cancel, bipartiteAutLeft_one])

@[simp]
theorem bipartiteAutRight_one {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)} :
    bipartiteAutRight (1 : bipartiteAut Γ) = 1 := by
  ext k
  have hs : (Sum.inr (bipartiteAutRight (1 : bipartiteAut Γ) k) : η ⊕ κ) = Sum.inr k := by
    rw [inr_bipartiteAutRight]
    rfl
  exact Sum.inr.inj hs

@[simp]
theorem bipartiteAutRight_mul {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ ψ : bipartiteAut Γ) :
    bipartiteAutRight (φ * ψ) = bipartiteAutRight φ * bipartiteAutRight ψ := by
  ext k
  have hs : (Sum.inr (bipartiteAutRight (φ * ψ) k) : η ⊕ κ) =
      Sum.inr ((bipartiteAutRight φ * bipartiteAutRight ψ) k) := by
    rw [inr_bipartiteAutRight, Subgroup.coe_mul, RelIso.mul_apply, bipartiteAut_apply_inr,
      bipartiteAut_apply_inr]
    rfl
  exact Sum.inr.inj hs

@[simp]
theorem bipartiteAutRight_inv {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) :
    bipartiteAutRight φ⁻¹ = (bipartiteAutRight φ)⁻¹ :=
  eq_inv_of_mul_eq_one_right
    (by rw [← bipartiteAutRight_mul, mul_inv_cancel, bipartiteAutRight_one])

@[simp]
theorem bipartiteAut_symm_apply_inl {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (h : η) :
    φ.1.symm (Sum.inl h) = Sum.inl ((bipartiteAutLeft φ).symm h) := by
  have hs : φ.1.symm (Sum.inl h) = (φ⁻¹).1 (Sum.inl h) := rfl
  rw [hs, bipartiteAut_apply_inl, bipartiteAutLeft_inv]
  rfl

@[simp]
theorem bipartiteAut_symm_apply_inr {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (k : κ) :
    φ.1.symm (Sum.inr k) = Sum.inr ((bipartiteAutRight φ).symm k) := by
  have hs : φ.1.symm (Sum.inr k) = (φ⁻¹).1 (Sum.inr k) := rfl
  rw [hs, bipartiteAut_apply_inr, bipartiteAutRight_inv]
  rfl

/-- Group homomorphism restricting `bipartiteAut Γ` to permutations of the left part `η`. -/
def bipartiteAutLeftHom {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ)) :
    bipartiteAut Γ →* Equiv.Perm η where
  toFun := bipartiteAutLeft
  map_one' := bipartiteAutLeft_one
  map_mul' := bipartiteAutLeft_mul

/-- Group homomorphism restricting `bipartiteAut Γ` to permutations of the right part `κ`. -/
def bipartiteAutRightHom {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ)) :
    bipartiteAut Γ →* Equiv.Perm κ where
  toFun := bipartiteAutRight
  map_one' := bipartiteAutRight_one
  map_mul' := bipartiteAutRight_mul

@[simp]
theorem bipartiteAutLeftHom_apply {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (φ : bipartiteAut Γ) :
    bipartiteAutLeftHom Γ φ = bipartiteAutLeft φ := by
  rfl

@[simp]
theorem bipartiteAutRightHom_apply {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (φ : bipartiteAut Γ) :
    bipartiteAutRightHom Γ φ = bipartiteAutRight φ := by
  rfl

/-- Permutation of `Γ.edgeSet` induced by a bipartite automorphism `φ : bipartiteAut Γ`. -/
def bipartiteAutEdge {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)} (φ : bipartiteAut Γ) :
    Equiv.Perm Γ.edgeSet :=
  φ.1.mapEdgeSet

@[simp]
theorem bipartiteAutEdge_coe {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (e : Γ.edgeSet) :
    (bipartiteAutEdge φ e : Sym2 (η ⊕ κ)) = Sym2.map φ.1 e.1 := by
  rfl

@[simp]
theorem bipartiteAutEdge_one {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)} :
    bipartiteAutEdge (1 : bipartiteAut Γ) = 1 := by
  ext ⟨e, he⟩
  simp

@[simp]
theorem bipartiteAutEdge_mul {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ ψ : bipartiteAut Γ) :
    bipartiteAutEdge (φ * ψ) = bipartiteAutEdge φ * bipartiteAutEdge ψ := by
  ext ⟨e, he⟩
  simp [Sym2.map_map, Function.comp]

@[simp]
theorem bipartiteAutEdge_inv {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) :
    bipartiteAutEdge φ⁻¹ = (bipartiteAutEdge φ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← bipartiteAutEdge_mul, mul_inv_cancel, bipartiteAutEdge_one])

/-- Group homomorphism sending `bipartiteAut Γ` to permutations of `Γ.edgeSet`. -/
def bipartiteAutEdgeHom {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ)) :
    bipartiteAut Γ →* Equiv.Perm Γ.edgeSet where
  toFun := bipartiteAutEdge
  map_one' := bipartiteAutEdge_one
  map_mul' := bipartiteAutEdge_mul

@[simp]
theorem bipartiteAutEdgeHom_apply {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (φ : bipartiteAut Γ) :
    bipartiteAutEdgeHom Γ φ = bipartiteAutEdge φ := by
  rfl

@[simp]
theorem bipartiteAut_adj_inl_inr_iff {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (φ : bipartiteAut Γ) (h : η) (k : κ) :
    Γ.Adj (Sum.inl (bipartiteAutLeft φ h)) (Sum.inr (bipartiteAutRight φ k)) ↔
      Γ.Adj (Sum.inl h) (Sum.inr k) := by
  rw [← bipartiteAut_apply_inl, ← bipartiteAut_apply_inr, φ.1.map_adj_iff]

/-- Construct a `bipartiteAut Γ` from permutations on `η` and `κ` preserving cross-edges of a
bipartite graph `Γ`. -/
def bipartiteAut.ofEquiv {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (f : Equiv.Perm η) (g : Equiv.Perm κ)
    (hadj : ∀ h k, Γ.Adj (Sum.inl (f h)) (Sum.inr (g k)) ↔ Γ.Adj (Sum.inl h) (Sum.inr k)) :
    bipartiteAut Γ :=
  ⟨⟨f.sumCongr g, by
    intro u v
    rcases u with h₁ | k₁ <;> rcases v with h₂ | k₂
    · simp only [Equiv.sumCongr_apply, Sum.map_inl]
      exact iff_of_false
        (fun h' ↦ Set.disjoint_left.mp hbip.disjoint
          ⟨f h₂, rfl⟩ (hbip.mem_of_mem_adj ⟨f h₁, rfl⟩ h'))
        (fun h' ↦ Set.disjoint_left.mp hbip.disjoint
          ⟨h₂, rfl⟩ (hbip.mem_of_mem_adj ⟨h₁, rfl⟩ h'))
    · exact hadj h₁ k₂
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Γ.adj_comm]
      exact hadj h₂ k₁
    · simp only [Equiv.sumCongr_apply, Sum.map_inr]
      exact iff_of_false
        (fun h' ↦ Set.disjoint_right.mp hbip.disjoint
          ⟨g k₁, rfl⟩ (hbip.mem_of_mem_adj' ⟨g k₂, rfl⟩ h'))
        (fun h' ↦ Set.disjoint_right.mp hbip.disjoint
          ⟨k₁, rfl⟩ (hbip.mem_of_mem_adj' ⟨k₂, rfl⟩ h'))⟩,
    (mem_bipartiteAut_iff _).mpr ⟨fun h ↦ ⟨f h, rfl⟩, fun k ↦ ⟨g k, rfl⟩⟩⟩

@[simp]
theorem bipartiteAutLeft_ofEquiv {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (f : Equiv.Perm η) (g : Equiv.Perm κ)
    (hadj : ∀ h k, Γ.Adj (Sum.inl (f h)) (Sum.inr (g k)) ↔ Γ.Adj (Sum.inl h) (Sum.inr k)) :
    bipartiteAutLeft (bipartiteAut.ofEquiv hbip f g hadj) = f := by
  ext h
  have hs : (Sum.inl (bipartiteAutLeft (bipartiteAut.ofEquiv hbip f g hadj) h) : η ⊕ κ) =
      Sum.inl (f h) := by
    rw [inl_bipartiteAutLeft]
    rfl
  exact Sum.inl.inj hs

@[simp]
theorem bipartiteAutRight_ofEquiv {η κ : Type*} {Γ : SimpleGraph (η ⊕ κ)}
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (f : Equiv.Perm η) (g : Equiv.Perm κ)
    (hadj : ∀ h k, Γ.Adj (Sum.inl (f h)) (Sum.inr (g k)) ↔ Γ.Adj (Sum.inl h) (Sum.inr k)) :
    bipartiteAutRight (bipartiteAut.ofEquiv hbip f g hadj) = g := by
  ext k
  have hs : (Sum.inr (bipartiteAutRight (bipartiteAut.ofEquiv hbip f g hadj) k) : η ⊕ κ) =
      Sum.inr (g k) := by
    rw [inr_bipartiteAutRight]
    rfl
  exact Sum.inr.inj hs

theorem isPretransitive_bipartiteAutEdgeHom_range_iff {η κ : Type*}
    (Γ : SimpleGraph (η ⊕ κ)) :
    MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet ↔
      ∀ e₁ e₂ : Γ.edgeSet, ∃ φ : bipartiteAut Γ, bipartiteAutEdge φ e₁ = e₂ :=
  ⟨fun h e₁ e₂ ↦ let ⟨⟨_, φ, rfl⟩, hσ⟩ := h.exists_smul_eq e₁ e₂; ⟨φ, hσ⟩,
   fun h ↦ ⟨fun e₁ e₂ ↦ let ⟨φ, hφ⟩ := h e₁ e₂; ⟨⟨bipartiteAutEdge φ, φ, rfl⟩, hφ⟩⟩⟩

theorem isPretransitive_bipartiteAutLeftHom_range_iff {η κ : Type*}
    (Γ : SimpleGraph (η ⊕ κ)) :
    MulAction.IsPretransitive (bipartiteAutLeftHom Γ).range η ↔
      ∀ h₁ h₂ : η, ∃ φ : bipartiteAut Γ, bipartiteAutLeft φ h₁ = h₂ :=
  ⟨fun h h₁ h₂ ↦ let ⟨⟨_, φ, rfl⟩, hσ⟩ := h.exists_smul_eq h₁ h₂; ⟨φ, hσ⟩,
   fun h ↦ ⟨fun h₁ h₂ ↦ let ⟨φ, hφ⟩ := h h₁ h₂; ⟨⟨bipartiteAutLeft φ, φ, rfl⟩, hφ⟩⟩⟩

theorem isPretransitive_bipartiteAutRightHom_range_iff {η κ : Type*}
    (Γ : SimpleGraph (η ⊕ κ)) :
    MulAction.IsPretransitive (bipartiteAutRightHom Γ).range κ ↔
      ∀ k₁ k₂ : κ, ∃ φ : bipartiteAut Γ, bipartiteAutRight φ k₁ = k₂ :=
  ⟨fun h k₁ k₂ ↦ let ⟨⟨_, φ, rfl⟩, hσ⟩ := h.exists_smul_eq k₁ k₂; ⟨φ, hσ⟩,
   fun h ↦ ⟨fun k₁ k₂ ↦ let ⟨φ, hφ⟩ := h k₁ k₂; ⟨⟨bipartiteAutRight φ, φ, rfl⟩, hφ⟩⟩⟩

end BipartiteAut

section GroupsAndGraphs

/-- Left translation by `g : G` induces a bipartite automorphism of `cosetIntersectionGraph H K`.
-/
def cosetIntersectionGraphAutHom {G : Type*} [Group G] (H K : Subgroup G) :
    G →* bipartiteAut (cosetIntersectionGraph H K) where
  toFun g :=
    bipartiteAut.ofEquiv (cosetIntersectionGraph_isBipartiteWith H K)
      (MulAction.toPerm g) (MulAction.toPerm g)
      (fun y z ↦ by
        simp only [MulAction.toPerm_apply, cosetIntersectionGraph_adj_inl_inr]
        constructor
        · rintro ⟨x, hxH, hxK⟩
          refine ⟨g⁻¹ * x, ?_, ?_⟩
          · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hxH, inv_smul_smul]
          · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hxK, inv_smul_smul]
        · rintro ⟨x, hxH, hxK⟩
          refine ⟨g * x, ?_, ?_⟩
          · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hxH]
          · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hxK])
  map_one' := by
    apply Subtype.ext
    ext v
    rcases v with y | z <;> simp
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    ext v
    rcases v with y | z <;> simp [mul_smul]

@[simp]
theorem cosetIntersectionGraphAutHom_apply_inl {G : Type*} [Group G] (H K : Subgroup G)
    (g : G) (y : G ⧸ H) :
    bipartiteAutLeft (cosetIntersectionGraphAutHom H K g) y = g • y := by
  rfl

@[simp]
theorem cosetIntersectionGraphAutHom_apply_inr {G : Type*} [Group G] (H K : Subgroup G)
    (g : G) (z : G ⧸ K) :
    bipartiteAutRight (cosetIntersectionGraphAutHom H K g) z = g • z := by
  rfl

/-- `bipartiteAut (cosetIntersectionGraph H K)` acts transitively on the edges of
`cosetIntersectionGraph H K`. -/
theorem cosetIntersectionGraph_edge_isPretransitive {G : Type*} [Group G] (H K : Subgroup G) :
    MulAction.IsPretransitive (bipartiteAutEdgeHom (cosetIntersectionGraph H K)).range
      (cosetIntersectionGraph H K).edgeSet := by
  rw [isPretransitive_bipartiteAutEdgeHom_range_iff]
  intro e₁ e₂
  obtain ⟨q₁, rfl⟩ := (cosetIntersectionGraphEdgeEquiv H K).surjective e₁
  obtain ⟨q₂, rfl⟩ := (cosetIntersectionGraphEdgeEquiv H K).surjective e₂
  induction q₁ using Quotient.inductionOn' with | h x₁ =>
  induction q₂ using Quotient.inductionOn' with | h x₂ =>
  refine ⟨cosetIntersectionGraphAutHom H K (x₂ * x₁⁻¹), Subtype.ext ?_⟩
  simp only [cosetIntersectionGraphEdgeEquiv_mk, bipartiteAutEdge_coe, Sym2.map_mk,
    bipartiteAut_apply_inl, bipartiteAut_apply_inr, cosetIntersectionGraphAutHom_apply_inl,
    cosetIntersectionGraphAutHom_apply_inr, MulAction.Quotient.smul_coe, smul_eq_mul,
    inv_mul_cancel_right]

/-- If `Γ` has no isolated vertices and `bipartiteAut Γ` acts transitively on `Γ.edgeSet`, then
`bipartiteAut Γ` acts transitively on the left part `η`. -/
theorem bipartiteAut_isPretransitive_left {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ v : η ⊕ κ, ¬ Γ.IsIsolated v)
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet) :
    MulAction.IsPretransitive (bipartiteAutLeftHom Γ).range η := by
  rw [isPretransitive_bipartiteAutLeftHom_range_iff]
  rw [isPretransitive_bipartiteAutEdgeHom_range_iff] at htrans
  intro h₁ h₂
  obtain ⟨v₁, hv₁⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso (Sum.inl h₁))
  obtain ⟨k₁, hk₁⟩ := hbip.mem_of_mem_adj ⟨h₁, rfl⟩ hv₁
  obtain ⟨v₂, hv₂⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso (Sum.inl h₂))
  obtain ⟨k₂, hk₂⟩ := hbip.mem_of_mem_adj ⟨h₂, rfl⟩ hv₂
  rw [← hk₁] at hv₁
  rw [← hk₂] at hv₂
  obtain ⟨φ, hφ⟩ := htrans ⟨s(Sum.inl h₁, Sum.inr k₁), hv₁⟩ ⟨s(Sum.inl h₂, Sum.inr k₂), hv₂⟩
  have hsym := congrArg Subtype.val hφ
  simp only [bipartiteAutEdge_coe, Sym2.map_mk, bipartiteAut_apply_inl,
    bipartiteAut_apply_inr, Sym2.eq_iff] at hsym
  rcases hsym with ⟨hl, _⟩ | ⟨hbad, _⟩
  · exact ⟨φ, Sum.inl.inj hl⟩
  · cases hbad

/-- If `Γ` has no isolated vertices and `bipartiteAut Γ` acts transitively on `Γ.edgeSet`, then
`bipartiteAut Γ` acts transitively on the right part `κ`. -/
theorem bipartiteAut_isPretransitive_right {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ v : η ⊕ κ, ¬ Γ.IsIsolated v)
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet) :
    MulAction.IsPretransitive (bipartiteAutRightHom Γ).range κ := by
  rw [isPretransitive_bipartiteAutRightHom_range_iff]
  rw [isPretransitive_bipartiteAutEdgeHom_range_iff] at htrans
  intro k₁ k₂
  obtain ⟨v₁, hv₁⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso (Sum.inr k₁))
  obtain ⟨h₁, hh₁⟩ := hbip.mem_of_mem_adj' ⟨k₁, rfl⟩ hv₁.symm
  obtain ⟨v₂, hv₂⟩ := SimpleGraph.exists_adj_iff_not_isIsolated.mpr (hiso (Sum.inr k₂))
  obtain ⟨h₂, hh₂⟩ := hbip.mem_of_mem_adj' ⟨k₂, rfl⟩ hv₂.symm
  rw [← hh₁] at hv₁
  rw [← hh₂] at hv₂
  obtain ⟨φ, hφ⟩ :=
    htrans ⟨s(Sum.inl h₁, Sum.inr k₁), hv₁.symm⟩ ⟨s(Sum.inl h₂, Sum.inr k₂), hv₂.symm⟩
  have hsym := congrArg Subtype.val hφ
  simp only [bipartiteAutEdge_coe, Sym2.map_mk, bipartiteAut_apply_inl,
    bipartiteAut_apply_inr, Sym2.eq_iff] at hsym
  rcases hsym with ⟨_, hr⟩ | ⟨hbad, _⟩
  · exact ⟨φ, Sum.inr.inj hr⟩
  · cases hbad

/-- All vertices in `η` have equal degree when `bipartiteAut Γ` acts transitively on `η`. -/
theorem bipartiteGraph_degree_inl_eq {η κ : Type*} [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj]
    (htrans : MulAction.IsPretransitive (bipartiteAutLeftHom Γ).range η) (h₁ h₂ : η) :
    Γ.degree (Sum.inl h₁) = Γ.degree (Sum.inl h₂) := by
  rw [isPretransitive_bipartiteAutLeftHom_range_iff] at htrans
  obtain ⟨φ, hφ⟩ := htrans h₁ h₂
  have heq : φ.1 (Sum.inl h₁) = Sum.inl h₂ := by simp [hφ]
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (φ.1.mapNeighborSet (Sum.inl h₁)), heq]

/-- All vertices in `κ` have equal degree when `bipartiteAut Γ` acts transitively on `κ`. -/
theorem bipartiteGraph_degree_inr_eq {η κ : Type*} [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj]
    (htrans : MulAction.IsPretransitive (bipartiteAutRightHom Γ).range κ) (k₁ k₂ : κ) :
    Γ.degree (Sum.inr k₁) = Γ.degree (Sum.inr k₂) := by
  rw [isPretransitive_bipartiteAutRightHom_range_iff] at htrans
  obtain ⟨φ, hφ⟩ := htrans k₁ k₂
  have heq : φ.1 (Sum.inr k₁) = Sum.inr k₂ := by simp [hφ]
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (φ.1.mapNeighborSet (Sum.inr k₁)), heq]

/-- Double counting from the left partition `η` when `bipartiteAut Γ` acts transitively on `η`.
-/
theorem bipartiteGraph_card_edgeSet_eq_mul_degree_left {η κ : Type*} [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj]
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (htrans : MulAction.IsPretransitive (bipartiteAutLeftHom Γ).range η) (h : η) :
    Fintype.card η * Γ.degree (Sum.inl h) = Nat.card Γ.edgeSet := by
  let s : Finset (η ⊕ κ) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (η ⊕ κ) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hst : Γ.IsBipartiteWith (s : Set (η ⊕ κ)) (t : Set (η ⊕ κ)) := by
    simpa [s, t, Finset.coe_map] using hbip
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hst
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hsum
  rw [← hsum]
  simp only [s, Finset.sum_map, Function.Embedding.coeFn_mk]
  calc
    Fintype.card η * Γ.degree (Sum.inl h) = ∑ _h' : η, Γ.degree (Sum.inl h) := by
      simp [Finset.sum_const, smul_eq_mul]
    _ = ∑ h' : η, Γ.degree (Sum.inl h') :=
      Finset.sum_congr rfl fun h' _ ↦ bipartiteGraph_degree_inl_eq Γ htrans h h'

/-- Double counting from the right partition `κ` when `bipartiteAut Γ` acts transitively on `κ`.
-/
theorem bipartiteGraph_card_edgeSet_eq_mul_degree_right {η κ : Type*} [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj]
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (htrans : MulAction.IsPretransitive (bipartiteAutRightHom Γ).range κ) (k : κ) :
    Fintype.card κ * Γ.degree (Sum.inr k) = Nat.card Γ.edgeSet := by
  let s : Finset (η ⊕ κ) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (η ⊕ κ) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hst : Γ.IsBipartiteWith (s : Set (η ⊕ κ)) (t : Set (η ⊕ κ)) := by
    simpa [s, t, Finset.coe_map] using hbip
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hst
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hsum
  rw [← hsum]
  simp only [t, Finset.sum_map, Function.Embedding.coeFn_mk]
  calc
    Fintype.card κ * Γ.degree (Sum.inr k) = ∑ _k' : κ, Γ.degree (Sum.inr k) := by
      simp [Finset.sum_const, smul_eq_mul]
    _ = ∑ k' : κ, Γ.degree (Sum.inr k') :=
      Finset.sum_congr rfl fun k' _ ↦ bipartiteGraph_degree_inr_eq Γ htrans k k'

/-- Index of the vertex stabilizer of `Sum.inl h` in `bipartiteAut Γ` under left transitivity. -/
theorem bipartiteAut_stabilizer_inl_index {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (htrans : MulAction.IsPretransitive (bipartiteAutLeftHom Γ).range η) (h : η) :
    (MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ)).index = Nat.card η := by
  have hstab : MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ) =
      (MulAction.stabilizer (bipartiteAutLeftHom Γ).range h).comap
        (bipartiteAutLeftHom Γ).rangeRestrict := by
    ext φ
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    change φ.1 (Sum.inl h) = Sum.inl h ↔ bipartiteAutLeft φ h = h
    simp [Sum.inl.injEq]
  rw [hstab, Subgroup.index_comap_of_surjective _ (bipartiteAutLeftHom Γ).rangeRestrict_surjective,
    MulAction.index_stabilizer_of_transitive]

/-- Index of the vertex stabilizer of `Sum.inr k` in `bipartiteAut Γ` under right transitivity. -/
theorem bipartiteAut_stabilizer_inr_index {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (htrans : MulAction.IsPretransitive (bipartiteAutRightHom Γ).range κ) (k : κ) :
    (MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ)).index = Nat.card κ := by
  have hstab : MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ) =
      (MulAction.stabilizer (bipartiteAutRightHom Γ).range k).comap
        (bipartiteAutRightHom Γ).rangeRestrict := by
    ext φ
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    change φ.1 (Sum.inr k) = Sum.inr k ↔ bipartiteAutRight φ k = k
    simp [Sum.inr.injEq]
  rw [hstab,
    Subgroup.index_comap_of_surjective _ (bipartiteAutRightHom Γ).rangeRestrict_surjective,
    MulAction.index_stabilizer_of_transitive]

/-- For an edge `s(Sum.inl h, Sum.inr k)`, the intersection of the vertex stabilizers equals the
edge stabilizer in `bipartiteAut Γ`. -/
theorem bipartiteAut_stabilizer_inf_eq_edge_stabilizer {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    {h : η} {k : κ} (hadj : Γ.Adj (Sum.inl h) (Sum.inr k)) :
    MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ) ⊓
        MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ) =
      (MulAction.stabilizer (bipartiteAutEdgeHom Γ).range
          (⟨s(Sum.inl h, Sum.inr k), hadj⟩ : Γ.edgeSet)).comap
        (bipartiteAutEdgeHom Γ).rangeRestrict := by
  ext φ
  rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  change (φ.1 (Sum.inl h) = Sum.inl h ∧ φ.1 (Sum.inr k) = Sum.inr k) ↔
    bipartiteAutEdge φ ⟨s(Sum.inl h, Sum.inr k), hadj⟩ = ⟨s(Sum.inl h, Sum.inr k), hadj⟩
  rw [Subtype.ext_iff, bipartiteAutEdge_coe, Sym2.map_mk, bipartiteAut_apply_inl,
    bipartiteAut_apply_inr, Sym2.eq_iff]
  constructor
  · rintro ⟨hh, hk⟩
    exact Or.inl ⟨by simpa using hh, by simpa using hk⟩
  · rintro (⟨hh, hk⟩ | ⟨hbad, _⟩)
    · exact ⟨by simpa using hh, by simpa using hk⟩
    · cases hbad

/-- Index of `Stab(h) ⊓ Stab(k)` in `bipartiteAut Γ` for an adjacent pair `(h, k)` under edge
transitivity. -/
theorem bipartiteAut_stabilizer_inf_index {η κ : Type*} (Γ : SimpleGraph (η ⊕ κ))
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet)
    {h : η} {k : κ} (hadj : Γ.Adj (Sum.inl h) (Sum.inr k)) :
    (MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ) ⊓
        MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ)).index = Nat.card Γ.edgeSet := by
  rw [bipartiteAut_stabilizer_inf_eq_edge_stabilizer Γ hadj,
    Subgroup.index_comap_of_surjective _ (bipartiteAutEdgeHom Γ).rangeRestrict_surjective,
    MulAction.index_stabilizer_of_transitive]

/-- Relative index `[Stab(k) : Stab(h) ⊓ Stab(k)]` equals `Γ.degree (Sum.inr k)` when `Γ` is
edge-transitive without isolated vertices. -/
theorem bipartiteAut_stabilizer_inf_relIndex_right {η κ : Type*} [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj]
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ v : η ⊕ κ, ¬ Γ.IsIsolated v)
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet)
    {h : η} {k : κ} (hadj : Γ.Adj (Sum.inl h) (Sum.inr k)) :
    (MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ) ⊓
        MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ)).relIndex
        (MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ)) =
      Γ.degree (Sum.inr k) := by
  have hright := bipartiteAut_isPretransitive_right Γ hbip hiso htrans
  have hmul := Subgroup.relIndex_mul_index
    (inf_le_right :
      MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ) ⊓
          MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ) ≤
        MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ))
  rw [bipartiteAut_stabilizer_inr_index Γ hright k,
    bipartiteAut_stabilizer_inf_index Γ htrans hadj,
    ← bipartiteGraph_card_edgeSet_eq_mul_degree_right Γ hbip hright k,
    Nat.card_eq_fintype_card, mul_comm] at hmul
  exact Nat.mul_left_cancel (Fintype.card_pos_iff.mpr ⟨k⟩) hmul

/-- Relative index `[Stab(h) : Stab(h) ⊓ Stab(k)]` equals `Γ.degree (Sum.inl h)` when `Γ` is
edge-transitive without isolated vertices. -/
theorem bipartiteAut_stabilizer_inf_relIndex_left {η κ : Type*} [Fintype η] [Fintype κ]
    (Γ : SimpleGraph (η ⊕ κ)) [DecidableRel Γ.Adj]
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ v : η ⊕ κ, ¬ Γ.IsIsolated v)
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet)
    {h : η} {k : κ} (hadj : Γ.Adj (Sum.inl h) (Sum.inr k)) :
    (MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ) ⊓
        MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ)).relIndex
        (MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ)) =
      Γ.degree (Sum.inl h) := by
  have hleft := bipartiteAut_isPretransitive_left Γ hbip hiso htrans
  have hmul := Subgroup.relIndex_mul_index
    (inf_le_left :
      MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ) ⊓
          MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k : η ⊕ κ) ≤
        MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h : η ⊕ κ))
  rw [bipartiteAut_stabilizer_inl_index Γ hleft h,
    bipartiteAut_stabilizer_inf_index Γ htrans hadj,
    ← bipartiteGraph_card_edgeSet_eq_mul_degree_left Γ hbip hleft h,
    Nat.card_eq_fintype_card, mul_comm] at hmul
  exact Nat.mul_left_cancel (Fintype.card_pos_iff.mpr ⟨h⟩) hmul

/-- An edge-transitive finite bipartite graph without isolated vertices realizes
`(|η|, |κ|, |E(Γ)|)`. -/
theorem indexRealizable_of_bipartiteGraph {η κ : Type*} [Finite η] [Finite κ]
    (Γ : SimpleGraph (η ⊕ κ))
    (hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ v : η ⊕ κ, ¬ Γ.IsIsolated v)
    {a b c : ℕ} (ha : Nat.card η = a) (hb : Nat.card κ = b) (hc : Nat.card Γ.edgeSet = c)
    (hcpos : 0 < c)
    (htrans : MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet) :
    IndexRealizable a b c := by
  have hcard_pos : 0 < Nat.card Γ.edgeSet := hc ▸ hcpos
  obtain ⟨⟨e₀, he₀⟩⟩ : Nonempty Γ.edgeSet := Nat.card_pos_iff.mp hcard_pos |>.1
  have hinc : ∃ (h₀ : η) (k₀ : κ), Γ.Adj (Sum.inl h₀) (Sum.inr k₀) := by
    induction e₀ using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he₀
    rcases hbip.mem_of_adj he₀ with ⟨⟨h₀, hu⟩, ⟨k₀, hv⟩⟩ | ⟨⟨k₀, hu⟩, ⟨h₀, hv⟩⟩
    · exact ⟨h₀, k₀, hu ▸ hv ▸ he₀⟩
    · exact ⟨h₀, k₀, (hu ▸ hv ▸ he₀).symm⟩
  obtain ⟨h₀, k₀, hadj₀⟩ := hinc
  have : Fintype η := Fintype.ofFinite η
  have : Fintype κ := Fintype.ofFinite κ
  have : Finite (Γ ≃g Γ) := Finite.of_injective SimpleGraph.Iso.toHom
    fun _ _ h ↦ RelIso.ext (fun v ↦ congrArg (fun f : Γ →g Γ ↦ f v) h)
  have : Finite (bipartiteAut Γ) := Subtype.finite
  let H : Subgroup (bipartiteAut Γ) := MulAction.stabilizer (bipartiteAut Γ) (Sum.inl h₀ : η ⊕ κ)
  let K : Subgroup (bipartiteAut Γ) := MulAction.stabilizer (bipartiteAut Γ) (Sum.inr k₀ : η ⊕ κ)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite
  have hleft := bipartiteAut_isPretransitive_left Γ hbip hiso htrans
  have hright := bipartiteAut_isPretransitive_right Γ hbip hiso htrans
  refine indexRealizable_of_group (G := bipartiteAut Γ) (H := H) (K := K) ?_ ?_ ?_
  · rw [bipartiteAut_stabilizer_inl_index Γ hleft h₀, ha]
  · rw [bipartiteAut_stabilizer_inr_index Γ hright k₀, hb]
  · rw [bipartiteAut_stabilizer_inf_index Γ htrans hadj₀, hc]

/-- Every index-realizable triple `(a, b, c)` is realized by the coset intersection graph of a
finite group realization. -/
theorem bipartiteGraph_of_indexRealizable {a b c : ℕ} (h : IndexRealizable a b c) :
    0 < a ∧ 0 < b ∧ 0 < c ∧
      ∃ (η κ : Type) (_ : Finite η) (_ : Finite κ) (Γ : SimpleGraph (η ⊕ κ)),
        Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
          (∀ v : η ⊕ κ, ¬ Γ.IsIsolated v) ∧
          Nat.card η = a ∧ Nat.card κ = b ∧ Nat.card Γ.edgeSet = c ∧
          MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet := by
  obtain ⟨ha, hb, hc, G, _, _, H, K, hHi, hKi, hHK⟩ :=
    (indexRealizable_iff_exists_finite_group a b c).mp h
  refine ⟨ha, hb, hc, G ⧸ H, G ⧸ K, inferInstance, inferInstance,
    cosetIntersectionGraph H K, cosetIntersectionGraph_isBipartiteWith H K,
    cosetIntersectionGraph_not_isIsolated H K, ?_, ?_, ?_,
    cosetIntersectionGraph_edge_isPretransitive H K⟩
  · rw [← Subgroup.index_eq_card, hHi]
  · rw [← Subgroup.index_eq_card, hKi]
  · rw [← Nat.card_congr (cosetIntersectionGraphEdgeEquiv H K), ← Subgroup.index_eq_card, hHK]

/-- Characterization of index-realizable triples in terms of edge-transitive bipartite graphs
without isolated vertices. -/
theorem indexRealizable_iff_exists_bipartiteGraph (a b c : ℕ) :
    IndexRealizable a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧
        ∃ (η κ : Type) (_ : Finite η) (_ : Finite κ) (Γ : SimpleGraph (η ⊕ κ)),
          Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
            (∀ v : η ⊕ κ, ¬ Γ.IsIsolated v) ∧
            Nat.card η = a ∧ Nat.card κ = b ∧ Nat.card Γ.edgeSet = c ∧
            MulAction.IsPretransitive (bipartiteAutEdgeHom Γ).range Γ.edgeSet :=
  ⟨bipartiteGraph_of_indexRealizable,
   fun ⟨_, _, hc, _, _, _, _, Γ, hbip, hiso, ha, hb, hcedge, htrans⟩ ↦
     indexRealizable_of_bipartiteGraph Γ hbip hiso ha hb hcedge hc htrans⟩

end GroupsAndGraphs

end Papers.arxiv_2511_22750
