module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Amarilli, Benoît Groz, "Cutwidth
   Bounds via Vertex Partitions", arXiv:2504.01574, https://arxiv.org/abs/2504.01574. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01574.Defs

import Mathlib.Data.Multiset.Count
import Mathlib.Order.RelClasses
import Mathlib.Tactic.Linarith

/-!
# Multiedge-Subdivision Invariance of Cutwidth

This module proves Proposition 2.1 (`prp:subdiv`, `main.tex:309-369`) of Antoine Amarilli and
Benoît Groz, *Cutwidth Bounds via Vertex Partitions* (`arXiv:2504.01574`): applying a
multiedge-subdivision to an undirected multigraph preserves its cutwidth. It also derives the
iterated consequence (`cutwidth_fullSubdivision_eq`, `fullSubdivision_isSimple`) that subdividing
every edge occurrence of a finite multigraph yields a simple undirected graph of the same cutwidth.

## Main definitions

* `indexedMultigraph`: finite undirected multigraph specified by an indexed edge family `ι → V × V`.
* `fullSubdivision`: simple undirected graph obtained by subdividing every indexed edge once.

## Main results

* `cutwidth_subdivide_eq` (`prp:subdiv`, `main.tex:309-313`): multiedge-subdivision preserves
  cutwidth.
* `cutwidth_fullSubdivision_eq`, `fullSubdivision_isSimple`: subdividing every edge occurrence
  produces a simple undirected graph with the same cutwidth.
-/

public section

namespace Papers.arxiv_2504_01574

open UndirectedMultigraph

section MultiedgeSubdivision

variable {V : Type*}

private theorem card_filter_replicate {α : Type*} (m : ℕ) (a : α) (p : α → Prop)
    [DecidablePred p] :
    ((Multiset.replicate m a).filter p).card = if p a then m else 0 := by
  by_cases h : p a
  · have heq : (Multiset.replicate m a).filter p = Multiset.replicate m a :=
      Multiset.filter_eq_self.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ h
    simp [heq, h]
  · have heq : (Multiset.replicate m a).filter p = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ h
    simp [heq, h]

private theorem cutSize_subdivide_add (G : UndirectedMultigraph V) (u v : V) (m : ℕ)
    (hm : m ≤ G.edgeMultiplicity u v) (S' : Set (Option V))
    [Decidable (edgeCrosses S' s(some u, some v))]
    [Decidable (edgeCrosses S' s(some u, none))]
    [Decidable (edgeCrosses S' s(some v, none))] :
    (G.subdivide u v m hm).cutSize S' +
      (if edgeCrosses S' s(some u, some v) then m else 0) =
    G.cutSize (some ⁻¹' S') +
      (if edgeCrosses S' s(some u, none) then m else 0) +
      (if edgeCrosses S' s(some v, none) then m else 0) := by
  classical
  have hedge := G.subdivide_edges_add u v m hm
  have hcard := congrArg (fun M : Multiset (Sym2 (Option V)) ↦
    (M.filter (edgeCrosses S')).card) hedge
  simp only [Multiset.filter_add, Multiset.card_add] at hcard
  have h1 : ((G.subdivide u v m hm).edges.filter (edgeCrosses S')).card =
      (G.subdivide u v m hm).cutSize S' := by
    rw [cutSize_eq_card_filter]
  have h2 : ((G.edges.map (Sym2.map some)).filter (edgeCrosses S')).card =
      G.cutSize (some ⁻¹' S') := by
    let f : V ↪ Option V := ⟨some, Option.some_injective V⟩
    have := G.cutSize_map f S'
    rw [cutSize_eq_card_filter] at this
    simpa [f] using this
  rw [h1, h2, card_filter_replicate, card_filter_replicate, card_filter_replicate] at hcard
  convert hcard

/-- Linear order on `Option V` inserting `none` immediately after `some u` in `r`. -/
@[instance_reducible]
private noncomputable def insertAfterOrder (r : LinearOrder V) (u : V) :
    LinearOrder (Option V) := by
  classical
  let lt : Option V → Option V → Prop := fun x y ↦
    match x, y with
    | some a, some b => r.lt a b
    | some a, none => r.le a u
    | none, some b => r.lt u b
    | none, none => False
  have hirr : Std.Irrefl lt := ⟨by
    intro x hx
    cases x with
    | none => exact hx
    | some a => exact @lt_irrefl V r.toPreorder a hx⟩
  have htrans : IsTrans (Option V) lt := ⟨by
    intro x y z hxy hyz
    cases x with
    | none =>
      cases y with
      | none => exact False.elim hxy
      | some b =>
        cases z with
        | none => exact False.elim (@lt_irrefl V r.toPreorder u
            (@lt_of_lt_of_le V r.toPreorder u b u hxy hyz))
        | some c => exact @lt_trans V r.toPreorder u b c hxy hyz
    | some a =>
      cases y with
      | none =>
        cases z with
        | none => exact False.elim hyz
        | some c => exact @lt_of_le_of_lt V r.toPreorder a u c hxy hyz
      | some b =>
        cases z with
        | none => exact @le_trans V r.toPreorder a b u (@le_of_lt V r.toPreorder a b hxy) hyz
        | some c => exact @lt_trans V r.toPreorder a b c hxy hyz⟩
  have htrich : Std.Trichotomous lt := ⟨by
    intro x y hxy hyx
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        rcases @lt_trichotomy V r u b with h | rfl | h
        · exact False.elim (hxy h)
        · exact False.elim (hyx (r.le_refl u))
        · exact False.elim (hyx (@le_of_lt V r.toPreorder b u h))
    | some a =>
      cases y with
      | none =>
        rcases @lt_trichotomy V r u a with h | rfl | h
        · exact False.elim (hyx h)
        · exact False.elim (hxy (r.le_refl u))
        · exact False.elim (hxy (@le_of_lt V r.toPreorder a u h))
      | some b =>
        rcases @lt_trichotomy V r a b with h | rfl | h
        · exact False.elim (hxy h)
        · rfl
        · exact False.elim (hyx h)⟩
  have hso : IsStrictOrder (Option V) lt := ⟨⟩
  have hsto : IsStrictTotalOrder (Option V) lt := ⟨⟩
  exact @linearOrderOfSTO (Option V) lt hsto (Classical.decRel _)

/-- **Proposition 2.1 (`prp:subdiv`, `main.tex:309-313`)**: applying a multiedge-subdivision to an
undirected multigraph leaves its cutwidth unchanged. -/
theorem cutwidth_subdivide_eq (G : UndirectedMultigraph V) (u v : V) (m : ℕ)
    (hm : m ≤ G.edgeMultiplicity u v) :
    (G.subdivide u v m hm).cutwidth = G.cutwidth := by
  classical
  by_cases hm0 : m = 0
  · subst hm0
    have heq : G.subdivide u v 0 hm = G.map ⟨some, Option.some_injective V⟩ := by
      ext e
      have h := G.subdivide_edges_add u v 0 hm
      simp only [Multiset.replicate_zero, add_zero] at h
      simp [h]
    rw [heq, G.cutwidth_map_eq]
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have huv : u ≠ v := by
      have hmem : s(u, v) ∈ G.edges := by
        have hle := (G.replicate_le_edges_iff_le_edgeMultiplicity u v m).mpr hm
        exact Multiset.mem_of_le hle (Multiset.mem_replicate.mpr ⟨hm0, rfl⟩)
      exact fun heq ↦ G.loopless s(u, v) hmem (Sym2.mk_isDiag_iff.mpr heq)
    apply le_antisymm
    · -- Direction 1 (`k' ≤ k`): insert the fresh vertex `none` between `u` and `v`.
      rcases G.exists_order_eq_cutwidth with ⟨r₀, hr₀⟩
      have hex : ∃ r : LinearOrder V, G.orderCutwidth r = G.cutwidth ∧ r.lt u v := by
        rcases @lt_trichotomy V r₀ u v with hlt | heq | hgt
        · exact ⟨r₀, hr₀, hlt⟩
        · exact False.elim (huv heq)
        · exact ⟨reverseOrder r₀, by rw [orderCutwidth_reverseOrder, hr₀],
            (reverseOrder_lt r₀ u v).mpr hgt⟩
      rcases hex with ⟨r, hr, huv_lt⟩
      let r' := insertAfterOrder r u
      rw [← hr]
      refine le_trans ((G.subdivide u v m hm).cutwidth_le_orderCutwidth r') ?_
      rw [orderCutwidth_le_iff]
      intro S' hS'
      have hS : IsCutRespecting r (some ⁻¹' S') := by
        rw [isCutRespecting_iff]
        intro a ha b hb
        exact hS'.lt ha hb
      have hu_lt_none : r'.lt (some u) none := r.le_refl u
      have hnone_lt_v : r'.lt none (some v) := huv_lt
      have hstep := cutSize_subdivide_add G u v m hm S'
      have hbound :
          (if edgeCrosses S' s(some u, none) then m else 0) +
            (if edgeCrosses S' s(some v, none) then m else 0) ≤
          (if edgeCrosses S' s(some u, some v) then m else 0) := by
        by_cases huS : some u ∈ S' <;> by_cases hnoneS : none ∈ S' <;>
            by_cases hvS : some v ∈ S'
        · simp [edgeCrosses_mk_iff, huS, hnoneS, hvS]
        · simp [edgeCrosses_mk_iff, huS, hnoneS, hvS]
        · exact False.elim (@lt_irrefl (Option V) r'.toPreorder none
            (@lt_trans (Option V) r'.toPreorder none (some v) none hnone_lt_v
              (hS'.lt hvS hnoneS)))
        · simp [edgeCrosses_mk_iff, huS, hnoneS, hvS]
        · exact False.elim (@lt_irrefl (Option V) r'.toPreorder (some u)
            (@lt_trans (Option V) r'.toPreorder (some u) none (some u) hu_lt_none
              (hS'.lt hnoneS huS)))
        · exact False.elim (@lt_irrefl (Option V) r'.toPreorder (some u)
            (@lt_trans (Option V) r'.toPreorder (some u) none (some u) hu_lt_none
              (hS'.lt hnoneS huS)))
        · exact False.elim (@lt_irrefl (Option V) r'.toPreorder (some u)
            (@lt_trans (Option V) r'.toPreorder (some u) (some v) (some u)
              (@lt_trans (Option V) r'.toPreorder (some u) none (some v) hu_lt_none hnone_lt_v)
              (hS'.lt hvS huS)))
        · simp [edgeCrosses_mk_iff, huS, hnoneS, hvS]
      have hcut_le : (G.subdivide u v m hm).cutSize S' ≤ G.cutSize (some ⁻¹' S') := by
        omega
      exact le_trans hcut_le (G.cutSize_le_orderCutwidth hS)
    · -- Direction 2 (`k ≤ k'`): delete the fresh vertex `none` from an optimal ordering of `G'`.
      rcases (G.subdivide u v m hm).exists_order_eq_cutwidth with ⟨r', hr'⟩
      let r : LinearOrder V := @LinearOrder.lift' V (Option V) r' some (Option.some_injective V)
      rw [← hr']
      refine le_trans (G.cutwidth_le_orderCutwidth r) ?_
      rw [orderCutwidth_le_iff]
      intro S hS
      let S' : Set (Option V) := {x : Option V | ∃ a ∈ S, r'.le x (some a)}
      have hpre : some ⁻¹' S' = S := by
        ext a
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S']
        constructor
        · rintro ⟨b, hb, hab⟩
          by_contra ha
          have hba : r'.lt (some b) (some a) := hS.lt hb ha
          exact @lt_irrefl (Option V) r'.toPreorder (some b)
            (@lt_of_lt_of_le (Option V) r'.toPreorder (some b) (some a) (some b) hba hab)
        · intro ha
          exact ⟨a, ha, r'.le_refl (some a)⟩
      have hS' : IsCutRespecting r' S' := by
        rw [isCutRespecting_iff]
        rintro x ⟨a, ha, hxa⟩ y hy
        have hay : r'.lt (some a) y := by
          rcases @lt_trichotomy (Option V) r' (some a) y with h | rfl | h
          · exact h
          · exact False.elim (hy ⟨a, ha, r'.le_refl (some a)⟩)
          · exact False.elim (hy ⟨a, ha, @le_of_lt (Option V) r'.toPreorder y (some a) h⟩)
        exact @lt_of_le_of_lt (Option V) r'.toPreorder x (some a) y hxa hay
      have hstep := cutSize_subdivide_add G u v m hm S'
      rw [hpre] at hstep
      have hbound :
          (if edgeCrosses S' s(some u, some v) then m else 0) ≤
          (if edgeCrosses S' s(some u, none) then m else 0) +
            (if edgeCrosses S' s(some v, none) then m else 0) := by
        by_cases huS : some u ∈ S' <;> by_cases hnoneS : none ∈ S' <;>
            by_cases hvS : some v ∈ S' <;>
          simp [edgeCrosses_mk_iff, huS, hnoneS, hvS]
      have hcut_le : G.cutSize S ≤ (G.subdivide u v m hm).cutSize S' := by
        omega
      exact le_trans hcut_le ((G.subdivide u v m hm).cutSize_le_orderCutwidth hS')

end MultiedgeSubdivision

/-! ### Full edge-by-edge subdivision of a finite multigraph -/

section FullSubdivision

variable {V ι : Type*}

/-- Undirected multigraph on `V` whose edges are indexed by `f : ι → V × V`. -/
def indexedMultigraph [Fintype ι] (f : ι → V × V) (hf : ∀ i, (f i).1 ≠ (f i).2) :
    UndirectedMultigraph V where
  edges := Finset.univ.val.map fun i ↦ s((f i).1, (f i).2)
  loopless e he := by
    rcases Multiset.mem_map.mp he with ⟨i, _, rfl⟩
    rw [Sym2.mk_isDiag_iff]
    exact hf i

/-- The edges of `indexedMultigraph f hf`. -/
@[simp]
theorem indexedMultigraph_edges [Fintype ι] (f : ι → V × V) (hf : ∀ i, (f i).1 ≠ (f i).2) :
    (indexedMultigraph f hf).edges = Finset.univ.val.map fun i ↦ s((f i).1, (f i).2) := by
  rfl

/-- Simple undirected graph on `V ⊕ ι` obtained by subdividing every indexed edge `i : ι` with its
own fresh intermediate vertex `Sum.inr i`. -/
def fullSubdivision [Fintype ι] (f : ι → V × V) :
    UndirectedMultigraph (V ⊕ ι) where
  edges :=
    (Finset.univ.val.map fun i ↦ s(Sum.inl (f i).1, Sum.inr i)) +
      (Finset.univ.val.map fun i ↦ s(Sum.inr i, Sum.inl (f i).2))
  loopless e he := by
    rcases Multiset.mem_add.mp he with h | h
    · rcases Multiset.mem_map.mp h with ⟨i, _, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact Sum.inl_ne_inr
    · rcases Multiset.mem_map.mp h with ⟨i, _, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact Sum.inr_ne_inl

/-- The edges of `fullSubdivision f`. -/
@[simp]
theorem fullSubdivision_edges [Fintype ι] (f : ι → V × V) :
    (fullSubdivision f).edges =
      (Finset.univ.val.map fun i ↦ s(Sum.inl (f i).1, Sum.inr i)) +
        (Finset.univ.val.map fun i ↦ s(Sum.inr i, Sum.inl (f i).2)) := by
  rfl

/-- Subdividing every edge occurrence yields a simple undirected graph (`main.tex:286-288`). -/
theorem fullSubdivision_isSimple [Fintype ι] (f : ι → V × V) (hf : ∀ i, (f i).1 ≠ (f i).2) :
    (fullSubdivision f).IsSimple := by
  rw [isSimple_iff_nodup, fullSubdivision_edges, Multiset.nodup_add]
  refine ⟨?_, ?_, Multiset.disjoint_left.mpr ?_⟩
  · refine Multiset.Nodup.map ?_ Finset.univ.nodup
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨_, h⟩ | ⟨h, _⟩
    · exact Sum.inr.inj h
    · exact False.elim (Sum.inl_ne_inr h)
  · refine Multiset.Nodup.map ?_ Finset.univ.nodup
    intro i j hij
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h, _⟩ | ⟨h, _⟩
    · exact Sum.inr.inj h
    · exact False.elim (Sum.inr_ne_inl h)
  · intro e he₁ he₂
    rcases Multiset.mem_map.mp he₁ with ⟨i, _, rfl⟩
    rcases Multiset.mem_map.mp he₂ with ⟨j, _, hij⟩
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact Sum.inr_ne_inl h
    · have hij' : j = i := Sum.inr.inj h1
      subst hij'
      exact hf j (Sum.inl.inj h2.symm)

private def partialSubdivision [Fintype ι] [DecidableEq ι] (f : ι → V × V)
    (hf : ∀ i, (f i).1 ≠ (f i).2) (T : Finset ι) : UndirectedMultigraph (V ⊕ ι) where
  edges :=
    ((Finset.univ \ T).val.map fun i ↦ s(Sum.inl (f i).1, Sum.inl (f i).2)) +
      (T.val.map fun i ↦ s(Sum.inl (f i).1, Sum.inr i)) +
      (T.val.map fun i ↦ s(Sum.inr i, Sum.inl (f i).2))
  loopless e he := by
    rcases Multiset.mem_add.mp he with h1 | h2
    · rcases Multiset.mem_add.mp h1 with h1a | h1b
      · rcases Multiset.mem_map.mp h1a with ⟨i, _, rfl⟩
        rw [Sym2.mk_isDiag_iff]
        exact fun h ↦ hf i (Sum.inl.inj h)
      · rcases Multiset.mem_map.mp h1b with ⟨i, _, rfl⟩
        rw [Sym2.mk_isDiag_iff]
        exact Sum.inl_ne_inr
    · rcases Multiset.mem_map.mp h2 with ⟨i, _, rfl⟩
      rw [Sym2.mk_isDiag_iff]
      exact Sum.inr_ne_inl

private theorem partialSubdivision_step [Fintype ι] [DecidableEq ι] (f : ι → V × V)
    (hf : ∀ i, (f i).1 ≠ (f i).2) (T : Finset ι) {a : ι} (ha : a ∉ T) :
    (partialSubdivision f hf (insert a T)).cutwidth = (partialSubdivision f hf T).cutwidth := by
  classical
  let W := {x : V ⊕ ι // x ≠ Sum.inr a}
  let embW : W ↪ V ⊕ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let toW_l : V → W := fun v ↦ ⟨Sum.inl v, Sum.inl_ne_inr⟩
  have hmemT : ∀ i ∈ T, (Sum.inr i : V ⊕ ι) ≠ Sum.inr a := fun i hi heq ↦
    ha ((Sum.inr.inj heq) ▸ hi)
  let G₀ : UndirectedMultigraph W :=
    { edges :=
        ((Finset.univ \ T).val.map fun i ↦ s(toW_l (f i).1, toW_l (f i).2)) +
          (T.attach.val.map fun i ↦ s(toW_l (f i.1).1, ⟨Sum.inr i.1, hmemT i.1 i.2⟩)) +
          (T.attach.val.map fun i ↦ s(⟨Sum.inr i.1, hmemT i.1 i.2⟩, toW_l (f i.1).2))
      loopless := by
        intro e he
        rcases Multiset.mem_add.mp he with h1 | h2
        · rcases Multiset.mem_add.mp h1 with h1a | h1b
          · rcases Multiset.mem_map.mp h1a with ⟨i, _, rfl⟩
            rw [Sym2.mk_isDiag_iff]
            intro h
            exact hf i (Sum.inl.inj (congrArg Subtype.val h))
          · rcases Multiset.mem_map.mp h1b with ⟨i, _, rfl⟩
            rw [Sym2.mk_isDiag_iff]
            intro h
            exact Sum.inl_ne_inr (congrArg Subtype.val h)
        · rcases Multiset.mem_map.mp h2 with ⟨i, _, rfl⟩
          rw [Sym2.mk_isDiag_iff]
          intro h
          exact Sum.inr_ne_inl (congrArg Subtype.val h) }
  have hG₀_map : G₀.map embW = partialSubdivision f hf T := by
    ext e
    simp only [map_edges, G₀, partialSubdivision, Multiset.map_add, Multiset.map_map]
    have hattach1 :
        (Multiset.map ((Sym2.map ⇑embW) ∘
            fun i : {x // x ∈ T} ↦ s(toW_l (f i.1).1, ⟨Sum.inr i.1, hmemT i.1 i.2⟩))
            T.attach.val) =
        T.val.map fun i ↦ s(Sum.inl (f i).1, Sum.inr i) := by
      have := congrArg (Multiset.map fun i ↦ s(Sum.inl (f i).1, Sum.inr i))
        (Multiset.attach_map_val T.val)
      rw [Multiset.map_map] at this
      exact this
    have hattach2 :
        (Multiset.map ((Sym2.map ⇑embW) ∘
            fun i : {x // x ∈ T} ↦ s(⟨Sum.inr i.1, hmemT i.1 i.2⟩, toW_l (f i.1).2))
            T.attach.val) =
        T.val.map fun i ↦ s(Sum.inr i, Sum.inl (f i).2) := by
      have := congrArg (Multiset.map fun i ↦ s(Sum.inr i, Sum.inl (f i).2))
        (Multiset.attach_map_val T.val)
      rw [Multiset.map_map] at this
      exact this
    rw [hattach1, hattach2]
    rfl
  have ha_sdiff : a ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩
  have h1_le : 1 ≤ G₀.edgeMultiplicity (toW_l (f a).1) (toW_l (f a).2) := by
    rw [← G₀.replicate_le_edges_iff_le_edgeMultiplicity, Multiset.replicate_one,
      Multiset.singleton_le]
    refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ?_)))
    exact Multiset.mem_map.mpr ⟨a, ha_sdiff, rfl⟩
  let eqv : Option W ≃ V ⊕ ι :=
    { toFun := fun o ↦ match o with | none => Sum.inr a | some w => w.1
      invFun := fun x ↦ if h : x = Sum.inr a then none else some ⟨x, h⟩
      left_inv := by
        intro o
        cases o with
        | none => simp
        | some w => simp [w.2]
      right_inv := by
        intro x
        by_cases h : x = Sum.inr a
        · simp [h]
        · simp [h] }
  have hsub_map :
      (G₀.subdivide (toW_l (f a).1) (toW_l (f a).2) 1 h1_le).map eqv.toEmbedding =
        partialSubdivision f hf (insert a T) := by
    have hadd := G₀.subdivide_edges_add (toW_l (f a).1) (toW_l (f a).2) 1 h1_le
    have hmap := congrArg (Multiset.map (Sym2.map eqv)) hadd
    simp only [Multiset.map_add, Multiset.map_map, Multiset.map_replicate] at hmap
    have heqv_some : (Sym2.map (eqv : Option W → V ⊕ ι)) ∘ (Sym2.map some) = Sym2.map embW := by
      funext e
      induction e using Sym2.ind with
      | _ x y => rfl
    rw [heqv_some] at hmap
    have hG₀_e : G₀.edges.map (Sym2.map embW) = (partialSubdivision f hf T).edges := by
      simpa [map_edges] using congrArg UndirectedMultigraph.edges hG₀_map
    rw [hG₀_e] at hmap
    have hsdiff_eq : (Finset.univ \ T).val = a ::ₘ (Finset.univ \ insert a T).val := by
      have hfs : Finset.univ \ T = insert a (Finset.univ \ insert a T) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and]
        by_cases hx : x = a
        · subst hx; simp [ha]
        · simp [hx]
      have hna : a ∉ Finset.univ \ insert a T := by simp
      rw [hfs, Finset.insert_val_of_notMem hna]
    have hT_eq : (insert a T).val = a ::ₘ T.val := Finset.insert_val_of_notMem ha
    have hstep_rhs :
        (partialSubdivision f hf (insert a T)).edges +
          Multiset.replicate 1 s(Sum.inl (f a).1, Sum.inl (f a).2) =
        (partialSubdivision f hf T).edges +
          Multiset.replicate 1 s(Sum.inl (f a).1, Sum.inr a) +
          Multiset.replicate 1 s(Sum.inr a, Sum.inl (f a).2) := by
      simp only [partialSubdivision, hsdiff_eq, hT_eq, Multiset.map_cons, Multiset.replicate_one]
      simp only [← Multiset.singleton_add]
      simp only [add_assoc, add_left_comm, add_comm]
    have hmap' :
        ((G₀.subdivide (toW_l (f a).1) (toW_l (f a).2) 1 h1_le).edges.map (Sym2.map eqv)) +
          Multiset.replicate 1 s(Sum.inl (f a).1, Sum.inl (f a).2) =
        (partialSubdivision f hf T).edges +
          Multiset.replicate 1 s(Sum.inl (f a).1, Sum.inr a) +
          Multiset.replicate 1 s(Sum.inl (f a).2, Sum.inr a) := hmap
    have hswap2 : s(Sum.inl (f a).2, Sum.inr a) = s(Sum.inr a, Sum.inl (f a).2) := Sym2.eq_swap
    rw [hswap2] at hmap'
    have hcancel :
        ((G₀.subdivide (toW_l (f a).1) (toW_l (f a).2) 1 h1_le).map eqv.toEmbedding).edges +
          Multiset.replicate 1 s(Sum.inl (f a).1, Sum.inl (f a).2) =
        (partialSubdivision f hf (insert a T)).edges +
          Multiset.replicate 1 s(Sum.inl (f a).1, Sum.inl (f a).2) := by
      rw [map_edges]
      simp only [Equiv.coe_toEmbedding]
      rw [hmap', ← hstep_rhs]
    exact UndirectedMultigraph.ext (add_right_cancel hcancel)
  calc
    (partialSubdivision f hf (insert a T)).cutwidth
      = ((G₀.subdivide (toW_l (f a).1) (toW_l (f a).2) 1 h1_le).map eqv.toEmbedding).cutwidth := by
        rw [hsub_map]
    _ = (G₀.subdivide (toW_l (f a).1) (toW_l (f a).2) 1 h1_le).cutwidth :=
        cutwidth_map_eq _ eqv.toEmbedding
    _ = G₀.cutwidth := cutwidth_subdivide_eq G₀ _ _ 1 h1_le
    _ = (G₀.map embW).cutwidth := (G₀.cutwidth_map_eq embW).symm
    _ = (partialSubdivision f hf T).cutwidth := by rw [hG₀_map]

/-- Repeated application of Proposition 2.1 (`prp:subdiv`, `main.tex:874-879`): subdividing every
occurrence of every edge of a finite multigraph preserves its cutwidth. -/
theorem cutwidth_fullSubdivision_eq [Fintype ι] (f : ι → V × V) (hf : ∀ i, (f i).1 ≠ (f i).2) :
    (fullSubdivision f).cutwidth = (indexedMultigraph f hf).cutwidth := by
  classical
  have hpart : ∀ T : Finset ι,
      (partialSubdivision f hf T).cutwidth = (indexedMultigraph f hf).cutwidth := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have heq : partialSubdivision f hf ∅ =
          (indexedMultigraph f hf).map ⟨Sum.inl, Sum.inl_injective⟩ := by
        apply UndirectedMultigraph.ext
        simp only [partialSubdivision, indexedMultigraph, map_edges, Finset.sdiff_empty,
          Finset.empty_val, Multiset.map_zero, add_zero, Multiset.map_map]
        rfl
      rw [heq, cutwidth_map_eq]
    | @insert a T ha ih =>
      rw [partialSubdivision_step f hf T ha, ih]
  have huniv : partialSubdivision f hf Finset.univ = fullSubdivision f := by
    apply UndirectedMultigraph.ext
    simp [partialSubdivision, fullSubdivision]
  rw [← huniv]
  exact hpart Finset.univ

end FullSubdivision

end Papers.arxiv_2504_01574
