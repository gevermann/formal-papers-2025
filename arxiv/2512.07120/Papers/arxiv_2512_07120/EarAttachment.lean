module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Allagan, G. Morgan, S. Langley, R.
   Lopez-Bonilla, V. Deriglazov, "Chromatic Feature Vectors for 2-Trees: Exact Formulas for
   Partition Enumeration with Network Applications", arXiv:2512.07120,
   https://arxiv.org/abs/2512.07120. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07120.Defs
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Tactic.Linarith

/-!
# Simplicial Ear Attachment and Bichromatic Partition Recurrence (`arXiv:2512.07120`)

This module defines simplicial ear attachment `attachEar G u v`, which adds a degree-2 vertex
adjacent to an existing edge `{u, v}` of `G`, proves that it preserves `SimpleGraph.IsTwoTree`,
and establishes an exact filtered partition-counting recurrence for bichromatic triangle
partitions. This recurrence enables fast structural verification of the non-isomorphic `2`-tree
counterexamples in Section 1 (`main.tex:59`).

## Main definitions

* `attachEar`: attach a new degree-2 vertex `none : Option V` to an edge `{u, v}` of `G`.
* `restrictEar`: restrict a `Finpartition` of `Option V` to `V` by deleting `none`.

## Main results

* `isTwoTree_attachEar`: attaching an ear to an edge preserves `SimpleGraph.IsTwoTree`.
* `restrictEar_part_eq_iff`: restriction preserves part-equality of vertices in `V`.
* `card_bichromaticPartitions_attachEar_filter` & `bichromaticPartitionCount_attachEar`: exact
  ear-attachment recurrence for bichromatic triangle partitions.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2512_07120

section EarAttachment

/-- Attach a new degree-2 vertex `none : Option V` adjacent to `some u` and `some v` of `G`. -/
def attachEar {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some w => w = u ∨ w = v
    | some w, none => w = u ∨ w = v
    | some a, some b => G.Adj a b
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | none => exact h
    | some a => exact G.loopless.irrefl a h⟩

/-- Adjacency characterization for `attachEar`. -/
@[simp]
theorem attachEar_adj {V : Type*} {G : SimpleGraph V} {u v : V} {x y : Option V} :
    (attachEar G u v).Adj x y ↔
      match x, y with
      | none, none => False
      | none, some w => w = u ∨ w = v
      | some w, none => w = u ∨ w = v
      | some a, some b => G.Adj a b := Iff.rfl

/-- Computable decidable adjacency for `attachEar`. -/
instance instDecidableRelAttachEarAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : DecidableRel (attachEar G u v).Adj
  | none, none => decidable_of_iff' False attachEar_adj
  | none, some w => decidable_of_iff' (w = u ∨ w = v) attachEar_adj
  | some w, none => decidable_of_iff' (w = u ∨ w = v) attachEar_adj
  | some a, some b => decidable_of_iff' (G.Adj a b) attachEar_adj

/-- Attaching a degree-2 vertex `none` to an edge `{u, v}` of a `2`-tree produces a `2`-tree. -/
theorem isTwoTree_attachEar {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTwoTree)
    {u v : V} (huv : G.Adj u v) : (attachEar G u v).IsTwoTree := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hcardG : 3 ≤ Nat.card V := (SimpleGraph.isTwoTree_iff G |>.mp hG).card_ge
  have hcardOpt : Nat.card (Option V) = Nat.card V + 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
  rw [SimpleGraph.isTwoTree_iff, SimpleGraph.isKTree_iff]
  refine Or.inr ⟨by omega, none, {some u, some v}, ?_, ?_, ?_, ?_⟩
  · intro x
    cases x with
    | none => simp
    | some w => simp [attachEar_adj]
  · rw [Finset.card_pair]
    exact fun h ↦ huv.ne (Option.some.inj h)
  · intro x hx y hy hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact attachEar_adj.mpr huv
    · exact attachEar_adj.mpr huv.symm
    · exact (hne rfl).elim
  · let e : G ≃g (attachEar G u v).induce {x : Option V | x ≠ none} :=
      { toFun := fun a ↦ ⟨some a, by simp⟩
        invFun := fun ⟨x, hx⟩ ↦
          match x, hx with
          | some a, _ => a
          | none, hx => (hx rfl).elim
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ by
          cases x with
          | none => exact (hx rfl).elim
          | some a => rfl
        map_rel_iff' := by
          intro a b
          simp [attachEar_adj] }
    exact (SimpleGraph.isTwoTree_iff _).mp ((e.isTwoTree_iff).mp hG)

private def optSomeEmb (V : Type*) : V ↪ Option V :=
  ⟨Option.some, Option.some_injective V⟩

private def pullEarPart {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset (Option V)) : Finset V :=
  Finset.univ.filter fun x : V ↦ some x ∈ s

private lemma mem_pullEarPart_iff {V : Type*} [Fintype V] [DecidableEq V]
    {s : Finset (Option V)} {x : V} :
    x ∈ pullEarPart s ↔ some x ∈ s := by
  simp only [pullEarPart, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma pullEarPart_map_some {V : Type*} [Fintype V] [DecidableEq V] (t : Finset V) :
    pullEarPart (t.map (optSomeEmb V)) = t := by
  ext x
  simp [mem_pullEarPart_iff, optSomeEmb]

private lemma pullEarPart_insert_none {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset (Option V)) : pullEarPart (insert none s) = pullEarPart s := by
  ext x
  simp [mem_pullEarPart_iff]

/-- Restrict a `Finpartition` of `Option V` to `V` by removing `none` from its part and
discarding `{none}` if it was a singleton part. -/
def restrictEar {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset (Option V))) :
    Finpartition (Finset.univ : Finset V) where
  parts := (P.parts.image pullEarPart).erase ∅
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hne
    simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image] at ha hb
    obtain ⟨_, sa, hsa, rfl⟩ := ha
    obtain ⟨_, sb, hsb, rfl⟩ := hb
    have hsne : sa ≠ sb := fun h ↦ hne (by subst h; rfl)
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact Finset.disjoint_left.mp (P.disjoint hsa hsb hsne)
      (mem_pullEarPart_iff.mp hx1) (mem_pullEarPart_iff.mp hx2)
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
      iff_true]
    have hxmem : x ∈ pullEarPart (P.part (some x)) :=
      mem_pullEarPart_iff.mpr (P.mem_part (Finset.mem_univ (some x)))
    exact ⟨pullEarPart (P.part (some x)),
      ⟨Finset.nonempty_iff_ne_empty.mp ⟨x, hxmem⟩,
        P.part (some x), P.part_mem.mpr (Finset.mem_univ _), rfl⟩, hxmem⟩
  bot_notMem := Finset.notMem_erase _ _

private lemma restrictEar_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset (Option V))) :
    (restrictEar P).parts = (P.parts.image pullEarPart).erase ∅ := rfl

private lemma restrictEar_part {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset (Option V))) (x : V) :
    (restrictEar P).part x = pullEarPart (P.part (some x)) := by
  have hxmem : x ∈ pullEarPart (P.part (some x)) :=
    mem_pullEarPart_iff.mpr (P.mem_part (Finset.mem_univ (some x)))
  refine (restrictEar P).part_eq_of_mem ?_ hxmem
  rw [restrictEar_parts]
  exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ⟨x, hxmem⟩,
    Finset.mem_image_of_mem _ (P.part_mem.mpr (Finset.mem_univ _))⟩

/-- Two vertices `x, y : V` share a part in `restrictEar P` iff `some x` and `some y` share a
part in `P`. -/
theorem restrictEar_part_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset (Option V))) (x y : V) :
    (restrictEar P).part x = (restrictEar P).part y ↔ P.part (some x) = P.part (some y) := by
  constructor
  · intro h
    have hx : x ∈ (restrictEar P).part y := h ▸ (restrictEar P).mem_part (Finset.mem_univ x)
    rw [restrictEar_part, mem_pullEarPart_iff] at hx
    exact P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ _)) hx
  · intro h
    rw [restrictEar_part, restrictEar_part, h]

private lemma isBichromaticTrianglePartition_attachEar_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    (P : Finpartition (Finset.univ : Finset (Option V))) :
    IsBichromaticTrianglePartition (attachEar G u v) P ↔
      IsBichromaticTrianglePartition G (restrictEar P) ∧
        IsBichromaticTriple (P.part none) (P.part (some u)) (P.part (some v)) := by
  rw [isBichromaticTrianglePartition_iff, isBichromaticTrianglePartition_iff]
  constructor
  · intro h
    refine ⟨fun {a b c} hab hac hbc ↦ ?_, ?_⟩
    · have htri := h ((attachEar_adj (x := some a) (y := some b)).mpr hab)
        ((attachEar_adj (x := some a) (y := some c)).mpr hac)
        ((attachEar_adj (x := some b) (y := some c)).mpr hbc)
      rw [isBichromaticTriple_iff] at htri ⊢
      rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(restrictEar_part_eq_iff P _ _).mpr h1,
          fun heq ↦ h2 ((restrictEar_part_eq_iff P _ _).mp heq)⟩
      · exact Or.inr (Or.inl ⟨(restrictEar_part_eq_iff P _ _).mpr h1,
          fun heq ↦ h2 ((restrictEar_part_eq_iff P _ _).mp heq)⟩)
      · exact Or.inr (Or.inr ⟨(restrictEar_part_eq_iff P _ _).mpr h1,
          fun heq ↦ h2 ((restrictEar_part_eq_iff P _ _).mp heq)⟩)
    · exact h ((attachEar_adj (x := none) (y := some u)).mpr (Or.inl rfl))
        ((attachEar_adj (x := none) (y := some v)).mpr (Or.inr rfl))
        ((attachEar_adj (x := some u) (y := some v)).mpr huv)
  · rintro ⟨hG, htri⟩ x y z hxy hxz hyz
    cases x with
    | none =>
      cases y with
      | none => exact False.elim (attachEar_adj.mp hxy)
      | some a =>
        cases z with
        | none => exact False.elim (attachEar_adj.mp hxz)
        | some b =>
          have ha : a = u ∨ a = v := attachEar_adj.mp hxy
          have hb : b = u ∨ b = v := attachEar_adj.mp hxz
          have hab : G.Adj a b := attachEar_adj.mp hyz
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact False.elim (hab.ne rfl)
          · exact htri
          · exact isBichromaticTriple_symm23 htri
          · exact False.elim (hab.ne rfl)
    | some a =>
      cases y with
      | none =>
        cases z with
        | none => exact False.elim (attachEar_adj.mp hyz)
        | some b =>
          have ha : a = u ∨ a = v := attachEar_adj.mp hxy
          have hb : b = u ∨ b = v := attachEar_adj.mp hyz
          have hab : G.Adj a b := attachEar_adj.mp hxz
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact False.elim (hab.ne rfl)
          · exact isBichromaticTriple_symm12 htri
          · exact isBichromaticTriple_symm12 (isBichromaticTriple_symm23 htri)
          · exact False.elim (hab.ne rfl)
      | some b =>
        cases z with
        | none =>
          have ha : a = u ∨ a = v := attachEar_adj.mp hxz
          have hb : b = u ∨ b = v := attachEar_adj.mp hyz
          have hab : G.Adj a b := attachEar_adj.mp hxy
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact False.elim (hab.ne rfl)
          · exact isBichromaticTriple_symm23 (isBichromaticTriple_symm12 htri)
          · exact isBichromaticTriple_symm23 (isBichromaticTriple_symm12
              (isBichromaticTriple_symm23 htri))
          · exact False.elim (hab.ne rfl)
        | some c =>
          have hGtri := hG (attachEar_adj.mp hxy) (attachEar_adj.mp hxz) (attachEar_adj.mp hyz)
          rw [isBichromaticTriple_iff] at hGtri ⊢
          rcases hGtri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(restrictEar_part_eq_iff P _ _).mp h1,
              fun heq ↦ h2 ((restrictEar_part_eq_iff P _ _).mpr heq)⟩
          · exact Or.inr (Or.inl ⟨(restrictEar_part_eq_iff P _ _).mp h1,
              fun heq ↦ h2 ((restrictEar_part_eq_iff P _ _).mpr heq)⟩)
          · exact Or.inr (Or.inr ⟨(restrictEar_part_eq_iff P _ _).mp h1,
              fun heq ↦ h2 ((restrictEar_part_eq_iff P _ _).mpr heq)⟩)

private def extendEarSing {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) :
    Finpartition (Finset.univ : Finset (Option V)) where
  parts := insert ({none} : Finset (Option V)) (Q.parts.image fun t ↦ t.map (optSomeEmb V))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at ha hb
    rcases ha with rfl | ⟨ta, hta, rfl⟩ <;> rcases hb with rfl | ⟨tb, htb, rfl⟩
    · exact (hne rfl).elim
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_singleton] at hx1
      subst hx1
      simp [optSomeEmb] at hx2
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_right]
      intro x hx1 hx2
      simp only [Finset.mem_singleton] at hx1
      subst hx1
      simp [optSomeEmb] at hx2
    · have htne : ta ≠ tb := fun h ↦ hne (by subst h; rfl)
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, hy1, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨z, hz2, hzy⟩ := Finset.mem_map.mp hx2
      have hEq : z = y := (optSomeEmb V).injective hzy
      subst hEq
      exact Finset.disjoint_left.mp (Q.disjoint hta htb htne) hy1 hz2
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      iff_true]
    cases x with
    | none => exact ⟨{none}, Or.inl rfl, Finset.mem_singleton_self none⟩
    | some a =>
      exact ⟨(Q.part a).map (optSomeEmb V),
        Or.inr ⟨Q.part a, Q.part_mem.mpr (Finset.mem_univ a), rfl⟩,
        Finset.mem_map.mpr ⟨a, Q.mem_part (Finset.mem_univ a), rfl⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, not_or, not_exists,
      not_and]
    refine ⟨(Finset.singleton_ne_empty none).symm, fun t ht h0 ↦ ?_⟩
    obtain ⟨a, ha⟩ := Q.nonempty_of_mem_parts ht
    exact Finset.notMem_empty (some a) (h0 ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)

private lemma extendEarSing_parts {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) :
    (extendEarSing Q).parts =
      insert ({none} : Finset (Option V)) (Q.parts.image fun t ↦ t.map (optSomeEmb V)) := rfl

private lemma extendEarSing_part_none {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) :
    (extendEarSing Q).part none = {none} :=
  (extendEarSing Q).part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_singleton_self none)

private lemma extendEarSing_part_some {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (x : V) :
    (extendEarSing Q).part (some x) = (Q.part x).map (optSomeEmb V) :=
  (extendEarSing Q).part_eq_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Q.part_mem.mpr (Finset.mem_univ x))))
    (Finset.mem_map.mpr ⟨x, Q.mem_part (Finset.mem_univ x), rfl⟩)

private lemma restrictEar_extendEarSing {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) :
    restrictEar (extendEarSing Q) = Q := by
  apply Finpartition.ext
  rw [restrictEar_parts, extendEarSing_parts]
  ext t
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨htne, s, rfl | ⟨r, hr, rfl⟩, rfl⟩
    · exfalso
      apply htne
      ext x
      simp [mem_pullEarPart_iff]
    · rwa [pullEarPart_map_some]
  · intro ht
    refine ⟨(Q.nonempty_of_mem_parts ht).ne_empty, t.map (optSomeEmb V),
      Or.inr ⟨t, ht, rfl⟩, pullEarPart_map_some t⟩

private lemma extendEarSing_parts_card {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) :
    (extendEarSing Q).parts.card = Q.parts.card + 1 := by
  rw [extendEarSing_parts, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective]
    intro t₁ t₂ h
    ext x
    have := Finset.ext_iff.mp h (some x)
    simpa [optSomeEmb] using this
  · intro hmem
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
    have : none ∈ t.map (optSomeEmb V) := ht ▸ Finset.mem_singleton_self none
    simp [optSomeEmb] at this

private lemma eq_extendEarSing_of_part_none {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset (Option V))} (hnone : P.part none = {none}) :
    P = extendEarSing (restrictEar P) := by
  apply Finpartition.ext
  rw [extendEarSing_parts, restrictEar_parts]
  have hsing_mem : ({none} : Finset (Option V)) ∈ P.parts :=
    hnone ▸ P.part_mem.mpr (Finset.mem_univ none)
  have hmap_pull : ∀ s ∈ P.parts, s ≠ {none} → (pullEarPart s).map (optSomeEmb V) = s := by
    intro s hs hsne
    ext x
    simp only [Finset.mem_map, mem_pullEarPart_iff, optSomeEmb, Function.Embedding.coeFn_mk]
    cases x with
    | none =>
      simp only [reduceCtorEq, and_false, exists_false, false_iff]
      intro hmem
      exact hsne (hnone ▸ P.eq_of_mem_parts hs (P.part_mem.mpr (Finset.mem_univ none))
        hmem (P.mem_part (Finset.mem_univ none)))
    | some a => simp
  ext s
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
  constructor
  · intro hs
    by_cases h1 : s = {none}
    · exact Or.inl h1
    · right
      have hne : pullEarPart s ≠ ∅ := by
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hs
        cases x with
        | none =>
          exfalso
          exact h1 (hnone ▸ P.eq_of_mem_parts hs (P.part_mem.mpr (Finset.mem_univ none))
            hx (P.mem_part (Finset.mem_univ none)))
        | some a => exact Finset.nonempty_iff_ne_empty.mp ⟨a, mem_pullEarPart_iff.mpr hx⟩
      exact ⟨pullEarPart s, ⟨hne, s, hs, rfl⟩, hmap_pull s hs h1⟩
  · rintro (rfl | ⟨t, ⟨htne, r, hr, rfl⟩, rfl⟩)
    · exact hsing_mem
    · have hrne : r ≠ {none} := by
        intro hEq
        apply htne
        rw [hEq]
        ext x; simp [mem_pullEarPart_iff]
      rwa [hmap_pull r hr hrne]

private def extendEarJoin {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (t : Finset V) (ht : t ∈ Q.parts) :
    Finpartition (Finset.univ : Finset (Option V)) where
  parts := insert (insert none (t.map (optSomeEmb V)))
    ((Q.parts.erase t).image fun s ↦ s.map (optSomeEmb V))
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hne
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_erase] at ha hb
    rcases ha with rfl | ⟨sa, ⟨hsane, hsa⟩, rfl⟩ <;> rcases hb with rfl | ⟨sb, ⟨hsbne, hsb⟩, rfl⟩
    · exact (hne rfl).elim
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, hy2, rfl⟩ := Finset.mem_map.mp hx2
      simp only [Finset.mem_insert, Finset.mem_map, optSomeEmb, Function.Embedding.coeFn_mk,
        reduceCtorEq, Option.some.injEq, exists_eq_right, false_or] at hx1
      exact Finset.disjoint_left.mp (Q.disjoint ht hsb hsbne.symm) hx1 hy2
    · dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_right]
      intro x hx1 hx2
      obtain ⟨y, hy2, rfl⟩ := Finset.mem_map.mp hx2
      simp only [Finset.mem_insert, Finset.mem_map, optSomeEmb, Function.Embedding.coeFn_mk,
        reduceCtorEq, Option.some.injEq, exists_eq_right, false_or] at hx1
      exact Finset.disjoint_left.mp (Q.disjoint ht hsa hsane.symm) hx1 hy2
    · have hsne : sa ≠ sb := fun h ↦ hne (by subst h; rfl)
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, hy1, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨z, hz2, hzy⟩ := Finset.mem_map.mp hx2
      have hEq : z = y := (optSomeEmb V).injective hzy
      subst hEq
      exact Finset.disjoint_left.mp (Q.disjoint hsa hsb hsne) hy1 hz2
  sup_parts := by
    ext x
    simp only [Finset.mem_sup, id_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, iff_true]
    cases x with
    | none =>
      exact ⟨insert none (t.map (optSomeEmb V)), Or.inl rfl, Finset.mem_insert_self _ _⟩
    | some a =>
      by_cases hat : a ∈ t
      · exact ⟨insert none (t.map (optSomeEmb V)), Or.inl rfl,
          Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, hat, rfl⟩)⟩
      · have hne : Q.part a ≠ t := fun h ↦ hat (h ▸ Q.mem_part (Finset.mem_univ a))
        exact ⟨(Q.part a).map (optSomeEmb V),
          Or.inr ⟨Q.part a, ⟨hne, Q.part_mem.mpr (Finset.mem_univ a)⟩, rfl⟩,
          Finset.mem_map.mpr ⟨a, Q.mem_part (Finset.mem_univ a), rfl⟩⟩
  bot_notMem := by
    simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, not_or,
      not_exists, not_and]
    refine ⟨(Finset.insert_ne_empty _ _).symm, fun s ⟨_, hs⟩ h0 ↦ ?_⟩
    obtain ⟨a, ha⟩ := Q.nonempty_of_mem_parts hs
    exact Finset.notMem_empty (some a) (h0 ▸ Finset.mem_map.mpr ⟨a, ha, rfl⟩)

private lemma extendEarJoin_parts {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (t : Finset V) (ht : t ∈ Q.parts) :
    (extendEarJoin Q t ht).parts =
      insert (insert none (t.map (optSomeEmb V)))
        ((Q.parts.erase t).image fun s ↦ s.map (optSomeEmb V)) := rfl

private lemma extendEarJoin_part_none {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (t : Finset V) (ht : t ∈ Q.parts) :
    (extendEarJoin Q t ht).part none = insert none (t.map (optSomeEmb V)) :=
  (extendEarJoin Q t ht).part_eq_of_mem (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)

private lemma extendEarJoin_part_none_ne_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (t : Finset V) (ht : t ∈ Q.parts) :
    (extendEarJoin Q t ht).part none ≠ {none} := by
  rw [extendEarJoin_part_none]
  intro h
  obtain ⟨a, ha⟩ := Q.nonempty_of_mem_parts ht
  have hmem : some a ∈ ({none} : Finset (Option V)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
  simp at hmem

private lemma restrictEar_extendEarJoin {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (t : Finset V) (ht : t ∈ Q.parts) :
    restrictEar (extendEarJoin Q t ht) = Q := by
  apply Finpartition.ext
  rw [restrictEar_parts, extendEarJoin_parts]
  ext s
  simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨_, r, rfl | ⟨w, ⟨_, hw⟩, rfl⟩, rfl⟩
    · rwa [pullEarPart_insert_none, pullEarPart_map_some]
    · rwa [pullEarPart_map_some]
  · intro hs
    refine ⟨(Q.nonempty_of_mem_parts hs).ne_empty, ?_⟩
    by_cases hst : s = t
    · subst hst
      exact ⟨insert none (s.map (optSomeEmb V)), Or.inl rfl,
        by rw [pullEarPart_insert_none, pullEarPart_map_some]⟩
    · exact ⟨s.map (optSomeEmb V), Or.inr ⟨s, ⟨hst, hs⟩, rfl⟩, pullEarPart_map_some s⟩

private lemma extendEarJoin_parts_card {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (t : Finset V) (ht : t ∈ Q.parts) :
    (extendEarJoin Q t ht).parts.card = Q.parts.card := by
  rw [extendEarJoin_parts, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective, Finset.card_erase_of_mem ht]
    · have hpos : 0 < Q.parts.card := Finset.card_pos.mpr ⟨t, ht⟩
      omega
    · intro s₁ s₂ h
      ext x
      have := Finset.ext_iff.mp h (some x)
      simpa [optSomeEmb] using this
  · intro hmem
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
    have : none ∈ s.map (optSomeEmb V) := hs ▸ Finset.mem_insert_self _ _
    simp [optSomeEmb] at this

private lemma extendEarJoin_part_none_eq_some_iff {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) (t : Finset V) (ht : t ∈ Q.parts) (x : V) :
    (extendEarJoin Q t ht).part none = (extendEarJoin Q t ht).part (some x) ↔ Q.part x = t := by
  constructor
  · intro h
    have hx : some x ∈ (extendEarJoin Q t ht).part none :=
      h ▸ (extendEarJoin Q t ht).mem_part (Finset.mem_univ (some x))
    rw [extendEarJoin_part_none] at hx
    simp only [Finset.mem_insert, Finset.mem_map, optSomeEmb, Function.Embedding.coeFn_mk,
      reduceCtorEq, Option.some.injEq, exists_eq_right, false_or] at hx
    exact Q.part_eq_of_mem ht hx
  · intro h
    have hx : some x ∈ insert none (t.map (optSomeEmb V)) :=
      Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, h ▸ Q.mem_part (Finset.mem_univ x), rfl⟩)
    rw [extendEarJoin_part_none,
      (extendEarJoin Q t ht).part_eq_of_mem (Finset.mem_insert_self _ _) hx]

private lemma eq_extendEarJoin_of_part_none_ne {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset (Option V))} (hne : P.part none ≠ {none}) :
    ∃ (ht : pullEarPart (P.part none) ∈ (restrictEar P).parts),
      P = extendEarJoin (restrictEar P) (pullEarPart (P.part none)) ht := by
  have ht_ne : pullEarPart (P.part none) ≠ ∅ := by
    intro h0
    apply hne
    ext x
    simp only [Finset.mem_singleton]
    cases x with
    | none => simp [P.mem_part (Finset.mem_univ none)]
    | some a =>
      simp only [reduceCtorEq, iff_false]
      intro ha
      have : a ∈ (∅ : Finset V) := h0 ▸ mem_pullEarPart_iff.mpr ha
      exact Finset.notMem_empty a this
  have ht : pullEarPart (P.part none) ∈ (restrictEar P).parts := by
    rw [restrictEar_parts]
    exact Finset.mem_erase.mpr ⟨ht_ne, Finset.mem_image_of_mem _
      (P.part_mem.mpr (Finset.mem_univ none))⟩
  refine ⟨ht, ?_⟩
  have hnone_eq : insert none ((pullEarPart (P.part none)).map (optSomeEmb V)) = P.part none := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, mem_pullEarPart_iff, optSomeEmb,
      Function.Embedding.coeFn_mk]
    cases x with
    | none => simp [P.mem_part (Finset.mem_univ none)]
    | some a => simp
  have hmap_other : ∀ s ∈ P.parts, s ≠ P.part none →
      (pullEarPart s).map (optSomeEmb V) = s := by
    intro s hs hsne
    ext x
    simp only [Finset.mem_map, mem_pullEarPart_iff, optSomeEmb, Function.Embedding.coeFn_mk]
    cases x with
    | none =>
      simp only [reduceCtorEq, and_false, exists_false, false_iff]
      intro hmem
      exact hsne (P.eq_of_mem_parts hs (P.part_mem.mpr (Finset.mem_univ none))
        hmem (P.mem_part (Finset.mem_univ none)))
    | some a => simp
  apply Finpartition.ext
  rw [extendEarJoin_parts, hnone_eq, restrictEar_parts]
  ext s
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
  constructor
  · intro hs
    by_cases h1 : s = P.part none
    · exact Or.inl h1
    · right
      have hs_pull_ne : pullEarPart s ≠ ∅ := by
        obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hs
        cases x with
        | none =>
          exfalso
          exact h1 (P.eq_of_mem_parts hs (P.part_mem.mpr (Finset.mem_univ none))
            hx (P.mem_part (Finset.mem_univ none)))
        | some a => exact Finset.nonempty_iff_ne_empty.mp ⟨a, mem_pullEarPart_iff.mpr hx⟩
      have hs_pull_ne_t : pullEarPart s ≠ pullEarPart (P.part none) := by
        intro heq
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs_pull_ne
        have h1' : some a ∈ s := mem_pullEarPart_iff.mp ha
        have h2' : some a ∈ P.part none := mem_pullEarPart_iff.mp (heq ▸ ha)
        exact h1 (P.eq_of_mem_parts hs (P.part_mem.mpr (Finset.mem_univ none)) h1' h2')
      exact ⟨pullEarPart s, ⟨hs_pull_ne_t, hs_pull_ne, s, hs, rfl⟩, hmap_other s hs h1⟩
  · rintro (rfl | ⟨w, ⟨hwne_t, hwne, r, hr, rfl⟩, rfl⟩)
    · exact P.part_mem.mpr (Finset.mem_univ none)
    · have hrne : r ≠ P.part none := fun hEq ↦ hwne_t (by rw [hEq])
      rwa [hmap_other r hr hrne]

private lemma extendEarJoin_inj_part {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Finpartition (Finset.univ : Finset V)) {t₁ t₂ : Finset V}
    (ht₁ : t₁ ∈ Q.parts) (ht₂ : t₂ ∈ Q.parts)
    (heq : extendEarJoin Q t₁ ht₁ = extendEarJoin Q t₂ ht₂) : t₁ = t₂ := by
  have hp : (extendEarJoin Q t₁ ht₁).part none = (extendEarJoin Q t₂ ht₂).part none := by rw [heq]
  rw [extendEarJoin_part_none, extendEarJoin_part_none] at hp
  have := congrArg pullEarPart hp
  rwa [pullEarPart_insert_none, pullEarPart_insert_none,
    pullEarPart_map_some, pullEarPart_map_some] at this

/-- **Filtered ear-attachment recurrence**: attaching a degree-2 vertex `none` to an edge
`{u, v}` of `G` yields the exact partition count identity
$$r_k(\mathrm{attachEar}(G, u, v); \mathcal{P}) =
  2 r_k^{\ne}(G, u, v; \mathcal{P}) + (k - 1) r_k^{=}(G, u, v; \mathcal{P}) +
  r_{k - 1}^{=}(G, u, v; \mathcal{P})$$
for every `1 ≤ k` and every restriction-invariant predicate `Ppred` on partitions of `V`. -/
theorem card_bichromaticPartitions_attachEar_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    (Ppred : Finpartition (Finset.univ : Finset V) → Prop) [DecidablePred Ppred]
    [DecidablePred (IsBichromaticTrianglePartition (attachEar G u v))]
    [DecidablePred (IsBichromaticTrianglePartition G)] {k : ℕ} (hk : 1 ≤ k) :
    #{P : Finpartition (Finset.univ : Finset (Option V)) |
        IsBichromaticTrianglePartition (attachEar G u v) P ∧ P.parts.card = k ∧
          Ppred (restrictEar P)} =
      2 * #{Q : Finpartition (Finset.univ : Finset V) |
            IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧
              Ppred Q ∧ Q.part u ≠ Q.part v} +
      (k - 1) * #{Q : Finpartition (Finset.univ : Finset V) |
            IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧
              Ppred Q ∧ Q.part u = Q.part v} +
      #{Q : Finpartition (Finset.univ : Finset V) |
            IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k - 1 ∧
              Ppred Q ∧ Q.part u = Q.part v} := by
  let All := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Option V)))).filter
    fun P ↦ IsBichromaticTrianglePartition (attachEar G u v) P ∧ P.parts.card = k ∧
      Ppred (restrictEar P)
  let Sing := All.filter fun P ↦ P.part none = {none}
  let NonSing := All.filter fun P ↦ P.part none ≠ {none}
  let JoinDiff := NonSing.filter fun P ↦ P.part (some u) ≠ P.part (some v)
  let JoinSame := NonSing.filter fun P ↦ P.part (some u) = P.part (some v)
  have hsplit : All.card = JoinDiff.card + JoinSame.card + Sing.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := All) (p := fun P ↦ P.part none = {none})
    have h2 := Finset.card_filter_add_card_filter_not (s := NonSing)
      (p := fun P ↦ P.part (some u) = P.part (some v))
    change Sing.card + NonSing.card = All.card at h1
    change JoinSame.card + JoinDiff.card = NonSing.card at h2
    omega
  have hSing : Sing.card =
      #{Q : Finpartition (Finset.univ : Finset V) |
        IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k - 1 ∧
          Ppred Q ∧ Q.part u = Q.part v} := by
    symm
    refine Finset.card_bij (fun Q _ ↦ extendEarSing Q) ?_ ?_ ?_
    · intro Q hQ
      obtain ⟨_, hGQ, hcardQ, hpredQ, huvQ⟩ := Finset.mem_filter.mp hQ
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_, ?_, by rwa [restrictEar_extendEarSing]⟩,
        extendEarSing_part_none Q⟩
      · rw [isBichromaticTrianglePartition_attachEar_iff huv, restrictEar_extendEarSing]
        refine ⟨hGQ, isBichromaticTriple_iff.mpr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
        · rw [extendEarSing_part_some, extendEarSing_part_some, huvQ]
        · rw [extendEarSing_part_some, extendEarSing_part_none]
          intro hEq
          have : none ∈ (Q.part u).map (optSomeEmb V) := hEq ▸ Finset.mem_singleton_self none
          simp [optSomeEmb] at this
      · rw [extendEarSing_parts_card, hcardQ]
        omega
    · intro Q₁ _ Q₂ _ heq
      have := congrArg restrictEar heq
      rwa [restrictEar_extendEarSing, restrictEar_extendEarSing] at this
    · intro P hP
      obtain ⟨hPAll, hnone⟩ := Finset.mem_filter.mp hP
      obtain ⟨_, hBP, hcardP, hpredP⟩ := Finset.mem_filter.mp hPAll
      have hPEq : P = extendEarSing (restrictEar P) := eq_extendEarSing_of_part_none hnone
      obtain ⟨hGQ, htri⟩ := (isBichromaticTrianglePartition_attachEar_iff huv P).mp hBP
      have hcardQ : (restrictEar P).parts.card = k - 1 := by
        have hc := extendEarSing_parts_card (restrictEar P)
        rw [← hPEq, hcardP] at hc
        omega
      have huvQ : (restrictEar P).part u = (restrictEar P).part v := by
        rw [restrictEar_part_eq_iff]
        have hne_u : P.part none ≠ P.part (some u) := by
          intro hEq
          have : some u ∈ ({none} : Finset (Option V)) :=
            hnone ▸ (hEq ▸ P.mem_part (Finset.mem_univ (some u)))
          simp at this
        have hne_v : P.part none ≠ P.part (some v) := by
          intro hEq
          have : some v ∈ ({none} : Finset (Option V)) :=
            hnone ▸ (hEq ▸ P.mem_part (Finset.mem_univ (some v)))
          simp at this
        rcases isBichromaticTriple_iff.mp htri with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact (hne_u h).elim
        · exact (hne_v h).elim
        · exact h
      exact ⟨restrictEar P, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGQ, hcardQ, hpredP, huvQ⟩,
        hPEq.symm⟩
  have hJoinDiff : JoinDiff.card =
      2 * #{Q : Finpartition (Finset.univ : Finset V) |
        IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧
          Ppred Q ∧ Q.part u ≠ Q.part v} := by
    let QDiff := (Finset.univ : Finset (Finpartition (Finset.univ : Finset V))).filter
      fun Q ↦ IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧
        Ppred Q ∧ Q.part u ≠ Q.part v
    have hmaps : ∀ P ∈ JoinDiff, restrictEar P ∈ QDiff := by
      intro P hP
      obtain ⟨hPNS, huvne⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPAll, hnone_ne⟩ := Finset.mem_filter.mp hPNS
      obtain ⟨_, hBP, hcardP, hpredP⟩ := Finset.mem_filter.mp hPAll
      obtain ⟨hGQ, _⟩ := (isBichromaticTrianglePartition_attachEar_iff huv P).mp hBP
      obtain ⟨ht, hPEq⟩ := eq_extendEarJoin_of_part_none_ne hnone_ne
      have hcardQ : (restrictEar P).parts.card = k := by
        have hc := extendEarJoin_parts_card (restrictEar P) _ ht
        rw [← hPEq, hcardP] at hc
        exact hc.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGQ, hcardQ, hpredP,
        fun h ↦ huvne ((restrictEar_part_eq_iff P u v).mp h)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ Q ∈ QDiff, (JoinDiff.filter fun P ↦ restrictEar P = Q).card = 2 := by
      intro Q hQ
      obtain ⟨_, hGQ, hcardQ, hpredQ, huvneQ⟩ := Finset.mem_filter.mp hQ
      have hu_mem : Q.part u ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ u)
      have hv_mem : Q.part v ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ v)
      have hEq : JoinDiff.filter (fun P ↦ restrictEar P = Q) =
          {extendEarJoin Q (Q.part u) hu_mem, extendEarJoin Q (Q.part v) hv_mem} := by
        ext P
        simp only [JoinDiff, NonSing, All, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨⟨_, hBP, _, _⟩, hnone_ne⟩, _⟩, rfl⟩
          obtain ⟨_, htri⟩ := (isBichromaticTrianglePartition_attachEar_iff huv P).mp hBP
          obtain ⟨ht, hPEq⟩ := eq_extendEarJoin_of_part_none_ne hnone_ne
          rcases isBichromaticTriple_iff.mp htri with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
          · left
            have ht_eq : pullEarPart (P.part none) = (restrictEar P).part u := by
              rw [restrictEar_part, h1]
            exact hPEq.trans (by
              apply Finpartition.ext
              rw [extendEarJoin_parts, extendEarJoin_parts, ht_eq])
          · right
            have ht_eq : pullEarPart (P.part none) = (restrictEar P).part v := by
              rw [restrictEar_part, h1]
            exact hPEq.trans (by
              apply Finpartition.ext
              rw [extendEarJoin_parts, extendEarJoin_parts, ht_eq])
          · exact (huvneQ ((restrictEar_part_eq_iff P u v).mpr h1)).elim
        · rintro (rfl | rfl)
          · refine ⟨⟨⟨⟨Finset.mem_univ _, ?_, extendEarJoin_parts_card Q _ hu_mem ▸ hcardQ,
              by rwa [restrictEar_extendEarJoin]⟩,
              extendEarJoin_part_none_ne_singleton Q _ hu_mem⟩, ?_⟩,
              restrictEar_extendEarJoin Q _ hu_mem⟩
            · rw [isBichromaticTrianglePartition_attachEar_iff huv, restrictEar_extendEarJoin]
              refine ⟨hGQ, isBichromaticTriple_iff.mpr (Or.inl ⟨?_, ?_⟩)⟩
              · exact (extendEarJoin_part_none_eq_some_iff Q _ hu_mem u).mpr rfl
              · intro h
                exact huvneQ.symm ((extendEarJoin_part_none_eq_some_iff Q _ hu_mem v).mp h)
            · intro h
              rw [← restrictEar_part_eq_iff, restrictEar_extendEarJoin] at h
              exact huvneQ h
          · refine ⟨⟨⟨⟨Finset.mem_univ _, ?_, extendEarJoin_parts_card Q _ hv_mem ▸ hcardQ,
              by rwa [restrictEar_extendEarJoin]⟩,
              extendEarJoin_part_none_ne_singleton Q _ hv_mem⟩, ?_⟩,
              restrictEar_extendEarJoin Q _ hv_mem⟩
            · rw [isBichromaticTrianglePartition_attachEar_iff huv, restrictEar_extendEarJoin]
              refine ⟨hGQ, isBichromaticTriple_iff.mpr (Or.inr (Or.inl ⟨?_, ?_⟩))⟩
              · exact (extendEarJoin_part_none_eq_some_iff Q _ hv_mem v).mpr rfl
              · intro h
                exact huvneQ ((extendEarJoin_part_none_eq_some_iff Q _ hv_mem u).mp h)
            · intro h
              rw [← restrictEar_part_eq_iff, restrictEar_extendEarJoin] at h
              exact huvneQ h
      rw [hEq, Finset.card_pair]
      intro hPair
      exact huvneQ (extendEarJoin_inj_part Q hu_mem hv_mem hPair)
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hJoinSame : JoinSame.card =
      (k - 1) * #{Q : Finpartition (Finset.univ : Finset V) |
        IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧
          Ppred Q ∧ Q.part u = Q.part v} := by
    let QSame := (Finset.univ : Finset (Finpartition (Finset.univ : Finset V))).filter
      fun Q ↦ IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧
        Ppred Q ∧ Q.part u = Q.part v
    have hmaps : ∀ P ∈ JoinSame, restrictEar P ∈ QSame := by
      intro P hP
      obtain ⟨hPNS, huveq⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPAll, hnone_ne⟩ := Finset.mem_filter.mp hPNS
      obtain ⟨_, hBP, hcardP, hpredP⟩ := Finset.mem_filter.mp hPAll
      obtain ⟨hGQ, _⟩ := (isBichromaticTrianglePartition_attachEar_iff huv P).mp hBP
      obtain ⟨ht, hPEq⟩ := eq_extendEarJoin_of_part_none_ne hnone_ne
      have hcardQ : (restrictEar P).parts.card = k := by
        have hc := extendEarJoin_parts_card (restrictEar P) _ ht
        rw [← hPEq, hcardP] at hc
        exact hc.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGQ, hcardQ, hpredP,
        (restrictEar_part_eq_iff P u v).mpr huveq⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ Q ∈ QSame, (JoinSame.filter fun P ↦ restrictEar P = Q).card = k - 1 := by
      intro Q hQ
      obtain ⟨_, hGQ, hcardQ, hpredQ, huveqQ⟩ := Finset.mem_filter.mp hQ
      have hu_mem : Q.part u ∈ Q.parts := Q.part_mem.mpr (Finset.mem_univ u)
      have hcard_erase : (Q.parts.erase (Q.part u)).card = k - 1 := by
        rw [Finset.card_erase_of_mem hu_mem, hcardQ]
      rw [← hcard_erase]
      symm
      refine Finset.card_bij (fun t ht ↦ extendEarJoin Q t (Finset.mem_of_mem_erase ht)) ?_ ?_ ?_
      · intro t ht
        have htne : t ≠ Q.part u := (Finset.mem_erase.mp ht).1
        have htQ : t ∈ Q.parts := Finset.mem_of_mem_erase ht
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_, extendEarJoin_parts_card Q t htQ ▸ hcardQ,
            by rwa [restrictEar_extendEarJoin]⟩,
          extendEarJoin_part_none_ne_singleton Q t htQ⟩, ?_⟩,
          restrictEar_extendEarJoin Q t htQ⟩
        · rw [isBichromaticTrianglePartition_attachEar_iff huv, restrictEar_extendEarJoin]
          refine ⟨hGQ, isBichromaticTriple_iff.mpr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
          · rw [← restrictEar_part_eq_iff, restrictEar_extendEarJoin]; exact huveqQ
          · intro h
            exact htne ((extendEarJoin_part_none_eq_some_iff Q t htQ u).mp h.symm).symm
        · rw [← restrictEar_part_eq_iff, restrictEar_extendEarJoin]; exact huveqQ
      · intro t₁ ht₁ t₂ ht₂ heq
        exact extendEarJoin_inj_part Q (Finset.mem_of_mem_erase ht₁)
          (Finset.mem_of_mem_erase ht₂) heq
      · intro P hP
        obtain ⟨hPJS, rfl⟩ := Finset.mem_filter.mp hP
        obtain ⟨hPNS, huveqP⟩ := Finset.mem_filter.mp hPJS
        obtain ⟨hPAll, hnone_ne⟩ := Finset.mem_filter.mp hPNS
        obtain ⟨_, hBP, _, _⟩ := Finset.mem_filter.mp hPAll
        obtain ⟨_, htri⟩ := (isBichromaticTrianglePartition_attachEar_iff huv P).mp hBP
        obtain ⟨ht, hPEq⟩ := eq_extendEarJoin_of_part_none_ne hnone_ne
        have ht_ne_u : pullEarPart (P.part none) ≠ (restrictEar P).part u := by
          intro hEq
          have hp_eq : P.part none = P.part (some u) := by
            rw [hPEq]
            exact (extendEarJoin_part_none_eq_some_iff (restrictEar P) _ ht u).mpr hEq.symm
          rcases isBichromaticTriple_iff.mp htri with ⟨_, hne⟩ | ⟨_, hne⟩ | ⟨_, hne⟩
          · exact hne (hp_eq.trans huveqP)
          · exact hne hp_eq
          · exact hne hp_eq.symm
        exact ⟨pullEarPart (P.part none), Finset.mem_erase.mpr ⟨ht_ne_u, ht⟩, hPEq.symm⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  change All.card = _
  rw [hsplit, hJoinDiff, hJoinSame, hSing]

/-- Unfiltered ear-attachment recurrence for `bichromaticPartitionCount`. -/
theorem bichromaticPartitionCount_attachEar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v)
    [DecidablePred (IsBichromaticTrianglePartition G)] {k : ℕ} (hk : 1 ≤ k) :
    bichromaticPartitionCount (attachEar G u v) k =
      2 * #{Q : Finpartition (Finset.univ : Finset V) |
            IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧ Q.part u ≠ Q.part v} +
      (k - 1) * #{Q : Finpartition (Finset.univ : Finset V) |
            IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k ∧ Q.part u = Q.part v} +
      #{Q : Finpartition (Finset.univ : Finset V) |
            IsBichromaticTrianglePartition G Q ∧ Q.parts.card = k - 1 ∧ Q.part u = Q.part v} := by
  let _ : DecidablePred (IsBichromaticTrianglePartition (attachEar G u v)) := Classical.decPred _
  rw [bichromaticPartitionCount_eq_filter_card]
  have h := card_bichromaticPartitions_attachEar_filter G huv (fun _ ↦ True) hk
  simpa only [and_true, true_and] using h

end EarAttachment

end Papers.arxiv_2512_07120
