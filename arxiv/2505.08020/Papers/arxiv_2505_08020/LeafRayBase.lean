module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Daniel W. Cranston, Jan van den Heuvel, Ross J. Kang, "Reconfiguration of List Colourings",
   arXiv:2505.08020, https://arxiv.org/abs/2505.08020. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Kempe.RubinBlock
public import Papers.arxiv_2505_08020.ClawPaw

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card

/-!
# Leaf-Ray Structural Helpers and Subdivided Claw/Paw Reductions (`LeafRayBase`)

Shared structural helpers for graphs whose endblocks are all `K_2`, together with the subdivided
claw and paw reduction steps (Subcases A0, A1, B0, B1 of the all-`K_2`-endblocks reduction in
lines 1356-1402 of `arXiv-version.tex`), under standard Lean
axioms only.

## Main declarations

- `leafRay_exists_deg_one_of_all_endblocks_K2`, `leafRay_exists_leaf_ray_from_deg_one`,
  `leafRay_adj_mem_support`, `leafRay_exists_long_leaf_ray_of_compl_deg_le_two`: structural
  existence of leaf-rays and long rays in graphs with all `K_2` endblocks.
- `leafRay_reduce_subdiv_univ_or_long`: handles the full subdivided claw/paw case and the
  length-`≥ 2` leaf-ray inductive reduction (`≤ 10 * |V|^2`).

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`,
Section `\label{general-sec}`, lines 1356-1380).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section BasicHelpers

variable {V α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ := List.length_pos_of_ne_nil h₁
  have hp₂ := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

/-- Pick an element of `S` outside `T` whenever `T.card < S.card`. -/
theorem leafRay_exists_mem_notMem_finset {S T : Finset α} (h : T.card < S.card) :
    ∃ x ∈ S, x ∉ T := by
  classical
  by_contra hno
  push Not at hno
  exact absurd (Finset.card_le_card fun _ hx ↦ hno _ hx) (by omega)

/-- Under a `+1`-list with no `+2`-list vertex, every list has exact size `deg(u) + 1`. -/
theorem leafRay_card_list_eq_deg_add_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (h2 : ∀ u : V, ¬ IsPlusListAt G L 2 u)
    (u : V) : (L u).card = G.degree u + 1 := by
  have h1 := hplus u
  have h2u := h2 u
  rw [isPlusListAt_iff] at h1 h2u
  omega

/-- Restricting a `+1`-list assignment to an induced subgraph preserves the `+1`-list property. -/
theorem leafRay_isPlusList_listRestrict [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] :
    IsPlusList (G.induce U) (listRestrict G L a U) 1 :=
  fun v ↦ isPlusListAt_listRestrict a U (hplus v.1)

/-- Restricted lists agree when two colourings agree outside `U`. -/
theorem leafRay_listRestrict_eq_of_eq_compl [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {a b : G.Coloring α} {U : Set V}
    (hagree : ∀ z : V, z ∉ U → a z = b z) :
    listRestrict G L a U = listRestrict G L b U := by
  funext v; ext c; simp only [mem_listRestrict_iff]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun w hvw hw ↦ hagree w hw ▸ h w hvw hw⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun w hvw hw ↦ (hagree w hw).symm ▸ h w hvw hw⟩⟩

/-- Overriding `a` on `U` by `b.induce U` recovers `b` when `a` and `b` agree outside `U`. -/
theorem leafRay_overrideColoring_induce_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {a b : G.Coloring α} {U : Set V}
    (hc : (b.induce U).RespectsList (listRestrict G L a U))
    (hagree : ∀ z : V, z ∉ U → a z = b z) :
    overrideColoring a U (b.induce U) hc = b := by
  classical
  ext v
  by_cases hv : v ∈ U
  · rw [overrideColoring_apply_mem a (b.induce U) hc hv]; rfl
  · rw [overrideColoring_apply_notMem a (b.induce U) hc hv, hagree v hv]

/-- Degree decomposition of `v ∈ U` into neighbours inside `U` and outside `U`. -/
theorem leafRay_degree_eq_induce_add_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] [DecidablePred (· ∈ U)] (v : U) :
    G.degree v.1 = (G.induce U).degree v + ((G.neighborFinset v.1).filter (· ∉ U)).card := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce U).card_neighborFinset_eq_degree]
  have hp := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v.1) (· ∈ U)
  have hin : ((G.neighborFinset v.1).filter (· ∈ U)).card =
      ((G.induce U).neighborFinset v).card :=
    Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun x hx ↦ (mem_neighborFinset _ _ _).mpr
        ((G.mem_neighborFinset v.1 x).mp (Finset.mem_filter.mp hx).1))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun ⟨x, hxU⟩ hx ↦
      ⟨x, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 x).mpr
        ((mem_neighborFinset (G.induce U) v ⟨x, hxU⟩).mp hx), hxU⟩, rfl⟩
  omega

private lemma isPlusListAt_listRestrict_plusTwo_of_drop [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj]
    {v : U} (hv1 : IsPlusListAt G L 1 v.1) {u : V} (hvu : G.Adj v.1 u) (huU : u ∉ U)
    (hdrop : a u ∈ L v.1 → ∃ u' : V, u' ≠ u ∧ G.Adj v.1 u' ∧ u' ∉ U ∧ a u' = a u) :
    IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v := by
  classical
  rw [isPlusListAt_iff] at hv1 ⊢
  let out := (G.neighborFinset v.1).filter (· ∉ U)
  have hu_out : u ∈ out := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 u).mpr hvu, huU⟩
  have hdeg := leafRay_degree_eq_induce_add_outside (G := G) U v
  have hsub : L v.1 \ (out.erase u).image a ⊆ listRestrict G L a U v := fun c hc ↦ by
    obtain ⟨hcL, hcnot⟩ := Finset.mem_sdiff.mp hc
    refine mem_listRestrict_iff.mpr ⟨hcL, fun z hvz hzU hcz ↦ hcnot <| Finset.mem_image.mpr ?_⟩
    by_cases hzu : z = u
    · obtain ⟨u', hne', hvu', hu'U, heq'⟩ := hdrop (hzu ▸ hcz ▸ hcL)
      exact ⟨u', Finset.mem_erase.mpr ⟨hne', Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset v.1 u').mpr hvu', hu'U⟩⟩, heq'.trans (hzu ▸ hcz)⟩
    · exact ⟨z, Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset v.1 z).mpr hvz, hzU⟩⟩, hcz⟩
  have h1 := Finset.card_sdiff_add_card_inter (L v.1) ((out.erase u).image a)
  have h1' : (L v.1 ∩ (out.erase u).image a).card ≤ out.card - 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_image_le.trans_eq (Finset.card_erase_of_mem hu_out))
  have h3 := Finset.card_le_card hsub
  have hp := Finset.card_pos.mpr ⟨u, hu_out⟩
  change _ = _ + out.card at hdeg
  omega

/-- A vertex `v ∈ U` gains a `+2`-list in `listRestrict G L a U` if an outside neighbour has a
colour not in `L v`. -/
theorem leafRay_isPlusListAt_listRestrict_plusTwo_of_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α) (U : Set V) [Fintype U]
    [DecidableRel (G.induce U).Adj] {v : U} (hv1 : IsPlusListAt G L 1 v.1) {u : V}
    (hvu : G.Adj v.1 u) (huU : u ∉ U) (hnot : a u ∉ L v.1) :
    IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v :=
  isPlusListAt_listRestrict_plusTwo_of_drop a U hv1 hvu huU fun h ↦ absurd h hnot

/-- A vertex `v ∈ U` gains a `+2`-list in `listRestrict G L a U` if two distinct outside
neighbours receive the same colour. -/
theorem leafRay_isPlusListAt_listRestrict_plusTwo_of_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α) (U : Set V) [Fintype U]
    [DecidableRel (G.induce U).Adj] {v : U} (hv1 : IsPlusListAt G L 1 v.1) {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (hvu₁ : G.Adj v.1 u₁) (hvu₂ : G.Adj v.1 u₂) (hu₁U : u₁ ∉ U) (hu₂U : u₂ ∉ U)
    (heq : a u₁ = a u₂) : IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v :=
  isPlusListAt_listRestrict_plusTwo_of_drop a U hv1 hvu₁ hu₁U
    fun _ ↦ ⟨u₂, hne.symm, hvu₂, hu₂U, heq.symm⟩

/-- Any walk from outside `T` into `T` crosses a boundary edge of `T`. -/
theorem leafRay_walk_exists_boundary_edge {G : SimpleGraph V} {T : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∉ T) (hb : b ∈ T) :
    ∃ u v : V, u ∈ p.support ∧ v ∈ p.support ∧ u ∉ T ∧ v ∈ T ∧ G.Adj u v := by
  induction p with
  | nil => exact absurd hb ha
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ T
    · exact ⟨x, y, Walk.start_mem_support _,
        List.mem_cons_of_mem _ (Walk.start_mem_support _), ha, hy, hxy⟩
    · obtain ⟨u, v, hu, hv, huT, hvT, huv⟩ := ih hy hb
      exact ⟨u, v, List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, huT, hvT, huv⟩

/-- Deleting a subset `T` whose only outside neighbour is a single vertex `b ∉ T` preserves
connectedness. -/
theorem leafRay_connected_induce_compl_of_unique_boundary {G : SimpleGraph V}
    (hconn : G.Connected) {T : Set V} {b : V} (hb : b ∉ T)
    (hbdry : ∀ u ∈ T, ∀ z ∉ T, G.Adj u z → z = b) :
    (G.induce (Tᶜ : Set V)).Connected := by
  classical
  refine Connected.mk (nonempty := ⟨⟨b, hb⟩⟩) fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_
  obtain ⟨w⟩ := hconn x y
  let p := w.toPath
  have havoid : ∀ u ∈ p.1.support, u ∈ (Tᶜ : Set V) := fun u hu huT ↦ by
    let p₁ := p.1.takeUntil u hu
    let p₂ := p.1.dropUntil u hu
    obtain ⟨v₁, w₁, hv₁, _, hv₁T, hw₁T, hvw₁⟩ := leafRay_walk_exists_boundary_edge p₁ hx huT
    obtain ⟨v₂, w₂, hv₂, _, hv₂T, hw₂T, hvw₂⟩ :=
      leafRay_walk_exists_boundary_edge p₂.reverse hy huT
    have hb₁ : b ∈ p₁.support := (hbdry w₁ hw₁T v₁ hv₁T hvw₁.symm) ▸ hv₁
    have hb₂ : b ∈ p₂.support := (hbdry w₂ hw₂T v₂ hv₂T hvw₂.symm) ▸
      (by simpa [Walk.support_reverse] using hv₂)
    have hbu : b ≠ u := fun h ↦ hb (h ▸ huT)
    have hdrop : p₁.support.dropLast ++ [u] = p₁.support := by
      simpa only [Walk.getLast_support] using List.dropLast_append_getLast (Walk.support_ne_nil p₁)
    have hp₂_cons : u :: p₂.support.tail = p₂.support := by
      simpa only [Walk.head_support] using List.cons_head_tail (Walk.support_ne_nil p₂)
    have hspec : p.1.support = p₁.support.dropLast ++ p₂.support := by
      have hsup := congrArg Walk.support (p.1.take_spec hu)
      rw [Walk.support_append] at hsup
      calc p.1.support = p₁.support ++ p₂.support.tail := hsup.symm
        _ = (p₁.support.dropLast ++ [u]) ++ p₂.support.tail := by rw [hdrop]
        _ = p₁.support.dropLast ++ p₂.support := by
          rw [List.append_assoc, List.singleton_append, hp₂_cons]
    have hb_drop : b ∈ p₁.support.dropLast := by
      rw [← hdrop, List.mem_append, List.mem_singleton] at hb₁
      exact hb₁.resolve_right hbu
    have hnd := p.2.support_nodup
    rw [hspec, List.nodup_append] at hnd
    exact hnd.2.2 b hb_drop b hb₂ rfl
  exact ⟨p.1.induce (Tᶜ : Set V) havoid⟩

private lemma walk_snd_mem_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.snd ∈ p.support :=
  Walk.getVert_mem_support p 1

private lemma walk_penultimate_mem_support {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    p.penultimate ∈ p.support :=
  Walk.getVert_mem_support p (p.length - 1)

/-- Length preservation for `Walk.induce`. -/
theorem leafRay_walk_induce_length {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ u ∈ p.support, u ∈ S),
      (p.induce S hp).length = p.length
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ q, _ => by
    change (q.induce S _).length + 1 = q.length + 1
    rw [leafRay_walk_induce_length S q _]

/-- Support mapping for `Walk.induce`. -/
theorem leafRay_walk_induce_support_map {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ u ∈ p.support, u ∈ S),
      (p.induce S hp).support.map Subtype.val = p.support
  | _, _, Walk.nil, _ => rfl
  | _, _, Walk.cons _ q, _ => by
    change _ :: (q.induce S _).support.map Subtype.val = _ :: q.support
    rw [leafRay_walk_induce_support_map S q _]

/-- Lifting membership in the support of a mapped induced walk back into the subtype support. -/
theorem leafRay_mem_support_map_induce {G : SimpleGraph V} {S : Set V} {a b : S}
    {p : (G.induce S).Walk a b} {x : V}
    (hx : x ∈ (p.map (Embedding.induce S).toHom).support) :
    ∃ hxS : x ∈ S, (⟨x, hxS⟩ : S) ∈ p.support := by
  induction p with
  | @nil a =>
    have hxa : x = a.1 := List.mem_singleton.mp (by simpa using hx)
    refine ⟨hxa ▸ a.2, ?_⟩
    have : (⟨x, hxa ▸ a.2⟩ : S) = a := Subtype.ext hxa
    rw [this]
    exact Walk.start_mem_support Walk.nil
  | @cons u v w huv q ih =>
    rcases List.mem_cons.mp hx with rfl | hq
    · exact ⟨u.2, Walk.start_mem_support _⟩
    · obtain ⟨hxS, hmem⟩ := ih hq
      exact ⟨hxS, List.mem_cons_of_mem _ hmem⟩

private lemma path_internal_exists_two_adj_mem_support {G : SimpleGraph V} {a b u : V}
    {P : G.Walk a b} (hP : P.IsPath) (hu : u ∈ P.support) (hua : u ≠ a) (hub : u ≠ b) :
    ∃ p₁ p₂ : V, p₁ ∈ P.support ∧ p₂ ∈ P.support ∧ p₁ ≠ p₂ ∧ G.Adj u p₁ ∧ G.Adj u p₂ := by
  induction P with
  | nil => exact absurd (List.mem_singleton.mp hu) hua
  | @cons x y z hxy Q ih =>
    rcases List.mem_cons.mp hu with rfl | huQ
    · exact absurd rfl hua
    · by_cases huy : u = y
      · subst huy
        cases Q with
        | nil => exact absurd rfl hub
        | @cons _ w _ hyw R =>
          have hxw : x ≠ w := fun h ↦ by
            have hw_in : w ∈ (Walk.cons hyw R).support :=
              List.mem_cons_of_mem _ (Walk.start_mem_support R)
            exact ((Walk.cons_isPath_iff hxy _).mp hP).2 (h ▸ hw_in)
          exact ⟨x, w, List.mem_cons_self,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (Walk.start_mem_support R)),
            hxw, hxy.symm, hyw⟩
      · obtain ⟨p₁, p₂, hp₁, hp₂, hne, ha₁, ha₂⟩ := ih hP.of_cons huQ huy hub
        exact ⟨p₁, p₂, List.mem_cons_of_mem _ hp₁, List.mem_cons_of_mem _ hp₂, hne, ha₁, ha₂⟩

end BasicHelpers

section LeafRayStructure

variable {V : Type*}

/-- A degree-`1` vertex has a unique neighbour. -/
theorem leafRay_adj_eq_of_deg_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (hd : G.degree u = 1) (huv : G.Adj u v) (huw : G.Adj u w) : w = v := by
  have hcard : (G.neighborFinset u).card = 1 := by rw [G.card_neighborFinset_eq_degree, hd]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have h1 : v = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset u v).mpr huv)
  have h2 : w = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset u w).mpr huw)
  exact h2.trans h1.symm

/-- Any neighbour of a degree-`2` vertex equals one of two given distinct neighbours. -/
theorem leafRay_adj_eq_or_of_deg_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v₁ v₂ w : V} (hd : G.degree u = 2) (h1 : G.Adj u v₁) (h2 : G.Adj u v₂) (hne : v₁ ≠ v₂)
    (huw : G.Adj u w) : w = v₁ ∨ w = v₂ := by
  classical
  have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset u := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact (G.mem_neighborFinset u _).mpr ‹_›
  have hcard : ({v₁, v₂} : Finset V).card = (G.neighborFinset u).card := by
    rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hd]
  have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  simpa using (heq ▸ (G.mem_neighborFinset u w).mpr huw : w ∈ ({v₁, v₂} : Finset V))

/-- A connected graph with cut-vertices whose endblocks are all `K_2` has a degree-`1` vertex. -/
theorem leafRay_exists_deg_one_of_all_endblocks_K2 [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcut : ∃ c : V, G.IsCutVertex c)
    (hallK2 : ∀ B : Set V, G.IsBlock B → (∃! c : V, c ∈ B ∧ G.IsCutVertex c) →
      ∃ u v : V, u ≠ v ∧ B = {u, v}) :
    ∃ z : V, G.degree z = 1 := by
  obtain ⟨B, -, -, hB, -, huniq, -⟩ := exists_two_endblocks_of_exists_isCutVertex hconn hcut
  obtain ⟨c, ⟨hcB, hccut⟩, hcuniq⟩ := huniq
  obtain ⟨u, v, huv, rfl⟩ := hallK2 B hB ⟨c, ⟨hcB, hccut⟩, hcuniq⟩
  have hpair : ∃ z : V, z ∈ ({u, v} : Set V) ∧ z ≠ c ∧ ({u, v} : Set V) = {c, z} := by
    rcases hcB with rfl | rfl
    · exact ⟨v, Or.inr rfl, huv.symm, rfl⟩
    · exact ⟨u, Or.inl rfl, huv, Set.pair_comm u c⟩
  obtain ⟨z, hzB, hzc, hBeq⟩ := hpair
  have hz_not_cut : ¬ G.IsCutVertex z := fun hzc' ↦ hzc (hcuniq z ⟨hzB, hzc'⟩)
  have hzc_adj : G.Adj z c := by
    obtain ⟨w, hwB, hzw⟩ := hB.exists_adj_of_mem_of_ne hzB hcB hzc
    rw [hBeq] at hwB
    exact hwB.elim (fun h ↦ h ▸ hzw) (fun h ↦ absurd h hzw.ne')
  refine ⟨z, ?_⟩
  rw [← G.card_neighborFinset_eq_degree]
  have hne : G.neighborFinset z = {c} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun hzw ↦ ?_, fun h ↦ h ▸ hzc_adj⟩
    have hwB := forall_adj_mem_isBlock_of_not_isCutVertex hB hzB hz_not_cut hzw
    rw [hBeq] at hwB
    exact hwB.resolve_right hzw.ne.symm
  rw [hne, Finset.card_singleton]

private lemma two_le_degree_of_internal_path [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b u : V} {P : G.Walk a b} (hP : P.IsPath) (hu : u ∈ P.support) (hua : u ≠ a)
    (hub : u ≠ b) : 2 ≤ G.degree u := by
  classical
  obtain ⟨p₁, p₂, -, -, hne, ha₁, ha₂⟩ := path_internal_exists_two_adj_mem_support hP hu hua hub
  have hsub : ({p₁, p₂} : Finset V) ⊆ G.neighborFinset u := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact (G.mem_neighborFinset u _).mpr ‹_›
  have hc := Finset.card_le_card hsub
  rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree] at hc
  exact hc

private lemma exists_prefix_first_deg_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : V} (hd : 3 ≤ G.degree d) :
    ∀ {c : V} (W : G.Walk c d), W.IsPath →
      ∃ (v : V) (S : G.Walk c v), S.IsPath ∧ (∀ x ∈ S.support, x ∈ W.support) ∧
        3 ≤ G.degree v ∧ ∀ u ∈ S.support, u ≠ v → G.degree u ≤ 2
  | p, Walk.nil, _ =>
    ⟨p, Walk.nil, Walk.IsPath.nil, fun _ h ↦ h, hd,
      fun u hu hup ↦ absurd (List.mem_singleton.mp hu) hup⟩
  | p, Walk.cons hpq W', hW => by
    by_cases hp3 : 3 ≤ G.degree p
    · exact ⟨p, Walk.nil, Walk.IsPath.nil, fun x hx ↦ by
        rw [List.mem_singleton.mp hx]; exact Walk.start_mem_support _, hp3,
        fun u hu hup ↦ absurd (List.mem_singleton.mp hu) hup⟩
    · obtain ⟨v, S, hS, hSsub, hvdeg, hSle⟩ := exists_prefix_first_deg_three hd W' hW.of_cons
      have hpS : p ∉ S.support := fun hp ↦
        ((Walk.cons_isPath_iff hpq W').mp hW).2 (hSsub p hp)
      refine ⟨v, Walk.cons hpq S, (Walk.cons_isPath_iff hpq S).mpr ⟨hS, hpS⟩, ?_, hvdeg, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hxp | hxS
        · rw [hxp]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hSsub x hxS)
      · intro u hu huv
        rcases List.mem_cons.mp hu with hup | huS
        · rw [hup]; omega
        · exact hSle u huS huv

/-- From any degree-`1` vertex `z` in a connected graph with a vertex of degree `≥ 3`, there is a
maximal degree-`2` leaf-ray `P` from some `v` (`deg(v) ≥ 3`) to `z`. -/
theorem leafRay_exists_leaf_ray_from_deg_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {z v₀ : V} (hz : G.degree z = 1) (hv₀ : 3 ≤ G.degree v₀) :
    ∃ (v : V) (P : G.Walk v z), P.IsPath ∧ 1 ≤ P.length ∧ 3 ≤ G.degree v ∧
      ∀ u ∈ P.support, u ≠ v → u ≠ z → G.degree u = 2 := by
  classical
  obtain ⟨w⟩ := hconn z v₀
  obtain ⟨v, R, hR, -, hvdeg, hRle⟩ :=
    exists_prefix_first_deg_three hv₀ w.toPath.1 w.toPath.2
  have hzv : z ≠ v := fun h ↦ by subst h; omega
  have hRlen : 1 ≤ R.length := Walk.not_nil_iff_lt_length.mp fun hn ↦ hzv hn.eq
  refine ⟨v, R.reverse, hR.reverse, by simpa using hRlen, hvdeg, fun u hu huv huz ↦ ?_⟩
  have huR : u ∈ R.support := by simpa [Walk.support_reverse] using hu
  have hge := two_le_degree_of_internal_path hR huR huz huv
  have hle := hRle u huR huv
  omega

/-- Every neighbour of a non-root vertex on a leaf-ray lies on the ray, and `P.snd` is the unique
neighbour of `v` on the ray. -/
theorem leafRay_adj_mem_support [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v z : V} {P : G.Walk v z} (hP : P.IsPath) (hPlen : 1 ≤ P.length) (hz : G.degree z = 1)
    (hPint : ∀ u ∈ P.support, u ≠ v → u ≠ z → G.degree u = 2) :
    (∀ u ∈ P.support, u ≠ v → ∀ w : V, G.Adj u w → w ∈ P.support) ∧
    (∀ w ∈ P.support, G.Adj v w → w = P.snd) := by
  classical
  cases P with
  | nil => simp at hPlen
  | @cons _ y _ hvy Q =>
    have hQ : Q.IsPath := hP.of_cons
    have hvQ : v ∉ Q.support := ((Walk.cons_isPath_iff hvy Q).mp hP).2
    have h1 : ∀ u ∈ (Walk.cons hvy Q).support, u ≠ v → ∀ w : V, G.Adj u w →
        w ∈ (Walk.cons hvy Q).support := fun u hu huv w huw ↦ by
      by_cases huz : u = z
      · subst huz
        have hpen := (Walk.cons hvy Q).adj_penultimate (by simp)
        exact (leafRay_adj_eq_of_deg_one hz hpen.symm huw) ▸ walk_penultimate_mem_support _
      · obtain ⟨p₁, p₂, hp₁, hp₂, hne, ha₁, ha₂⟩ :=
          path_internal_exists_two_adj_mem_support hP hu huv huz
        rcases leafRay_adj_eq_or_of_deg_two (hPint u hu huv huz) ha₁ ha₂ hne huw with rfl | rfl
        exacts [hp₁, hp₂]
    have h2 : ∀ w ∈ (Walk.cons hvy Q).support, G.Adj v w → w = y := fun w hw hvw ↦ by
      have hwQ : w ∈ Q.support := (List.mem_cons.mp hw).resolve_left hvw.ne.symm
      by_contra hwy
      by_cases hwz : w = z
      · subst hwz
        cases Q with
        | nil => exact hwy rfl
        | @cons _ b _ hyb R =>
          have hpen := (Walk.cons hyb R).adj_penultimate (by simp)
          have hveq := leafRay_adj_eq_of_deg_one hz hpen.symm hvw.symm
          exact hvQ (hveq ▸ walk_penultimate_mem_support (Walk.cons hyb R))
      · obtain ⟨p₁, p₂, hp₁, hp₂, hne, ha₁, ha₂⟩ :=
          path_internal_exists_two_adj_mem_support hQ hwQ hwy hwz
        rcases leafRay_adj_eq_or_of_deg_two (hPint w hw hvw.ne.symm hwz) ha₁ ha₂ hne hvw.symm with
          rfl | rfl
        exacts [hvQ hp₁, hvQ hp₂]
    exact ⟨h1, by simpa [Walk.snd] using h2⟩

private lemma not_isCutVertex_of_two_regular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (h2 : ∀ u : V, G.degree u = 2) (c : V) : ¬ G.IsCutVertex c := by
  classical
  intro hcut
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
  obtain ⟨s₁, s₂, hs₁c, hs₂c, -, hsep⟩ := hcut
  let comp : ∀ s : V, s ≠ c → Set V := fun s hs ↦
    {u : V | ∃ hu : u ≠ c, (G.induce ({c}ᶜ : Set V)).Reachable ⟨s, hs⟩ ⟨u, hu⟩}
  have hbdry : ∀ (s : V) (hs : s ≠ c), ∀ u ∈ comp s hs, ∀ z ∉ comp s hs, G.Adj u z → z = c :=
    fun s hs u ⟨hu, hr⟩ z hz huz ↦ by_contra fun hzc ↦
      hz ⟨hzc, hr.trans (Adj.reachable (show (G.induce ({c}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨z, hzc⟩ from
        huz))⟩
  let C : Set V := comp s₁ hs₁c
  have hs₁C : s₁ ∈ C := ⟨hs₁c, Reachable.refl _⟩
  have hs₂C : s₂ ∉ C := fun ⟨_, ⟨w⟩⟩ ↦ by
    obtain ⟨hc_in, _⟩ := leafRay_mem_support_map_induce
      (hsep (w.map (Embedding.induce ({c}ᶜ : Set V)).toHom))
    exact hc_in rfl
  have hcC : c ∉ C := fun ⟨h, _⟩ ↦ h rfl
  have hex_in : ∃ u ∈ C, G.Adj c u := by
    obtain ⟨w⟩ := hconn c s₁
    obtain ⟨u, v, _, _, huC, hvC, huv⟩ := leafRay_walk_exists_boundary_edge w hcC hs₁C
    exact ⟨v, hvC, hbdry s₁ hs₁c v hvC u huC huv.symm ▸ huv⟩
  have hex_out : ∃ v ∉ C, G.Adj c v := by
    let D : Set V := comp s₂ hs₂c
    have hDC : ∀ u ∈ D, u ∉ C := fun u ⟨_, hru⟩ ⟨_, hru'⟩ ↦ hs₂C ⟨hs₂c, hru'.trans hru.symm⟩
    obtain ⟨w'⟩ := hconn c s₂
    obtain ⟨x, y, _, _, hxD, hyD, hxy⟩ :=
      leafRay_walk_exists_boundary_edge (T := D) w' (fun ⟨h, _⟩ ↦ h rfl) ⟨hs₂c, Reachable.refl _⟩
    exact ⟨y, hDC y hyD, hbdry s₂ hs₂c y hyD x hxD hxy.symm ▸ hxy⟩
  obtain ⟨u₀, hu₀C, hcu₀⟩ := hex_in
  obtain ⟨v₀, hv₀C, hcv₀⟩ := hex_out
  have huniq_c : ∀ u ∈ C, G.Adj c u → u = u₀ := fun u hu hcu ↦
    (leafRay_adj_eq_or_of_deg_two (h2 c) hcu₀ hcv₀ (fun h ↦ hv₀C (h ▸ hu₀C)) hcu).resolve_right
      fun h ↦ hv₀C (h ▸ hu)
  have hdeg_u₀ : (G.induce C).degree ⟨u₀, hu₀C⟩ = 1 := by
    have hd := leafRay_degree_eq_induce_add_outside (G := G) C ⟨u₀, hu₀C⟩
    have hout : (G.neighborFinset u₀).filter (· ∉ C) = {c} := by
      ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ hbdry s₁ hs₁c u₀ hu₀C z h2 h1, fun h ↦ h ▸ ⟨hcu₀.symm, hcC⟩⟩
    rw [hout, Finset.card_singleton, h2 u₀] at hd; omega
  have hdeg_other : ∀ x : C, x ≠ ⟨u₀, hu₀C⟩ → (G.induce C).degree x = 2 := fun x hx ↦ by
    have hd := leafRay_degree_eq_induce_add_outside (G := G) C x
    have hout : (G.neighborFinset x.1).filter (· ∉ C) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z hz hzC
      have hzc := hbdry s₁ hs₁c x.1 x.2 z hzC ((G.mem_neighborFinset x.1 z).mp hz)
      exact hx (Subtype.ext (huniq_c x.1 x.2 (hzc ▸ (G.mem_neighborFinset x.1 z).mp hz).symm))
    rw [hout, Finset.card_empty, h2 x.1] at hd; omega
  have hsum := (G.induce C).sum_degrees_eq_twice_card_edges
  have hsplit := Finset.add_sum_erase Finset.univ (fun x : C ↦ (G.induce C).degree x)
    (Finset.mem_univ (⟨u₀, hu₀C⟩ : C))
  have heven_rest : Even (∑ x ∈ Finset.univ.erase (⟨u₀, hu₀C⟩ : C), (G.induce C).degree x) :=
    Finset.even_sum _ fun x hx ↦ by rw [hdeg_other x (Finset.mem_erase.mp hx).1]; exact even_two
  rw [hdeg_u₀] at hsplit
  have hodd : ¬ Even (∑ x : C, (G.induce C).degree x) := by
    rw [← hsplit]; exact Nat.not_even_iff_odd.mpr (Even.one_add heven_rest)
  exact hodd (hsum ▸ even_two_mul _)

/-- If deleting a degree-`1` leaf `y` adjacent to `v` leaves maximum degree `≤ 2` in a graph with
`≥ 5` vertices whose endblocks are all `K_2`, then `G` contains a degree-`2` leaf-ray from `v` of
length `≥ 2` whose other two neighbours of `v` are non-adjacent. -/
theorem leafRay_exists_long_leaf_ray_of_compl_deg_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected)
    (hallK2 : ∀ B : Set V, G.IsBlock B → (∃! c : V, c ∈ B ∧ G.IsCutVertex c) →
      ∃ u v : V, u ≠ v ∧ B = {u, v})
    {v w x y : V} (hy_deg : G.degree y = 1) (hvy : G.Adj v y)
    (hvw : G.Adj v w) (hvx : G.Adj v x) (hwx_ne : w ≠ x) (hwy : w ≠ y) (hxy : x ≠ y)
    (hcard : 5 ≤ Fintype.card V)
    [Fintype (({y}ᶜ : Set V))] [DecidableRel (G.induce ({y}ᶜ : Set V)).Adj]
    (hdegS_in : ∀ u : ({y}ᶜ : Set V), (G.induce ({y}ᶜ : Set V)).degree u ≤ 2) :
    ∃ (z' : V) (P' : G.Walk v z') (w₁ w₂ : V),
      P'.IsPath ∧ 2 ≤ P'.length ∧ G.degree v = 3 ∧ G.degree z' = 1 ∧
      G.Adj v w₁ ∧ G.Adj v w₂ ∧ w₁ ≠ w₂ ∧ ¬ G.Adj w₁ w₂ ∧
      w₁ ∉ P'.support ∧ w₂ ∉ P'.support ∧
      (∀ u ∈ P'.support, u ≠ v → u ≠ z' → G.degree u = 2) := by
  classical
  let S : Set V := ({y}ᶜ : Set V)
  have hdegS : ∀ u : S, (G.induce S).degree u ≤ 2 := fun u ↦ by convert hdegS_in u
  have hvS : v ∈ S := hvy.ne
  have hwS : w ∈ S := hwy
  have hxS : x ∈ S := hxy
  have hconnS : (G.induce S).Connected :=
    leafRay_connected_induce_compl_of_unique_boundary hconn (b := v) hvS fun u hu z _ huz ↦
      leafRay_adj_eq_of_deg_one hy_deg hvy.symm (Set.mem_singleton_iff.mp hu ▸ huz)
  have hcardS : 4 ≤ Fintype.card S := by
    have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = y)
    have h2 : Fintype.card {u : V // u = y} = 1 := Fintype.card_unique
    have h3 : Fintype.card S = Fintype.card {u : V // ¬ u = y} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  have hdvS_ge : 2 ≤ (G.induce S).degree ⟨v, hvS⟩ := by
    have hsub : ({⟨w, hwS⟩, ⟨x, hxS⟩} : Finset S) ⊆ (G.induce S).neighborFinset ⟨v, hvS⟩ := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr ‹_›
    have hne : (⟨w, hwS⟩ : S) ≠ ⟨x, hxS⟩ := fun h ↦ hwx_ne (congrArg Subtype.val h)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne, (G.induce S).card_neighborFinset_eq_degree] at hc; exact hc
  have hdvS : (G.induce S).degree ⟨v, hvS⟩ = 2 := le_antisymm (hdegS ⟨v, hvS⟩) hdvS_ge
  have hdvG : G.degree v = 3 := by
    have hd := leafRay_degree_eq_induce_add_outside (G := G) S ⟨v, hvS⟩
    have hout : (G.neighborFinset v).filter (· ∉ S) = {y} := by
      ext z; simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, not_not, Finset.mem_filter,
        mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hvy, h⟩⟩
    rw [hout, Finset.card_singleton, hdvS] at hd; omega
  have hdeg_other_eq : ∀ u : S, u.1 ≠ v → G.degree u.1 = (G.induce S).degree u := fun u huv ↦ by
    have hd := leafRay_degree_eq_induce_add_outside (G := G) S u
    have hout : (G.neighborFinset u.1).filter (· ∉ S) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z hz hzS
      have hzy : z = y := not_not.mp hzS
      exact huv (leafRay_adj_eq_of_deg_one hy_deg hvy.symm
        (hzy ▸ (G.mem_neighborFinset u.1 z).mp hz).symm)
    rw [hout, Finset.card_empty] at hd; omega
  have hnot_2reg : ¬ ∀ u : S, (G.induce S).degree u = 2 := by
    intro h2reg
    have hS_nocut : ∀ u : S, ¬ (G.induce S).IsCutVertex u :=
      not_isCutVertex_of_two_regular hconnS h2reg
    have hv_cut : G.IsCutVertex v := by
      rw [isCutVertex_iff_exists_forall_walk_mem_support]
      refine ⟨y, w, hvy.ne', hvw.ne', hconn y w, fun p ↦ ?_⟩
      cases p with
      | nil => exact absurd rfl hwy.symm
      | @cons _ t _ hyt q =>
        exact List.mem_cons_of_mem _ ((leafRay_adj_eq_of_deg_one hy_deg hvy.symm hyt) ▸
          Walk.start_mem_support q)
    have hS_block : G.IsBlock S := by
      rw [isBlock_iff]
      refine ⟨hconnS, hS_nocut, fun C hCconn hCnocut hSC ↦ by_contra fun hne ↦ ?_⟩
      have hyC : y ∈ C := by_contra fun hyC ↦
        hne (Set.Subset.antisymm hSC fun z hz hzy ↦ hyC (hzy ▸ hz))
      have hCuniv : C = Set.univ := by
        ext z; simp only [Set.mem_univ, iff_true]
        exact if hzy : z = y then hzy ▸ hyC else hSC hzy
      subst hCuniv
      apply hCnocut ⟨v, trivial⟩
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv_cut ⊢
      obtain ⟨a, b, hav, hbv, -, hsep⟩ := hv_cut
      refine ⟨⟨a, trivial⟩, ⟨b, trivial⟩, fun h ↦ hav (congrArg Subtype.val h),
        fun h ↦ hbv (congrArg Subtype.val h), hCconn _ _, fun p ↦ ?_⟩
      exact (leafRay_mem_support_map_induce (hsep (p.map (Embedding.induce Set.univ).toHom))).2
    have hS_uniq : ∃! c : V, c ∈ S ∧ G.IsCutVertex c := by
      refine ⟨v, ⟨hvS, hv_cut⟩, fun c ⟨hcS, hccut⟩ ↦ by_contra fun hcv ↦ ?_⟩
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hccut
      obtain ⟨a, b, hac, hbc, -, hsep⟩ := hccut
      have hreach_any : ∀ t : V, t ≠ c → ∃ p : G.Walk t v, c ∉ p.support := fun t htc ↦ by
        by_cases hty : t = y
        · subst hty
          exact ⟨Walk.cons hvy.symm Walk.nil, by simp [htc.symm, hcv]⟩
        · obtain ⟨q, hqc⟩ :=
            (hconnS ⟨t, hty⟩ ⟨v, hvS⟩).exists_walk_notMem_support_of_not_isCutVertex
              (hS_nocut ⟨c, hcS⟩) (fun h ↦ htc (congrArg Subtype.val h))
              (fun h ↦ hcv (congrArg Subtype.val h).symm)
          exact ⟨q.map (Embedding.induce S).toHom, fun hc ↦
            hqc (leafRay_mem_support_map_induce hc).2⟩
      obtain ⟨pa, hpa⟩ := hreach_any a hac
      obtain ⟨pb, hpb⟩ := hreach_any b hbc
      have hmem := hsep (pa.append pb.reverse)
      rw [Walk.support_append] at hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hpa h
      · exact hpb (by simpa [Walk.support_reverse] using List.mem_of_mem_tail h)
    obtain ⟨u₁, u₂, -, hSeq⟩ := hallK2 S hS_block hS_uniq
    have hle2 : Fintype.card S ≤ 2 := by
      let f : Bool → S := fun b ↦ ⟨if b then u₁ else u₂, hSeq ▸ by cases b <;> simp⟩
      exact (Fintype.card_le_of_surjective f fun ⟨z, hz⟩ ↦ by
        rw [hSeq] at hz; rcases hz with rfl | rfl <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]).trans
        (by simp)
    omega
  have hwx_deg2 : (G.induce S).degree ⟨w, hwS⟩ = 2 ∨ (G.induce S).degree ⟨x, hxS⟩ = 2 := by
    by_contra hno; push Not at hno
    have hdeg1 : ∀ (u : V) (huS : u ∈ S), G.Adj v u → (G.induce S).degree ⟨u, huS⟩ ≠ 2 →
        (G.induce S).degree ⟨u, huS⟩ = 1 := fun u huS hvu hne2 ↦ by
      have hge : 1 ≤ (G.induce S).degree ⟨u, huS⟩ := by
        rw [← (G.induce S).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨⟨v, hvS⟩, (mem_neighborFinset _ _ _).mpr hvu.symm⟩
      have hle := hdegS ⟨u, huS⟩; omega
    have hdw1 := hdeg1 w hwS hvw hno.1
    have hdx1 := hdeg1 x hxS hvx hno.2
    have hclosed3 : ∀ t : S, (t = ⟨v, hvS⟩ ∨ t = ⟨w, hwS⟩ ∨ t = ⟨x, hxS⟩) →
        ∀ s : S, (G.induce S).Adj t s → s = ⟨v, hvS⟩ ∨ s = ⟨w, hwS⟩ ∨ s = ⟨x, hxS⟩ := by
      intro t ht s hts
      rcases ht with rfl | rfl | rfl
      · rcases leafRay_adj_eq_or_of_deg_two hdvS
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨w, hwS⟩ from hvw)
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨x, hxS⟩ from hvx)
          (fun h ↦ hwx_ne (congrArg Subtype.val h)) hts with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · exact Or.inl (leafRay_adj_eq_of_deg_one hdw1
          (show (G.induce S).Adj ⟨w, hwS⟩ ⟨v, hvS⟩ from hvw.symm) hts)
      · exact Or.inl (leafRay_adj_eq_of_deg_one hdx1
          (show (G.induce S).Adj ⟨x, hxS⟩ ⟨v, hvS⟩ from hvx.symm) hts)
    have hstep : ∀ {p q : S} (W : (G.induce S).Walk p q),
        (p = ⟨v, hvS⟩ ∨ p = ⟨w, hwS⟩ ∨ p = ⟨x, hxS⟩) →
        q = ⟨v, hvS⟩ ∨ q = ⟨w, hwS⟩ ∨ q = ⟨x, hxS⟩ := fun W hp ↦ by
      induction W with
      | nil => exact hp
      | @cons p₁ p₂ _ h₁₂ _ ih => exact ih (hclosed3 p₁ hp p₂ h₁₂)
    have hle3 : Fintype.card S ≤ 3 := by
      let f : Fin 3 → S := fun
        | ⟨0, _⟩ => ⟨v, hvS⟩ | ⟨1, _⟩ => ⟨w, hwS⟩ | ⟨2, _⟩ => ⟨x, hxS⟩
      exact (Fintype.card_le_of_surjective f fun u ↦ by
        obtain ⟨p⟩ := hconnS ⟨v, hvS⟩ u
        rcases hstep p (Or.inl rfl) with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩).trans (by simp)
    omega
  suffices hstep : ∀ (a b : V) (haS : a ∈ S) (hbS : b ∈ S),
      G.Adj v a → G.Adj v b → a ≠ b → (G.induce S).degree ⟨a, haS⟩ = 2 →
      ∃ (z' : V) (P' : G.Walk v z'), P'.IsPath ∧ 2 ≤ P'.length ∧ G.degree z' = 1 ∧
        b ∉ P'.support ∧ y ∉ P'.support ∧
        (∀ u ∈ P'.support, u ≠ v → u ≠ z' → G.degree u = 2) by
    rcases hwx_deg2 with hdw2 | hdx2
    · obtain ⟨z', P', hP', hlen, hz', hbP, hyP, hint⟩ := hstep w x hwS hxS hvw hvx hwx_ne hdw2
      exact ⟨z', P', x, y, hP', hlen, hdvG, hz', hvx, hvy, hxy,
        fun h ↦ hvx.ne' (leafRay_adj_eq_of_deg_one hy_deg hvy.symm h.symm), hbP, hyP, hint⟩
    · obtain ⟨z', P', hP', hlen, hz', hbP, hyP, hint⟩ := hstep x w hxS hwS hvx hvw hwx_ne.symm hdx2
      exact ⟨z', P', w, y, hP', hlen, hdvG, hz', hvw, hvy, hwy,
        fun h ↦ hvw.ne' (leafRay_adj_eq_of_deg_one hy_deg hvy.symm h.symm), hbP, hyP, hint⟩
  intro a b haS hbS hva hvb hab hda2
  let Sv : Set V := {u : V | u ∈ S ∧ u ≠ v}
  have haSv : a ∈ Sv := ⟨haS, hva.ne'⟩
  have hbSv : b ∈ Sv := ⟨hbS, hvb.ne'⟩
  let D : Set V := {u : V | ∃ hu : u ∈ Sv, (G.induce Sv).Reachable ⟨a, haSv⟩ ⟨u, hu⟩}
  have haD : a ∈ D := ⟨haSv, Reachable.refl _⟩
  have hvD : v ∉ D := fun ⟨⟨_, h⟩, _⟩ ↦ h rfl
  have hyD : y ∉ D := fun ⟨⟨h, _⟩, _⟩ ↦ h rfl
  have hbD : b ∉ D := by
    intro ⟨_, ⟨q₀⟩⟩
    let q := q₀.toPath
    let Cset : Set S := {u : S | u.1 = v ∨ ∃ hu : u.1 ∈ Sv, ⟨u.1, hu⟩ ∈ q.1.support}
    have hpair_le : ∀ (u t₁ t₂ : S), t₁ ≠ t₂ → (G.induce S).Adj u t₁ → (G.induce S).Adj u t₂ →
        t₁ ∈ Cset → t₂ ∈ Cset →
        2 ≤ (((G.induce S).neighborFinset u).filter (· ∈ Cset)).card := by
      intro u t₁ t₂ hne h1 h2 m1 m2
      have hsub : ({t₁, t₂} : Finset S) ⊆ ((G.induce S).neighborFinset u).filter (· ∈ Cset) := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr h1, m1⟩
        · exact Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr h2, m2⟩
      exact (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have hCdeg2 : ∀ u : S, u ∈ Cset →
        2 ≤ (((G.induce S).neighborFinset u).filter (· ∈ Cset)).card := fun u hu ↦ by
      have hqne : ¬ q.1.Nil := fun hn ↦ hab (congrArg Subtype.val hn.eq)
      rcases hu with huv | ⟨huSv, huq⟩
      · have huv' : u = ⟨v, hvS⟩ := Subtype.ext huv; subst huv'
        exact hpair_le ⟨v, hvS⟩ ⟨a, haS⟩ ⟨b, hbS⟩ (fun h ↦ hab (congrArg Subtype.val h))
          hva hvb (Or.inr ⟨haSv, Walk.start_mem_support _⟩) (Or.inr ⟨hbSv, Walk.end_mem_support _⟩)
      · by_cases hua : u.1 = a
        · have hua' : u = ⟨a, haS⟩ := Subtype.ext hua; subst hua'
          let nxt : Sv := q.1.snd
          exact hpair_le ⟨a, haS⟩ ⟨v, hvS⟩ ⟨nxt.1, nxt.2.1⟩
            (fun h ↦ nxt.2.2.symm (congrArg Subtype.val h)) hva.symm (q.1.adj_snd hqne)
            (Or.inl rfl) (Or.inr ⟨nxt.2, walk_snd_mem_support _⟩)
        · by_cases hub : u.1 = b
          · have hub' : u = ⟨b, hbS⟩ := Subtype.ext hub; subst hub'
            let prv : Sv := q.1.penultimate
            exact hpair_le ⟨b, hbS⟩ ⟨v, hvS⟩ ⟨prv.1, prv.2.1⟩
              (fun h ↦ prv.2.2.symm (congrArg Subtype.val h)) hvb.symm
              (q.1.adj_penultimate hqne).symm (Or.inl rfl)
              (Or.inr ⟨prv.2, walk_penultimate_mem_support _⟩)
          · obtain ⟨p₁, p₂, hp₁, hp₂, hne, ha₁, ha₂⟩ :=
              path_internal_exists_two_adj_mem_support q.2 huq
                (fun h ↦ hua (congrArg Subtype.val h)) (fun h ↦ hub (congrArg Subtype.val h))
            exact hpair_le u ⟨p₁.1, p₁.2.1⟩ ⟨p₂.1, p₂.2.1⟩
              (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : S → V) h)))
              ha₁ ha₂ (Or.inr ⟨p₁.2, hp₁⟩) (Or.inr ⟨p₂.2, hp₂⟩)
    have hclosed : ∀ u : S, u ∈ Cset → ∀ t : S, (G.induce S).Adj u t → t ∈ Cset := by
      intro u hu t hut
      have hge := hCdeg2 u hu
      have hle : ((G.induce S).neighborFinset u).card ≤ 2 := by
        rw [(G.induce S).card_neighborFinset_eq_degree]; exact hdegS u
      have heq := Finset.eq_of_subset_of_card_le
        (Finset.filter_subset (· ∈ Cset) ((G.induce S).neighborFinset u)) (by omega)
      have ht_mem : t ∈ (G.induce S).neighborFinset u := (mem_neighborFinset _ _ _).mpr hut
      rw [← heq] at ht_mem
      exact (Finset.mem_filter.mp ht_mem).2
    have hwalkC : ∀ {p₁ p₂ : S} (W : (G.induce S).Walk p₁ p₂), p₁ ∈ Cset → p₂ ∈ Cset := by
      intro p₁ p₂ W hp₁
      induction W with
      | nil => exact hp₁
      | @cons s₁ s₂ _ h₁₂ _ ih => exact ih (hclosed s₁ hp₁ s₂ h₁₂)
    exact hnot_2reg fun u ↦ by
      obtain ⟨p⟩ := hconnS ⟨v, hvS⟩ u
      have h1 := hCdeg2 u (hwalkC p (Or.inl rfl))
      have h2 := Finset.card_filter_le ((G.induce S).neighborFinset u) (· ∈ Cset)
      rw [(G.induce S).card_neighborFinset_eq_degree] at h2
      have h3 := hdegS u; omega
  have hbdryD : ∀ u ∈ D, ∀ z ∉ D, G.Adj u z → z = v := fun u ⟨huSv, hr⟩ z hzD huz ↦ by
    have hzS : z ∈ S := fun hzy ↦
      huSv.2 (leafRay_adj_eq_of_deg_one hy_deg hvy.symm ((hzy : z = y) ▸ huz).symm)
    exact by_contra fun hzv ↦ hzD ⟨⟨hzS, hzv⟩, hr.trans
      (Adj.reachable (show (G.induce Sv).Adj ⟨u, huSv⟩ ⟨z, ⟨hzS, hzv⟩⟩ from huz))⟩
  have hdegD_a : (G.induce D).degree ⟨a, haD⟩ = 1 := by
    have hd := leafRay_degree_eq_induce_add_outside (G := G) D ⟨a, haD⟩
    have hout : (G.neighborFinset a).filter (· ∉ D) = {v} := by
      ext z; simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ hbdryD a haD z h2 h1, fun h ↦ ⟨h ▸ hva.symm, h ▸ hvD⟩⟩
    have hdaG : G.degree a = 2 := by rw [hdeg_other_eq ⟨a, haS⟩ hva.ne', hda2]
    rw [hout, Finset.card_singleton, hdaG] at hd; omega
  have hdegD_other : ∀ u : D, u.1 ≠ a → (G.induce D).degree u = G.degree u.1 := fun u hua ↦ by
    have hd := leafRay_degree_eq_induce_add_outside (G := G) D u
    have hout : (G.neighborFinset u.1).filter (· ∉ D) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z hz hzD
      have hzv := hbdryD u.1 u.2 z hzD ((G.mem_neighborFinset u.1 z).mp hz)
      have hvu : (G.induce S).Adj ⟨v, hvS⟩ ⟨u.1, u.2.1.1⟩ :=
        (hzv ▸ (G.mem_neighborFinset u.1 z).mp hz).symm
      rcases leafRay_adj_eq_or_of_deg_two hdvS
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨a, haS⟩ from hva)
          (show (G.induce S).Adj ⟨v, hvS⟩ ⟨b, hbS⟩ from hvb)
          (fun h ↦ hab (congrArg Subtype.val h)) hvu with heq | heq
      · exact hua (congrArg (Subtype.val : S → V) heq)
      · have hub : u.1 = b := congrArg (Subtype.val : S → V) heq
        exact hbD (hub ▸ u.2)
    rw [hout, Finset.card_empty] at hd; omega
  have hex_z' : ∃ z' : D, z'.1 ≠ a ∧ G.degree z'.1 = 1 := by
    by_contra hno; push Not at hno
    have hall_even : ∀ u : D, u ≠ ⟨a, haD⟩ → Even ((G.induce D).degree u) := fun u hu ↦ by
      have hua : u.1 ≠ a := fun h ↦ hu (Subtype.ext h)
      rw [hdegD_other u hua, hdeg_other_eq ⟨u.1, u.2.1.1⟩ u.2.1.2]
      have hle := hdegS ⟨u.1, u.2.1.1⟩
      have hne1 : (G.induce S).degree ⟨u.1, u.2.1.1⟩ ≠ 1 := by
        rw [← hdeg_other_eq ⟨u.1, u.2.1.1⟩ u.2.1.2]; exact hno u hua
      have hpos : 0 < (G.induce S).degree ⟨u.1, u.2.1.1⟩ := by
        rw [← (G.induce S).card_neighborFinset_eq_degree]
        obtain ⟨q⟩ := hconnS ⟨u.1, u.2.1.1⟩ ⟨v, hvS⟩
        have hnotnil : ¬ q.Nil := fun hn ↦ u.2.1.2 (congrArg (Subtype.val : S → V) hn.eq)
        exact Finset.card_pos.mpr ⟨q.snd, (mem_neighborFinset _ _ _).mpr (q.adj_snd hnotnil)⟩
      have h2 : (G.induce S).degree ⟨u.1, u.2.1.1⟩ = 2 := by omega
      rw [h2]; exact even_two
    have hsum := (G.induce D).sum_degrees_eq_twice_card_edges
    have hsplit := Finset.add_sum_erase Finset.univ (fun u : D ↦ (G.induce D).degree u)
      (Finset.mem_univ (⟨a, haD⟩ : D))
    have heven_rest : Even (∑ u ∈ Finset.univ.erase (⟨a, haD⟩ : D), (G.induce D).degree u) :=
      Finset.even_sum _ fun u hu ↦ hall_even u (Finset.mem_erase.mp hu).1
    rw [hdegD_a] at hsplit
    have hodd : ¬ Even (∑ u : D, (G.induce D).degree u) := by
      rw [← hsplit]; exact Nat.not_even_iff_odd.mpr (Even.one_add heven_rest)
    exact hodd (hsum ▸ even_two_mul _)
  obtain ⟨⟨z', hz'D⟩, hz'a, hz'deg⟩ := hex_z'
  obtain ⟨w0⟩ := hz'D.2
  let Q : G.Walk a z' := (w0.toPath.1).map (Embedding.induce Sv).toHom
  have hQ_path : Q.IsPath := w0.toPath.2.map (Embedding.induce (G := G) Sv).injective
  have hQ_inD : ∀ u ∈ Q.support, u ∈ D := fun u hu ↦ by
    obtain ⟨huSv, hmem⟩ := leafRay_mem_support_map_induce hu
    exact ⟨huSv, ⟨w0.toPath.1.takeUntil ⟨u, huSv⟩ hmem⟩⟩
  let P' : G.Walk v z' := Walk.cons hva Q
  have hP'_path : P'.IsPath :=
    (Walk.cons_isPath_iff hva Q).mpr ⟨hQ_path, fun hv ↦ hvD (hQ_inD v hv)⟩
  have hQ_len : 1 ≤ Q.length := Walk.not_nil_iff_lt_length.mp fun hn ↦ hz'a hn.eq.symm
  refine ⟨z', P', hP'_path, by simp [P']; omega, hz'deg,
    fun h ↦ (List.mem_cons.mp h).elim (fun hvb' ↦ hvb.ne' hvb') (fun hb ↦ hbD (hQ_inD b hb)),
    fun h ↦ (List.mem_cons.mp h).elim (fun hvy' ↦ hvy.ne' hvy') (fun hy ↦ hyD (hQ_inD y hy)),
    fun u hu huv huz' ↦ ?_⟩
  have hge := two_le_degree_of_internal_path hP'_path hu huv huz'
  have huD := hQ_inD u ((List.mem_cons.mp hu).resolve_left huv)
  have hle : G.degree u ≤ 2 := by
    rw [hdeg_other_eq ⟨u, huD.1.1⟩ huD.1.2]; exact hdegS ⟨u, huD.1.1⟩
  omega

end LeafRayStructure

section SubdivReduction

variable {V α : Type*}

private lemma j_subdiv_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w x z : V} {P : G.Walk v z} (hP : P.IsPath) (hPlen : 1 ≤ P.length) (hz : G.degree z = 1)
    (hPint : ∀ u ∈ P.support, u ≠ v → u ≠ z → G.degree u = 2)
    (hvw : G.Adj v w) (hvx : G.Adj v x) (hwx : w ≠ x)
    (hwP : w ∉ P.support) (hxP : x ∉ P.support)
    {Jset : Set V} (hJset : Jset = ({w, x} : Set V) ∪ {u | u ∈ P.support})
    [Fintype Jset] [DecidableRel (G.induce Jset).Adj]
    {L_J : Jset → Finset α} (hplusJ : IsPlusList (G.induce Jset) L_J 1)
    {c₁ c₂ : (G.induce Jset).Coloring α}
    (hc₁ : c₁.RespectsList L_J) (hc₂ : c₂.RespectsList L_J)
    (hu₁ : IsColoringUnfrozen (G.induce Jset) L_J c₁)
    (hu₂ : IsColoringUnfrozen (G.induce Jset) L_J c₂) :
    ∃ seq : List ((G.induce Jset).Coloring α),
      IsListRecoloringSeqFrom L_J c₁ c₂ seq ∧
      seq.length - 1 ≤ (3 * Fintype.card Jset ^ 2 + 9 * Fintype.card Jset) / 2 + 35 := by
  classical
  subst hJset
  let Js : Set V := ({w, x} : Set V) ∪ {u | u ∈ P.support}
  obtain ⟨hP_adj, hP_v⟩ := leafRay_adj_mem_support hP hPlen hz hPint
  have hvJ : v ∈ Js := Or.inr (Walk.start_mem_support P)
  have hwJ : w ∈ Js := Or.inl (Or.inl rfl)
  have hxJ : x ∈ Js := Or.inl (Or.inr rfl)
  have hzJ : z ∈ Js := Or.inr (Walk.end_mem_support P)
  let PJ : (G.induce Js).Walk ⟨v, hvJ⟩ ⟨z, hzJ⟩ := P.induce Js fun _ hu ↦ Or.inr hu
  have hPJ_map : PJ.support.map Subtype.val = P.support :=
    leafRay_walk_induce_support_map Js P _
  have hPJ_path : PJ.IsPath := by
    rw [Walk.isPath_def]; exact List.Nodup.of_map Subtype.val (hPJ_map ▸ hP.support_nodup)
  have hPJ_len : 1 ≤ PJ.length :=
    (leafRay_walk_induce_length Js P _).symm ▸ hPlen
  have hPJ_supp : ∀ u : Js, u ∈ PJ.support ↔ u.1 ∈ P.support := fun u ↦ by
    refine ⟨fun hu ↦ hPJ_map ▸ List.mem_map_of_mem hu, fun hu ↦ ?_⟩
    rw [← hPJ_map, List.mem_map] at hu
    obtain ⟨t, ht, htu⟩ := hu
    exact Subtype.ext htu ▸ ht
  have hconnJ : (G.induce Js).Connected := by
    refine Connected.mk (nonempty := ⟨⟨v, hvJ⟩⟩) fun a b ↦ ?_
    have htoV : ∀ u : Js, (G.induce Js).Reachable u ⟨v, hvJ⟩ := fun ⟨u, hu⟩ ↦ by
      rcases hu with (h | h) | huP
      · exact Adj.reachable (show (G.induce Js).Adj ⟨u, Or.inl (Or.inl h)⟩ ⟨v, hvJ⟩ from
          h ▸ hvw.symm)
      · exact Adj.reachable (show (G.induce Js).Adj ⟨u, Or.inl (Or.inr h)⟩ ⟨v, hvJ⟩ from
          h ▸ hvx.symm)
      · exact ⟨(PJ.takeUntil ⟨u, Or.inr huP⟩ ((hPJ_supp _).mpr huP)).reverse⟩
    exact (htoV a).trans (htoV b).symm
  have hcoverJ : ∀ u : Js, u = ⟨w, hwJ⟩ ∨ u = ⟨x, hxJ⟩ ∨ u ∈ PJ.support := fun ⟨u, hu⟩ ↦ by
    rcases hu with (h | h) | huP
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr ((hPJ_supp _).mpr huP))
  have hdeg_v : (G.induce Js).degree ⟨v, hvJ⟩ = 3 := by
    let y := P.snd
    have hvy : G.Adj v y := P.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))
    have hyJ : y ∈ Js := Or.inr (walk_snd_mem_support P)
    rw [← (G.induce Js).card_neighborFinset_eq_degree]
    have hnbr : (G.induce Js).neighborFinset ⟨v, hvJ⟩ = {⟨w, hwJ⟩, ⟨x, hxJ⟩, ⟨y, hyJ⟩} := by
      ext ⟨u, hu⟩; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hvu ↦ ?_, fun h ↦ by rcases h with h | h | h <;> cases h <;> assumption⟩
      rcases hu with (h | h) | huP
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext (hP_v u huP hvu)))
    rw [hnbr, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have hxy : x = y := congrArg Subtype.val h
      exact hxP (hxy ▸ walk_snd_mem_support P)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, not_or]
      exact ⟨hwx, fun h ↦ hwP (h ▸ walk_snd_mem_support P)⟩
  have hdeg_P : ∀ u : Js, u.1 ∈ P.support → u.1 ≠ v →
      (G.induce Js).degree u = G.degree u.1 := fun u huP huv ↦ by
    have hd := leafRay_degree_eq_induce_add_outside (G := G) Js u
    have hout : (G.neighborFinset u.1).filter (· ∉ Js) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht htJ
      exact htJ (Or.inr (hP_adj u.1 huP huv t ((G.mem_neighborFinset u.1 t).mp ht)))
    rw [hout, Finset.card_empty] at hd; omega
  have hzv : z ≠ v := by
    cases P with
    | nil => simp at hPlen
    | @cons _ _ _ hvy Q =>
      exact fun h ↦ ((Walk.cons_isPath_iff hvy Q).mp hP).2 (h ▸ Walk.end_mem_support Q)
  have hdeg_z : (G.induce Js).degree ⟨z, hzJ⟩ = 1 :=
    (hdeg_P ⟨z, hzJ⟩ (Walk.end_mem_support P) hzv).trans hz
  have hdeg_int : ∀ u ∈ PJ.support, u ≠ ⟨v, hvJ⟩ → u ≠ ⟨z, hzJ⟩ →
      (G.induce Js).degree u = 2 := fun u hu huv huz ↦
    (hdeg_P u ((hPJ_supp u).mp hu) (fun h ↦ huv (Subtype.ext h))).trans
      (hPint u.1 ((hPJ_supp u).mp hu) (fun h ↦ huv (Subtype.ext h)) (fun h ↦ huz (Subtype.ext h)))
  have hwPJ : (⟨w, hwJ⟩ : Js) ∉ PJ.support := fun h ↦ hwP ((hPJ_supp _).mp h)
  have hxPJ : (⟨x, hxJ⟩ : Js) ∉ PJ.support := fun h ↦ hxP ((hPJ_supp _).mp h)
  have hno_P : ∀ a : V, a ∉ P.support → ∀ u ∈ P.support, u ≠ v → ¬ G.Adj a u :=
    fun a haP u hu huv hau ↦ haP (hP_adj u hu huv a hau.symm)
  have hvwJ : (G.induce Js).Adj ⟨v, hvJ⟩ ⟨w, hwJ⟩ := hvw
  have hvxJ : (G.induce Js).Adj ⟨v, hvJ⟩ ⟨x, hxJ⟩ := hvx
  have hcov_wx : ∀ u : Js, u.1 = w ∨ u.1 = x ∨ u.1 ∈ P.support := fun u ↦
    u.2.elim (fun h ↦ h.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))) (fun h ↦ Or.inr (Or.inr h))
  have hcov_xw : ∀ u : Js, u.1 = x ∨ u.1 = w ∨ u.1 ∈ P.support := fun u ↦
    u.2.elim (fun h ↦ h.elim (fun h1 ↦ Or.inr (Or.inl h1)) Or.inl) (fun h ↦ Or.inr (Or.inr h))
  by_cases hadjwx : G.Adj w x
  · have hdeg2 : ∀ (a b : V) (haJ : a ∈ Js) (hbJ : b ∈ Js),
        G.Adj v a → G.Adj v b → G.Adj a b → a ∉ P.support →
        (∀ u : Js, u.1 = a ∨ u.1 = b ∨ u.1 ∈ P.support) → (G.induce Js).degree ⟨a, haJ⟩ = 2 :=
      fun a b haJ hbJ hva hvb hab haP hcov ↦ by
        rw [← (G.induce Js).card_neighborFinset_eq_degree]
        have hnbr : (G.induce Js).neighborFinset ⟨a, haJ⟩ = {⟨v, hvJ⟩, ⟨b, hbJ⟩} := by
          ext u; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hau ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact hva.symm; exact hab]⟩
          have hauG : G.Adj a u.1 := hau
          rcases hcov u with h | h | huP
          · exact absurd h hauG.ne'
          · exact Or.inr (Subtype.ext h)
          · by_cases huv : u.1 = v
            · exact Or.inl (Subtype.ext huv)
            · exact absurd hauG (hno_P a haP u.1 huP huv)
        rw [hnbr, Finset.card_pair (fun h ↦ hvb.ne (congrArg Subtype.val h))]
    have hdeg_w := hdeg2 w x hwJ hxJ hvw hvx hadjwx hwP hcov_wx
    have hdeg_x := hdeg2 x w hxJ hwJ hvx hvw hadjwx.symm hxP hcov_xw
    exact paw_subdiv_exists_seq hconnJ hplusJ hdeg_v hvwJ hvxJ hadjwx hdeg_w hdeg_x
      PJ hPJ_path hPJ_len hdeg_z hwPJ hxPJ hdeg_int hcoverJ hc₁ hc₂ hu₁ hu₂
  · have hdeg1 : ∀ (a b : V) (haJ : a ∈ Js), G.Adj v a → ¬ G.Adj a b → a ∉ P.support →
        (∀ u : Js, u.1 = a ∨ u.1 = b ∨ u.1 ∈ P.support) → (G.induce Js).degree ⟨a, haJ⟩ = 1 :=
      fun a b haJ hva hnab haP hcov ↦ by
        rw [← (G.induce Js).card_neighborFinset_eq_degree]
        have hnbr : (G.induce Js).neighborFinset ⟨a, haJ⟩ = {⟨v, hvJ⟩} := by
          ext u; simp only [mem_neighborFinset, Finset.mem_singleton]
          refine ⟨fun hau ↦ ?_, fun h ↦ h ▸ hva.symm⟩
          have hauG : G.Adj a u.1 := hau
          rcases hcov u with h | h | huP
          · exact absurd h hauG.ne'
          · exact absurd (h ▸ hauG) hnab
          · by_cases huv : u.1 = v
            · exact Subtype.ext huv
            · exact absurd hauG (hno_P a haP u.1 huP huv)
        rw [hnbr, Finset.card_singleton]
    have hdeg_w := hdeg1 w x hwJ hvw hadjwx hwP hcov_wx
    have hdeg_x := hdeg1 x w hxJ hvx (fun h ↦ hadjwx h.symm) hxP hcov_xw
    exact claw_subdiv_exists_seq hconnJ hplusJ hdeg_v hdeg_w hdeg_x hvwJ hvxJ
      (fun h ↦ hwx (congrArg Subtype.val h)) PJ hPJ_path hPJ_len hdeg_z hwPJ hxPJ hdeg_int
      hcoverJ hc₁ hc₂ hu₁ hu₂

private lemma arith_subdiv_univ {n : ℕ} (hn : 4 ≤ n) :
    (3 * n ^ 2 + 9 * n) / 2 + 35 ≤ 10 * n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmul : (3 * (4 + k) ^ 2 + 9 * (4 + k)) + 70 ≤ 20 * (4 + k) ^ 2 := by
    have heq : (3 * (4 + k) ^ 2 + 9 * (4 + k)) + 70 + (17 * k ^ 2 + 127 * k + 166) =
        20 * (4 + k) ^ 2 := by ring
    omega
  omega

private lemma arith_subdiv_long {n d : ℕ} (hd : 1 ≤ d) (hn : d + 5 ≤ n) :
    2 * (n - 1) + (3 * (d + 4) ^ 2 + 9 * (d + 4)) / 2 + 35 + 10 * (n - d) ^ 2 ≤ 10 * n ^ 2 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show d' + 1 + 5 ≤ n by omega)
  have hsub1 : d' + 1 + 5 + k - 1 = d' + k + 5 := by omega
  have hsub2 : d' + 1 + 5 + k - (d' + 1) = k + 5 := by omega
  rw [hsub1, hsub2]
  have hmul : 2 * (2 * (d' + k + 5) + 35) + (3 * (d' + 1 + 4) ^ 2 + 9 * (d' + 1 + 4)) +
      20 * (k + 5) ^ 2 ≤ 20 * (d' + 1 + 5 + k) ^ 2 := by
    have heq : 2 * (2 * (d' + k + 5) + 35) + (3 * (d' + 1 + 4) ^ 2 + 9 * (d' + 1 + 4)) +
        20 * (k + 5) ^ 2 + (17 * d' ^ 2 + 40 * d' * k + 197 * d' + 36 * k + 10) =
        20 * (d' + 1 + 5 + k) ^ 2 := by ring
    omega
  omega

/-- Subcases A0, A1, B0, and B1 of the all-`K_2`-endblocks reduction: handles both the case where
`{w, x} ∪ V(P)` spans `G` (direct subdivided claw/paw) and the case where `P` has length `≥ 2`
(inductive reduction removing `V(P) \ {v, y}`). -/
theorem leafRay_reduce_subdiv_univ_or_long [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w x z : V} (hv_deg : 3 ≤ G.degree v)
    (P : G.Walk v z) (hP : P.IsPath) (hPlen : 1 ≤ P.length) (hz : G.degree z = 1)
    (hPint : ∀ u ∈ P.support, u ≠ v → u ≠ z → G.degree u = 2)
    (hvw : G.Adj v w) (hvx : G.Adj v x) (hwx : w ≠ x)
    (hwP : w ∉ P.support) (hxP : x ∉ P.support)
    (hcase : (({w, x} : Set V) ∪ {u | u ∈ P.support}) = Set.univ ∨ 2 ≤ P.length)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hIH : ∀ (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj],
      Fintype.card S < Fintype.card V → (G.induce S).Connected →
      (∃ u : S, 3 ≤ (G.induce S).degree u) →
      ∀ (L' : S → Finset α), IsPlusList (G.induce S) L' 1 →
      ∀ (a' b' : (G.induce S).Coloring α),
        a'.RespectsList L' → b'.RespectsList L' →
        IsColoringUnfrozen (G.induce S) L' a' → IsColoringUnfrozen (G.induce S) L' b' →
        ∃ seq : List ((G.induce S).Coloring α),
          IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card S ^ 2) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  let Jset : Set V := ({w, x} : Set V) ∪ {u | u ∈ P.support}
  have hcardV4 : 4 ≤ Fintype.card V := by
    have hc := Finset.card_le_card (Finset.subset_univ (insert v (G.neighborFinset v)))
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
      G.card_neighborFinset_eq_degree, Finset.card_univ] at hc
    omega
  by_cases huniv : Jset = Set.univ
  · have hplusJ := leafRay_isPlusList_listRestrict hplus a Jset
    have haJ := induce_respectsList_listRestrict ha Jset
    have hbJ : (b.induce Jset).RespectsList (listRestrict G L a Jset) := fun u ↦
      mem_listRestrict_iff.mpr ⟨hb u.1, fun t _ ht ↦ absurd (huniv ▸ Set.mem_univ t) ht⟩
    obtain ⟨ua, hua'⟩ := hua
    obtain ⟨ub, hub'⟩ := hub
    have huaJ : IsColoringUnfrozen (G.induce Jset) (listRestrict G L a Jset) (a.induce Jset) :=
      ⟨⟨ua, huniv ▸ Set.mem_univ ua⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen _ hua'⟩
    have hubJ : IsColoringUnfrozen (G.induce Jset) (listRestrict G L a Jset) (b.induce Jset) := by
      rw [leafRay_listRestrict_eq_of_eq_compl (b := b) fun t ht ↦
        absurd (huniv ▸ Set.mem_univ t) ht]
      exact ⟨⟨ub, huniv ▸ Set.mem_univ ub⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen _ hub'⟩
    obtain ⟨seqJ, hseqJ, hlenJ⟩ := j_subdiv_exists_seq hP hPlen hz hPint hvw hvx hwx hwP hxP rfl
      hplusJ haJ hbJ huaJ hubJ
    obtain ⟨hc', seq, hseq, hlen, _⟩ := lift_listRecoloringSeq_of_induce ha hseqJ
    rw [leafRay_overrideColoring_induce_eq hc' fun t ht ↦
      absurd (huniv ▸ Set.mem_univ t) ht] at hseq
    have hcardJ : Fintype.card Jset = Fintype.card V :=
      Fintype.card_of_bijective (f := Subtype.val)
        ⟨Subtype.val_injective, fun u ↦ ⟨⟨u, huniv ▸ Set.mem_univ u⟩, rfl⟩⟩
    rw [hcardJ] at hlenJ
    exact ⟨seq, hseq, hlen ▸ hlenJ.trans (arith_subdiv_univ hcardV4)⟩
  · have hPlen2 : 2 ≤ P.length := hcase.resolve_left huniv
    obtain ⟨hP_adj, hP_v⟩ := leafRay_adj_mem_support hP hPlen hz hPint
    cases P with
    | nil => simp at hPlen2
    | @cons _ y _ hvy Q =>
      have hQ : Q.IsPath := hP.of_cons
      have hvQ : v ∉ Q.support := ((Walk.cons_isPath_iff hvy Q).mp hP).2
      have hP_vy : ∀ t ∈ (Walk.cons hvy Q).support, G.Adj v t → t = y := fun t ht hvt ↦ by
        simpa [Walk.snd] using hP_v t ht hvt
      have hQlen : 1 ≤ Q.length := by simp at hPlen2; omega
      have hy_ne_z : y ≠ z := by
        cases Q with
        | nil => simp at hQlen
        | @cons _ _ _ hyb R =>
          exact fun h ↦ ((Walk.cons_isPath_iff hyb R).mp hQ).2 (h ▸ Walk.end_mem_support R)
      have hy_deg : G.degree y = 2 :=
        hPint y (List.mem_cons_of_mem _ (Walk.start_mem_support Q)) hvy.ne' hy_ne_z
      have hy_adj_Q : G.Adj y Q.snd := Q.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))
      have hv_ne_Qsnd : v ≠ Q.snd := fun h ↦ hvQ (h ▸ walk_snd_mem_support Q)
      obtain ⟨a₁, sA, hsA, hwa₁, hlA⟩ :=
        exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua w
      obtain ⟨b₁, sB, hsB, hwb₁, hlB⟩ :=
        exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub w
      have ha₁L : a₁.RespectsList L := hsA.2 a₁ (List.mem_of_getLast? hsA.1.2.2)
      have hb₁L : b₁.RespectsList L := hsB.2 b₁ (List.mem_of_getLast? hsB.1.2.2)
      have hLy3 : 3 ≤ (L y).card := by
        have h := isPlusListAt_iff.mp (hplus y); rw [hy_deg] at h; omega
      obtain ⟨col_y, hcol_yL, hcol_y_not⟩ := leafRay_exists_mem_notMem_finset
        (S := L y) (T := {a₁ v, b₁ Q.snd}) (Finset.card_le_two.trans_lt (by omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcol_y_not
      let TailSet : Set V := {u : V | u ∈ Q.support ∧ u ≠ y}
      have hTail_sub_J : ∀ u ∈ TailSet, u ∈ Jset := fun _ hu ↦
        Or.inr (List.mem_cons_of_mem _ hu.1)
      have hTail_no_vwx : ∀ u ∈ TailSet, u ≠ v ∧ u ≠ w ∧ u ≠ x := fun u hu ↦
        ⟨fun h ↦ hvQ (h ▸ hu.1), fun h ↦ hwP (h ▸ List.mem_cons_of_mem _ hu.1),
         fun h ↦ hxP (h ▸ List.mem_cons_of_mem _ hu.1)⟩
      have hTail_adj_in : ∀ u ∈ TailSet, ∀ t : V, G.Adj u t → t ∈ Q.support := fun u hu t hut ↦ by
        have hmem := hP_adj u (List.mem_cons_of_mem _ hu.1) (hTail_no_vwx u hu).1 t hut
        rcases List.mem_cons.mp hmem with rfl | htQ
        · exact absurd (hP_vy u (List.mem_cons_of_mem _ hu.1) hut.symm) hu.2
        · exact htQ
      let f' : Jset → α := fun u ↦
        if u.1 ∈ TailSet then b₁ u.1 else if u.1 = y then col_y else a₁ u.1
      have hf'_tail : ∀ u : Jset, u.1 ∈ TailSet → f' u = b₁ u.1 := fun u hu ↦ by simp [f', hu]
      have hf'_y : ∀ u : Jset, u.1 = y → f' u = col_y := fun u hu ↦ by simp [f', hu, TailSet]
      have hf'_other : ∀ u : Jset, u.1 ∉ TailSet → u.1 ≠ y → f' u = a₁ u.1 :=
        fun u h1 h2 ↦ by simp [f', h1, h2]
      have ha'_valid : ∀ {u₁ u₂ : Jset}, (G.induce Jset).Adj u₁ u₂ → f' u₁ ≠ f' u₂ := by
        intro u₁ u₂ hadj
        have h12 : G.Adj u₁.1 u₂.1 := hadj
        have hy_nbr : ∀ t : V, G.Adj y t → t = v ∨ t = Q.snd := fun t hyt ↦
          leafRay_adj_eq_or_of_deg_two hy_deg hvy.symm hy_adj_Q hv_ne_Qsnd hyt
        have hQsnd_tail : Q.snd ∈ TailSet := ⟨walk_snd_mem_support Q, hy_adj_Q.ne'⟩
        by_cases h1 : u₁.1 ∈ TailSet <;> by_cases h2 : u₂.1 ∈ TailSet
        · rw [hf'_tail u₁ h1, hf'_tail u₂ h2]; exact b₁.valid h12
        · have hu₂y : u₂.1 = y := by_contra fun hne ↦ h2 ⟨hTail_adj_in u₁.1 h1 u₂.1 h12, hne⟩
          have hu₁q : u₁.1 = Q.snd := (hy_nbr u₁.1 (hu₂y ▸ h12.symm)).resolve_left
            (hTail_no_vwx u₁.1 h1).1
          rw [hf'_tail u₁ h1, hf'_y u₂ hu₂y, hu₁q]; exact Ne.symm hcol_y_not.2
        · have hu₁y : u₁.1 = y := by_contra fun hne ↦ h1 ⟨hTail_adj_in u₂.1 h2 u₁.1 h12.symm, hne⟩
          have hu₂q : u₂.1 = Q.snd := (hy_nbr u₂.1 (hu₁y ▸ h12)).resolve_left
            (hTail_no_vwx u₂.1 h2).1
          rw [hf'_y u₁ hu₁y, hf'_tail u₂ h2, hu₂q]; exact hcol_y_not.2
        · by_cases hy1 : u₁.1 = y <;> by_cases hy2 : u₂.1 = y
          · exact absurd (hy1.trans hy2.symm) h12.ne
          · have hu₂v : u₂.1 = v := (hy_nbr u₂.1 (hy1 ▸ h12)).resolve_right fun h ↦
              h2 (h ▸ hQsnd_tail)
            rw [hf'_y u₁ hy1, hf'_other u₂ h2 hy2, hu₂v]; exact hcol_y_not.1
          · have hu₁v : u₁.1 = v := (hy_nbr u₁.1 (hy2 ▸ h12.symm)).resolve_right fun h ↦
              h1 (h ▸ hQsnd_tail)
            rw [hf'_other u₁ h1 hy1, hf'_y u₂ hy2, hu₁v]; exact Ne.symm hcol_y_not.1
          · rw [hf'_other u₁ h1 hy1, hf'_other u₂ h2 hy2]; exact a₁.valid h12
      let a' : (G.induce Jset).Coloring α := Coloring.mk f' ha'_valid
      have ha'L : a'.RespectsList (listRestrict G L a₁ Jset) := fun u ↦ by
        rw [mem_listRestrict_iff]
        change f' u ∈ L u.1 ∧ ∀ t : V, G.Adj u.1 t → t ∉ Jset → a₁ t ≠ f' u
        by_cases huT : u.1 ∈ TailSet
        · rw [hf'_tail u huT]
          exact ⟨hb₁L u.1, fun t hut htJ ↦
            absurd (Or.inr (List.mem_cons_of_mem _ (hTail_adj_in u.1 huT t hut))) htJ⟩
        · by_cases huy : u.1 = y
          · rw [hf'_y u huy]
            refine ⟨huy ▸ hcol_yL, fun t hut htJ ↦ absurd ?_ htJ⟩
            exact Or.inr (hP_adj y (List.mem_cons_of_mem _ (Walk.start_mem_support Q))
              hvy.ne' t (huy ▸ hut))
          · rw [hf'_other u huT huy]
            exact mem_listRestrict_iff.mp (induce_respectsList_listRestrict ha₁L Jset u)
      have hwJ : w ∈ Jset := Or.inl (Or.inl rfl)
      have hwa₁J : IsVertexUnfrozen (G.induce Jset) (listRestrict G L a₁ Jset)
          (a₁.induce Jset) ⟨w, hwJ⟩ := isVertexUnfrozen_induce_of_isVertexUnfrozen hwJ hwa₁
      have hwa'J : IsVertexUnfrozen (G.induce Jset) (listRestrict G L a₁ Jset) a' ⟨w, hwJ⟩ := by
        obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hwa₁J
        have hwT : w ∉ TailSet := fun h ↦ hwP (List.mem_cons_of_mem _ h.1)
        have hwy : w ≠ y := fun h ↦ by
          rw [h] at hwP; exact hwP (List.mem_cons_of_mem _ (Walk.start_mem_support Q))
        refine ⟨col, hcolL, by change col ≠ f' ⟨w, hwJ⟩; rw [hf'_other _ hwT hwy]; exact hcolne,
          fun u hwu ↦ ?_⟩
        have hwuG : G.Adj w u.1 := hwu
        have huT : u.1 ∉ TailSet := fun h ↦
          hwP (List.mem_cons_of_mem _ (hTail_adj_in u.1 h w hwuG.symm))
        have huy : u.1 ≠ y := fun h ↦
          hwP (hP_adj y (List.mem_cons_of_mem _ (Walk.start_mem_support Q)) hvy.ne' w
            (h ▸ hwuG).symm)
        change f' u ≠ col; rw [hf'_other u huT huy]; exact hcolnbr u hwu
      obtain ⟨sJ, hsJ, hlJ⟩ := j_subdiv_exists_seq hP hPlen hz hPint hvw hvx hwx hwP hxP rfl
        (leafRay_isPlusList_listRestrict hplus a₁ Jset)
        (induce_respectsList_listRestrict ha₁L Jset) ha'L
        ⟨⟨w, hwJ⟩, hwa₁J⟩ ⟨⟨w, hwJ⟩, hwa'J⟩
      obtain ⟨ha'L', s₂, hs₂, hl₂, _⟩ := lift_listRecoloringSeq_of_induce ha₁L hsJ
      let a₂ := overrideColoring a₁ Jset a' ha'L'
      have ha₂L : a₂.RespectsList L := overrideColoring_respectsList ha₁L a' ha'L'
      have hwa₂ : IsVertexUnfrozen G L a₂ w :=
        isVertexUnfrozen_overrideColoring_of_isVertexUnfrozen a₁ ha'L' hwJ hwa'J
      have ha₂_agree : ∀ u ∈ TailSet, a₂ u = b₁ u := fun u hu ↦ by
        rw [overrideColoring_apply_mem a₁ a' ha'L' (hTail_sub_J u hu)]
        exact hf'_tail ⟨u, hTail_sub_J u hu⟩ hu
      let S : Set V := TailSetᶜ
      have hvS : v ∈ S := fun h ↦ hvQ h.1
      have hwS : w ∈ S := fun h ↦ hwP (List.mem_cons_of_mem _ h.1)
      have hyS : y ∈ S := fun h ↦ h.2 rfl
      have hconnS : (G.induce S).Connected :=
        leafRay_connected_induce_compl_of_unique_boundary hconn hyS fun u hu t ht hut ↦
          by_contra fun hty ↦ ht ⟨hTail_adj_in u hu t hut, hty⟩
      have hdeg_vS : 3 ≤ (G.induce S).degree ⟨v, hvS⟩ := by
        have hd := leafRay_degree_eq_induce_add_outside (G := G) S ⟨v, hvS⟩
        have hout : (G.neighborFinset v).filter (· ∉ S) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t ht htS
          have htT : t ∈ TailSet := not_not.mp htS
          exact htT.2 (hP_vy t (List.mem_cons_of_mem _ htT.1) ((G.mem_neighborFinset v t).mp ht))
        rw [hout, Finset.card_empty, Nat.add_zero] at hd
        rw [← hd]; exact hv_deg
      have hlr_eq : listRestrict G L a₂ S = listRestrict G L b₁ S :=
        leafRay_listRestrict_eq_of_eq_compl fun t ht ↦ ha₂_agree t (not_not.mp ht)
      have hcard_Tail : Fintype.card TailSet = Q.length := by
        have h1 : (Q.support.toFinset.erase y).card = Q.length := by
          rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (Walk.start_mem_support Q)),
            List.toFinset_card_of_nodup hQ.support_nodup, Walk.length_support]; omega
        rw [← h1, ← Fintype.card_coe]
        let fT : TailSet → {u // u ∈ Q.support.toFinset.erase y} := fun u ↦
          ⟨u.1, Finset.mem_erase.mpr ⟨u.2.2, List.mem_toFinset.mpr u.2.1⟩⟩
        refine Fintype.card_of_bijective (f := fT)
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h),
          fun ⟨u, hu⟩ ↦ ⟨⟨u, (List.mem_toFinset.mp (Finset.mem_erase.mp hu).2),
            (Finset.mem_erase.mp hu).1⟩, rfl⟩⟩
      have hcard_S : Fintype.card S + Q.length = Fintype.card V := by
        have h := Fintype.card_subtype_compl (· ∈ TailSet)
        have hle := Fintype.card_subtype_le (· ∈ TailSet)
        rw [hcard_Tail] at h hle
        have hS : Fintype.card S = Fintype.card {x // ¬ x ∈ TailSet} := rfl
        omega
      have hcard_J : Fintype.card Jset = Q.length + 4 := by
        let Jfin : Finset V := insert w (insert x (Walk.cons hvy Q).support.toFinset)
        have hJfin : Jfin.card = Q.length + 4 := by
          have hw_not : w ∉ insert x (Walk.cons hvy Q).support.toFinset := by
            simp only [Finset.mem_insert, List.mem_toFinset, not_or]; exact ⟨hwx, hwP⟩
          have hx_not : x ∉ (Walk.cons hvy Q).support.toFinset := by
            simpa [List.mem_toFinset] using hxP
          rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem hx_not,
            List.toFinset_card_of_nodup hP.support_nodup, Walk.length_support, Walk.length_cons]
        rw [← hJfin, ← Fintype.card_coe]
        let fJ : Jset → {u // u ∈ Jfin} := fun u ↦ ⟨u.1, by
          rcases u with ⟨u, (rfl | rfl) | huP⟩
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (List.mem_toFinset.mpr huP))⟩
        refine Fintype.card_of_bijective (f := fJ)
          ⟨fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h), fun ⟨u, hu⟩ ↦ by
            simp only [Jfin, Finset.mem_insert, List.mem_toFinset] at hu
            rcases hu with h | h | huP
            · exact ⟨⟨u, Or.inl (Or.inl h)⟩, rfl⟩
            · exact ⟨⟨u, Or.inl (Or.inr h)⟩, rfl⟩
            · exact ⟨⟨u, Or.inr huP⟩, rfl⟩⟩
      have hcard_J_lt : Fintype.card Jset < Fintype.card V := by
        by_contra hge
        have heq : Fintype.card Jset = Fintype.card V :=
          le_antisymm (Fintype.card_subtype_le _) (not_lt.mp hge)
        apply huniv; ext u; simp only [Set.mem_univ, iff_true]
        have hfin : (Finset.univ.filter (· ∈ Jset)) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, ← Fintype.card_subtype]; exact ge_of_eq heq
        have hu_mem : u ∈ Finset.univ.filter (· ∈ Jset) := by rw [hfin]; exact Finset.mem_univ u
        exact (Finset.mem_filter.mp hu_mem).2
      obtain ⟨sS, hsS, hlS⟩ := hIH S (by omega) hconnS ⟨⟨v, hvS⟩, hdeg_vS⟩
        (listRestrict G L a₂ S) (leafRay_isPlusList_listRestrict hplus a₂ S)
        (a₂.induce S) (b₁.induce S) (induce_respectsList_listRestrict ha₂L S)
        (hlr_eq ▸ induce_respectsList_listRestrict hb₁L S)
        ⟨⟨w, hwS⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hwS hwa₂⟩
        ⟨⟨w, hwS⟩, hlr_eq ▸ isVertexUnfrozen_induce_of_isVertexUnfrozen hwS hwb₁⟩
      obtain ⟨hbS', s₃, hs₃, hl₃, _⟩ := lift_listRecoloringSeq_of_induce ha₂L hsS
      rw [leafRay_overrideColoring_induce_eq hbS' fun t ht ↦ ha₂_agree t (not_not.mp ht)] at hs₃
      let s12 := sA ++ s₂.tail
      let s123 := s12 ++ s₃.tail
      let seq := s123 ++ sB.reverse.tail
      have hs12 := hsA.append hs₂
      have hs123 := hs12.append hs₃
      refine ⟨seq, hs123.append hsB.reverse, ?_⟩
      rw [append_length_sub_one hs123.1.ne_nil hsB.reverse.1.ne_nil,
        append_length_sub_one hs12.1.ne_nil hs₃.1.ne_nil,
        append_length_sub_one hsA.1.ne_nil hs₂.1.ne_nil, List.length_reverse, hl₂, hl₃]
      rw [hcard_J] at hlJ
      have hS_eq : Fintype.card S = Fintype.card V - Q.length := by omega
      rw [hS_eq] at hlS
      have hkey := arith_subdiv_long hQlen (n := Fintype.card V) (by omega)
      omega

end SubdivReduction

end Papers.arxiv_2505_08020
