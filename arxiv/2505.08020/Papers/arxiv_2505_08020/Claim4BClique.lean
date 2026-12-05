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
public import Papers.arxiv_2505_08020.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_08020.ClawPaw
import Papers.arxiv_2505_08020.KeyLemma
import Papers.arxiv_2505_08020.P3AndCliques

/-!
# Clique Endblock Reduction and Shared Helpers (Claim `clm4B`, part 1)

Formalizes the shared structural helpers and the clique endblock case of Claim `clm4B` from
Section 4.2 of `arXiv:2505.08020`, reducing an endblock that induces a clique
of order at least `3` to smaller graphs with maximum degree at least `3` or to a subdivided paw,
under standard Lean axioms only.

## Main declarations

- `endblock_clique_step`: inductive step reducing an endblock that induces a clique of order at
  least `3` to a recolouring sequence of length at most `10 * |V|^2`.
- Shared list-restriction, graph-isomorphism transport, endblock-degree, and spanning-path
  structural lemmas reused by `Claim4BCycle`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Section 4.2, Claim `\label{clm4B}` (lines 1324-1342): `endblock_clique_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section SharedHelpers

variable {V W α : Type*}

/-- Step-count additivity when concatenating two nonempty recolouring sequences via tail-join. -/
lemma claim4B_append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ := List.length_pos_of_ne_nil h₁
  have hp₂ := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

/-- If `T.card < S.card`, there exists an element of `S` outside `T`. -/
lemma exists_mem_notMem_finset {S T : Finset α} (h : T.card < S.card) :
    ∃ x ∈ S, x ∉ T := by
  classical
  by_contra hno
  push Not at hno
  exact absurd (Finset.card_le_card fun _ hx ↦ hno _ hx) (by omega)

/-- A single recolouring step at an unfrozen vertex `u`. -/
lemma recolor_step_from_unfrozen {G : SimpleGraph V} {L : V → Finset α}
    {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u ≠ a u ∧ (∀ z : V, z ≠ u → c z = a z) ∧ seq.length = 2 :=
  let ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  ⟨a.recolorVertex u col hcolnbr, [a, a.recolorVertex u col hcolnbr],
    IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL,
    by simpa using hcolne, fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, rfl⟩

private lemma isVertexUnfrozen_of_recolor_self {G : SimpleGraph V} {L : V → Finset α}
    {a c : G.Coloring α} (ha : a.RespectsList L) {u : V}
    (hne : c u ≠ a u) (heq : ∀ z : V, z ≠ u → c z = a z) :
    IsVertexUnfrozen G L c u :=
  ⟨a u, ha u, hne.symm, fun z huz ↦ by rw [heq z huz.ne.symm]; exact a.valid huz.symm⟩

/-- Unfrozenness at `u` is preserved when a colouring agrees with `a` on the closed neighbourhood
of `u`. -/
lemma isVertexUnfrozen_of_agree_closedNbr {G : SimpleGraph V} {L : V → Finset α}
    {a c : G.Coloring α} {u : V} (hu : IsVertexUnfrozen G L a u)
    (hself : c u = a u) (hnbr : ∀ z : V, G.Adj u z → c z = a z) :
    IsVertexUnfrozen G L c u :=
  let ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  ⟨col, hcolL, hself ▸ hcolne, fun z huz ↦ (hnbr z huz) ▸ hcolnbr z huz⟩

/-- Restricting a `+1`-list assignment to an induced subgraph preserves the `+1`-list property. -/
lemma isPlusList_listRestrict [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] :
    IsPlusList (G.induce U) (listRestrict G L a U) 1 :=
  fun v ↦ isPlusListAt_listRestrict a U (hplus v.1)

/-- Degree decomposition of a vertex `v ∈ U` into induced-subgraph degree and outside neighbours. -/
lemma degree_eq_induce_add_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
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

/-- If an outside neighbour `u` of `v ∈ U` either uses a colour outside `L v` or duplicates another
outside neighbour's colour, the restricted list at `v` has size at least `deg_{G[U]}(v) + 2`. -/
lemma isPlusListAt_listRestrict_plusTwo_of_drop [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj]
    {v : U} (hv1 : IsPlusListAt G L 1 v.1) {u : V} (hvu : G.Adj v.1 u) (huU : u ∉ U)
    (hdrop : a u ∈ L v.1 → ∃ u' : V, u' ≠ u ∧ G.Adj v.1 u' ∧ u' ∉ U ∧ a u' = a u) :
    IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v := by
  classical
  rw [isPlusListAt_iff] at hv1 ⊢
  let out := (G.neighborFinset v.1).filter (· ∉ U)
  have hu_out : u ∈ out := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 u).mpr hvu, huU⟩
  have hdeg := degree_eq_induce_add_outside (G := G) U v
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

/-- If `a` and `b` agree outside `U`, then `b.induce U` respects `listRestrict G L a U`. -/
lemma induce_respectsList_agree_outside [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {a b : G.Coloring α}
    (hb : b.RespectsList L) {U : Set V} (hagree : ∀ z : V, z ∉ U → a z = b z) :
    (b.induce U).RespectsList (listRestrict G L a U) := fun u ↦ mem_listRestrict_iff.mpr
  ⟨hb u.1, fun z huz hzU ↦ by rw [hagree z hzU]; exact (b.valid huz).symm⟩

/-- Lifting an induced-subgraph recolouring sequence from `a|_U` to `b|_U` when `a = b` outside
`U`. -/
lemma lift_seq_agree_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {a b : G.Coloring α} (ha : a.RespectsList L) {U : Set V}
    (hagree : ∀ z : V, z ∉ U → a z = b z) {seqU : List ((G.induce U).Coloring α)}
    (hseqU : IsListRecoloringSeqFrom (listRestrict G L a U) (a.induce U) (b.induce U) seqU) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length = seqU.length := by
  classical
  obtain ⟨hc, seq, hseq, hlen, _⟩ := lift_listRecoloringSeq_of_induce ha hseqU
  have heq : overrideColoring a U (b.induce U) hc = b := by
    ext z
    by_cases hz : z ∈ U
    · exact overrideColoring_apply_mem a _ hc hz
    · rw [overrideColoring_apply_notMem a _ hc hz, hagree z hz]
  exact ⟨seq, heq ▸ hseq, hlen⟩

/-- Restricted lists on `U` depend only on the colours assigned outside `U`. -/
lemma listRestrict_congr_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {a b : G.Coloring α} {U : Set V}
    (hagree : ∀ z : V, z ∉ U → a z = b z) :
    listRestrict G L a U = listRestrict G L b U := by
  funext v; ext c; simp only [mem_listRestrict_iff]
  constructor <;> rintro ⟨hc, h⟩ <;> refine ⟨hc, fun w hvw hwU ↦ ?_⟩ <;>
    [rw [← hagree w hwU]; rw [hagree w hwU]] <;> exact h w hvw hwU

/-- If a vertex `v ∈ U` has no neighbours outside `U`, its restricted list equals `L v`. -/
lemma listRestrict_eq_of_no_outside_nbr [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α) {U : Set V} {v : U}
    (hno : ∀ w : V, G.Adj v.1 w → w ∈ U) :
    listRestrict G L a U v = L v.1 := by
  ext c; simp only [mem_listRestrict_iff, and_iff_left_iff_imp]
  exact fun _ w hvw hwU ↦ absurd (hno w hvw) hwU

/-- Pullback of a graph colouring along a graph isomorphism `e : G ≃g H`. -/
def isoColoring {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : H.Coloring α) : G.Coloring α :=
  Coloring.mk (fun x ↦ c (e x)) fun {_ _} hxy ↦ c.valid (e.map_adj_iff.mpr hxy)

/-- Pointwise evaluation of `isoColoring`. -/
@[simp]
lemma isoColoring_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : H.Coloring α) (x : V) : isoColoring e c x = c (e x) := by rfl

/-- Pulling back a list-respecting colouring along an isomorphism respects the pulled-back lists. -/
lemma isoColoring_respectsList {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {c : H.Coloring α} (hc : c.RespectsList L) :
    (isoColoring e c).RespectsList (fun x ↦ L (e x)) := fun x ↦ hc (e x)

/-- Unfrozenness transports along a graph isomorphism. -/
lemma isoColoring_isVertexUnfrozen {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {c : H.Coloring α} {y : W} (hu : IsVertexUnfrozen H L c y) :
    IsVertexUnfrozen G (fun x ↦ L (e x)) (isoColoring e c) (e.symm y) :=
  let ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  ⟨col, by simpa using hcolL, by rw [isoColoring_apply]; simpa using hcolne,
    fun u hu_adj ↦ hcolnbr (e u) (by simpa using e.map_adj_iff.mpr hu_adj)⟩

/-- A `+t`-list assignment transports along a graph isomorphism. -/
lemma isoColoring_isPlusList [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {L : W → Finset α} {t : ℕ} (hplus : IsPlusList H L t) :
    IsPlusList G (fun x ↦ L (e x)) t := fun x ↦ by
  rw [isPlusListAt_iff, ← e.degree_eq x]; exact isPlusListAt_iff.mp (hplus (e x))

/-- Transporting an `L`-recolouring sequence along a graph isomorphism. -/
lemma seq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {a b : H.Coloring α} {seq : List (G.Coloring α)}
    (hseq : IsListRecoloringSeqFrom (fun x ↦ L (e x)) (isoColoring e a) (isoColoring e b) seq) :
    IsListRecoloringSeqFrom L a b (seq.map (isoColoring e.symm)) := by
  have hiso : ∀ d : H.Coloring α, isoColoring e.symm (isoColoring e d) = d := fun d ↦ by
    ext y; simp
  refine ⟨⟨?_, by simp [hseq.1.2.1, hiso], by simp [hseq.1.2.2, hiso]⟩, fun d hd ↦ ?_⟩
  · rw [isRecoloringSeq_iff, List.isChain_map]
    exact hseq.1.1.imp fun c₁ c₂ ⟨v, hv⟩ ↦
      ⟨e v, fun y hy ↦ by
        rw [isoColoring_apply, isoColoring_apply]
        exact hv (e.symm y) fun h ↦ hy (by simpa using congrArg e h)⟩
  · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hd
    intro y; rw [isoColoring_apply]; simpa using hseq.2 c hc_mem (e.symm y)

/-- A degree-`1` vertex has a unique neighbour. -/
lemma adj_eq_of_deg_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v z : V} (hd : G.degree u = 1) (huv : G.Adj u v) (huz : G.Adj u z) : z = v := by
  classical
  have hs : G.neighborFinset u = {v} := (Finset.eq_of_subset_of_card_le (by simp [huv])
    (by simp [G.card_neighborFinset_eq_degree, hd])).symm
  simpa [hs] using (G.mem_neighborFinset u z).mpr huz

/-- Any neighbour of a degree-`2` vertex equals one of its two distinct neighbours. -/
lemma adj_eq_or_of_deg_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v₁ v₂ z : V} (hd : G.degree u = 2) (h1 : G.Adj u v₁) (h2 : G.Adj u v₂)
    (hne : v₁ ≠ v₂) (huz : G.Adj u z) : z = v₁ ∨ z = v₂ := by
  classical
  have hs : G.neighborFinset u = {v₁, v₂} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, h1, h2])
    (by simp [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hd])).symm
  simpa [hs] using (G.mem_neighborFinset u z).mpr huz

/-- A cut vertex `v` in a block `B` has at least one neighbour outside `B`. -/
lemma exists_adj_notMem_of_isCutVertex [Finite V] {G : SimpleGraph V}
    {B : Set V} {v : V} (hB : G.IsBlock B) (hvB : v ∈ B) (hv_cut : G.IsCutVertex v) :
    ∃ u : V, u ∉ B ∧ G.Adj v u := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hne12, hv1, hv2⟩ := hv_cut.exists_isBlock_ne
  obtain ⟨C, hC, hCB, hvC⟩ : ∃ C, G.IsBlock C ∧ C ≠ B ∧ v ∈ C :=
    if h1 : B₁ = B then ⟨B₂, hB₂, fun h2 ↦ hne12 (h1.trans h2.symm), hv2⟩
    else ⟨B₁, hB₁, h1, hv1⟩
  obtain ⟨u, huC, hvu⟩ := hC.exists_adj_of_ne hB hCB hvC hvB
  refine ⟨u, fun huB ↦ hvu.ne' ?_, hvu⟩
  exact hB.inter_subsingleton hC hCB.symm ⟨huB, huC⟩ ⟨hvB, hvC⟩

/-- Non-cut vertices of an endblock have all their neighbours inside the endblock. -/
lemma no_adj_outside_endblock {G : SimpleGraph V} {B : Set V} {v : V}
    (hB : G.IsBlock B) (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v)
    {z w : V} (hzB : z ∈ B) (hzv : z ≠ v) (hzw : G.Adj z w) : w ∈ B :=
  forall_adj_mem_isBlock_of_not_isCutVertex hB hzB (fun hc ↦ hzv (huniq z hzB hc)) hzw

/-- Inserting a vertex adjacent to a vertex of a connected induced subgraph keeps it connected. -/
lemma connected_induce_insert_of_adj {G : SimpleGraph V} {S : Set V} {x v : V}
    (hconn : (G.induce S).Connected) (hvS : v ∈ S) (hxv : G.Adj x v) :
    (G.induce (insert x S)).Connected := by
  have : Nonempty (insert x S : Set V) := ⟨⟨v, Set.mem_insert_of_mem x hvS⟩⟩
  have hv_reach : ∀ z : (insert x S : Set V),
      (G.induce (insert x S)).Reachable z ⟨v, Set.mem_insert_of_mem x hvS⟩ := fun ⟨z, hz⟩ ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hzS
    · exact Adj.reachable hxv
    · obtain ⟨p⟩ := hconn.preconnected ⟨z, hzS⟩ ⟨v, hvS⟩
      let f : G.induce S →g G.induce (insert x S) :=
        ⟨fun w ↦ ⟨w.1, Set.mem_insert_of_mem x w.2⟩, fun h ↦ h⟩
      exact ⟨p.map f⟩
  exact Connected.mk fun a b ↦ (hv_reach a).trans (hv_reach b).symm

/-- Inserting a non-neighbour `y` leaves the induced-subgraph degree of `z ∈ S` unchanged. -/
lemma degree_induce_insert_of_not_adj {G : SimpleGraph V}
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    {y : V} [Fintype (insert y S : Set V)] [DecidableRel (G.induce (insert y S)).Adj]
    {z : V} (hzS : z ∈ S) (hzy : ¬ G.Adj z y) :
    (G.induce (insert y S)).degree ⟨z, Set.mem_insert_of_mem y hzS⟩ =
      (G.induce S).degree ⟨z, hzS⟩ := by
  classical
  rw [← (G.induce (insert y S)).card_neighborFinset_eq_degree,
    ← (G.induce S).card_neighborFinset_eq_degree]
  refine (Finset.card_bij
    (fun (w : S) _ ↦ (⟨w.1, Set.mem_insert_of_mem y w.2⟩ : (insert y S : Set V)))
    (fun (w : S) hw ↦ (mem_neighborFinset (G.induce (insert y S))
        ⟨z, Set.mem_insert_of_mem y hzS⟩ ⟨w.1, Set.mem_insert_of_mem y w.2⟩).mpr
      ((mem_neighborFinset (G.induce S) ⟨z, hzS⟩ w).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    fun w hw ↦ ?_).symm
  have hzw : G.Adj z w.1 := (mem_neighborFinset (G.induce (insert y S)) _ _).mp hw
  have hwS : w.1 ∈ S := (Set.mem_insert_iff.mp w.2).resolve_left fun hwy ↦ hzy (hwy ▸ hzw)
  exact ⟨⟨w.1, hwS⟩, (mem_neighborFinset _ _ _).mpr hzw, Subtype.ext rfl⟩

/-- Inserting a new neighbour `y ∉ S` increases the induced-subgraph degree of `z ∈ S` by `1`. -/
lemma degree_induce_insert_of_adj {G : SimpleGraph V}
    {S : Set V} [Fintype S] [DecidableRel (G.induce S).Adj]
    {y : V} (hyS : y ∉ S) [Fintype (insert y S : Set V)]
    [DecidableRel (G.induce (insert y S)).Adj] {z : V} (hzS : z ∈ S) (hzy : G.Adj z y) :
    (G.induce (insert y S)).degree ⟨z, Set.mem_insert_of_mem y hzS⟩ =
      (G.induce S).degree ⟨z, hzS⟩ + 1 := by
  classical
  rw [← (G.induce (insert y S)).card_neighborFinset_eq_degree,
    ← (G.induce S).card_neighborFinset_eq_degree]
  let y' : (insert y S : Set V) := ⟨y, Set.mem_insert y S⟩
  have hy'_mem : y' ∈ (G.induce (insert y S)).neighborFinset ⟨z, Set.mem_insert_of_mem y hzS⟩ :=
    (mem_neighborFinset _ _ _).mpr hzy
  have heq : ((G.induce S).neighborFinset ⟨z, hzS⟩).card =
      (((G.induce (insert y S)).neighborFinset
        ⟨z, Set.mem_insert_of_mem y hzS⟩).erase y').card :=
    Finset.card_bij
      (fun (w : S) _ ↦ (⟨w.1, Set.mem_insert_of_mem y w.2⟩ : (insert y S : Set V)))
      (fun (w : S) hw ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hyS ((show w.1 = y from by simpa [y'] using congrArg Subtype.val h) ▸ w.2),
        (mem_neighborFinset (G.induce (insert y S))
            ⟨z, Set.mem_insert_of_mem y hzS⟩ ⟨w.1, Set.mem_insert_of_mem y w.2⟩).mpr
          ((mem_neighborFinset (G.induce S) ⟨z, hzS⟩ w).mp hw)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      fun w hw ↦ by
        obtain ⟨hne, hadj⟩ := Finset.mem_erase.mp hw
        have hwS : w.1 ∈ S :=
          (Set.mem_insert_iff.mp w.2).resolve_left fun h ↦ hne (Subtype.ext h)
        exact ⟨⟨w.1, hwS⟩,
          (mem_neighborFinset (G.induce S) ⟨z, hzS⟩ ⟨w.1, hwS⟩).mpr
            ((mem_neighborFinset (G.induce (insert y S)) _ _).mp hadj),
          Subtype.ext rfl⟩
  have hc := Finset.card_erase_add_one hy'_mem
  omega

/-- Inserting an element `u ∉ S` increases the subtype cardinality by `1`. -/
lemma card_insert_set {S : Set V} [Fintype S] {u : V} (hu : u ∉ S)
    [Fintype (insert u S : Set V)] :
    Fintype.card (insert u S : Set V) = Fintype.card S + 1 := by
  classical
  let e : (insert u S : Set V) ≃ Option S :=
    { toFun := fun x ↦ if hx : x.1 = u then none else
        some ⟨x.1, (Set.mem_insert_iff.mp x.2).resolve_left hx⟩
      invFun := fun | none => ⟨u, Set.mem_insert u S⟩ | some y => ⟨y.1, Set.mem_insert_of_mem u y.2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [hxu]
      right_inv := fun
        | none => by simp
        | some y => by
          have hne : y.1 ≠ u := fun h ↦ hu (h ▸ y.2)
          simp [hne] }
  rw [Fintype.card_congr e, Fintype.card_option]

/-- Cardinality of `(B \ {v, x})ᶜ` for two distinct elements `v, x ∈ B`. -/
lemma card_compl_sdiff_pair [Fintype V] {B : Set V} [Fintype B]
    {v x : V} (hvB : v ∈ B) (hxB : x ∈ B) (hvx : v ≠ x)
    [Fintype ((B \ ({v, x} : Set V))ᶜ : Set V)] :
    Fintype.card ((B \ ({v, x} : Set V))ᶜ : Set V) =
      Fintype.card V - (Fintype.card B - 2) := by
  classical
  have hB : (Set.toFinset B).card = Fintype.card B := Set.toFinset_card B
  have hdiff : (Set.toFinset (B \ ({v, x} : Set V))).card = Fintype.card B - 2 := by
    have hsub : ({v, x} : Finset V) ⊆ Set.toFinset B := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Set.mem_toFinset]
      rcases hz with rfl | rfl <;> assumption
    have hEq : Set.toFinset (B \ ({v, x} : Set V)) = Set.toFinset B \ {v, x} := by
      ext z; simp
    rw [hEq, Finset.card_sdiff_of_subset hsub, Finset.card_pair hvx, hB]
  have hcompl : (Set.toFinset ((B \ ({v, x} : Set V))ᶜ)).card =
      Fintype.card V - (Set.toFinset (B \ ({v, x} : Set V))).card := by
    rw [Set.toFinset_compl, Finset.card_compl]
  rw [← Set.toFinset_card, hcompl, hdiff]

/-- If `u ∉ B`, then `|B| + 1 ≤ |V|`. -/
lemma card_lt_of_notMem [Fintype V] {B : Set V} [Fintype B] {u : V} (huB : u ∉ B) :
    Fintype.card B + 1 ≤ Fintype.card V := by
  classical
  have h := card_insert_set (S := B) huB
  have hle : Fintype.card (insert u B : Set V) ≤ Fintype.card V := by
    rw [← Set.toFinset_card]; exact Finset.card_le_univ _
  omega

end SharedHelpers

section PathStructure

variable {W : Type*}

private def walkPenult {H : SimpleGraph W} : ∀ {a b : W} (Q : H.Walk a b), ¬ Q.Nil → W
  | _, _, .nil, hne => (hne Walk.Nil.nil).elim
  | a, _, .cons _ .nil, _ => a
  | _, _, .cons _ (.cons h r), _ => walkPenult (.cons h r) (by simp)

private lemma walkPenult_props {H : SimpleGraph W} :
    ∀ {a b : W} (Q : H.Walk a b) (hne : ¬ Q.Nil), Q.IsPath →
      H.Adj (walkPenult Q hne) b ∧ walkPenult Q hne ∈ Q.support ∧
      ∀ z ∈ Q.support, z ≠ a → z ≠ b →
        ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ H.Adj z u₁ ∧ H.Adj z u₂ ∧
          u₁ ∈ Q.support ∧ u₂ ∈ Q.support ∧ u₁ ≠ b ∧ (u₂ = b → z = walkPenult Q hne)
  | _, _, .nil, hne, _ => (hne Walk.Nil.nil).elim
  | a, b, .cons h .nil, _, _ =>
    ⟨h, by simp [walkPenult], fun z hz hza hzb ↦ by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      exact (hz.elim hza hzb).elim⟩
  | a, b, .cons (v := c) h₁₂ (.cons (v := d) h₂₃ r), _, hpath => by
    have hpath_r : (Walk.cons h₂₃ r).IsPath := hpath.of_cons
    have ha_not : a ∉ (Walk.cons h₂₃ r).support := by
      have hnd := hpath.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd; exact hnd.1
    obtain ⟨hpen_adj, hpen_mem, hrec⟩ := walkPenult_props (.cons h₂₃ r) (by simp) hpath_r
    refine ⟨hpen_adj, List.mem_cons_of_mem a hpen_mem, fun z hz hza hzb ↦ ?_⟩
    have hz_r : z ∈ (Walk.cons h₂₃ r).support :=
      (List.mem_cons.mp (Walk.support_cons h₁₂ (.cons h₂₃ r) ▸ hz)).resolve_left hza
    by_cases hzc : z = c
    · subst hzc
      refine ⟨a, d,
        fun had ↦ ha_not (by rw [had]; exact List.mem_cons_of_mem z r.start_mem_support),
        h₁₂.symm, h₂₃, Walk.start_mem_support _,
        List.mem_cons_of_mem a (List.mem_cons_of_mem z r.start_mem_support),
        fun hab ↦ ha_not (by rw [hab]; exact (Walk.cons h₂₃ r).end_mem_support), fun hdb ↦ ?_⟩
      cases r with
      | nil => rfl
      | cons h₃₄ r' =>
        exfalso
        have hnd := hpath_r.of_cons.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (by rw [hdb]; exact r'.end_mem_support)
    · obtain ⟨u₁, u₂, hne12, hadj1, hadj2, hm1, hm2, h1b, h2b⟩ := hrec z hz_r hzc hzb
      exact ⟨u₁, u₂, hne12, hadj1, hadj2, List.mem_cons_of_mem a hm1,
        List.mem_cons_of_mem a hm2, h1b, h2b⟩

/-- A finite connected graph with maximum degree `≤ 2` and a degree-`1` vertex `x₀` is a spanning
path starting at `x₀`. -/
lemma path_of_connected_deg_le_two_of_deg_one [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hconn : H.Connected) (hmax : ∀ z : W, H.degree z ≤ 2)
    {x₀ : W} (hx₀ : H.degree x₀ = 1) :
    ∃ (y : W) (Q : H.Walk x₀ y),
      Q.IsPath ∧ 1 ≤ Q.length ∧ H.degree y = 1 ∧ y ≠ x₀ ∧
      (∀ z : W, z ∈ Q.support) ∧ (∀ z : W, z ≠ x₀ → z ≠ y → H.degree z = 2) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (y : W) (Q : H.Walk x₀ y), Q.IsPath ∧ Q.length = k
  have hP0 : P 0 := ⟨x₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  let k := Nat.findGreatest P (Fintype.card W)
  have hPk : P k := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) hP0
  obtain ⟨y, Q, hQ_path, hQ_len⟩ := hPk
  have hQ_pos : 1 ≤ Q.length := by
    have hne : (H.neighborFinset x₀).Nonempty :=
      Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree, hx₀]; omega)
    obtain ⟨v₀, hv₀⟩ := hne
    have hxv : H.Adj x₀ v₀ := (H.mem_neighborFinset x₀ v₀).mp hv₀
    have hP1 : P 1 := ⟨v₀, Walk.cons hxv Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hxv.ne]), rfl⟩
    have hcard_ge : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨x₀⟩
    have hk1 : 1 ≤ k := Nat.le_findGreatest hcard_ge hP1
    omega
  have hQ_notNil : ¬ Q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have hy_ne : y ≠ x₀ := by
    intro hyx; subst hyx
    cases Q with
    | nil => simp at hQ_pos
    | cons h r =>
      have hnd := hQ_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 r.end_mem_support
  obtain ⟨hpen_adj, hpen_mem, hintern⟩ := walkPenult_props Q hQ_notNil hQ_path
  let p := walkPenult Q hQ_notNil
  have hnbr_y_supp : ∀ w : W, H.Adj y w → w ∈ Q.support := fun w hyw ↦ by
    by_contra hwQ
    let Q' : H.Walk x₀ w := Q.concat hyw
    have hQ'_path : Q'.IsPath := hQ_path.concat hwQ hyw
    have hQ'_len : Q'.length = k + 1 := by rw [Walk.length_concat, hQ_len]
    have hle_card : k + 1 ≤ Fintype.card W := by
      have hnd := hQ'_path.support_nodup.length_le_card
      rw [Walk.length_support, hQ'_len] at hnd; omega
    have hlt := Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hle_card
    exact hlt ⟨w, Q', hQ'_path, hQ'_len⟩
  have hy_deg : H.degree y = 1 := by
    have hsub : H.neighborFinset y = {p} := by
      ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
      refine ⟨fun hyw ↦ ?_, fun hw ↦ hw ▸ hpen_adj.symm⟩
      by_contra hwp
      have hwQ := hnbr_y_supp w hyw
      have hwy : w ≠ y := hyw.ne'
      by_cases hwx : w = x₀
      · subst hwx
        cases Q with
        | nil => simp at hQ_pos
        | cons h₁ r =>
          cases r with
          | nil => exact hwp rfl
          | cons h₂ r' =>
            have h1 := adj_eq_of_deg_one hx₀ h₁ hyw.symm
            have hnd := hQ_path.of_cons.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (h1 ▸ r'.end_mem_support)
      · obtain ⟨u₁, u₂, hne12, hadj1, hadj2, _, _, h1y, h2y⟩ := hintern w hwQ hwx hwy
        have hy_ne2 : y ≠ u₂ := fun h ↦ hwp (h2y h.symm)
        have h3 : ({u₁, u₂, y} : Finset W) ⊆ H.neighborFinset w := by
          simp [Finset.insert_subset_iff, hadj1, hadj2, hyw.symm]
        have hc := Finset.card_le_card h3
        rw [Finset.card_insert_of_notMem (by simp [hne12, h1y]),
          Finset.card_pair hy_ne2.symm, H.card_neighborFinset_eq_degree] at hc
        have := hmax w; omega
    rw [← H.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
  have hdeg_int : ∀ z ∈ Q.support, z ≠ x₀ → z ≠ y → H.degree z = 2 := fun z hz hzx hzy ↦ by
    obtain ⟨u₁, u₂, hne12, hadj1, hadj2, _, _, _, _⟩ := hintern z hz hzx hzy
    have h2 : ({u₁, u₂} : Finset W) ⊆ H.neighborFinset z := by
      simp [Finset.insert_subset_iff, hadj1, hadj2]
    have hc := Finset.card_le_card h2
    rw [Finset.card_pair hne12, H.card_neighborFinset_eq_degree] at hc
    have := hmax z; omega
  have hclosed : ∀ z ∈ Q.support, ∀ w : W, H.Adj z w → w ∈ Q.support := fun z hz w hzw ↦ by
    by_cases hzx : z = x₀
    · rcases hzx with rfl
      cases Q with
      | nil => simp at hQ_pos
      | cons h₁ r =>
        rw [adj_eq_of_deg_one hx₀ h₁ hzw]
        exact List.mem_cons_of_mem z r.start_mem_support
    · by_cases hzy : z = y
      · subst hzy; exact hnbr_y_supp w hzw
      · obtain ⟨u₁, u₂, hne12, hadj1, hadj2, hm1, hm2, _, _⟩ := hintern z hz hzx hzy
        rcases adj_eq_or_of_deg_two (hdeg_int z hz hzx hzy) hadj1 hadj2 hne12 hzw with rfl | rfl
        · exact hm1
        · exact hm2
  have hcov : ∀ z : W, z ∈ Q.support := fun z ↦ by
    obtain ⟨R⟩ := hconn.preconnected x₀ z
    have hmem : ∀ {a b : W} (R : H.Walk a b), a ∈ Q.support → b ∈ Q.support := fun R ha ↦ by
      induction R with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
    exact hmem R Q.start_mem_support
  exact ⟨y, Q, hQ_path, hQ_pos, hy_deg, hy_ne, hcov, fun z hzx hzy ↦ hdeg_int z (hcov z) hzx hzy⟩

end PathStructure

section CliqueEndblock

variable {V α : Type*}

private lemma clique_induce_exists_seq_of_union_gt [DecidableEq α] {G : SimpleGraph V}
    {B : Set V} [Fintype B] [DecidableRel (G.induce B).Adj]
    (hcardB : 2 ≤ Fintype.card B)
    (hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    {L' : B → Finset α} (hplus : IsPlusList (G.induce B) L' 1)
    (hgt : Fintype.card B < (Finset.univ.biUnion L').card)
    {a b : (G.induce B).Coloring α} (ha : a.RespectsList L') (hb : b.RespectsList L') :
    ∃ seq : List ((G.induce B).Coloring α),
      IsListRecoloringSeqFrom L' a b seq ∧ seq.length - 1 ≤ 3 * Fintype.card B / 2 + 2 := by
  classical
  let e : (⊤ : SimpleGraph B) ≃g G.induce B :=
    ⟨Equiv.refl B, fun {x y} ↦
      ⟨fun h heq ↦ by subst heq; exact G.loopless.irrefl x.1 h,
       fun h ↦ hclique x.1 x.2 y.1 y.2 (fun heq ↦ h (Subtype.ext heq))⟩⟩
  have hplus' := isoColoring_isPlusList e hplus
  obtain ⟨seq, hseq, hlen⟩ := clique_exists_seq_of_union_card_gt hcardB hplus'
    (by simpa [e] using hgt) (a := isoColoring e a) (b := isoColoring e b)
    (isoColoring_respectsList e ha) (isoColoring_respectsList e hb)
  exact ⟨seq.map (isoColoring e.symm), seq_of_iso e hseq, by simpa using hlen⟩

private lemma clique_recolor_u_for_union_gt [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hplus : IsPlusList G L 1)
    {B : Set V} [Fintype B] {v u : V}
    (hB : G.IsBlock B) (hvB : v ∈ B) (huniq : ∀ w ∈ B, G.IsCutVertex w → w = v)
    (hcardB : 3 ≤ Fintype.card B)
    (hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (huB : u ∉ B) (hvu : G.Adj v u)
    {a₁ : G.Coloring α} (ha₁ : a₁.RespectsList L) (hu₁ : IsVertexUnfrozen G L a₁ u) :
    ∃ (a₂ : G.Coloring α) (s₂ : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a₁ a₂ s₂ ∧ a₂.RespectsList L ∧
      IsVertexUnfrozen G L a₂ u ∧ s₂.length - 1 ≤ 1 ∧
      Fintype.card B < (Finset.univ.biUnion (listRestrict G L a₂ B)).card := by
  classical
  by_cases hgt : Fintype.card B < (Finset.univ.biUnion (listRestrict G L a₁ B)).card
  · exact ⟨a₁, [a₁], IsListRecoloringSeqFrom.refl ha₁, ha₁, hu₁, by simp, hgt⟩
  push Not at hgt
  have hdegB : ∀ z : B, (G.induce B).degree z = Fintype.card B - 1 := fun z ↦ by
    have hs : (G.induce B).neighborFinset z = Finset.univ.erase z := by
      ext w; simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.ne', fun h ↦ hclique z.1 z.2 w.1 w.2 (fun heq ↦ h (Subtype.ext heq.symm))⟩
    rw [← (G.induce B).card_neighborFinset_eq_degree, hs,
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
  have hcard_ge : ∀ z : B, Fintype.card B ≤ (listRestrict G L a₁ B z).card := fun z ↦ by
    have hp := isPlusListAt_listRestrict a₁ B (hplus z.1)
    rw [isPlusListAt_iff, hdegB z] at hp; omega
  let S₀ := listRestrict G L a₁ B ⟨v, hvB⟩
  have hS₀_sub : S₀ ⊆ Finset.univ.biUnion (listRestrict G L a₁ B) :=
    Finset.subset_biUnion_of_mem (listRestrict G L a₁ B) (Finset.mem_univ (⟨v, hvB⟩ : B))
  have hS₀_eq : S₀ = Finset.univ.biUnion (listRestrict G L a₁ B) :=
    Finset.eq_of_subset_of_card_le hS₀_sub (hgt.trans (hcard_ge ⟨v, hvB⟩))
  have hS₀_card : S₀.card = Fintype.card B :=
    le_antisymm (hS₀_eq ▸ hgt) (hcard_ge ⟨v, hvB⟩)
  have hno_drop : ¬ (a₁ u ∈ L v →
      ∃ u' : V, u' ≠ u ∧ G.Adj v u' ∧ u' ∉ B ∧ a₁ u' = a₁ u) := fun hdrop ↦ by
    have h2 := isPlusListAt_listRestrict_plusTwo_of_drop a₁ B (v := ⟨v, hvB⟩)
      (hplus v) hvu huB hdrop
    rw [isPlusListAt_iff, hdegB ⟨v, hvB⟩] at h2
    change _ ≤ S₀.card at h2; omega
  push Not at hno_drop
  obtain ⟨hau_Lv, huniq_out⟩ := hno_drop
  have hau_notS₀ : a₁ u ∉ S₀ := fun h ↦
    (mem_listRestrict_iff.mp h).2 u hvu huB rfl
  obtain ⟨z₀, hz₀_ne⟩ : ∃ z₀ : B, z₀.1 ≠ v := by
    have hpos : 0 < ((Finset.univ : Finset B).erase ⟨v, hvB⟩).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hpos
    exact ⟨z₀, fun h ↦ (Finset.mem_erase.mp hz₀).1 (Subtype.ext h)⟩
  have hz₀_eq : listRestrict G L a₁ B z₀ = S₀ := by
    have hsub : listRestrict G L a₁ B z₀ ⊆ S₀ := hS₀_eq ▸
      Finset.subset_biUnion_of_mem (listRestrict G L a₁ B) (Finset.mem_univ z₀)
    exact Finset.eq_of_subset_of_card_le hsub (hS₀_card ▸ hcard_ge z₀)
  obtain ⟨a₂, s₂, hs₂, ha₂u, ha₂_o, hl₂⟩ := recolor_step_from_unfrozen ha₁ u hu₁
  have ha₂L := hs₂.2 a₂ (List.mem_of_getLast? hs₂.1.2.2)
  have hz₀_a₂ : listRestrict G L a₂ B z₀ = S₀ := by
    have h1 := listRestrict_eq_of_no_outside_nbr (L := L) a₂ (U := B) (v := z₀)
      fun w hw ↦ no_adj_outside_endblock hB huniq z₀.2 hz₀_ne hw
    have h2 := listRestrict_eq_of_no_outside_nbr (L := L) a₁ (U := B) (v := z₀)
      fun w hw ↦ no_adj_outside_endblock hB huniq z₀.2 hz₀_ne hw
    rw [h1, ← h2, hz₀_eq]
  have hau_a₂ : a₁ u ∈ listRestrict G L a₂ B ⟨v, hvB⟩ := by
    refine mem_listRestrict_iff.mpr ⟨hau_Lv, fun w hvw hwB ↦ ?_⟩
    by_cases hwu : w = u
    · exact hwu ▸ ha₂u
    · rw [ha₂_o w hwu]; exact huniq_out w hwu hvw hwB
  have hsub_u : insert (a₁ u) S₀ ⊆ Finset.univ.biUnion (listRestrict G L a₂ B) :=
    Finset.insert_subset
      (Finset.mem_biUnion.mpr ⟨⟨v, hvB⟩, Finset.mem_univ _, hau_a₂⟩)
      (hz₀_a₂ ▸ Finset.subset_biUnion_of_mem (listRestrict G L a₂ B) (Finset.mem_univ z₀))
  have hgt₂ : Fintype.card B < (Finset.univ.biUnion (listRestrict G L a₂ B)).card := by
    have hle := Finset.card_le_card hsub_u
    rw [Finset.card_insert_of_notMem hau_notS₀, hS₀_card] at hle; omega
  exact ⟨a₂, s₂, hs₂, ha₂L, isVertexUnfrozen_of_recolor_self ha₁ ha₂u ha₂_o, by omega, hgt₂⟩

private lemma clique_paw_arith_bound {n k m₂ : ℕ} (hk3 : 3 ≤ k) (hkn : k + 1 ≤ n)
    (hm₂ : m₂ ≤ n) :
    2 * (n - 1) + 1 + (3 * k / 2 + 2) + ((3 * m₂ ^ 2 + 9 * m₂) / 2 + 35) ≤ 10 * n ^ 2 := by
  have hn4 : 4 ≤ n := by omega
  have hsub : n - 1 + 1 = n := by omega
  have hsq_le : 3 * m₂ ^ 2 + 9 * m₂ ≤ 3 * n ^ 2 + 9 * n := by nlinarith
  have hdiv1 : (3 * m₂ ^ 2 + 9 * m₂) / 2 ≤ (3 * n ^ 2 + 9 * n) / 2 := Nat.div_le_div_right hsq_le
  have hdiv2 : 3 * k / 2 ≤ 2 * n := by omega
  have hdiv3 : (3 * n ^ 2 + 9 * n) / 2 * 2 ≤ 3 * n ^ 2 + 9 * n := Nat.div_mul_le_self _ 2
  nlinarith

/-- Clique endblock reduction: if an endblock `B` induces a clique of order at least `3`
with unique cut vertex `v`, then any two unfrozen `+1`-list colourings are connected by an
`L`-recolouring sequence of length at most `10 * |V|^2` (given the strong induction hypothesis
on smaller connected induced subgraphs of maximum degree at least `3`). -/
theorem endblock_clique_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {B : Set V} [Fintype B] {v : V}
    (hB : G.IsBlock B) (hvB : v ∈ B) (hv_cut : G.IsCutVertex v)
    (huniq : ∀ u ∈ B, G.IsCutVertex u → u = v)
    (hcardB : 3 ≤ Fintype.card B)
    (hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hIH : ∀ (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj],
      Fintype.card S < Fintype.card V →
      (G.induce S).Connected →
      (∃ w : S, 3 ≤ (G.induce S).degree w) →
      ∀ (L' : S → Finset α), IsPlusList (G.induce S) L' 1 →
      ∀ (a' b' : (G.induce S).Coloring α),
        a'.RespectsList L' → b'.RespectsList L' →
        IsColoringUnfrozen (G.induce S) L' a' →
        IsColoringUnfrozen (G.induce S) L' b' →
        ∃ seq : List ((G.induce S).Coloring α),
          IsListRecoloringSeqFrom L' a' b' seq ∧ seq.length - 1 ≤ 10 * Fintype.card S ^ 2) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 10 * Fintype.card V ^ 2 := by
  classical
  obtain ⟨u, huB, hvu⟩ := exists_adj_notMem_of_isCutVertex hB hvB hv_cut
  have hcard_le : Fintype.card B + 1 ≤ Fintype.card V := card_lt_of_notMem huB
  obtain ⟨a₁, s₁, hs₁, hua₁, hl₁⟩ := exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua u
  obtain ⟨b₁, sb, hsb, hub₁, hlb⟩ := exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub u
  have ha₁L := hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2)
  have hb₁L := hsb.2 b₁ (List.mem_of_getLast? hsb.1.2.2)
  obtain ⟨a₂, s₂, hs₂, ha₂L, hua₂, hl₂, hgt₂⟩ :=
    clique_recolor_u_for_union_gt hplus hB hvB huniq hcardB hclique huB hvu ha₁L hua₁
  -- Choose `x ∈ B \ {v}` so `b₁ y ≠ a₂ v` for all `y ∈ B \ {v, x}`.
  have hcard_univ_B : (Finset.univ : Finset B).card = Fintype.card B := Finset.card_univ
  obtain ⟨x, hxB, hxv, hb₁_ne⟩ :
      ∃ x : V, x ∈ B ∧ x ≠ v ∧ ∀ y ∈ B, y ≠ v → y ≠ x → b₁ y ≠ a₂ v := by
    by_cases hex : ∃ x₀ ∈ B, x₀ ≠ v ∧ b₁ x₀ = a₂ v
    · obtain ⟨x₀, hx₀B, hx₀v, hbx₀⟩ := hex
      exact ⟨x₀, hx₀B, hx₀v, fun y hyB _ hyx hby ↦
        b₁.valid (hclique y hyB x₀ hx₀B hyx) (hby.trans hbx₀.symm)⟩
    · push Not at hex
      have hpos : 0 < ((Finset.univ : Finset B).erase ⟨v, hvB⟩).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ_B]; omega
      obtain ⟨⟨x₀, hx₀B⟩, hx₀m⟩ := Finset.card_pos.mp hpos
      have hx₀v : x₀ ≠ v := fun h ↦ (Finset.mem_erase.mp hx₀m).1 (Subtype.ext h)
      exact ⟨x₀, hx₀B, hx₀v, fun y hyB hyv _ ↦ hex y hyB hyv⟩
  -- Pick `col_x ∈ L x` avoiding `{a₂ v} ∪ b₁(B \ {v, x})`.
  have hdeg_x : G.degree x = Fintype.card B - 1 := by
    have hs : G.neighborFinset x = (Set.toFinset B).erase x := by
      ext z; simp only [mem_neighborFinset, Finset.mem_erase, Set.mem_toFinset]
      exact ⟨fun h ↦ ⟨h.ne', no_adj_outside_endblock hB huniq hxB hxv h⟩,
        fun ⟨hne, hzB⟩ ↦ hclique x hxB z hzB hne.symm⟩
    rw [← G.card_neighborFinset_eq_degree, hs,
      Finset.card_erase_of_mem (Set.mem_toFinset.mpr hxB), Set.toFinset_card]
  let rem : Finset B := ((Finset.univ : Finset B).erase ⟨v, hvB⟩).erase ⟨x, hxB⟩
  have hrem_card : rem.card = Fintype.card B - 2 := by
    have hmem : (⟨x, hxB⟩ : B) ∈ (Finset.univ : Finset B).erase ⟨v, hvB⟩ :=
      Finset.mem_erase.mpr ⟨fun h ↦ hxv (Subtype.mk.inj h), Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _), hcard_univ_B]
    omega
  let forb : Finset α := insert (a₂ v) (rem.image fun y ↦ b₁ y.1)
  have hforb_lt : forb.card < (L x).card := by
    have h1 : forb.card ≤ (rem.image fun y ↦ b₁ y.1).card + 1 := Finset.card_insert_le _ _
    have h2 : (rem.image fun y ↦ b₁ y.1).card ≤ rem.card := Finset.card_image_le
    have h3 := isPlusListAt_iff.mp (hplus x); omega
  obtain ⟨col_x, hcol_xL, hcol_x_not⟩ := exists_mem_notMem_finset hforb_lt
  have hcol_ne_v : col_x ≠ a₂ v := fun h ↦ hcol_x_not (h ▸ Finset.mem_insert_self _ _)
  have hcol_ne_rem : ∀ y ∈ B, y ≠ v → y ≠ x → col_x ≠ b₁ y := fun y hyB hyv hyx hEq ↦ by
    apply hcol_x_not
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨y, hyB⟩, ?_, hEq.symm⟩)
    exact Finset.mem_erase.mpr ⟨fun h ↦ hyx (Subtype.mk.inj h),
      Finset.mem_erase.mpr ⟨fun h ↦ hyv (Subtype.mk.inj h), Finset.mem_univ _⟩⟩
  -- Build `a'` on `G.induce B` and recolour `a₂|_B → a'`.
  let fB : B → α := fun z ↦ if z.1 = v then a₂ v else if z.1 = x then col_x else b₁ z.1
  have hfB_val : ∀ {z₁ z₂ : B}, (G.induce B).Adj z₁ z₂ → fB z₁ ≠ fB z₂ := fun {z₁ z₂} h ↦ by
    have hne : z₁.1 ≠ z₂.1 := (show G.Adj z₁.1 z₂.1 from h).ne
    dsimp only [fB]
    split_ifs with h1v h2v h2x h1x h2v' h2x'
    · exact absurd (h1v.trans h2v.symm) hne
    · exact hcol_ne_v.symm
    · exact (hb₁_ne z₂.1 z₂.2 h2v h2x).symm
    · exact hcol_ne_v
    · exact absurd (h1x.trans h2x'.symm) hne
    · exact hcol_ne_rem z₂.1 z₂.2 h2v' h2x'
    · exact hb₁_ne z₁.1 z₁.2 h1v h1x
    · exact (hcol_ne_rem z₁.1 z₁.2 h1v h1x).symm
    · exact b₁.valid h
  let a' : (G.induce B).Coloring α := Coloring.mk fB hfB_val
  have ha'L : a'.RespectsList (listRestrict G L a₂ B) := fun z ↦ by
    change fB z ∈ listRestrict G L a₂ B z; dsimp only [fB]
    split_ifs with hzv hzx
    · have hz_eq : z = ⟨v, hvB⟩ := Subtype.ext hzv
      rw [hz_eq]; exact induce_respectsList_listRestrict ha₂L B ⟨v, hvB⟩
    · rw [listRestrict_eq_of_no_outside_nbr a₂ fun w hw ↦
        no_adj_outside_endblock hB huniq z.2 hzv hw, hzx]; exact hcol_xL
    · rw [listRestrict_eq_of_no_outside_nbr a₂ fun w hw ↦
        no_adj_outside_endblock hB huniq z.2 hzv hw]; exact hb₁L z.1
  obtain ⟨sB, hsB, hlB⟩ := clique_induce_exists_seq_of_union_gt (by omega) hclique
    (isPlusList_listRestrict hplus a₂ B) hgt₂ (induce_respectsList_listRestrict ha₂L B) ha'L
  obtain ⟨ha'L', s₃, hs₃, hl₃, _⟩ := lift_listRecoloringSeq_of_induce ha₂L hsB
  let a₃ := overrideColoring a₂ B a' ha'L'
  have ha₃L : a₃.RespectsList L := overrideColoring_respectsList ha₂L a' ha'L'
  have hua₃ : IsVertexUnfrozen G L a₃ u := by
    refine isVertexUnfrozen_of_agree_closedNbr hua₂
      (overrideColoring_apply_notMem a₂ a' ha'L' huB) fun z huz ↦ ?_
    by_cases hzB : z ∈ B
    · have hzv : z = v := by_contra fun h ↦
        huB (no_adj_outside_endblock hB huniq hzB h huz.symm)
      subst hzv
      rw [overrideColoring_apply_mem a₂ a' ha'L' hvB]
      change fB ⟨z, hvB⟩ = a₂ z; simp [fB]
    · exact overrideColoring_apply_notMem a₂ a' ha'L' hzB
  have ha₃_b₁ : ∀ z : V, z ∈ B → z ≠ v → z ≠ x → a₃ z = b₁ z := fun z hzB hzv hzx ↦ by
    rw [overrideColoring_apply_mem a₂ a' ha'L' hzB]
    change fB ⟨z, hzB⟩ = b₁ z; simp [fB, hzv, hzx]
  -- Restrict to `S = (B \ {v, x})ᶜ`.
  let S : Set V := (B \ ({v, x} : Set V))ᶜ
  have hvS : v ∈ S := fun h ↦ h.2 (Set.mem_insert v _)
  have hxS : x ∈ S := fun h ↦ h.2 (Set.mem_insert_of_mem v rfl)
  have huS : u ∈ S := fun h ↦ huB h.1
  have hS_eq : S = insert x ((B \ ({v} : Set V))ᶜ) := by
    ext z; simp only [S, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_and, not_or]; tauto
  have hconnS : (G.induce S).Connected := by
    rw [hS_eq]
    exact connected_induce_insert_of_adj (connected_induce_compl_endblock_noncut hconn hB hvB huniq)
      (fun h ↦ h.2 rfl) (hclique x hxB v hvB hxv)
  have hcardS : Fintype.card S = Fintype.card V - (Fintype.card B - 2) :=
    card_compl_sdiff_pair hvB hxB hxv.symm
  have hagreeS : ∀ z : V, z ∉ S → a₃ z = b₁ z := fun z hzS ↦ by
    have hz : z ∈ B ∧ z ≠ v ∧ z ≠ x := by simpa [S, not_or] using hzS
    exact ha₃_b₁ z hz.1 hz.2.1 hz.2.2
  have hua₃S : IsColoringUnfrozen (G.induce S) (listRestrict G L a₃ S) (a₃.induce S) :=
    ⟨⟨u, huS⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen huS hua₃⟩
  have hub₁S : IsColoringUnfrozen (G.induce S) (listRestrict G L a₃ S) (b₁.induce S) :=
    ⟨⟨u, huS⟩, listRestrict_congr_outside hagreeS ▸
      isVertexUnfrozen_induce_of_isVertexUnfrozen huS hub₁⟩
  -- Branch on `Δ(G[S]) ≥ 3` vs `Δ(G[S]) ≤ 2`.
  by_cases hdeg3 : ∃ w' : S, 3 ≤ (G.induce S).degree w'
  · obtain ⟨sS, hsS, hlS⟩ := hIH S (by omega) hconnS hdeg3 (listRestrict G L a₃ S)
      (isPlusList_listRestrict hplus a₃ S) (a₃.induce S) (b₁.induce S)
      (induce_respectsList_listRestrict ha₃L S) (induce_respectsList_agree_outside hb₁L hagreeS)
      hua₃S hub₁S
    obtain ⟨s₄, hs₄, hl₄⟩ := lift_seq_agree_outside ha₃L hagreeS hsS
    refine ⟨(((s₁ ++ s₂.tail) ++ s₃.tail) ++ s₄.tail) ++ sb.reverse.tail,
      (((hs₁.append hs₂).append hs₃).append hs₄).append hsb.reverse, ?_⟩
    rw [hcardS] at hlS
    rw [claim4B_append_length_sub_one (((hs₁.append hs₂).append hs₃).append hs₄).1.ne_nil
        hsb.reverse.1.ne_nil,
      claim4B_append_length_sub_one ((hs₁.append hs₂).append hs₃).1.ne_nil hs₄.1.ne_nil,
      claim4B_append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
      claim4B_append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, List.length_reverse, hl₃, hl₄]
    set n := Fintype.card V
    set k := Fintype.card B
    set d := k - 2
    have hkd : k = d + 2 := by omega
    have hnd : d + 3 ≤ n := by omega
    have hd1 : 1 ≤ d := by omega
    have hsq : 2 * n + (3 * k / 2 + 1) + 10 * (n - d) ^ 2 ≤ 10 * n ^ 2 := by
      zify [show d ≤ n by omega]; nlinarith [show 3 * k / 2 ≤ 2 * d + 3 by omega]
    omega
  · push Not at hdeg3
    have hmaxS : ∀ w' : S, (G.induce S).degree w' ≤ 2 := fun w' ↦ by have := hdeg3 w'; omega
    have hdeg_xS : (G.induce S).degree ⟨x, hxS⟩ = 1 := by
      have hs : (G.induce S).neighborFinset ⟨x, hxS⟩ = {⟨v, hvS⟩} := by
        ext z; simp only [mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ show G.Adj x z.1 from h.symm ▸ hclique x hxB v hvB hxv⟩
        have hzB := no_adj_outside_endblock hB huniq hxB hxv h
        have hzx : z.1 ≠ x := (show G.Adj x z.1 from h).ne'
        by_contra hzv
        exact z.2 ⟨hzB, by simp [hzv, hzx]⟩
      rw [← (G.induce S).card_neighborFinset_eq_degree, hs, Finset.card_singleton]
    have hdeg_vS : (G.induce S).degree ⟨v, hvS⟩ = 2 := by
      have h2 : ({⟨x, hxS⟩, ⟨u, huS⟩} : Finset S) ⊆ (G.induce S).neighborFinset ⟨v, hvS⟩ := by
        simp [Finset.insert_subset_iff, hclique v hvB x hxB hxv.symm, hvu]
      have hc := Finset.card_le_card h2
      have hne_xu : (⟨x, hxS⟩ : S) ≠ ⟨u, huS⟩ := fun h ↦ huB (Subtype.mk.inj h ▸ hxB)
      rw [Finset.card_pair hne_xu, (G.induce S).card_neighborFinset_eq_degree] at hc
      have := hmaxS ⟨v, hvS⟩; omega
    obtain ⟨y_end, Q, hQ_path, hQ_len, hy_degS, _, hQ_cov, hQ_deg⟩ :=
      path_of_connected_deg_le_two_of_deg_one hconnS hmaxS hdeg_xS
    -- Split `Q` after its first step `x - v`.
    obtain ⟨P₀, hP₀_path, hP₀_supp, hx_notP₀⟩ :
        ∃ P₀ : (G.induce S).Walk ⟨v, hvS⟩ y_end,
          P₀.IsPath ∧ Q.support = ⟨x, hxS⟩ :: P₀.support ∧ ⟨x, hxS⟩ ∉ P₀.support := by
      cases Q with
      | nil => simp at hQ_len
      | cons h₁ r =>
        have hv_eq : _ = (⟨v, hvS⟩ : S) :=
          adj_eq_of_deg_one hdeg_xS (hclique x hxB v hvB hxv) h₁
        subst hv_eq
        have hnd := hQ_path.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact ⟨r, hQ_path.of_cons, rfl, hnd.1⟩
    have hP₀_len : 1 ≤ P₀.length := by
      cases P₀ with
      | nil => omega
      | cons _ _ => simp
    -- Add back one vertex `y ∈ B \ {v, x}` to form a subdivided paw `G[S₂]`.
    obtain ⟨⟨y, hyB⟩, hy_mem⟩ := Finset.card_pos.mp (by omega : 0 < rem.card)
    have hyv : y ≠ v := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp hy_mem).2).1 (Subtype.ext h)
    have hyx : y ≠ x := fun h ↦ (Finset.mem_erase.mp hy_mem).1 (Subtype.ext h)
    have hyS : y ∉ S := fun h ↦ h ⟨hyB, by simp [hyv, hyx]⟩
    let S₂ : Set V := insert y S
    have hvS₂ : v ∈ S₂ := Set.mem_insert_of_mem y hvS
    have hxS₂ : x ∈ S₂ := Set.mem_insert_of_mem y hxS
    have hyS₂ : y ∈ S₂ := Set.mem_insert y S
    have huS₂ : u ∈ S₂ := Set.mem_insert_of_mem y huS
    have hconnS₂ : (G.induce S₂).Connected :=
      connected_induce_insert_of_adj hconnS hvS (hclique y hyB v hvB hyv)
    have hagreeS₂ : ∀ z : V, z ∉ S₂ → a₃ z = b₁ z :=
      fun z hz ↦ hagreeS z fun h ↦ hz (Set.mem_insert_of_mem y h)
    have hnot_adj_y : ∀ z ∈ S, z ≠ v → z ≠ x → ¬ G.Adj z y := fun z hzS hzv hzx hzy ↦
      hzS ⟨no_adj_outside_endblock hB huniq hyB hyv hzy.symm, by simp [hzv, hzx]⟩
    have hdeg_vS₂ : (G.induce S₂).degree ⟨v, hvS₂⟩ = 3 := by
      rw [degree_induce_insert_of_adj hyS hvS (hclique v hvB y hyB hyv.symm), hdeg_vS]
    have hdeg_xS₂ : (G.induce S₂).degree ⟨x, hxS₂⟩ = 2 := by
      rw [degree_induce_insert_of_adj hyS hxS (hclique x hxB y hyB hyx.symm), hdeg_xS]
    have hdeg_yS₂ : (G.induce S₂).degree ⟨y, hyS₂⟩ = 2 := by
      have hs : (G.induce S₂).neighborFinset ⟨y, hyS₂⟩ = {⟨v, hvS₂⟩, ⟨x, hxS₂⟩} := by
        ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ h.elim
          (fun h1 ↦ show G.Adj y z.1 from h1.symm ▸ hclique y hyB v hvB hyv)
          (fun h2 ↦ show G.Adj y z.1 from h2.symm ▸ hclique y hyB x hxB hyx)⟩
        rcases Set.mem_insert_iff.mp z.2 with hzy | hzS
        · have h' : G.Adj y z.1 := h; rw [hzy] at h'; exact (G.loopless.irrefl y h').elim
        · by_contra hno; push Not at hno
          exact hnot_adj_y z.1 hzS hno.1 hno.2 h.symm
      have hne_vx : (⟨v, hvS₂⟩ : S₂) ≠ ⟨x, hxS₂⟩ := fun h ↦ hxv (Subtype.mk.inj h).symm
      rw [← (G.induce S₂).card_neighborFinset_eq_degree, hs, Finset.card_pair hne_vx]
    let fS : G.induce S →g G.induce S₂ := ⟨fun z ↦ ⟨z.1, Set.mem_insert_of_mem y z.2⟩, fun h ↦ h⟩
    have hfS_inj : Function.Injective fS := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    let P := P₀.map fS
    have hP_path : P.IsPath := hP₀_path.map hfS_inj
    have hy_end_ne_v : y_end.1 ≠ v := fun h ↦ by
      have : y_end = ⟨v, hvS⟩ := Subtype.ext h; rw [this, hdeg_vS] at hy_degS; omega
    have hy_end_ne_x : y_end.1 ≠ x := fun h ↦ hx_notP₀ ((Subtype.ext h : y_end = ⟨x, hxS⟩) ▸
      P₀.end_mem_support)
    have hdeg_yend : (G.induce S₂).degree (fS y_end) = 1 := by
      change (G.induce (insert y S)).degree ⟨y_end.1, Set.mem_insert_of_mem y y_end.2⟩ = 1
      rw [degree_induce_insert_of_not_adj y_end.2
        (hnot_adj_y y_end.1 y_end.2 hy_end_ne_v hy_end_ne_x), hy_degS]
    obtain ⟨sS₂, hsS₂, hlS₂⟩ := paw_subdiv_exists_seq hconnS₂
      (isPlusList_listRestrict hplus a₃ S₂) (v := ⟨v, hvS₂⟩) (w₁ := ⟨x, hxS₂⟩) (w₂ := ⟨y, hyS₂⟩)
      (y := fS y_end) hdeg_vS₂ (hclique v hvB x hxB hxv.symm) (hclique v hvB y hyB hyv.symm)
      (hclique x hxB y hyB hyx.symm) hdeg_xS₂ hdeg_yS₂ P hP_path (by simpa [P] using hP₀_len)
      hdeg_yend
      (fun h ↦ by
        rw [Walk.support_map, List.mem_map] at h
        obtain ⟨z, hz, hzx⟩ := h
        have hzx' : z = ⟨x, hxS⟩ := Subtype.ext (congrArg (Subtype.val : S₂ → V) hzx)
        exact hx_notP₀ (hzx' ▸ hz))
      (fun h ↦ by
        rw [Walk.support_map, List.mem_map] at h
        obtain ⟨z, _, hzy⟩ := h
        have hzy' : z.1 = y := congrArg (Subtype.val : S₂ → V) hzy
        exact hyS (hzy' ▸ z.2))
      (fun z hz hzv hzy ↦ by
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨z₀, hz₀, rfl⟩ := hz
        have hz₀x : z₀.1 ≠ x := fun h ↦ hx_notP₀ ((Subtype.ext h : z₀ = ⟨x, hxS⟩) ▸ hz₀)
        have hz₀v : z₀.1 ≠ v := fun h ↦ hzv (Subtype.ext h)
        change (G.induce (insert y S)).degree ⟨z₀.1, Set.mem_insert_of_mem y z₀.2⟩ = 2
        rw [degree_induce_insert_of_not_adj z₀.2 (hnot_adj_y z₀.1 z₀.2 hz₀v hz₀x)]
        exact hQ_deg z₀ (fun h ↦ hz₀x (Subtype.mk.inj h))
          fun h ↦ hzy (congrArg fS h))
      (fun z ↦ by
        rcases Set.mem_insert_iff.mp z.2 with hzy | hzS
        · exact Or.inr (Or.inl (Subtype.ext hzy))
        · have hmem := hQ_cov ⟨z.1, hzS⟩
          rw [hP₀_supp, List.mem_cons] at hmem
          rcases hmem with hzx | hzP
          · exact Or.inl (Subtype.ext (Subtype.mk.inj hzx))
          · exact Or.inr (Or.inr (Walk.support_map fS P₀ ▸
              List.mem_map.mpr ⟨⟨z.1, hzS⟩, hzP, Subtype.ext rfl⟩)))
      (induce_respectsList_listRestrict ha₃L S₂) (induce_respectsList_agree_outside hb₁L hagreeS₂)
      ⟨⟨u, huS₂⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen huS₂ hua₃⟩
      ⟨⟨u, huS₂⟩, listRestrict_congr_outside hagreeS₂ ▸
        isVertexUnfrozen_induce_of_isVertexUnfrozen huS₂ hub₁⟩
    obtain ⟨s₄, hs₄, hl₄⟩ := lift_seq_agree_outside ha₃L hagreeS₂ hsS₂
    have hcardS₂ : Fintype.card S₂ ≤ Fintype.card V := by
      rw [← Set.toFinset_card]; exact Finset.card_le_univ _
    refine ⟨(((s₁ ++ s₂.tail) ++ s₃.tail) ++ s₄.tail) ++ sb.reverse.tail,
      (((hs₁.append hs₂).append hs₃).append hs₄).append hsb.reverse, ?_⟩
    rw [claim4B_append_length_sub_one (((hs₁.append hs₂).append hs₃).append hs₄).1.ne_nil
        hsb.reverse.1.ne_nil,
      claim4B_append_length_sub_one ((hs₁.append hs₂).append hs₃).1.ne_nil hs₄.1.ne_nil,
      claim4B_append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
      claim4B_append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, List.length_reverse, hl₃, hl₄]
    have hbound := clique_paw_arith_bound hcardB hcard_le hcardS₂
    omega

end CliqueEndblock

end Papers.arxiv_2505_08020
