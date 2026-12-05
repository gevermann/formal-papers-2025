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

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Papers.arxiv_2505_08020.P3AndCliques

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Subdivided Claw and Paw List Colouring Reconfiguration (`claw-lem` and `paw-lem`)

Formalizes Lemmas `claw-lem` and `paw-lem` from Section 4.1 of `arXiv:2505.08020`, both for
abstract subdivided claw and paw graphs and for their canonical iterated edge-subdivision
realizations (`subdivideRayClaw` and `subdividePendentPaw`), under standard Lean axioms only.

## Main declarations

- `claw_subdiv_exists_seq`, `claw_subdiv_equiv` (`claw-lem`): connectedness and quadratic
  recolouring sequence bound (`≤ 3 * |V|^2 + 5 * |V| + 20`) for subdivided claws.
- `SubdivideIterVertex`, `subdivideEdgeIter`, `subdivideRayClaw`, `subdivideRayClaw_exists_seq`,
  `subdivideRayClaw_equiv`: iterated subdivision construction starting from
  `SimpleGraph.clawGraph 3`.
- `paw_subdiv_exists_seq`, `paw_subdiv_equiv` (`paw-lem`): connectedness and quadratic
  recolouring sequence bound (`≤ 3 * |V|^2 + 5 * |V| + 25`) for subdivided paws.
- `subdividePendentPaw`, `subdividePendentPaw_exists_seq`, `subdividePendentPaw_equiv`: canonical
  iterated subdivision construction starting from `SimpleGraph.pawGraph`.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{claw-lem}` (lines 1055-1086): `claw_subdiv_exists_seq`, `claw_subdiv_equiv`,
  `subdivideRayClaw`, `subdivideRayClaw_exists_seq`, `subdivideRayClaw_equiv`.
- Lemma `\label{paw-lem}` (lines 1088-1118): `paw_subdiv_exists_seq`, `paw_subdiv_equiv`,
  `subdividePendentPaw`, `subdividePendentPaw_exists_seq`, `subdividePendentPaw_equiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section SharedHelpers

variable {V W α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ := List.length_pos_of_ne_nil h₁; have hp₂ := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]; omega

private lemma exists_mem_notMem_finset {S T : Finset α} (h : T.card < S.card) :
    ∃ x ∈ S, x ∉ T := by
  classical
  by_contra hno; push Not at hno
  exact absurd (Finset.card_le_card fun _ hx ↦ hno _ hx) (by omega)

private lemma card_list_eq_deg_add_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (h2 : ∀ u : V, ¬ IsPlusListAt G L 2 u)
    {u : V} {d : ℕ} (hd : G.degree u = d) : (L u).card = d + 1 := by
  have h1 := hplus u; have h2u := h2 u; rw [isPlusListAt_iff, hd] at h1 h2u; omega

private lemma recolor_step_from_unfrozen {G : SimpleGraph V} {L : V → Finset α}
    {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)), IsListRecoloringSeqFrom L a c seq ∧
      c u ≠ a u ∧ (∀ z : V, z ≠ u → c z = a z) ∧ seq.length = 2 :=
  let ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  ⟨a.recolorVertex u col hcolnbr, [a, a.recolorVertex u col hcolnbr],
    IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL,
    by simpa using hcolne, fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, rfl⟩

private lemma recolor_step_to_target {G : SimpleGraph V} {L : V → Finset α}
    {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)), IsListRecoloringSeqFrom L a c seq ∧
      c u = col ∧ (∀ z : V, z ≠ u → c z = a z) ∧ seq.length - 1 ≤ 1 := by
  classical
  exact if hau : a u = col then
    ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hau, fun _ _ ↦ rfl, by simp⟩
  else ⟨a.recolorVertex u col hnbr, [a, a.recolorVertex u col hnbr],
    IsListRecoloringSeqFrom.of_recolorVertex ha u col hnbr hcolL, by simp,
    fun z hz ↦ a.recolorVertex_of_ne u col hnbr hz, by simp⟩

private lemma isVertexUnfrozen_of_recolor_self {G : SimpleGraph V} {L : V → Finset α}
    {a c : G.Coloring α} (ha : a.RespectsList L) {u : V}
    (hne : c u ≠ a u) (heq : ∀ z : V, z ≠ u → c z = a z) : IsVertexUnfrozen G L c u :=
  ⟨a u, ha u, hne.symm, fun z huz ↦ by rw [heq z huz.ne.symm]; exact a.valid huz.symm⟩

private lemma isPlusList_listRestrict [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] :
    IsPlusList (G.induce U) (listRestrict G L a U) 1 :=
  fun v ↦ isPlusListAt_listRestrict a U (hplus v.1)

private lemma degree_eq_induce_add_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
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
  have h3 := Finset.card_le_card hsub; have hp := Finset.card_pos.mpr ⟨u, hu_out⟩
  change _ = _ + out.card at hdeg; omega

private lemma isPlusListAt_listRestrict_plusTwo_of_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α) (U : Set V) [Fintype U]
    [DecidableRel (G.induce U).Adj] {v : U} (hv1 : IsPlusListAt G L 1 v.1) {u : V}
    (hvu : G.Adj v.1 u) (huU : u ∉ U) (hnot : a u ∉ L v.1) :
    IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v :=
  isPlusListAt_listRestrict_plusTwo_of_drop a U hv1 hvu huU fun h ↦ absurd h hnot

private lemma isPlusListAt_listRestrict_plusTwo_of_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α) (U : Set V) [Fintype U]
    [DecidableRel (G.induce U).Adj] {v : U} (hv1 : IsPlusListAt G L 1 v.1) {u₁ u₂ : V}
    (hne : u₁ ≠ u₂) (hvu₁ : G.Adj v.1 u₁) (hvu₂ : G.Adj v.1 u₂) (hu₁U : u₁ ∉ U) (hu₂U : u₂ ∉ U)
    (heq : a u₁ = a u₂) : IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v :=
  isPlusListAt_listRestrict_plusTwo_of_drop a U hv1 hvu₁ hu₁U
    fun _ ↦ ⟨u₂, hne.symm, hvu₂, hu₂U, heq.symm⟩

private def isoColoring {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : H.Coloring α) : G.Coloring α :=
  Coloring.mk (fun x ↦ c (e x)) fun {_ _} hxy ↦ c.valid (e.map_adj_iff.mpr hxy)

private lemma isoColoring_isVertexUnfrozen {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {c : H.Coloring α} {y : W} (hu : IsVertexUnfrozen H L c y) :
    IsVertexUnfrozen G (fun x ↦ L (e x)) (isoColoring e c) (e.symm y) :=
  let ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  ⟨col, by simpa using hcolL, by change col ≠ c (e (e.symm y)); simpa using hcolne,
    fun u hu_adj ↦ hcolnbr (e u) (by simpa using e.map_adj_iff.mpr hu_adj)⟩

private lemma isoColoring_isPlusList [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {L : W → Finset α} {t : ℕ} (hplus : IsPlusList H L t) :
    IsPlusList G (fun x ↦ L (e x)) t := fun x ↦ by
  rw [isPlusListAt_iff, ← e.degree_eq x]; exact isPlusListAt_iff.mp (hplus (e x))

private lemma seq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {a b : H.Coloring α} {seq : List (G.Coloring α)}
    (hseq : IsListRecoloringSeqFrom (fun x ↦ L (e x)) (isoColoring e a) (isoColoring e b) seq) :
    IsListRecoloringSeqFrom L a b (seq.map (isoColoring e.symm)) := by
  have hiso : ∀ d : H.Coloring α, isoColoring e.symm (isoColoring e d) = d := fun d ↦ by
    ext y; change d (e (e.symm y)) = d y; simp
  refine ⟨⟨?_, by simp [hseq.1.2.1, hiso], by simp [hseq.1.2.2, hiso]⟩, fun d hd ↦ ?_⟩
  · rw [isRecoloringSeq_iff, List.isChain_map]
    exact hseq.1.1.imp fun c₁ c₂ ⟨v, hv⟩ ↦
      ⟨e v, fun y hy ↦ hv (e.symm y) fun h ↦ hy (by simpa using congrArg e h)⟩
  · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hd
    intro y; change c (e.symm y) ∈ L y; simpa using hseq.2 c hc_mem (e.symm y)

private noncomputable def fin3EquivOfTriple {U : Set V} {x y z : V}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z) : Fin 3 ≃ U := by
  classical
  exact ⟨fun | ⟨0, _⟩ => ⟨x, hx⟩ | ⟨1, _⟩ => ⟨y, hy⟩ | ⟨2, _⟩ => ⟨z, hz⟩,
    fun u ↦ if u.1 = x then 0 else if u.1 = y then 1 else 2,
    fun i ↦ by fin_cases i <;> simp [hxy.symm, hxz.symm, hyz.symm], fun ⟨u, hu⟩ ↦ by
      rcases hcover u hu with rfl | rfl | rfl <;> simp [hxy.symm, hxz.symm, hyz.symm]⟩

private lemma p3_induce_exists_seq {G : SimpleGraph V} {U : Set V} [Fintype U]
    [DecidableRel (G.induce U).Adj] {x y z : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hne_xz : x ≠ z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z) {L' : U → Finset α}
    (hplus : IsPlusList (G.induce U) L' 1) {a b : (G.induce U).Coloring α}
    (ha : a.RespectsList L') (hb : b.RespectsList L')
    (hua : IsColoringUnfrozen (G.induce U) L' a) (hub : IsColoringUnfrozen (G.induce U) L' b) :
    ∃ seq : List ((G.induce U).Coloring α),
      IsListRecoloringSeqFrom L' a b seq ∧ seq.length - 1 ≤ 12 := by
  classical
  let e : pathGraph 3 ≃g G.induce U :=
    ⟨fin3EquivOfTriple hx hy hz hxy.ne hyz.ne hne_xz hcover, fun {i j} ↦ by
      have hzx : ¬ G.Adj z x := fun h ↦ hxz h.symm
      fin_cases i <;> fin_cases j <;>
        simp [fin3EquivOfTriple, pathGraph_adj, hxy, hxy.symm, hyz, hyz.symm, hxz, hzx]⟩
  obtain ⟨u₁, hu₁⟩ := hua; obtain ⟨u₂, hu₂⟩ := hub
  obtain ⟨seq, hseq, hlen⟩ := pathGraph_three_exists_seq (isoColoring_isPlusList e hplus)
    (fun k ↦ ha (e k)) (fun k ↦ hb (e k)) ⟨e.symm u₁, isoColoring_isVertexUnfrozen e hu₁⟩
    ⟨e.symm u₂, isoColoring_isVertexUnfrozen e hu₂⟩
  exact ⟨seq.map (isoColoring e.symm), seq_of_iso e hseq, by simpa using hlen⟩

private lemma k3_induce_exists_seq_of_card_gt {G : SimpleGraph V} {U : Set V} [Fintype U]
    [DecidableRel (G.induce U).Adj] {x y z : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z) {L' : U → Finset α}
    (hplus : IsPlusList (G.induce U) L' 1) {c : α} {u₁ u₂ : U} (hc1 : c ∈ L' u₁)
    (hc2 : c ∉ L' u₂) {a b : (G.induce U).Coloring α} (ha : a.RespectsList L')
    (hb : b.RespectsList L') : ∃ seq : List ((G.induce U).Coloring α),
      IsListRecoloringSeqFrom L' a b seq ∧ seq.length - 1 ≤ 6 := by
  classical
  let e : (⊤ : SimpleGraph (Fin 3)) ≃g G.induce U :=
    ⟨fin3EquivOfTriple hx hy hz hxy.ne hyz.ne hxz.ne hcover, fun {i j} ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [fin3EquivOfTriple, hxy, hxy.symm, hyz, hyz.symm, hxz, hxz.symm]⟩
  have hplus' := isoColoring_isPlusList e hplus
  have hL2 : 3 ≤ (L' u₂).card := by
    have h2 := isPlusListAt_iff.mp (hplus' (e.symm u₂))
    simpa [show (⊤ : SimpleGraph (Fin 3)).degree (e.symm u₂) = 2 by
      simpa using (⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one (e.symm u₂)] using h2
  have hunion' : 3 < (Finset.univ.biUnion (fun i : Fin 3 ↦ L' (e i))).card := by
    have hsub : insert c (L' u₂) ⊆ Finset.univ.biUnion (fun i : Fin 3 ↦ L' (e i)) :=
      Finset.insert_subset (Finset.mem_biUnion.mpr ⟨e.symm u₁, Finset.mem_univ _, by simpa⟩)
        fun d hd ↦ Finset.mem_biUnion.mpr ⟨e.symm u₂, Finset.mem_univ _, by simpa using hd⟩
    have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hc2] at hle; omega
  obtain ⟨seq, hseq, hlen⟩ := clique_exists_seq_of_union_card_gt (by simp) hplus'
    (by simpa using hunion') (a := isoColoring e a) (b := isoColoring e b)
    (fun k ↦ ha (e k)) (fun k ↦ hb (e k))
  exact ⟨seq.map (isoColoring e.symm), seq_of_iso e hseq, by simpa using hlen⟩

private lemma induce_respectsList_agree_outside [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {a b : G.Coloring α}
    (hb : b.RespectsList L) {W : Set V} (hagree : ∀ z : V, z ∉ W → a z = b z) :
    (b.induce W).RespectsList (listRestrict G L a W) := fun u ↦ mem_listRestrict_iff.mpr
  ⟨hb u.1, fun z huz hzW ↦ by rw [hagree z hzW]; exact (b.valid huz).symm⟩

private lemma lift_seq_agree_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {a b : G.Coloring α} (ha : a.RespectsList L) {W : Set V}
    (hagree : ∀ z : V, z ∉ W → a z = b z) {seqW : List ((G.induce W).Coloring α)}
    (hseqW : IsListRecoloringSeqFrom (listRestrict G L a W) (a.induce W) (b.induce W) seqW) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧ seq.length = seqW.length := by
  classical
  obtain ⟨hc, seq, hseq, hlen, _⟩ := lift_listRecoloringSeq_of_induce ha hseqW
  have heq : overrideColoring a W (b.induce W) hc = b := by
    ext z; by_cases hz : z ∈ W <;> [exact overrideColoring_apply_mem a _ hc hz;
      rw [overrideColoring_apply_notMem a _ hc hz, hagree z hz]]
  exact ⟨seq, heq ▸ hseq, hlen⟩

private lemma listRestrict_congr_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {a b : G.Coloring α} {W : Set V}
    (hagree : ∀ z : V, z ∉ W → a z = b z) : listRestrict G L a W = listRestrict G L b W := by
  funext v; ext c; simp only [mem_listRestrict_iff]
  constructor <;> rintro ⟨hc, h⟩ <;> refine ⟨hc, fun w hvw hwW ↦ ?_⟩ <;>
    [rw [← hagree w hwW]; rw [hagree w hwW]] <;> exact h w hvw hwW

private lemma adj_eq_of_deg_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v z : V} (hd : G.degree u = 1) (huv : G.Adj u v) (huz : G.Adj u z) : z = v := by
  classical
  have hs : G.neighborFinset u = {v} := (Finset.eq_of_subset_of_card_le (by simp [huv])
    (by simp [G.card_neighborFinset_eq_degree, hd])).symm
  simpa [hs] using (G.mem_neighborFinset u z).mpr huz

private lemma adj_eq_or_of_deg_two [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v₁ v₂ z : V} (hd : G.degree u = 2) (h1 : G.Adj u v₁) (h2 : G.Adj u v₂)
    (hne : v₁ ≠ v₂) (huz : G.Adj u z) : z = v₁ ∨ z = v₂ := by
  classical
  have hs : G.neighborFinset u = {v₁, v₂} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, h1, h2])
    (by simp [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hd])).symm
  simpa [hs] using (G.mem_neighborFinset u z).mpr huz

private lemma adj_eq_triple_of_deg_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v₁ v₂ v₃ z : V} (hd : G.degree u = 3) (h1 : G.Adj u v₁) (h2 : G.Adj u v₂)
    (h3 : G.Adj u v₃) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (huz : G.Adj u z) : z = v₁ ∨ z = v₂ ∨ z = v₃ := by
  classical
  have hs : G.neighborFinset u = {v₁, v₂, v₃} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, h1, h2, h3]) (by rw [Finset.card_insert_of_notMem
      (by simp [h12, h13]), Finset.card_pair h23, G.card_neighborFinset_eq_degree, hd])).symm
  simpa [hs] using (G.mem_neighborFinset u z).mpr huz

private lemma card_eq_four_of_four_cover [Fintype V] {x₁ x₂ x₃ x₄ : V} (h12 : x₁ ≠ x₂)
    (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hcover : ∀ u : V, u = x₁ ∨ u = x₂ ∨ u = x₃ ∨ u = x₄) : Fintype.card V = 4 := by
  classical
  have huniv : (Finset.univ : Finset V) = {x₁, x₂, x₃, x₄} := by ext u; simpa using hcover u
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]

private lemma connected_of_four_star {G : SimpleGraph V} {v w₁ w₂ w₃ : V}
    (h1 : G.Adj v w₁) (h2 : G.Adj v w₂) (h3 : G.Adj v w₃)
    (hcover : ∀ u : V, u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃) : G.Connected := by
  rw [connected_iff]; refine ⟨fun u₁ u₂ ↦ ?_, ⟨v⟩⟩
  have hr : ∀ u : V, G.Reachable v u := fun u ↦ by
    rcases hcover u with rfl | rfl | rfl | rfl <;>
      [exact Reachable.refl _; exact h1.reachable; exact h2.reachable; exact h3.reachable]
  exact (hr u₁).symm.trans (hr u₂)

private lemma induce_degree_eq_of_adj_mem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj]
    (x : U) (hsub : ∀ z : V, G.Adj x.1 z → z ∈ U) : (G.induce U).degree x = G.degree x.1 := by
  classical
  have hdeg := degree_eq_induce_add_outside (G := G) U x
  rw [Finset.filter_eq_empty_iff.mpr fun z hz hnz ↦
    hnz (hsub z ((G.mem_neighborFinset x.1 z).mp hz)), Finset.card_empty, Nat.add_zero] at hdeg
  exact hdeg.symm

private lemma induce_connected_of_path_cover {G : SimpleGraph V} {W : Set V} {s t : V}
    (hsW : s ∈ W) (P : G.Walk s t) (hPW : ∀ z ∈ P.support, z ∈ W)
    (hcov : ∀ u ∈ W, u ∈ P.support ∨ ∃ p ∈ P.support, G.Adj p u) : (G.induce W).Connected := by
  classical
  rw [connected_iff]; refine ⟨fun u₁ u₂ ↦ ?_, ⟨⟨s, hsW⟩⟩⟩
  have hreach : ∀ u : W, (G.induce W).Reachable ⟨s, hsW⟩ u := fun ⟨u, huW⟩ ↦
    (hcov u huW).elim (fun huP ↦ ⟨(P.takeUntil u huP).induce W fun z hz ↦
      hPW z (Walk.support_takeUntil_subset_support P huP hz)⟩) fun ⟨p, hpP, hpu⟩ ↦
      ⟨((P.takeUntil p hpP).induce W fun z hz ↦
        hPW z (Walk.support_takeUntil_subset_support P hpP hz)).concat hpu⟩
  exact (hreach u₁).symm.trans (hreach u₂)

private lemma lift_keyLemma_on_subset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {W : Set V} [Fintype W]
    [DecidableRel (G.induce W).Adj] (hconnW : (G.induce W).Connected) {u₀ : W}
    {a_in c_col : G.Coloring α} (ha_in : a_in.RespectsList L) (hc : c_col.RespectsList L)
    (hu₀2 : IsPlusListAt (G.induce W) (listRestrict G L a_in W) 2 u₀)
    (hagreeW : ∀ z : V, z ∉ W → a_in z = c_col z) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a_in c_col seq ∧
      seq.length - 1 ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 := by
  classical
  obtain ⟨sW, hsW, hlW⟩ := keyLemma_exists_seq hconnW (isPlusList_listRestrict hplus a_in W)
    ⟨u₀, hu₀2⟩ (induce_respectsList_listRestrict ha_in W)
    (induce_respectsList_agree_outside hc hagreeW)
  obtain ⟨s, hs, hl⟩ := lift_seq_agree_outside ha_in hagreeW hsW
  have hcardW : Fintype.card W ≤ Fintype.card V := Fintype.card_subtype_le _
  have hsq : Fintype.card W ^ 2 ≤ Fintype.card V ^ 2 := Nat.pow_le_pow_left hcardW 2
  exact ⟨s, hs, by omega⟩

private lemma mk_top_tail_coloring [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {v w₁ w₂ w₃ y : V} (hw₃_deg : G.degree w₃ = 2)
    (hvw₃ : G.Adj v w₃) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (hS_adj : ∀ x ∈ ({v, w₁, w₂} : Finset V), ∀ z : V,
      G.Adj x z → z ∈ ({v, w₁, w₂} : Finset V) ∨ (x = v ∧ z = w₃))
    (Q : G.Walk w₃ y) (hQ_len : 1 ≤ Q.length) (hvQ : v ∉ Q.support) {f_top : V → α}
    (hf_list : ∀ u ∈ ({v, w₁, w₂} : Finset V), f_top u ∈ L u)
    (hf_adj : ∀ u ∈ ({v, w₁, w₂} : Finset V), ∀ z ∈ ({v, w₁, w₂} : Finset V),
      G.Adj u z → f_top u ≠ f_top z)
    {col₃ : α} (hcol₃L : col₃ ∈ L w₃) (hcol₃_v : col₃ ≠ f_top v)
    {b' : G.Coloring α} (hb' : b'.RespectsList L) (hcol₃_w₄ : col₃ ≠ b' Q.snd) :
    ∃ c_col : G.Coloring α,
      c_col.RespectsList L ∧ (∀ u ∈ ({v, w₁, w₂} : Finset V), c_col u = f_top u) ∧
      c_col w₃ = col₃ ∧ (∀ u : V, u ≠ v → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → c_col u = b' u) := by
  classical
  let S_top : Finset V := {v, w₁, w₂}
  have hw₃_nS : w₃ ∉ S_top := by simp [S_top, hvw₃.ne.symm, hw₁₃.symm, hw₂₃.symm]
  have hvS : v ∈ S_top := Finset.mem_insert_self _ _
  have hw₃₄ : G.Adj w₃ Q.snd := Walk.adj_snd (Walk.not_nil_iff_lt_length.mpr hQ_len)
  have hw₃_nbr : ∀ {z : V}, G.Adj w₃ z → z = v ∨ z = Q.snd := fun {_} ↦
    adj_eq_or_of_deg_two hw₃_deg hvw₃.symm hw₃₄ (fun h ↦ hvQ (h.symm ▸ Q.getVert_mem_support 1))
  let f_col : V → α := fun u ↦ if u ∈ S_top then f_top u else if u = w₃ then col₃ else b' u
  have hf_valid : ∀ {x₀ y₀ : V}, G.Adj x₀ y₀ → f_col x₀ ≠ f_col y₀ := fun {x₀ y₀} hxy ↦ by
    by_cases hx : x₀ ∈ S_top <;> by_cases hy : y₀ ∈ S_top
    · simp only [f_col, hx, hy, ↓reduceIte]; exact hf_adj x₀ hx y₀ hy hxy
    · rcases hS_adj x₀ hx y₀ hxy with hm | ⟨rfl, rfl⟩ <;>
        [exact absurd hm hy; simp [f_col, hx, hw₃_nS, hcol₃_v.symm]]
    · rcases hS_adj y₀ hy x₀ hxy.symm with hm | ⟨rfl, rfl⟩ <;>
        [exact absurd hm hx; simp [f_col, hy, hw₃_nS, hcol₃_v]]
    · by_cases hx3 : x₀ = w₃ <;> by_cases hy3 : y₀ = w₃
      · exact absurd (hx3.trans hy3.symm) hxy.ne
      · have hq : y₀ = Q.snd := (hw₃_nbr (hx3 ▸ hxy)).resolve_left fun h ↦ hy (h ▸ hvS)
        rw [hx3, hq]; simpa [f_col, hw₃_nS, hq ▸ hy, hw₃₄.ne.symm] using hcol₃_w₄
      · have hq : x₀ = Q.snd := (hw₃_nbr (hy3 ▸ hxy.symm)).resolve_left fun h ↦ hx (h ▸ hvS)
        rw [hy3, hq]; simpa [f_col, hw₃_nS, hq ▸ hx, hw₃₄.ne.symm] using hcol₃_w₄.symm
      · simp [f_col, hx, hy, hx3, hy3, b'.valid hxy]
  refine ⟨Coloring.mk f_col hf_valid, fun u ↦ ?_,
    fun u hu ↦ by change f_col u = f_top u; simp [f_col, show u ∈ S_top from hu],
    by change f_col w₃ = col₃; simp [f_col, hw₃_nS],
    fun u h1 h2 h3 h4 ↦ by change f_col u = b' u; simp [f_col, S_top, h1, h2, h3, h4]⟩
  change (if u ∈ S_top then f_top u else if u = w₃ then col₃ else b' u) ∈ L u
  split_ifs with hu hu3 <;> [exact hf_list u hu; exact hu3 ▸ hcol₃L; exact hb' u]

private lemma induce_base4_lift [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (hplus : IsPlusList G L 1)
    {v w₁ w₂ w₃ : V} (hv_deg : G.degree v = 3)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hvw₃ : G.Adj v w₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (h1 : ∀ z : V, G.Adj w₁ z → z = v ∨ z = w₂) (h2 : ∀ z : V, G.Adj w₂ z → z = v ∨ z = w₁)
    {c_col b' : G.Coloring α} (hc : c_col.RespectsList L) (hb' : b'.RespectsList L)
    (hvc : IsVertexUnfrozen G L c_col v) (hvb' : IsVertexUnfrozen G L b' v)
    (hagree : ∀ z : V, z ≠ v → z ≠ w₁ → z ≠ w₂ → z ≠ w₃ → c_col z = b' z)
    (hbase : ∀ (U₀ : Set V) [Fintype U₀] [DecidableRel (G.induce U₀).Adj]
      (hvU : v ∈ U₀) (hw₁U : w₁ ∈ U₀) (hw₂U : w₂ ∈ U₀) (hw₃U : w₃ ∈ U₀),
      (G.induce U₀).degree ⟨v, hvU⟩ = 3 → (G.induce U₀).degree ⟨w₁, hw₁U⟩ = G.degree w₁ →
      (G.induce U₀).degree ⟨w₂, hw₂U⟩ = G.degree w₂ → (G.induce U₀).degree ⟨w₃, hw₃U⟩ = 1 →
      (∀ u : U₀, u = ⟨v, hvU⟩ ∨ u = ⟨w₁, hw₁U⟩ ∨ u = ⟨w₂, hw₂U⟩ ∨ u = ⟨w₃, hw₃U⟩) →
      IsPlusList (G.induce U₀) (listRestrict G L c_col U₀) 1 →
      (c_col.induce U₀).RespectsList (listRestrict G L c_col U₀) →
      (b'.induce U₀).RespectsList (listRestrict G L c_col U₀) →
      IsVertexUnfrozen (G.induce U₀) (listRestrict G L c_col U₀) (c_col.induce U₀) ⟨v, hvU⟩ →
      IsVertexUnfrozen (G.induce U₀) (listRestrict G L c_col U₀) (b'.induce U₀) ⟨v, hvU⟩ →
      ∃ sU : List ((G.induce U₀).Coloring α), IsListRecoloringSeqFrom
        (listRestrict G L c_col U₀) (c_col.induce U₀) (b'.induce U₀) sU ∧ sU.length - 1 ≤ 34) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L c_col b' seq ∧ seq.length - 1 ≤ 34 := by
  classical
  let U₀ : Set V := {v, w₁, w₂, w₃}
  have hvU : v ∈ U₀ := Or.inl rfl; have hw₁U : w₁ ∈ U₀ := Or.inr (Or.inl rfl)
  have hw₂U : w₂ ∈ U₀ := Or.inr (Or.inr (Or.inl rfl))
  have hw₃U : w₃ ∈ U₀ := Or.inr (Or.inr (Or.inr rfl))
  have hn13 : ¬ G.Adj w₁ w₃ := fun h ↦ (h1 w₃ h).elim hvw₃.ne.symm hw₂₃.symm
  have hn23 : ¬ G.Adj w₂ w₃ := fun h ↦ (h2 w₃ h).elim hvw₃.ne.symm hw₁₃.symm
  have hagreeU : ∀ z : V, z ∉ U₀ → c_col z = b' z := fun z hz ↦ by
    have hz' : z ≠ v ∧ z ≠ w₁ ∧ z ≠ w₂ ∧ z ≠ w₃ := by simpa [U₀] using hz
    exact hagree z hz'.1 hz'.2.1 hz'.2.2.1 hz'.2.2.2
  have hdeg_vU : (G.induce U₀).degree ⟨v, hvU⟩ = 3 :=
    (induce_degree_eq_of_adj_mem U₀ ⟨v, hvU⟩ fun z hvz ↦ by
      rcases adj_eq_triple_of_deg_three hv_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ hvz with
        rfl | rfl | rfl <;> simp [U₀]).trans hv_deg
  have hdeg_w₃U : (G.induce U₀).degree ⟨w₃, hw₃U⟩ = 1 := by
    have hsub : (G.induce U₀).neighborFinset ⟨w₃, hw₃U⟩ = {⟨v, hvU⟩} := by
      ext ⟨z, hz⟩
      simp only [mem_neighborFinset, induce_adj, Finset.mem_singleton, Subtype.mk.injEq]
      refine ⟨fun h3z ↦ ?_, fun hzv ↦ hzv ▸ hvw₃.symm⟩
      rcases hz with rfl | rfl | rfl | rfl <;>
        [rfl; exact absurd h3z.symm hn13; exact absurd h3z.symm hn23; exact absurd rfl h3z.ne]
    rw [← (G.induce U₀).card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
  obtain ⟨sU, hsU, hlU⟩ := hbase U₀ hvU hw₁U hw₂U hw₃U hdeg_vU
    (induce_degree_eq_of_adj_mem U₀ ⟨w₁, hw₁U⟩ fun _ h ↦ (h1 _ h).elim (· ▸ hvU) (· ▸ hw₂U))
    (induce_degree_eq_of_adj_mem U₀ ⟨w₂, hw₂U⟩ fun _ h ↦ (h2 _ h).elim (· ▸ hvU) (· ▸ hw₁U))
    hdeg_w₃U (fun ⟨u, hu⟩ ↦ by rcases hu with rfl | rfl | rfl | rfl <;> simp)
    (isPlusList_listRestrict hplus c_col U₀) (induce_respectsList_listRestrict hc U₀)
    (induce_respectsList_agree_outside hb' hagreeU)
    (isVertexUnfrozen_induce_of_isVertexUnfrozen hvU hvc)
    (listRestrict_congr_outside hagreeU ▸ isVertexUnfrozen_induce_of_isVertexUnfrozen hvU hvb')
  obtain ⟨s, hs, hl⟩ := lift_seq_agree_outside hc hagreeU hsU; exact ⟨s, hs, hl ▸ hlU⟩

private lemma walk_decompose_of_cover [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v w₁ w₂ y : V} (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hw₁₂ : w₁ ≠ w₂)
    (P : G.Walk v y) (hP : P.IsPath) (hP_len : 1 ≤ P.length) (hw₁P : w₁ ∉ P.support)
    (hw₂P : w₂ ∉ P.support) (hP_deg : ∀ u ∈ P.support, u ≠ v → u ≠ y → G.degree u = 2)
    (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u ∈ P.support) :
    4 ≤ Fintype.card V ∧ ∃ (w₃ : V) (_ : G.Adj v w₃) (Q : G.Walk w₃ y),
      w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ v ∉ Q.support ∧ w₁ ∉ Q.support ∧ w₂ ∉ Q.support ∧
      Q.IsPath ∧ (∀ u : V, u = w₁ ∨ u = w₂ ∨ u = v ∨ u ∈ Q.support) ∧
      (Q.length = 0 → w₃ = y ∧ ∀ u : V, u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃) ∧
      (1 ≤ Q.length → w₃ ≠ y ∧ G.degree w₃ = 2) := by
  classical
  have hvy : v ≠ y := fun h ↦ by
    subst h; cases P with | nil => simp at hP_len | cons _ r =>
      exact (List.nodup_cons.mp (Walk.support_cons _ r ▸ hP.support_nodup)).1 r.end_mem_support
  have h4V : 4 ≤ Fintype.card V := by
    have hcard := Finset.card_le_univ ({v, w₁, w₂, y} : Finset V)
    have hw₁y : w₁ ≠ y := fun h ↦ hw₁P (h ▸ P.end_mem_support)
    have hw₂y : w₂ ≠ y := fun h ↦ hw₂P (h ▸ P.end_mem_support)
    rw [Finset.card_insert_of_notMem (by simp [hvw₁.ne, hvw₂.ne, hvy]),
      Finset.card_insert_of_notMem (by simp [hw₁₂, hw₁y]), Finset.card_pair hw₂y] at hcard
    exact hcard
  cases hP_eq : P with
  | nil => simp [hP_eq] at hP_len
  | @cons _ w₃ _ hvw₃ Q =>
    have hP' : (Walk.cons hvw₃ Q).IsPath := hP_eq ▸ hP
    have hQ : Q.IsPath := hP'.of_cons; have hw₃P : w₃ ∈ P.support := by rw [hP_eq]; simp
    have hvQ : v ∉ Q.support :=
      (List.nodup_cons.mp (Walk.support_cons hvw₃ Q ▸ hP'.support_nodup)).1
    have hcoverQ : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u = v ∨ u ∈ Q.support := fun u ↦ by
      rcases hcover u with rfl | rfl | huP <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
        (rw [hP_eq, Walk.support_cons, List.mem_cons] at huP; exact Or.inr (Or.inr huP))]
    refine ⟨h4V, w₃, hvw₃, Q, fun h ↦ hw₁P (h ▸ hw₃P), fun h ↦ hw₂P (h ▸ hw₃P), hvQ,
      fun h ↦ hw₁P (by rw [hP_eq]; simp [h]), fun h ↦ hw₂P (by rw [hP_eq]; simp [h]),
      hQ, hcoverQ, fun hQ0 ↦ ⟨Walk.eq_of_length_eq_zero hQ0, fun u ↦ by
        have hsupp : Q.support = [w₃] := by cases Q with | nil => simp | cons _ _ => simp at hQ0
        rcases hcoverQ u with rfl | rfl | rfl | huQ <;> simp_all⟩, fun hQ_pos ↦ ?_⟩
    have hw₃y : w₃ ≠ y := fun h ↦ by
      subst h; cases Q with | nil => simp at hQ_pos | cons _ r =>
        exact (List.nodup_cons.mp (Walk.support_cons _ r ▸ hQ.support_nodup)).1 r.end_mem_support
    exact ⟨hw₃y, hP_deg w₃ hw₃P hvw₃.ne.symm hw₃y⟩

private lemma S_top_adj_of_nbr [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v w₁ w₂ w₃ : V} (hv_deg : G.degree v = 3)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hvw₃ : G.Adj v w₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (h1 : ∀ z : V, G.Adj w₁ z → z = v ∨ z = w₂) (h2 : ∀ z : V, G.Adj w₂ z → z = v ∨ z = w₁) :
    ∀ x ∈ ({v, w₁, w₂} : Finset V), ∀ z : V,
      G.Adj x z → z ∈ ({v, w₁, w₂} : Finset V) ∨ (x = v ∧ z = w₃) := fun x hx z hxz ↦ by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl
  · rcases adj_eq_triple_of_deg_three hv_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ hxz with
      rfl | rfl | rfl <;> simp
  · rcases h1 z hxz with rfl | rfl <;> simp
  · rcases h2 z hxz with rfl | rfl <;> simp

private lemma long_case_top_tail_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {v w₁ w₂ w₃ y : V}
    (hv_deg : G.degree v = 3) (hw₃_deg : G.degree w₃ = 2)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hvw₃ : G.Adj v w₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (h1 : ∀ z : V, G.Adj w₁ z → z = v ∨ z = w₂) (h2 : ∀ z : V, G.Adj w₂ z → z = v ∨ z = w₁)
    (Q : G.Walk w₃ y) (hQ_len : 1 ≤ Q.length) (hvQ : v ∉ Q.support) (hw₁Q : w₁ ∉ Q.support)
    (hw₂Q : w₂ ∉ Q.support) (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u = v ∨ u ∈ Q.support)
    (hv4 : (L v).card = 4) (hw₃3 : (L w₃).card = 3) {c : α} (hcL : c ∈ L v) (hc_not : c ∉ L w₃)
    {a' b' : G.Coloring α} (ha' : a'.RespectsList L) (hb' : b'.RespectsList L)
    (hva' : IsVertexUnfrozen G L a' v) (hne_c : ¬ (a' w₁ = c ∧ a' w₂ = c)) :
    ∃ (c_col : G.Coloring α) (s : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a' c_col s ∧ c_col.RespectsList L ∧
      IsVertexUnfrozen G L c_col v ∧
      (∀ u : V, u ≠ v → u ≠ w₁ → u ≠ w₂ → u ≠ w₃ → c_col u = b' u) ∧
      s.length - 1 ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 + 3 := by
  classical
  obtain ⟨a'', s₀, hs₀, ha''v, hl₀⟩ : ∃ (a'' : G.Coloring α) (s₀ : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a' a'' s₀ ∧ a'' v = c ∧ s₀.length - 1 ≤ 3 := by
    by_cases hav : a' v = c
    · exact ⟨a', [a'], IsListRecoloringSeqFrom.refl ha', hav, by simp⟩
    have free_leaf : ∀ {x z : V}, G.Adj v x → x ≠ z → x ≠ w₃ → z ≠ v → a' x = c →
        a' z ≠ c → ∃ (a₁ : G.Coloring α) (s₁ : List (G.Coloring α)),
          IsListRecoloringSeqFrom L a' a₁ s₁ ∧ a₁ x ≠ c ∧ a₁ z ≠ c ∧
          a₁ w₃ = a' w₃ ∧ s₁.length - 1 ≤ 2 := fun {x z} hvx hxz hx₃ hzv hax haz ↦ by
      by_cases hux : IsVertexUnfrozen G L a' x
      · obtain ⟨a₁, s₁, hs₁, ha₁x, ha₁_o, _⟩ := recolor_step_from_unfrozen ha' x hux
        exact ⟨a₁, s₁, hs₁, hax ▸ ha₁x, (ha₁_o z hxz.symm).symm ▸ haz,
          ha₁_o w₃ hx₃.symm, by omega⟩
      obtain ⟨a₀, s₁, hs₁, ha₀v, ha₀_o, _⟩ := recolor_step_from_unfrozen ha' v hva'
      obtain ⟨a₁, s₂, hs₂, ha₁x, ha₁_o, _⟩ := recolor_step_from_unfrozen
        (hs₁.2 a₀ (List.mem_of_getLast? hs₁.1.2.2)) x
        (isVertexUnfrozen_of_recolor_neighbor (hplus x) hvx hux ha₀v ha₀_o)
      exact ⟨a₁, s₁ ++ s₂.tail, hs₁.append hs₂,
        by rw [ha₀_o x hvx.ne.symm, hax] at ha₁x; exact ha₁x,
        by rw [ha₁_o z hxz.symm, ha₀_o z hzv]; exact haz,
        by rw [ha₁_o w₃ hx₃.symm, ha₀_o w₃ hvw₃.ne.symm],
        by rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega⟩
    obtain ⟨a₁, s₁, hs₁, ha₁w₁, ha₁w₂, ha₁w₃, hl₁⟩ :
        ∃ (a₁ : G.Coloring α) (s₁ : List (G.Coloring α)), IsListRecoloringSeqFrom L a' a₁ s₁ ∧
          a₁ w₁ ≠ c ∧ a₁ w₂ ≠ c ∧ a₁ w₃ = a' w₃ ∧ s₁.length - 1 ≤ 2 := by
      by_cases h1 : a' w₁ = c
      · exact free_leaf hvw₁ hw₁₂ hw₁₃ hvw₂.ne.symm h1 fun h ↦ hne_c ⟨h1, h⟩
      by_cases h2 : a' w₂ = c
      · obtain ⟨a₁, s₁, hs₁, h2', h1', hw3, hl1⟩ :=
          free_leaf hvw₂ hw₁₂.symm hw₂₃ hvw₁.ne.symm h2 h1
        exact ⟨a₁, s₁, hs₁, h1', h2', hw3, hl1⟩
      exact ⟨a', [a'], IsListRecoloringSeqFrom.refl ha', h1, h2, rfl, by simp⟩
    obtain ⟨a'', s₂, hs₂, ha''v, _, hl₂⟩ := recolor_step_to_target
      (hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2)) v c hcL fun z hvz heq ↦ by
        rcases adj_eq_triple_of_deg_three hv_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ hvz with
          hz1 | hz2 | hz3 <;> [exact ha₁w₁ (hz1 ▸ heq); exact ha₁w₂ (hz2 ▸ heq);
            exact hc_not ((ha₁w₃ ▸ hz3 ▸ heq) ▸ ha' w₃)]
    exact ⟨a'', s₁ ++ s₂.tail, hs₁.append hs₂, ha''v,
      by rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega⟩
  have ha''L := hs₀.2 a'' (List.mem_of_getLast? hs₀.1.2.2)
  obtain ⟨col_v, hcol_vL, hcol_v_not⟩ := exists_mem_notMem_finset (S := L v)
    (T := {c, a'' w₁, a'' w₂}) ((Finset.card_insert_le _ _).trans_lt (by
      have := Finset.card_le_two (a := a'' w₁) (b := a'' w₂); omega))
  obtain ⟨col₃, hcol₃L, hcol₃_not⟩ := exists_mem_notMem_finset (S := L w₃)
    (T := {b' Q.snd, col_v}) (Finset.card_le_two.trans_lt (by omega))
  obtain ⟨c_col, hc_colL, hcS, hc3, hc_out⟩ := mk_top_tail_coloring hw₃_deg hvw₃ hw₁₃ hw₂₃
    (S_top_adj_of_nbr hv_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ h1 h2) Q hQ_len hvQ
    (fun u _ ↦ ha''L u) (fun _ _ _ _ huv ↦ a''.valid huv) hcol₃L
    (ha''v.symm ▸ fun h ↦ hc_not (h ▸ hcol₃L)) hb'
    (fun h ↦ hcol₃_not (h ▸ Finset.mem_insert_self _ _))
  let W : Set V := ({v, w₁, w₂}ᶜ : Set V)
  have hw₃W : w₃ ∈ W := by simp [W, hvw₃.ne.symm, hw₁₃.symm, hw₂₃.symm]
  have hconnW : (G.induce W).Connected := induce_connected_of_path_cover hw₃W Q
    (fun z hz h ↦ h.elim (fun e ↦ hvQ (e ▸ hz)) fun h' ↦
      h'.elim (fun e ↦ hw₁Q (e ▸ hz)) (fun e ↦ hw₂Q (e ▸ hz)))
    fun u huW ↦ by
      have hn : u ≠ v ∧ u ≠ w₁ ∧ u ≠ w₂ := by simpa [W] using huW
      rcases hcover u with rfl | rfl | rfl | huQ <;> simp_all
  obtain ⟨s₁, hs₁, hl₁⟩ := lift_keyLemma_on_subset hplus hconnW (u₀ := ⟨w₃, hw₃W⟩) ha''L hc_colL
    (isPlusListAt_listRestrict_plusTwo_of_notMem a'' W (v := ⟨w₃, hw₃W⟩) (hplus w₃) hvw₃.symm
      (by simp [W]) (ha''v ▸ hc_not))
    fun z hz ↦ by
      rcases (not_not.mp hz : z = v ∨ z = w₁ ∨ z = w₂) with rfl | rfl | rfl <;>
        exact (hcS _ (by simp)).symm
  refine ⟨c_col, s₀ ++ s₁.tail, hs₀.append hs₁, hc_colL, ⟨col_v, hcol_vL, ?_, fun u hvu ↦ ?_⟩,
    hc_out, by rw [append_length_sub_one hs₀.1.ne_nil hs₁.1.ne_nil]; omega⟩
  · rw [hcS v (by simp), ha''v]; exact fun h ↦ hcol_v_not (by simp [h])
  · rcases adj_eq_triple_of_deg_three hv_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ hvu with
      hu1 | hu2 | hu3
    · rw [hu1, hcS w₁ (by simp)]; exact fun h ↦ hcol_v_not (by simp [h])
    · rw [hu2, hcS w₂ (by simp)]; exact fun h ↦ hcol_v_not (by simp [h])
    · rw [hu3, hc3]; exact fun h ↦ hcol₃_not (by simp [h])

private lemma subdiv_outer_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1) {v w₁ w₂ y : V}
    (hv_deg : G.degree v = 3) (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hw₁₂ : w₁ ≠ w₂)
    (h1 : ∀ z : V, G.Adj w₁ z → z = v ∨ z = w₂) (h2 : ∀ z : V, G.Adj w₂ z → z = v ∨ z = w₁)
    (P : G.Walk v y) (hP : P.IsPath) (hP_len : 1 ≤ P.length) (hw₁P : w₁ ∉ P.support)
    (hw₂P : w₂ ∉ P.support) (hP_deg : ∀ u ∈ P.support, u ≠ v → u ≠ y → G.degree u = 2)
    (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u ∈ P.support)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b)
    (hbase : ∀ (w₃ : V), G.Adj v w₃ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      (∀ u : V, u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃) → w₃ = y →
      ∀ (a' b' : G.Coloring α), a'.RespectsList L → b'.RespectsList L →
      IsVertexUnfrozen G L a' v → IsVertexUnfrozen G L b' v →
      ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a' b' seq ∧ seq.length - 1 ≤ 34)
    (hreduce : ∀ (w₃ : V), G.Adj v w₃ → w₁ ≠ w₃ → w₂ ≠ w₃ →
      ∀ (c_col b' : G.Coloring α), c_col.RespectsList L → b'.RespectsList L →
      IsVertexUnfrozen G L c_col v → IsVertexUnfrozen G L b' v →
      (∀ z : V, z ≠ v → z ≠ w₁ → z ≠ w₂ → z ≠ w₃ → c_col z = b' z) →
      ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L c_col b' seq ∧ seq.length - 1 ≤ 34)
    (h_all_eq : ∀ (w₃ : V), G.Adj v w₃ → ∀ (Q : G.Walk w₃ y), 1 ≤ Q.length →
      w₁ ≠ w₃ → w₂ ≠ w₃ → v ∉ Q.support → w₁ ∉ Q.support → w₂ ∉ Q.support →
      (∀ u : V, u = w₁ ∨ u = w₂ ∨ u = v ∨ u ∈ Q.support) → G.degree w₃ = 2 →
      (L v).card = 4 → (L w₃).card = 3 → ∀ (c : α) (a' b' : G.Coloring α),
      a'.RespectsList L → b'.RespectsList L → IsVertexUnfrozen G L b' v →
      a' w₁ = c → a' w₂ = c → ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a' b' seq ∧
        seq.length - 1 ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 + 37) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤ (3 * Fintype.card V ^ 2 + 9 * Fintype.card V) / 2 + 35 := by
  classical
  by_cases h2p : ∃ u : V, IsPlusListAt G L 2 u
  · obtain ⟨seq, hseq, hlen⟩ := keyLemma_exists_seq hconn hplus h2p ha hb
    exact ⟨seq, hseq, hlen.trans (by omega)⟩
  push Not at h2p
  obtain ⟨a', sa, hsa, hva', _⟩ := exists_unfrozen_at_of_isColoringUnfrozen hconn hplus ha hua v
  obtain ⟨b', sb, hsb, hvb', _⟩ := exists_unfrozen_at_of_isColoringUnfrozen hconn hplus hb hub v
  have ha'L := hsa.2 a' (List.mem_of_getLast? hsa.1.2.2)
  have hb'L := hsb.2 b' (List.mem_of_getLast? hsb.1.2.2)
  obtain ⟨h4V, w₃, hvw₃, Q, hw₁₃, hw₂₃, hvQ, hw₁Q, hw₂Q, _, hcoverQ, hQ0_f, hQpos_f⟩ :=
    walk_decompose_of_cover hvw₁ hvw₂ hw₁₂ P hP hP_len hw₁P hw₂P hP_deg hcover
  obtain ⟨seq_m, hseq_m, hm_len⟩ : ∃ seq_m : List (G.Coloring α),
      IsListRecoloringSeqFrom L a' b' seq_m ∧
      seq_m.length - 1 ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 + 37 := by
    by_cases hQ0 : Q.length = 0
    · obtain ⟨hw₃y, hc4⟩ := hQ0_f hQ0
      obtain ⟨sm, hsm, hlm⟩ := hbase w₃ hvw₃ hw₁₃ hw₂₃ hc4 hw₃y a' b' ha'L hb'L hva' hvb'
      exact ⟨sm, hsm, hlm.trans (by omega)⟩
    have hQ_len : 1 ≤ Q.length := Nat.pos_of_ne_zero hQ0
    obtain ⟨_, hw₃_deg⟩ := hQpos_f hQ_len
    have hv4 := card_list_eq_deg_add_one hplus h2p hv_deg
    have hw₃3 := card_list_eq_deg_add_one hplus h2p hw₃_deg
    obtain ⟨c, hcL, hc_not⟩ := exists_mem_notMem_finset (S := L v) (T := L w₃) (by omega)
    by_cases hcc : a' w₁ = c ∧ a' w₂ = c
    · exact h_all_eq w₃ hvw₃ Q hQ_len hw₁₃ hw₂₃ hvQ hw₁Q hw₂Q hcoverQ hw₃_deg hv4 hw₃3
        c a' b' ha'L hb'L hvb' hcc.1 hcc.2
    obtain ⟨c_col, s₁, hs₁, hc_colL, hvc_unf, hc_out, hl₁⟩ := long_case_top_tail_step hplus
      hv_deg hw₃_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ h1 h2 Q hQ_len hvQ hw₁Q hw₂Q hcoverQ
      hv4 hw₃3 hcL hc_not ha'L hb'L hva' hcc
    obtain ⟨s₂, hs₂, hl₂⟩ := hreduce w₃ hvw₃ hw₁₃ hw₂₃ c_col b' hc_colL hb'L hvc_unf hvb' hc_out
    exact ⟨s₁ ++ s₂.tail, hs₁.append hs₂,
      by rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega⟩
  refine ⟨(sa ++ seq_m.tail) ++ sb.reverse.tail, (hsa.append hseq_m).append hsb.reverse, ?_⟩
  rw [append_length_sub_one (hsa.append hseq_m).1.ne_nil hsb.reverse.1.ne_nil,
    append_length_sub_one hsa.1.ne_nil hseq_m.1.ne_nil, List.length_reverse]
  omega

end SharedHelpers

section ClawLemma

variable {V α : Type*}

private lemma claw_k13_not_subset_leaf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v x y₁ y₂ : V} (hvx : G.Adj v x) (hvy₁ : G.Adj v y₁) (hvy₂ : G.Adj v y₂)
    (hx_deg : G.degree x = 1) (hx_ne₁ : x ≠ y₁) (hx_ne₂ : x ≠ y₂) (hy₁₂ : y₁ ≠ y₂)
    (hcover : ∀ u : V, u = v ∨ u = x ∨ u = y₁ ∨ u = y₂) (hplus : IsPlusList G L 1)
    (hnot : ¬ L x ⊆ L v) {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 34 := by
  classical
  obtain ⟨col, hcolL, hcol_not⟩ := Finset.not_subset.mp hnot
  obtain ⟨a₁, s₁, hs₁, ha₁x, _, hl₁⟩ := recolor_step_to_target ha x col hcolL
    fun z hxz heq ↦ hcol_not ((adj_eq_of_deg_one hx_deg hvx.symm hxz ▸ heq) ▸ ha v)
  obtain ⟨b₁, s₂, hs₂, hb₁x, _, hl₂⟩ := recolor_step_to_target hb x col hcolL
    fun z hxz heq ↦ hcol_not ((adj_eq_of_deg_one hx_deg hvx.symm hxz ▸ heq) ▸ hb v)
  have ha₁L := hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2)
  have hb₁L := hs₂.2 b₁ (List.mem_of_getLast? hs₂.1.2.2)
  let W : Set V := ({x}ᶜ : Set V); have hvW : v ∈ W := hvx.ne
  have hconnW : (G.induce W).Connected := induce_connected_of_path_cover hvW (Walk.nil (u := v))
    (fun z hz ↦ (List.mem_singleton.mp hz) ▸ hvW) fun u huW ↦ by
      rcases hcover u with rfl | rfl | rfl | rfl <;> [exact Or.inl (by simp);
        exact absurd rfl huW; exact Or.inr ⟨v, by simp, hvy₁⟩; exact Or.inr ⟨v, by simp, hvy₂⟩]
  have hagree : ∀ z : V, z ∉ W → a₁ z = b₁ z := fun z hz ↦
    (by_contra fun h ↦ hz h : z = x) ▸ ha₁x.trans hb₁x.symm
  obtain ⟨sW, hsW, hlW⟩ := keyLemma_exists_seq hconnW (isPlusList_listRestrict hplus a₁ W)
    ⟨⟨v, hvW⟩, isPlusListAt_listRestrict_plusTwo_of_notMem a₁ W (hplus v) hvx
      (Set.notMem_compl_iff.mpr rfl) (ha₁x ▸ hcol_not)⟩
    (induce_respectsList_listRestrict ha₁L W) (induce_respectsList_agree_outside hb₁L hagree)
  obtain ⟨s_mid, hs_mid, hl_mid⟩ := lift_seq_agree_outside ha₁L hagree hsW
  have hcardW : Fintype.card W = 3 := (Fintype.card_congr (fin3EquivOfTriple hvW hx_ne₁.symm
    hx_ne₂.symm hvy₁.ne hy₁₂ hvy₂.ne fun u huW ↦ by rcases hcover u with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl huW | simp)).symm.trans (Fintype.card_fin 3)
  rw [hcardW] at hlW
  refine ⟨(s₁ ++ s_mid.tail) ++ s₂.reverse.tail, (hs₁.append hs_mid).append hs₂.reverse, ?_⟩
  rw [append_length_sub_one (hs₁.append hs_mid).1.ne_nil hs₂.reverse.1.ne_nil,
    append_length_sub_one hs₁.1.ne_nil hs_mid.1.ne_nil, List.length_reverse, hl_mid]; omega

private lemma claw_k13_same_pair [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v x y₁ y₂ : V} (hv_deg : G.degree v = 3)
    (hx_deg : G.degree x = 1) (hy₁_deg : G.degree y₁ = 1)
    (hvx : G.Adj v x) (hvy₁ : G.Adj v y₁) (hvy₂ : G.Adj v y₂)
    (hx_ne₁ : x ≠ y₁) (hx_ne₂ : x ≠ y₂) (hy₁₂ : y₁ ≠ y₂)
    (hcover : ∀ u : V, u = v ∨ u = x ∨ u = y₁ ∨ u = y₂) (hplus : IsPlusList G L 1)
    (hv4 : (L v).card = 4) {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hvb : IsVertexUnfrozen G L b v) (heq : a y₁ = a y₂) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 34 := by
  classical
  obtain ⟨cv, hcvL, hcv_not⟩ := exists_mem_notMem_finset (S := L v) (T := {a y₁, a x, b x})
    (((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)).trans_lt
      (by omega))
  obtain ⟨a₁, s₁, hs₁, ha₁v, ha₁_o, hl₁⟩ :=
    recolor_step_to_target ha v cv hcvL fun z hvz heq_z ↦ by
      rcases adj_eq_triple_of_deg_three hv_deg hvx hvy₁ hvy₂ hx_ne₁ hx_ne₂ hy₁₂ hvz with
        rfl | rfl | rfl <;> exact hcv_not (by simp [*])
  have ha₁L := hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2)
  obtain ⟨a₂, s₂, hs₂, ha₂x, ha₂_o, hl₂⟩ :=
    recolor_step_to_target ha₁L x (b x) (hb x) fun z hxz heq_z ↦ by
      rw [adj_eq_of_deg_one hx_deg hvx.symm hxz, ha₁v] at heq_z; exact hcv_not (by simp [heq_z])
  have ha₂L := hs₂.2 a₂ (List.mem_of_getLast? hs₂.1.2.2)
  have ha₂_eq : a₂ y₁ = a₂ y₂ := (ha₂_o y₁ hx_ne₁.symm).trans ((ha₁_o y₁ hvy₁.ne.symm).trans
    (heq.trans ((ha₁_o y₂ hvy₂.ne.symm).symm.trans (ha₂_o y₂ hx_ne₂.symm).symm)))
  let W : Set V := ({x}ᶜ : Set V)
  have hvW : v ∈ W := hvx.ne; have hy₁W : y₁ ∈ W := hx_ne₁.symm; have hy₂W : y₂ ∈ W := hx_ne₂.symm
  have hn_y₁y₂ : ¬ G.Adj y₁ y₂ := fun h ↦ hvy₂.ne.symm (adj_eq_of_deg_one hy₁_deg hvy₁.symm h)
  have hagree : ∀ z : V, z ∉ W → a₂ z = b z := fun z hz ↦ (by_contra fun h ↦ hz h : z = x) ▸ ha₂x
  have ha₂_unf : IsVertexUnfrozen (G.induce W) (listRestrict G L a₂ W) (a₂.induce W) ⟨v, hvW⟩ :=
    isVertexUnfrozen_of_exists_ne_adj_eq (isPlusList_listRestrict hplus a₂ W ⟨v, hvW⟩)
      (a₂.induce W) (fun h ↦ hy₁₂ (congrArg Subtype.val h))
      (show (G.induce W).Adj ⟨v, hvW⟩ ⟨y₁, hy₁W⟩ from hvy₁)
      (show (G.induce W).Adj ⟨v, hvW⟩ ⟨y₂, hy₂W⟩ from hvy₂) ha₂_eq
  obtain ⟨sW, hsW, hlW⟩ := p3_induce_exists_seq hy₁W hvW hy₂W hvy₁.symm hvy₂ hn_y₁y₂ hy₁₂
    (fun u huW ↦ by
      rcases hcover u with rfl | rfl | rfl | rfl <;> first | exact absurd rfl huW | simp)
    (isPlusList_listRestrict hplus a₂ W) (induce_respectsList_listRestrict ha₂L W)
    (induce_respectsList_agree_outside hb hagree) ⟨⟨v, hvW⟩, ha₂_unf⟩
    ⟨⟨v, hvW⟩, listRestrict_congr_outside hagree ▸
      isVertexUnfrozen_induce_of_isVertexUnfrozen hvW hvb⟩
  obtain ⟨s₃, hs₃, hl₃⟩ := lift_seq_agree_outside ha₂L hagree hsW
  refine ⟨(s₁ ++ s₂.tail) ++ s₃.tail, (hs₁.append hs₂).append hs₃, ?_⟩
  rw [append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
    append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, hl₃]; omega

/-- Exact `34`-step recolouring bound for `K_{1,3}` when the central vertex is unfrozen. -/
theorem claw_k13_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v w₁ w₂ w₃ : V} (hv_deg : G.degree v = 3)
    (hw₁_deg : G.degree w₁ = 1) (hw₂_deg : G.degree w₂ = 1) (hw₃_deg : G.degree w₃ = 1)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hvw₃ : G.Adj v w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hcover : ∀ u : V, u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃) (hplus : IsPlusList G L 1)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hva : IsVertexUnfrozen G L a v) (hvb : IsVertexUnfrozen G L b v) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 34 := by
  classical
  have hcardV := card_eq_four_of_four_cover hvw₁.ne hvw₂.ne hvw₃.ne h12 h13 h23 hcover
  by_cases h2 : ∃ u : V, IsPlusListAt G L 2 u
  · obtain ⟨seq, hseq, hlen⟩ :=
      keyLemma_exists_seq (connected_of_four_star hvw₁ hvw₂ hvw₃ hcover) hplus h2 ha hb
    rw [hcardV] at hlen; exact ⟨seq, hseq, hlen.trans (by omega)⟩
  push Not at h2; have hv4 := card_list_eq_deg_add_one hplus h2 hv_deg
  by_cases hsub₁ : ¬ L w₁ ⊆ L v
  · exact claw_k13_not_subset_leaf hvw₁ hvw₂ hvw₃ hw₁_deg h12 h13 h23 hcover hplus hsub₁ ha hb
  by_cases hsub₂ : ¬ L w₂ ⊆ L v
  · exact claw_k13_not_subset_leaf hvw₂ hvw₁ hvw₃ hw₂_deg h12.symm h23 h13
      (fun u ↦ by rcases hcover u with rfl | rfl | rfl | rfl <;> simp) hplus hsub₂ ha hb
  by_cases hsub₃ : ¬ L w₃ ⊆ L v
  · exact claw_k13_not_subset_leaf hvw₃ hvw₁ hvw₂ hw₃_deg h13.symm h23.symm h12
      (fun u ↦ by rcases hcover u with rfl | rfl | rfl | rfl <;> simp) hplus hsub₃ ha hb
  push Not at hsub₁ hsub₂ hsub₃; obtain ⟨c₀, hc₀L, hc₀ne, hc₀nbr⟩ := hva
  have hpair : a w₁ = a w₂ ∨ a w₁ = a w₃ ∨ a w₂ = a w₃ := by
    by_contra hno; push Not at hno; rcases hno with ⟨h12_c, h13_c, h23_c⟩
    have hle := Finset.card_le_card (by
      simp [Finset.insert_subset_iff, ha v, hc₀L, hsub₁ (ha w₁), hsub₂ (ha w₂), hsub₃ (ha w₃)] :
      ({a v, c₀, a w₁, a w₂, a w₃} : Finset α) ⊆ L v)
    rw [Finset.card_insert_of_notMem (by simp [hc₀ne.symm, a.valid hvw₁, a.valid hvw₂,
        a.valid hvw₃]), Finset.card_insert_of_notMem (by simp [(hc₀nbr w₁ hvw₁).symm,
        (hc₀nbr w₂ hvw₂).symm, (hc₀nbr w₃ hvw₃).symm]),
      Finset.card_insert_of_notMem (by simp [h12_c, h13_c]), Finset.card_pair h23_c] at hle; omega
  rcases hpair with heq12 | heq13 | heq23
  · exact claw_k13_same_pair hv_deg hw₃_deg hw₁_deg hvw₃ hvw₁ hvw₂ h13.symm h23.symm h12
      (fun u ↦ by rcases hcover u with rfl | rfl | rfl | rfl <;> simp) hplus hv4 ha hb hvb heq12
  · exact claw_k13_same_pair hv_deg hw₂_deg hw₁_deg hvw₂ hvw₁ hvw₃ h12.symm h23 h13
      (fun u ↦ by rcases hcover u with rfl | rfl | rfl | rfl <;> simp) hplus hv4 ha hb hvb heq13
  · exact claw_k13_same_pair hv_deg hw₁_deg hw₂_deg hvw₁ hvw₂ hvw₃ h12 h13 h23
      hcover hplus hv4 ha hb hvb heq23

private lemma claw_reduce_to_base [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {v w₁ w₂ w₃ : V} (hv_deg : G.degree v = 3)
    (hw₁_deg : G.degree w₁ = 1) (hw₂_deg : G.degree w₂ = 1)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hvw₃ : G.Adj v w₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    {c_col b' : G.Coloring α} (hc_colL : c_col.RespectsList L) (hb' : b'.RespectsList L)
    (hvc_unf : IsVertexUnfrozen G L c_col v) (hvb' : IsVertexUnfrozen G L b' v)
    (hagree : ∀ z : V, z ≠ v → z ≠ w₁ → z ≠ w₂ → z ≠ w₃ → c_col z = b' z) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L c_col b' seq ∧ seq.length - 1 ≤ 34 :=
  induce_base4_lift hplus hv_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃
    (fun _ h ↦ Or.inl (adj_eq_of_deg_one hw₁_deg hvw₁.symm h))
    (fun _ h ↦ Or.inl (adj_eq_of_deg_one hw₂_deg hvw₂.symm h))
    hc_colL hb' hvc_unf hvb' hagree
    fun _ _ _ _ _ _ _ dv dw₁ dw₂ dw₃ hcov hpl hcU hbU hcu hbu ↦
      claw_k13_exists_seq dv (dw₁.trans hw₁_deg) (dw₂.trans hw₂_deg) dw₃ hvw₁ hvw₂ hvw₃
        (fun h ↦ hw₁₂ (congrArg Subtype.val h)) (fun h ↦ hw₁₃ (congrArg Subtype.val h))
        (fun h ↦ hw₂₃ (congrArg Subtype.val h)) hcov hpl hcU hbU hcu hbu

private lemma claw_subdiv_case_long_all_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) {v w₁ w₂ w₃ y : V}
    (hv_deg : G.degree v = 3) (hw₁_deg : G.degree w₁ = 1) (hw₂_deg : G.degree w₂ = 1)
    (hw₃_deg : G.degree w₃ = 2) (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hvw₃ : G.Adj v w₃)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃) (Q : G.Walk w₃ y) (hQ_len : 1 ≤ Q.length)
    (hvQ : v ∉ Q.support) (hw₁Q : w₁ ∉ Q.support) (hw₂Q : w₂ ∉ Q.support)
    (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u = v ∨ u ∈ Q.support)
    (hv4 : (L v).card = 4) (hw₃3 : (L w₃).card = 3) {c : α}
    {a' b' : G.Coloring α} (ha' : a'.RespectsList L) (hb' : b'.RespectsList L)
    (hvb' : IsVertexUnfrozen G L b' v) (haw₁ : a' w₁ = c) (haw₂ : a' w₂ = c) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a' b' seq ∧
      seq.length - 1 ≤ (3 * Fintype.card V ^ 2 + 5 * Fintype.card V) / 2 + 34 := by
  classical
  have hadj12 : ¬ G.Adj w₁ w₂ := fun h ↦ hvw₂.ne.symm (adj_eq_of_deg_one hw₁_deg hvw₁.symm h)
  obtain ⟨col₃, hcol₃L, hcol₃_not⟩ :=
    exists_mem_notMem_finset (S := L w₃) (T := {b' Q.snd}) (by simp; omega)
  obtain ⟨col_v, hcol_vL, hcol_v_not⟩ :=
    exists_mem_notMem_finset (S := L v) (T := {c, col₃}) (Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcol_v_not
  let f_top : V → α := fun u ↦ if u = v then col_v else a' u
  have hf_list : ∀ u ∈ ({v, w₁, w₂} : Finset V), f_top u ∈ L u := fun u _ ↦ by
    dsimp [f_top]; split_ifs with h <;> [exact h ▸ hcol_vL; exact ha' u]
  have hf_adj : ∀ u ∈ ({v, w₁, w₂} : Finset V), ∀ z ∈ ({v, w₁, w₂} : Finset V),
      G.Adj u z → f_top u ≠ f_top z := fun u hu z hz huz ↦ by
    rcases (by simpa using hu : u = v ∨ u = w₁ ∨ u = w₂) with h1 | h1 | h1 <;>
      rcases (by simpa using hz : z = v ∨ z = w₁ ∨ z = w₂) with h2 | h2 | h2 <;>
      (rw [h1, h2] at huz ⊢; first | exact absurd rfl huz.ne | exact absurd huz hadj12 |
        exact absurd huz.symm hadj12 | simp [f_top, hvw₁.ne.symm, hvw₂.ne.symm, haw₁, haw₂,
          hcol_v_not.1, Ne.symm hcol_v_not.1])
  obtain ⟨c_col, hc_colL, hcS, _, hc_out⟩ := mk_top_tail_coloring hw₃_deg hvw₃ hw₁₃ hw₂₃
    (S_top_adj_of_nbr hv_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃
      (fun _ h ↦ Or.inl (adj_eq_of_deg_one hw₁_deg hvw₁.symm h))
      fun _ h ↦ Or.inl (adj_eq_of_deg_one hw₂_deg hvw₂.symm h))
    Q hQ_len hvQ hf_list hf_adj hcol₃L (by simpa [f_top] using Ne.symm hcol_v_not.2) hb'
    (fun h ↦ hcol₃_not (Finset.mem_singleton.mpr h))
  let W : Set V := ({w₁, w₂}ᶜ : Set V); have hvW : v ∈ W := by simp [W, hvw₁.ne, hvw₂.ne]
  have hconnW : (G.induce W).Connected := induce_connected_of_path_cover hvW (Walk.cons hvw₃ Q)
    (fun z hz h ↦ (List.mem_cons.mp (Walk.support_cons hvw₃ Q ▸ hz)).elim
      (fun hzv ↦ by subst hzv; exact hvW h) fun hzQ ↦ h.elim (fun h1 ↦ hw₁Q (h1 ▸ hzQ))
      (fun h2 ↦ hw₂Q (h2 ▸ hzQ)))
    fun u huW ↦ by
      have hn : u ≠ w₁ ∧ u ≠ w₂ := by simpa [W] using huW
      rcases hcover u with rfl | rfl | rfl | huQ <;> simp_all
  have hcw₁ : c_col w₁ = c := by rw [hcS w₁ (by simp)]; simp [f_top, hvw₁.ne.symm, haw₁]
  have hcw₂ : c_col w₂ = c := by rw [hcS w₂ (by simp)]; simp [f_top, hvw₂.ne.symm, haw₂]
  obtain ⟨s₁, hs₁, hl₁⟩ := lift_keyLemma_on_subset hplus hconnW (u₀ := ⟨v, hvW⟩) ha' hc_colL
    (isPlusListAt_listRestrict_plusTwo_of_eq a' W (v := ⟨v, hvW⟩) (hplus v) hw₁₂ hvw₁ hvw₂
      (by simp [W]) (by simp [W]) (haw₁.trans haw₂.symm))
    fun z hz ↦ (not_not.mp hz : z = w₁ ∨ z = w₂).elim
      (fun h ↦ h ▸ haw₁.trans hcw₁.symm) (fun h ↦ h ▸ haw₂.trans hcw₂.symm)
  have hvc_unf : IsVertexUnfrozen G L c_col v :=
    isVertexUnfrozen_of_exists_ne_adj_eq (hplus v) c_col hw₁₂ hvw₁ hvw₂ (hcw₁.trans hcw₂.symm)
  obtain ⟨s₂, hs₂, hl₂⟩ := claw_reduce_to_base hplus hv_deg hw₁_deg hw₂_deg
    hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ hc_colL hb' hvc_unf hvb' hc_out
  refine ⟨s₁ ++ s₂.tail, hs₁.append hs₂, ?_⟩
  rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil]; omega

/-- Lemma `claw-lem` (quantitative sequence form): if `G` is formed from `K_{1,3}` by subdividing
a single edge `0` or more times, `L` is a `+1`-list assignment, and `a, b` are unfrozen
`L`-colourings, then `a` recolours to `b` in at most `(3 * |V|^2 + 9 * |V|) / 2 + 35` steps. -/
theorem claw_subdiv_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w₁ w₂ y : V} (hv_deg : G.degree v = 3)
    (hw₁_deg : G.degree w₁ = 1) (hw₂_deg : G.degree w₂ = 1)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hw₁₂ : w₁ ≠ w₂)
    (P : G.Walk v y) (hP : P.IsPath) (hP_len : 1 ≤ P.length) (hy_deg : G.degree y = 1)
    (hw₁P : w₁ ∉ P.support) (hw₂P : w₂ ∉ P.support)
    (hP_deg : ∀ u ∈ P.support, u ≠ v → u ≠ y → G.degree u = 2)
    (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u ∈ P.support)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤ (3 * Fintype.card V ^ 2 + 9 * Fintype.card V) / 2 + 35 :=
  subdiv_outer_step hconn hplus hv_deg hvw₁ hvw₂ hw₁₂
    (fun _ h ↦ Or.inl (adj_eq_of_deg_one hw₁_deg hvw₁.symm h))
    (fun _ h ↦ Or.inl (adj_eq_of_deg_one hw₂_deg hvw₂.symm h))
    P hP hP_len hw₁P hw₂P hP_deg hcover ha hb hua hub
    (fun _ hvw₃ hw₁₃ hw₂₃ hc4 hw₃y _ _ ha'L hb'L hva' hvb' ↦
      claw_k13_exists_seq hv_deg hw₁_deg hw₂_deg (hw₃y ▸ hy_deg) hvw₁ hvw₂ hvw₃
        hw₁₂ hw₁₃ hw₂₃ hc4 hplus ha'L hb'L hva' hvb')
    (fun _ hvw₃ hw₁₃ hw₂₃ _ _ hc_colL hb'L hvc_unf hvb' hc_out ↦
      claw_reduce_to_base hplus hv_deg hw₁_deg hw₂_deg hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃
        hc_colL hb'L hvc_unf hvb' hc_out)
    (fun _ hvw₃ Q hQ_len hw₁₃ hw₂₃ hvQ hw₁Q hw₂Q hcoverQ hw₃_deg hv4 hw₃3 _ a' _ ha'L hb'L
        hvb' h1c h2c ↦ by
      obtain ⟨sm, hsm, hlm⟩ := claw_subdiv_case_long_all_eq hplus hv_deg hw₁_deg hw₂_deg hw₃_deg
        hvw₁ hvw₂ hvw₃ hw₁₂ hw₁₃ hw₂₃ Q hQ_len hvQ hw₁Q hw₂Q hcoverQ hv4 hw₃3 ha'L hb'L hvb'
        h1c h2c
      exact ⟨sm, hsm, hlm.trans (by omega)⟩)

/-- Lemma `claw-lem` (equivalence form): under the hypotheses of `claw_subdiv_exists_seq`,
`ListRecoloringEquiv G L a b` holds. -/
theorem claw_subdiv_equiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w₁ w₂ y : V} (hv_deg : G.degree v = 3)
    (hw₁_deg : G.degree w₁ = 1) (hw₂_deg : G.degree w₂ = 1)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hw₁₂ : w₁ ≠ w₂)
    (P : G.Walk v y) (hP : P.IsPath) (hP_len : 1 ≤ P.length) (hy_deg : G.degree y = 1)
    (hw₁P : w₁ ∉ P.support) (hw₂P : w₂ ∉ P.support)
    (hP_deg : ∀ u ∈ P.support, u ≠ v → u ≠ y → G.degree u = 2)
    (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u ∈ P.support)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ListRecoloringEquiv G L a b :=
  (claw_subdiv_exists_seq hconn hplus hv_deg hw₁_deg hw₂_deg hvw₁ hvw₂ hw₁₂
    P hP hP_len hy_deg hw₁P hw₂P hP_deg hcover ha hb hua hub).elim fun _ h ↦ h.1.equiv

end ClawLemma

section PawLemma

variable {V α : Type*}

private lemma paw_k13e_ordered [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v yk ys w₃ : V} (hw₃_deg : G.degree w₃ = 1)
    (hvyk : G.Adj v yk) (hvys : G.Adj v ys) (hyks : G.Adj yk ys) (hvw₃ : G.Adj v w₃)
    (hyk₃ : yk ≠ w₃) (hys₃ : ys ≠ w₃)
    (hcover : ∀ u : V, u = v ∨ u = yk ∨ u = ys ∨ u = w₃) (hplus : IsPlusList G L 1)
    (hv4 : (L v).card = 4) (hyk3 : (L yk).card = 3) {a b : G.Coloring α}
    (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hw₃a : IsVertexUnfrozen G L a w₃) (hvb : IsVertexUnfrozen G L b v) (hne : a v ≠ b ys) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 20 := by
  classical
  have hnot_w₃ : ∀ {u}, G.Adj v u → ¬ G.Adj u w₃ := fun hvu huw ↦
    hvu.ne (adj_eq_of_deg_one hw₃_deg hvw₃.symm huw.symm).symm
  let U₁ : Set V := ({w₃}ᶜ : Set V)
  have hzw₃ : ∀ {z : V}, z ∉ U₁ → z = w₃ := fun h ↦ by_contra fun h' ↦ h h'
  have hvU : v ∈ U₁ := hvw₃.ne; have hykU : yk ∈ U₁ := hyk₃; have hysU : ys ∈ U₁ := hys₃
  obtain ⟨a₁, s₁, cw, u₁, u₂, hs₁, ha₁L, hw₃a₁, ha₁v, hcw1, hcw2, hl₁⟩ :
      ∃ (a₁ : G.Coloring α) (s₁ : List (G.Coloring α)) (cw : α) (u₁ u₂ : U₁),
        IsListRecoloringSeqFrom L a a₁ s₁ ∧ a₁.RespectsList L ∧ IsVertexUnfrozen G L a₁ w₃ ∧
        a₁ v = a v ∧ cw ∈ listRestrict G L a₁ U₁ u₁ ∧ cw ∉ listRestrict G L a₁ U₁ u₂ ∧
        s₁.length - 1 ≤ 1 := by
    by_cases hsub : ¬ listRestrict G L a U₁ ⟨v, hvU⟩ ⊆ listRestrict G L a U₁ ⟨yk, hykU⟩
    · obtain ⟨cw, hc1, hc2⟩ := Finset.not_subset.mp hsub
      exact ⟨a, [a], cw, ⟨v, hvU⟩, ⟨yk, hykU⟩, IsListRecoloringSeqFrom.refl ha, ha, hw₃a,
        rfl, hc1, hc2, by simp⟩
    push Not at hsub
    have hlr_v : ∀ c ∈ L v, c ≠ a w₃ → c ∈ listRestrict G L a U₁ ⟨v, hvU⟩ :=
      fun c hc hcne ↦ mem_listRestrict_iff.mpr ⟨hc, fun z _ hzU h ↦ hcne (hzw₃ hzU ▸ h).symm⟩
    have haw₃_v : a w₃ ∈ L v := by_contra fun hnot ↦
      absurd (Finset.card_le_card (s := L v) (t := L yk) fun c hc ↦
        (mem_listRestrict_iff.mp (hsub (hlr_v c hc fun h ↦ hnot (h ▸ hc)))).1) (by omega)
    have haw₃_nyk : a w₃ ∉ L yk := fun hin ↦
      absurd (Finset.card_le_card (s := L v) (t := L yk) fun c hc ↦ if hcw : c = a w₃
        then hcw ▸ hin else (mem_listRestrict_iff.mp (hsub (hlr_v c hc hcw))).1) (by omega)
    obtain ⟨a₁, s₁, hs₁, ha₁_ne, ha₁_o, hl₁⟩ := recolor_step_from_unfrozen ha w₃ hw₃a
    have hc1 : a w₃ ∈ listRestrict G L a₁ U₁ ⟨v, hvU⟩ := mem_listRestrict_iff.mpr
      ⟨haw₃_v, fun z _ hzU ↦ (hzw₃ hzU).symm ▸ ha₁_ne⟩
    exact ⟨a₁, s₁, a w₃, ⟨v, hvU⟩, ⟨yk, hykU⟩, hs₁, hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2),
      isVertexUnfrozen_of_recolor_self ha ha₁_ne ha₁_o, ha₁_o v hvw₃.ne, hc1,
      fun h ↦ haw₃_nyk (mem_listRestrict_iff.mp h).1, by omega⟩
  obtain ⟨cyk, hcykL, hcyk_not⟩ := exists_mem_notMem_finset (S := L yk) (T := {a₁ v, b ys})
    (Finset.card_le_two.trans_lt (by omega))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcyk_not
  let f₂ : V → α := fun u ↦ if u = ys then b ys else if u = yk then cyk else a₁ u
  have hf₂_v : f₂ v = a₁ v := by simp [f₂, hvys.ne, hvyk.ne]
  have hf₂_ys : f₂ ys = b ys := by simp [f₂]
  have hf₂_yk : f₂ yk = cyk := by simp [f₂, hyks.ne]
  have hf₂_w₃ : f₂ w₃ = a₁ w₃ := by simp [f₂, hys₃.symm, hyk₃.symm]
  have hne₁ : a₁ v ≠ b ys := ha₁v.symm ▸ hne
  have hf₂_val : ∀ {x z : V}, G.Adj x z → f₂ x ≠ f₂ z := fun {x z} hxz ↦ by
    rcases hcover x with hx | hx | hx | hx <;> rcases hcover z with hz | hz | hz | hz <;>
      (rw [hx, hz] at hxz ⊢; first | exact absurd rfl hxz.ne |
        exact absurd hxz (hnot_w₃ hvyk) | exact absurd hxz (hnot_w₃ hvys) |
        exact absurd hxz.symm (hnot_w₃ hvyk) | exact absurd hxz.symm (hnot_w₃ hvys) |
        (simp only [hf₂_v, hf₂_yk, hf₂_ys, hf₂_w₃]; first
          | exact a₁.valid hxz | exact Ne.symm hcyk_not.1 | exact hcyk_not.1
          | exact hcyk_not.2 | exact Ne.symm hcyk_not.2 | exact hne₁ | exact hne₁.symm))
  let a₂ : G.Coloring α := Coloring.mk f₂ hf₂_val
  have ha₂L : a₂.RespectsList L := fun u ↦ by
    change f₂ u ∈ L u; rcases hcover u with hu | hu | hu | hu <;> rw [hu] <;>
      [rw [hf₂_v]; rw [hf₂_yk]; rw [hf₂_ys]; rw [hf₂_w₃]] <;>
      [exact ha₁L v; exact hcykL; exact hb ys; exact ha₁L w₃]
  have hagree₁ : ∀ z : V, z ∉ U₁ → a₁ z = a₂ z := fun z hz ↦ (hzw₃ hz).symm ▸ hf₂_w₃.symm
  obtain ⟨sU₁, hsU₁, hlU₁⟩ := k3_induce_exists_seq_of_card_gt hvU hykU hysU hvyk hyks hvys
    (fun u hu ↦ by
      rcases hcover u with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hu | simp)
    (isPlusList_listRestrict hplus a₁ U₁) hcw1 hcw2
    (induce_respectsList_listRestrict ha₁L U₁) (induce_respectsList_agree_outside ha₂L hagree₁)
  obtain ⟨s₂, hs₂, hl₂⟩ := lift_seq_agree_outside ha₁L hagree₁ hsU₁
  let U₂ : Set V := ({ys}ᶜ : Set V); have hvU₂ : v ∈ U₂ := hvys.ne
  have hagree₂ : ∀ z : V, z ∉ U₂ → a₂ z = b z := fun z hz ↦
    (by_contra fun h ↦ hz h : z = ys) ▸ hf₂_ys
  have hw₃_a₂ : IsVertexUnfrozen G L a₂ w₃ := let ⟨col, hL, hne, hnb⟩ := hw₃a₁
    ⟨col, hL, by change col ≠ f₂ w₃; rw [hf₂_w₃]; exact hne, fun z hz ↦ by
      rw [adj_eq_of_deg_one hw₃_deg hvw₃.symm hz]; change f₂ v ≠ col
      rw [hf₂_v]; exact hnb v hvw₃.symm⟩
  obtain ⟨sU₂, hsU₂, hlU₂⟩ := p3_induce_exists_seq hys₃.symm hvU₂ hyks.ne hvw₃.symm hvyk
    (fun h ↦ hnot_w₃ hvyk h.symm) hyk₃.symm
    (fun u hu ↦ by
      rcases hcover u with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hu | simp)
    (isPlusList_listRestrict hplus a₂ U₂) (induce_respectsList_listRestrict ha₂L U₂)
    (induce_respectsList_agree_outside hb hagree₂)
    ⟨⟨w₃, hys₃.symm⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hys₃.symm hw₃_a₂⟩
    ⟨⟨v, hvU₂⟩, listRestrict_congr_outside hagree₂ ▸
      isVertexUnfrozen_induce_of_isVertexUnfrozen hvU₂ hvb⟩
  obtain ⟨s₃, hs₃, hl₃⟩ := lift_seq_agree_outside ha₂L hagree₂ hsU₂
  refine ⟨(s₁ ++ s₂.tail) ++ s₃.tail, (hs₁.append hs₂).append hs₃, ?_⟩
  rw [append_length_sub_one (hs₁.append hs₂).1.ne_nil hs₃.1.ne_nil,
    append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, hl₂, hl₃]; omega

/-- Exact `34`-step recolouring bound for `K_{1,3} + e` when the central vertex is unfrozen. -/
theorem paw_k13e_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} {v w₁ w₂ w₃ : V} (hv_deg : G.degree v = 3)
    (hw₁_deg : G.degree w₁ = 2) (hw₂_deg : G.degree w₂ = 2) (hw₃_deg : G.degree w₃ = 1)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hw₁₂ : G.Adj w₁ w₂) (hvw₃ : G.Adj v w₃)
    (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (hcover : ∀ u : V, u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃) (hplus : IsPlusList G L 1)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hva : IsVertexUnfrozen G L a v) (hvb : IsVertexUnfrozen G L b v) :
    ∃ seq : List (G.Coloring α), IsListRecoloringSeqFrom L a b seq ∧ seq.length - 1 ≤ 34 := by
  classical
  have hcardV := card_eq_four_of_four_cover hvw₁.ne hvw₂.ne hvw₃.ne hw₁₂.ne hw₁₃ hw₂₃ hcover
  by_cases h2 : ∃ u : V, IsPlusListAt G L 2 u
  · obtain ⟨seq, hseq, hlen⟩ :=
      keyLemma_exists_seq (connected_of_four_star hvw₁ hvw₂ hvw₃ hcover) hplus h2 ha hb
    rw [hcardV] at hlen; exact ⟨seq, hseq, hlen.trans (by omega)⟩
  push Not at h2
  obtain ⟨a₁, s₀, hs₀, ha₁L, hw₃a₁, hl₀⟩ : ∃ (a₁ : G.Coloring α) (s₀ : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a a₁ s₀ ∧ a₁.RespectsList L ∧
      IsVertexUnfrozen G L a₁ w₃ ∧ s₀.length - 1 ≤ 1 := by
    by_cases hw₃a : IsVertexUnfrozen G L a w₃
    · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, ha, hw₃a, by simp⟩
    obtain ⟨a₁, s₀, hs₀, ha₁v, ha₁_o, hl₀⟩ := recolor_step_from_unfrozen ha v hva
    exact ⟨a₁, s₀, hs₀, hs₀.2 a₁ (List.mem_of_getLast? hs₀.1.2.2),
      isVertexUnfrozen_of_recolor_neighbor (hplus w₃) hvw₃ hw₃a ha₁v ha₁_o, by omega⟩
  obtain ⟨s₁, hs₁, hl₁⟩ := if hne2 : a₁ v ≠ b w₂ then
    paw_k13e_ordered hw₃_deg hvw₁ hvw₂ hw₁₂ hvw₃ hw₁₃ hw₂₃ hcover hplus
      (card_list_eq_deg_add_one hplus h2 hv_deg) (card_list_eq_deg_add_one hplus h2 hw₁_deg)
      ha₁L hb hw₃a₁ hvb hne2
  else paw_k13e_ordered hw₃_deg hvw₂ hvw₁ hw₁₂.symm hvw₃ hw₂₃ hw₁₃
    (fun u ↦ by rcases hcover u with rfl | rfl | rfl | rfl <;> simp) hplus
    (card_list_eq_deg_add_one hplus h2 hv_deg) (card_list_eq_deg_add_one hplus h2 hw₂_deg)
    ha₁L hb hw₃a₁ hvb fun h ↦ b.valid hw₁₂ (h.symm.trans (not_ne_iff.mp hne2))
  refine ⟨s₀ ++ s₁.tail, hs₀.append hs₁, ?_⟩
  rw [append_length_sub_one hs₀.1.ne_nil hs₁.1.ne_nil]; omega

/-- Lemma `paw-lem` (quantitative sequence form): if `G` is formed from the paw `K_{1,3} + e`
by subdividing the pendent edge `0` or more times, `L` is a `+1`-list assignment, and `a, b` are
unfrozen `L`-colourings, then `a` recolours to `b` in at most `(3 * |V|^2 + 9 * |V|) / 2 + 35`
steps. -/
theorem paw_subdiv_exists_seq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w₁ w₂ y : V} (hv_deg : G.degree v = 3)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hw₁₂ : G.Adj w₁ w₂)
    (hw₁_deg : G.degree w₁ = 2) (hw₂_deg : G.degree w₂ = 2)
    (P : G.Walk v y) (hP : P.IsPath) (hP_len : 1 ≤ P.length) (hy_deg : G.degree y = 1)
    (hw₁P : w₁ ∉ P.support) (hw₂P : w₂ ∉ P.support)
    (hP_deg : ∀ u ∈ P.support, u ≠ v → u ≠ y → G.degree u = 2)
    (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u ∈ P.support)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤ (3 * Fintype.card V ^ 2 + 9 * Fintype.card V) / 2 + 35 := by
  let h1 := fun z ↦ adj_eq_or_of_deg_two (z := z) hw₁_deg hvw₁.symm hw₁₂ hvw₂.ne
  let h2 := fun z ↦ adj_eq_or_of_deg_two (z := z) hw₂_deg hvw₂.symm hw₁₂.symm hvw₁.ne
  obtain ⟨seq, hseq, hlen⟩ := subdiv_outer_step hconn hplus hv_deg hvw₁ hvw₂ hw₁₂.ne h1 h2
    P hP hP_len hw₁P hw₂P hP_deg hcover ha hb hua hub
    (fun _ hvw₃ hw₁₃ hw₂₃ hc4 hw₃y _ _ ha'L hb'L hva' hvb' ↦
      paw_k13e_exists_seq hv_deg hw₁_deg hw₂_deg (hw₃y ▸ hy_deg) hvw₁ hvw₂ hw₁₂ hvw₃
        hw₁₃ hw₂₃ hc4 hplus ha'L hb'L hva' hvb')
    (fun _ hvw₃ hw₁₃ hw₂₃ _ _ hc_colL hb'L hvc_unf hvb' hc_out ↦
      induce_base4_lift hplus hv_deg hvw₁ hvw₂ hvw₃ hw₁₂.ne hw₁₃ hw₂₃ h1 h2
        hc_colL hb'L hvc_unf hvb' hc_out
        fun _ _ _ _ _ _ _ dv dw₁ dw₂ dw₃ hcov hpl hcU hbU hcu hbu ↦
          paw_k13e_exists_seq dv (dw₁.trans hw₁_deg) (dw₂.trans hw₂_deg) dw₃ hvw₁ hvw₂ hw₁₂ hvw₃
            (fun h ↦ hw₁₃ (congrArg Subtype.val h)) (fun h ↦ hw₂₃ (congrArg Subtype.val h))
            hcov hpl hcU hbU hcu hbu)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ a' _ _ _ _ h1c h2c ↦
      absurd (h1c.trans h2c.symm) (a'.valid hw₁₂))
  exact ⟨seq, hseq, hlen⟩

/-- Lemma `paw-lem` (equivalence form): under the hypotheses of `paw_subdiv_exists_seq`,
`ListRecoloringEquiv G L a b` holds. -/
theorem paw_subdiv_equiv [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w₁ w₂ y : V} (hv_deg : G.degree v = 3)
    (hvw₁ : G.Adj v w₁) (hvw₂ : G.Adj v w₂) (hw₁₂ : G.Adj w₁ w₂)
    (hw₁_deg : G.degree w₁ = 2) (hw₂_deg : G.degree w₂ = 2)
    (P : G.Walk v y) (hP : P.IsPath) (hP_len : 1 ≤ P.length) (hy_deg : G.degree y = 1)
    (hw₁P : w₁ ∉ P.support) (hw₂P : w₂ ∉ P.support)
    (hP_deg : ∀ u ∈ P.support, u ≠ v → u ≠ y → G.degree u = 2)
    (hcover : ∀ u : V, u = w₁ ∨ u = w₂ ∨ u ∈ P.support)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ListRecoloringEquiv G L a b :=
  (paw_subdiv_exists_seq hconn hplus hv_deg hvw₁ hvw₂ hw₁₂ hw₁_deg hw₂_deg
    P hP hP_len hy_deg hw₁P hw₂P hP_deg hcover ha hb hua hub).elim fun _ h ↦ h.1.equiv

end PawLemma

section IteratedSubdivision

variable {α : Type*}

/-- Vertex type after `k` iterated edge subdivisions, adjoining `Unit` at each step. -/
@[expose] def SubdivideIterVertex (V : Type*) : ℕ → Type _
  | 0 => V
  | k + 1 => SubdivideIterVertex V k ⊕ Unit

/-- `Fintype` instance for `SubdivideIterVertex V k`. -/
instance instFintypeSubdivideIterVertex {V : Type*} [Fintype V] :
    (k : ℕ) → Fintype (SubdivideIterVertex V k)
  | 0 => inferInstanceAs (Fintype V)
  | k + 1 => let _ := instFintypeSubdivideIterVertex (V := V) k
    inferInstanceAs (Fintype (SubdivideIterVertex V k ⊕ Unit))

/-- `DecidableEq` instance for `SubdivideIterVertex V k`. -/
instance instDecidableEqSubdivideIterVertex {V : Type*} [DecidableEq V] :
    (k : ℕ) → DecidableEq (SubdivideIterVertex V k)
  | 0 => inferInstanceAs (DecidableEq V)
  | k + 1 => let _ := instDecidableEqSubdivideIterVertex (V := V) k
    inferInstanceAs (DecidableEq (SubdivideIterVertex V k ⊕ Unit))

/-- Cardinality of `SubdivideIterVertex V k`. -/
@[simp] theorem card_subdivideIterVertex {V : Type*} [Fintype V] (k : ℕ) :
    Fintype.card (SubdivideIterVertex V k) = Fintype.card V + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (Fintype.card_sum (α := SubdivideIterVertex V k) (β := Unit)).trans
      (by simp [ih, Nat.add_assoc])

/-- Canonical embedding of `V` into `SubdivideIterVertex V k`. -/
@[expose] def embedSubdivideIter {V : Type*} (x : V) : (k : ℕ) → SubdivideIterVertex V k
  | 0 => x
  | k + 1 => Sum.inl (embedSubdivideIter x k)

/-- Base case of `embedSubdivideIter`. -/
@[simp] theorem embedSubdivideIter_zero {V : Type*} (x : V) : embedSubdivideIter x 0 = x := rfl

/-- Step equation for `embedSubdivideIter`. -/
@[simp] theorem embedSubdivideIter_succ {V : Type*} (x : V) (k : ℕ) :
    embedSubdivideIter x (k + 1) = Sum.inl (embedSubdivideIter x k) := rfl

/-- `embedSubdivideIter · k` is injective. -/
theorem embedSubdivideIter_injective {V : Type*} (k : ℕ) :
    Function.Injective (fun x : V ↦ embedSubdivideIter x k) :=
  Nat.rec (motive := fun n ↦ Function.Injective (fun x : V ↦ embedSubdivideIter x n))
    Function.injective_id (fun _ ih ↦ Sum.inl_injective.comp ih) k

/-- Active endpoint of the subdivided ray `s(u, v)` at step `k`. -/
@[expose] def subdivideTip {V : Type*} (v : V) : (k : ℕ) → SubdivideIterVertex V k
  | 0 => v
  | _ + 1 => Sum.inr ()

/-- Base case of `subdivideTip`. -/
@[simp] theorem subdivideTip_zero {V : Type*} (v : V) : subdivideTip v 0 = v := rfl

/-- Step equation for `subdivideTip`. -/
@[simp] theorem subdivideTip_succ {V : Type*} (v : V) (k : ℕ) :
    subdivideTip v (k + 1) = Sum.inr () := rfl

/-- Iterated edge subdivision of `G` starting from edge `{u, v}` (`k` times). -/
@[expose] def subdivideEdgeIter {V : Type*} (G : SimpleGraph V) (u v : V) :
    (k : ℕ) → SimpleGraph (SubdivideIterVertex V k)
  | 0 => G
  | k + 1 =>
    (subdivideEdgeIter G u v k).subdivideEdge s(embedSubdivideIter u k, subdivideTip v k)

/-- Base case of `subdivideEdgeIter`. -/
@[simp] theorem subdivideEdgeIter_zero {V : Type*} (G : SimpleGraph V) (u v : V) :
    subdivideEdgeIter G u v 0 = G := rfl

/-- Step equation for `subdivideEdgeIter`. -/
@[simp] theorem subdivideEdgeIter_succ {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ) :
    subdivideEdgeIter G u v (k + 1) =
      (subdivideEdgeIter G u v k).subdivideEdge s(embedSubdivideIter u k, subdivideTip v k) := rfl

/-- `DecidableRel` instance for `(subdivideEdgeIter G u v k).Adj`. -/
instance instDecidableRelSubdivideEdgeIterAdj {V : Type*} (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    (k : ℕ) → DecidableRel (subdivideEdgeIter G u v k).Adj
  | 0 => inferInstanceAs (DecidableRel G.Adj)
  | k + 1 => fun a b ↦
    let _ := instDecidableEqSubdivideIterVertex (V := V) k
    let _ := instDecidableRelSubdivideEdgeIterAdj G u v k
    match a, b with
    | Sum.inl x, Sum.inl y => decidable_of_iff ((subdivideEdgeIter G u v k).Adj x y ∧
        s(x, y) ≠ s(embedSubdivideIter u k, subdivideTip v k))
        (subdivideEdge_adj_inl_inl _ _ x y).symm
    | Sum.inl x, Sum.inr p => decidable_of_iff (x ∈ s(embedSubdivideIter u k, subdivideTip v k))
        (subdivideEdge_adj_inl_inr _ _ x p).symm
    | Sum.inr p, Sum.inl y => decidable_of_iff (y ∈ s(embedSubdivideIter u k, subdivideTip v k))
        (subdivideEdge_adj_inr_inl _ _ p y).symm
    | Sum.inr p, Sum.inr q => isFalse (subdivideEdge_adj_inr_inr _ _ p q)

private noncomputable def liftWalkSubdiv {W : Type*} {H : SimpleGraph W} {a b : W}
    (hab : H.Adj a b) :
    ∀ {x y : W}, H.Walk x y → (H.subdivideEdge s(a, b)).Walk (Sum.inl x) (Sum.inl y)
  | _, _, .nil => .nil
  | x, _, @Walk.cons _ _ _ z _ hxz r => by
    classical
    by_cases he : s(x, z) = s(a, b)
    · exact Walk.cons ((subdivideEdge_adj_inl_inr H _ x ()).mpr (he ▸ Sym2.mem_mk_left x z))
        (Walk.cons ((subdivideEdge_adj_inr_inl H _ () z).mpr (he ▸ Sym2.mem_mk_right x z))
          (liftWalkSubdiv hab r))
    · exact Walk.cons ((subdivideEdge_adj_inl_inl H _ x z).mpr ⟨hxz, he⟩) (liftWalkSubdiv hab r)

private lemma connected_subdivideEdge {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    {a b : W} (hab : H.Adj a b) : (H.subdivideEdge s(a, b)).Connected := by
  rw [connected_iff]
  have hr : ∀ z : W ⊕ Unit, (H.subdivideEdge s(a, b)).Reachable (Sum.inl a) z := by
    rintro (w | ⟨⟩)
    · obtain ⟨P⟩ := hH.preconnected a w; exact ⟨liftWalkSubdiv hab P⟩
    · exact Adj.reachable ((subdivideEdge_adj_inl_inr H s(a, b) a ()).mpr (Sym2.mem_mk_left a b))
  exact ⟨fun u v ↦ (hr u).symm.trans (hr v), ⟨Sum.inl a⟩⟩

private lemma degree_subdivideEdge_inl {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {a b : W} [DecidableRel (H.subdivideEdge s(a, b)).Adj]
    (hab : H.Adj a b) (x : W) : (H.subdivideEdge s(a, b)).degree (Sum.inl x) = H.degree x := by
  classical
  rw [← H.card_neighborFinset_eq_degree,
    ← (H.subdivideEdge s(a, b)).card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun y _ ↦ if s(x, y) = s(a, b) then Sum.inr () else Sum.inl y)
    (fun y hy ↦ ?_) (fun y₁ _ y₂ hy₂ h ↦ ?_) (fun z hz ↦ ?_)).symm
  · have hxy := (H.mem_neighborFinset x y).mp hy; rw [mem_neighborFinset]
    by_cases he : s(x, y) = s(a, b)
    · simp only [he, ↓reduceIte, subdivideEdge_adj_inl_inr]; exact he ▸ Sym2.mem_mk_left x y
    · simp only [he, ↓reduceIte, subdivideEdge_adj_inl_inl]; exact ⟨hxy, he⟩
  · by_cases h1 : s(x, y₁) = s(a, b) <;> by_cases h2 : s(x, y₂) = s(a, b)
    · rcases Sym2.eq_iff.mp (h1.trans h2.symm) with ⟨_, h'⟩ | ⟨hxy₂, _⟩ <;>
        [exact h'; exact absurd (hxy₂ ▸ (H.mem_neighborFinset x y₂).mp hy₂) (H.loopless.irrefl x)]
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at h; exact h
  · rw [mem_neighborFinset] at hz; cases z with
    | inl y =>
      rw [subdivideEdge_adj_inl_inl] at hz
      exact ⟨y, (H.mem_neighborFinset x y).mpr hz.1, by simp [hz.2]⟩
    | inr p =>
      cases p; rw [subdivideEdge_adj_inl_inr, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> [exact ⟨b, (H.mem_neighborFinset _ b).mpr hab, by simp⟩;
        exact ⟨a, (H.mem_neighborFinset _ a).mpr hab.symm, by simp [Sym2.eq_swap]⟩]

private lemma degree_subdivideEdge_inr {W : Type*} [Fintype W] {H : SimpleGraph W}
    {a b : W} [DecidableRel (H.subdivideEdge s(a, b)).Adj] (hab : H.Adj a b) :
    (H.subdivideEdge s(a, b)).degree (Sum.inr ()) = 2 := by
  classical
  have hsub : (H.subdivideEdge s(a, b)).neighborFinset (Sum.inr ()) = {Sum.inl a, Sum.inl b} := by
    ext (y | ⟨⟩) <;> simp [mem_neighborFinset, Sym2.mem_iff]
  rw [← (H.subdivideEdge s(a, b)).card_neighborFinset_eq_degree, hsub,
    Finset.card_pair (fun h ↦ hab.ne (Sum.inl.inj h))]

private def liftWalkAvoid {W : Type*} {H : SimpleGraph W} {a b : W} :
    ∀ {s t : W} (R : H.Walk s t), a ∉ R.support →
      (H.subdivideEdge s(a, b)).Walk (Sum.inl s) (Sum.inl t)
  | _, _, .nil, _ => .nil
  | x, _, @Walk.cons _ _ _ z _ hxz r, haR =>
    have hxa : x ≠ a := fun h ↦ haR (h ▸ Walk.start_mem_support _)
    have hr : a ∉ r.support := fun h ↦ haR (Walk.support_cons hxz r ▸ List.mem_cons_of_mem _ h)
    have hza : z ≠ a := fun h ↦ hr (h ▸ Walk.start_mem_support _)
    have hne : s(x, z) ≠ s(a, b) := fun h ↦
      (Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left a b)).elim hxa.symm hza.symm
    Walk.cons ((subdivideEdge_adj_inl_inl H _ x z).mpr ⟨hxz, hne⟩) (liftWalkAvoid r hr)

private lemma liftWalkAvoid_support {W : Type*} {H : SimpleGraph W} {a b : W} :
    ∀ {s t : W} (R : H.Walk s t) (haR : a ∉ R.support),
      (liftWalkAvoid (b := b) R haR).support = R.support.map Sum.inl
  | _, _, .nil, _ => rfl
  | _, _, .cons _ r, haR => by simp [liftWalkAvoid, liftWalkAvoid_support r]

private lemma subdivideEdgeIter_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u₀ v₀ : V} (huv₀ : G.Adj u₀ v₀) :
    ∀ k : ℕ,
      (subdivideEdgeIter G u₀ v₀ k).Connected ∧
      (subdivideEdgeIter G u₀ v₀ k).Adj (embedSubdivideIter u₀ k) (subdivideTip v₀ k) ∧
      (∀ x : V, (subdivideEdgeIter G u₀ v₀ k).degree (embedSubdivideIter x k) = G.degree x) ∧
      (∀ x y : V, s(x, y) ≠ s(u₀, v₀) →
        ((subdivideEdgeIter G u₀ v₀ k).Adj (embedSubdivideIter x k) (embedSubdivideIter y k) ↔
          G.Adj x y)) ∧
      ∃ Q : (subdivideEdgeIter G u₀ v₀ k).Walk (subdivideTip v₀ k) (embedSubdivideIter v₀ k),
        Q.IsPath ∧ embedSubdivideIter u₀ k ∉ Q.support ∧
        (∀ z ∈ Q.support, z ≠ embedSubdivideIter v₀ k →
          (subdivideEdgeIter G u₀ v₀ k).degree z = 2) ∧
        (∀ z ∈ Q.support, z ≠ embedSubdivideIter v₀ k → ∀ x : V, z ≠ embedSubdivideIter x k) ∧
        (∀ z : SubdivideIterVertex V k, z ∈ Q.support ∨ ∃ x : V, z = embedSubdivideIter x k)
  | 0 => ⟨hG, huv₀, fun _ ↦ rfl, fun _ _ _ ↦ Iff.rfl, Walk.nil, Walk.IsPath.nil,
      by change u₀ ∉ [v₀]; simpa using huv₀.ne,
      fun _ hz hne ↦ absurd (List.mem_singleton.mp hz) hne,
      fun _ hz hne ↦ absurd (List.mem_singleton.mp hz) hne, fun z ↦ Or.inr ⟨z, rfl⟩⟩
  | k + 1 => by
    obtain ⟨hconn_k, hadj_k, hdeg_k, he_k, Q, hQ_path, huQ, hQ_deg, hQ_not, hcov_k⟩ :=
      subdivideEdgeIter_props hG huv₀ k
    let _ : DecidableRel ((subdivideEdgeIter G u₀ v₀ k).subdivideEdge
        s(embedSubdivideIter u₀ k, subdivideTip v₀ k)).Adj :=
      instDecidableRelSubdivideEdgeIterAdj G u₀ v₀ (k + 1)
    have hstep := (subdivideEdge_adj_inr_inl (subdivideEdgeIter G u₀ v₀ k)
      s(embedSubdivideIter u₀ k, subdivideTip v₀ k) () (subdivideTip v₀ k)).mpr
      (Sym2.mem_mk_right _ _)
    let Q' := liftWalkAvoid (b := subdivideTip v₀ k) Q huQ
    let Q₁ := Walk.cons hstep Q'
    have hQ'_supp : Q'.support = Q.support.map Sum.inl := liftWalkAvoid_support Q huQ
    have hQ₁_path : Q₁.IsPath :=
      (Walk.IsPath.mk' (hQ'_supp ▸ hQ_path.support_nodup.map Sum.inl_injective)).cons
        fun hmem ↦ by
          simp only [hQ'_supp, List.mem_map] at hmem; exact Sum.inl_ne_inr hmem.choose_spec.2
    have hQ₁_supp : ∀ w : SubdivideIterVertex V k ⊕ Unit,
        w ∈ Q₁.support ↔ w = Sum.inr () ∨ ∃ u ∈ Q.support, Sum.inl u = w :=
      fun w ↦ by simp only [Q₁, Walk.support_cons, hQ'_supp, List.mem_cons, List.mem_map]
    refine ⟨connected_subdivideEdge hconn_k hadj_k,
      (subdivideEdge_adj_inl_inr _ _ _ ()).mpr (Sym2.mem_mk_left _ _),
      fun x ↦ (degree_subdivideEdge_inl hadj_k _).trans (hdeg_k x), fun x y hne ↦ ?_,
      Q₁, hQ₁_path, fun h ↦ ((hQ₁_supp _).mp h).elim Sum.inl_ne_inr
        fun ⟨_, hwQ, hweq⟩ ↦ huQ (Sum.inl.inj hweq ▸ hwQ),
      fun z hz hzv ↦ ?_, fun z hz hzv x ↦ ?_, fun z ↦ ?_⟩
    · simp only [subdivideEdgeIter_succ, embedSubdivideIter_succ,
        subdivideEdge_adj_inl_inl, he_k x y hne]
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ ?_⟩⟩
      cases k with
      | zero => exact hne h'
      | succ k' => rcases Sym2.mem_iff.mp (h' ▸ Sym2.mem_mk_right (embedSubdivideIter u₀ (k' + 1))
          (subdivideTip v₀ (k' + 1))) with hc | hc <;> exact Sum.inl_ne_inr hc.symm
    · rcases (hQ₁_supp z).mp hz with rfl | ⟨w, hwQ, rfl⟩ <;>
        [exact degree_subdivideEdge_inr hadj_k; exact (degree_subdivideEdge_inl hadj_k w).trans
          (hQ_deg w hwQ fun h ↦ hzv (congrArg Sum.inl h))]
    · rcases (hQ₁_supp z).mp hz with rfl | ⟨w, hwQ, rfl⟩ <;>
        [exact Sum.inl_ne_inr.symm;
          exact fun h ↦ hQ_not w hwQ (fun h' ↦ hzv (congrArg Sum.inl h')) x (Sum.inl.inj h)]
    · cases z with
      | inr p => cases p; exact Or.inl ((hQ₁_supp _).mpr (Or.inl rfl))
      | inl w => exact ((hcov_k w).elim (fun h ↦ Or.inl ((hQ₁_supp _).mpr (Or.inr ⟨w, h, rfl⟩)))
                 fun ⟨x, hx⟩ ↦ Or.inr ⟨x, congrArg Sum.inl hx⟩)

private lemma subdivideEdgeIter_ray_witness {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u₀ v₀ w₁₀ w₂₀ : V}
    (huv₀ : G.Adj u₀ v₀) (hw₁u : w₁₀ ≠ u₀) (hw₁v : w₁₀ ≠ v₀) (hw₂u : w₂₀ ≠ u₀) (hw₂v : w₂₀ ≠ v₀)
    (hcov0 : ∀ x : V, x = u₀ ∨ x = v₀ ∨ x = w₁₀ ∨ x = w₂₀) (k : ℕ) :
    (subdivideEdgeIter G u₀ v₀ k).Connected ∧
    (∀ x : V, (subdivideEdgeIter G u₀ v₀ k).degree (embedSubdivideIter x k) = G.degree x) ∧
    (∀ x y : V, s(x, y) ≠ s(u₀, v₀) →
      ((subdivideEdgeIter G u₀ v₀ k).Adj (embedSubdivideIter x k) (embedSubdivideIter y k) ↔
        G.Adj x y)) ∧
    ∃ P : (subdivideEdgeIter G u₀ v₀ k).Walk
        (embedSubdivideIter u₀ k) (embedSubdivideIter v₀ k),
      P.IsPath ∧ 1 ≤ P.length ∧ embedSubdivideIter w₁₀ k ∉ P.support ∧
      embedSubdivideIter w₂₀ k ∉ P.support ∧
      (∀ u ∈ P.support, u ≠ embedSubdivideIter u₀ k → u ≠ embedSubdivideIter v₀ k →
        (subdivideEdgeIter G u₀ v₀ k).degree u = 2) ∧
      (∀ u : SubdivideIterVertex V k,
        u = embedSubdivideIter w₁₀ k ∨ u = embedSubdivideIter w₂₀ k ∨ u ∈ P.support) := by
  obtain ⟨hconn, hadj, hdeg, he, Q, hQ_path, huQ, hQ_deg, hQ_not, hcov⟩ :=
    subdivideEdgeIter_props hG huv₀ k
  have hinj := embedSubdivideIter_injective (V := V) k
  let P : (subdivideEdgeIter G u₀ v₀ k).Walk
      (embedSubdivideIter u₀ k) (embedSubdivideIter v₀ k) := Walk.cons hadj Q
  have hP_supp : P.support = embedSubdivideIter u₀ k :: Q.support := Walk.support_cons hadj Q
  have hnotin : ∀ {w : V}, w ≠ u₀ → w ≠ v₀ → embedSubdivideIter w k ∉ P.support :=
    fun {w} hwu hwv hmem ↦ by
      rw [hP_supp, List.mem_cons] at hmem; rcases hmem with h | hQ <;> [exact hwu (hinj h);
        exact if hy : embedSubdivideIter w k = embedSubdivideIter v₀ k then hwv (hinj hy)
          else hQ_not _ hQ hy w rfl]
  refine ⟨hconn, hdeg, he, P, hQ_path.cons huQ, by rw [Walk.length_cons]; omega,
    hnotin hw₁u hw₁v, hnotin hw₂u hw₂v,
    fun u hu huv huy ↦ hQ_deg u ((List.mem_cons.mp (hP_supp ▸ hu)).resolve_left huv) huy,
    fun u ↦ ?_⟩
  rcases hcov u with huQ | ⟨x, rfl⟩
  · exact Or.inr (Or.inr (hP_supp ▸ List.mem_cons_of_mem _ huQ))
  · rcases hcov0 x with rfl | rfl | rfl | rfl <;> simp [hP_supp, Q.end_mem_support]

/-- Canonical `k`-fold subdivision of one ray edge `{none, some 0}` of `SimpleGraph.clawGraph 3`.
-/
@[expose] def subdivideRayClaw (k : ℕ) : SimpleGraph (SubdivideIterVertex (Option (Fin 3)) k) :=
  subdivideEdgeIter (clawGraph 3) none (some 0) k

/-- Definitional expansion of `subdivideRayClaw`. -/
theorem subdivideRayClaw_def (k : ℕ) :
    subdivideRayClaw k = subdivideEdgeIter (clawGraph 3) none (some 0) k := rfl

/-- `DecidableRel` instance for `(subdivideRayClaw k).Adj`. -/
instance instDecidableRelSubdivideRayClawAdj (k : ℕ) : DecidableRel (subdivideRayClaw k).Adj :=
  instDecidableRelSubdivideEdgeIterAdj (clawGraph 3) none (some 0) k

/-- Lemma `claw-lem` instantiated on the canonical iterated subdivision `subdivideRayClaw k`. -/
theorem subdivideRayClaw_exists_seq (k : ℕ)
    {L : SubdivideIterVertex (Option (Fin 3)) k → Finset α}
    (hplus : IsPlusList (subdivideRayClaw k) L 1)
    {a b : (subdivideRayClaw k).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (subdivideRayClaw k) L a)
    (hub : IsColoringUnfrozen (subdivideRayClaw k) L b) :
    ∃ seq : List ((subdivideRayClaw k).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤
        (3 * Fintype.card (SubdivideIterVertex (Option (Fin 3)) k) ^ 2 +
          9 * Fintype.card (SubdivideIterVertex (Option (Fin 3)) k)) / 2 + 35 := by
  classical
  obtain ⟨hconn, hdeg, he, P, hP_path, hP_len, hw₁P, hw₂P, hP_deg, hcov⟩ :=
    subdivideEdgeIter_ray_witness (u₀ := none) (v₀ := some 0) (w₁₀ := some 1) (w₂₀ := some 2)
      (isTree_clawGraph 3).connected
      (by simp [clawGraph_adj] : (clawGraph 3).Adj none (some 0)) (by decide) (by decide)
      (by decide) (by decide)
      (fun x ↦ by cases x with | none => exact Or.inl rfl | some i => fin_cases i <;> simp) k
  exact claw_subdiv_exists_seq hconn hplus ((hdeg none).trans (degree_clawGraph_none 3))
    ((hdeg (some 1)).trans (degree_clawGraph_some 3 1))
    ((hdeg (some 2)).trans (degree_clawGraph_some 3 2))
    ((he none (some 1) (by decide)).mpr (by simp [clawGraph_adj]))
    ((he none (some 2) (by decide)).mpr (by simp [clawGraph_adj]))
    (fun h ↦ absurd (embedSubdivideIter_injective k h) (by decide))
    P hP_path hP_len ((hdeg (some 0)).trans (degree_clawGraph_some 3 0))
    hw₁P hw₂P hP_deg hcov ha hb hua hub

/-- Equivalence form of `subdivideRayClaw_exists_seq`. -/
theorem subdivideRayClaw_equiv (k : ℕ) {L : SubdivideIterVertex (Option (Fin 3)) k → Finset α}
    (hplus : IsPlusList (subdivideRayClaw k) L 1)
    {a b : (subdivideRayClaw k).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (subdivideRayClaw k) L a)
    (hub : IsColoringUnfrozen (subdivideRayClaw k) L b) :
    ListRecoloringEquiv (subdivideRayClaw k) L a b :=
  (subdivideRayClaw_exists_seq k hplus ha hb hua hub).elim fun _ h ↦ h.1.equiv

/-- Canonical `k`-fold subdivision of the pendent edge `s(2, 3)` of `SimpleGraph.pawGraph`. -/
@[expose] def subdividePendentPaw (k : ℕ) : SimpleGraph (SubdivideIterVertex (Fin 4) k) :=
  subdivideEdgeIter pawGraph 2 3 k

/-- Definitional expansion of `subdividePendentPaw`. -/
theorem subdividePendentPaw_def (k : ℕ) :
    subdividePendentPaw k = subdivideEdgeIter pawGraph 2 3 k := rfl

/-- `DecidableRel` instance for `(subdividePendentPaw k).Adj`. -/
instance instDecidableRelSubdividePendentPawAdj (k : ℕ) :
    DecidableRel (subdividePendentPaw k).Adj :=
  instDecidableRelSubdivideEdgeIterAdj pawGraph 2 3 k

/-- Lemma `paw-lem` instantiated on the canonical iterated subdivision `subdividePendentPaw k`. -/
theorem subdividePendentPaw_exists_seq (k : ℕ) {L : SubdivideIterVertex (Fin 4) k → Finset α}
    (hplus : IsPlusList (subdividePendentPaw k) L 1)
    {a b : (subdividePendentPaw k).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (subdividePendentPaw k) L a)
    (hub : IsColoringUnfrozen (subdividePendentPaw k) L b) :
    ∃ seq : List ((subdividePendentPaw k).Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤
        (3 * Fintype.card (SubdivideIterVertex (Fin 4) k) ^ 2 +
          9 * Fintype.card (SubdivideIterVertex (Fin 4) k)) / 2 + 35 := by
  classical
  have hpaw_conn : pawGraph.Connected := connected_of_four_star (v := (2 : Fin 4))
    (by simp : pawGraph.Adj 2 0) (by simp : pawGraph.Adj 2 1) (by simp : pawGraph.Adj 2 3)
    fun x ↦ by fin_cases x <;> simp
  have hdeg_p : ∀ x : Fin 4, pawGraph.degree x =
      (match x with | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 1) := fun x ↦ by
    have hnp : pawGraph.neighborFinset x = match x with
        | 0 => {1, 2} | 1 => {0, 2} | 2 => {0, 1, 3} | 3 => {2} := by
      fin_cases x <;> ext z <;> fin_cases z <;> simp [mem_neighborFinset]
    rw [← pawGraph.card_neighborFinset_eq_degree, hnp]; fin_cases x <;> decide
  obtain ⟨hconn, hdeg, he, P, hP_path, hP_len, hw₁P, hw₂P, hP_deg, hcov⟩ :=
    subdivideEdgeIter_ray_witness (u₀ := (2 : Fin 4)) (v₀ := 3) (w₁₀ := 0) (w₂₀ := 1)
      hpaw_conn (by simp : pawGraph.Adj 2 3)
      (by decide) (by decide) (by decide) (by decide) (fun x ↦ by fin_cases x <;> simp) k
  exact paw_subdiv_exists_seq hconn hplus ((hdeg 2).trans (hdeg_p 2))
    ((he 2 0 (by decide)).mpr (by simp)) ((he 2 1 (by decide)).mpr (by simp))
    ((he 0 1 (by decide)).mpr (by simp)) ((hdeg 0).trans (hdeg_p 0)) ((hdeg 1).trans (hdeg_p 1))
    P hP_path hP_len ((hdeg 3).trans (hdeg_p 3)) hw₁P hw₂P hP_deg hcov ha hb hua hub

/-- Equivalence form of `subdividePendentPaw_exists_seq`. -/
theorem subdividePendentPaw_equiv (k : ℕ) {L : SubdivideIterVertex (Fin 4) k → Finset α}
    (hplus : IsPlusList (subdividePendentPaw k) L 1)
    {a b : (subdividePendentPaw k).Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen (subdividePendentPaw k) L a)
    (hub : IsColoringUnfrozen (subdividePendentPaw k) L b) :
    ListRecoloringEquiv (subdividePendentPaw k) L a b :=
  (subdividePendentPaw_exists_seq k hplus ha hb hua hub).elim fun _ h ↦ h.1.equiv

end IteratedSubdivision

end Papers.arxiv_2505_08020
