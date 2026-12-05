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

public import Papers.arxiv_2505_08020.P3AndCliques

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Two-Connected Non-Identical List Colouring Reconfiguration (`2connected-lem`)

Formalizes Lemma `2connected-lem` from Section 4.1 of `arXiv:2505.08020`, with both
list-recolouring equivalence (`ListRecoloringEquiv`) and explicit quadratic sequence-length
bounds (`seq.length - 1 ≤ 3 * |V|^2 + 2 * |V| + 30`), under standard Lean axioms only.

## Main declarations

- `twoConnected_nonId_of_not_mem_exists_seq`, `twoConnected_nonId_exists_seq`,
  `twoConnected_nonId_equiv`: Lemma `2connected-lem` when `G.Adj v w`, `¬ L v ⊆ L w`, and `G - v`
  is connected.

## Source correspondence

Corresponds to `arXiv:2505.08020` (`arXiv-version.tex`):
- Lemma `\label{2connected-lem}` (lines 1171-1219): `twoConnected_nonId_of_not_mem_exists_seq`,
  `twoConnected_nonId_exists_seq`, `twoConnected_nonId_equiv`.

## Formalization Notes

None (the index `i ∈ {1, 2}` on line 1212 of the TeX source is a minor typographical slip for
`i ∈ {0, 1}`; the intended objects `β₀', β₁'` are clear from line 1213).
-/

public section

namespace Papers.arxiv_2505_08020

open SimpleGraph Finset

section SharedHelpers

variable {V W α : Type*}

private lemma append_length_sub_one {X : Type*} {s₁ s₂ : List X}
    (h₁ : s₁ ≠ []) (h₂ : s₂ ≠ []) :
    (s₁ ++ s₂.tail).length - 1 = (s₁.length - 1) + (s₂.length - 1) := by
  have hp₁ : 0 < s₁.length := List.length_pos_of_ne_nil h₁
  have hp₂ : 0 < s₂.length := List.length_pos_of_ne_nil h₂
  simp only [List.length_append, List.length_tail]
  omega

private lemma exists_mem_notMem_finset {S T : Finset α} (h : T.card < S.card) :
    ∃ x ∈ S, x ∉ T := by
  classical
  by_contra hno
  push Not at hno
  exact absurd (Finset.card_le_card (Finset.subset_iff.mpr hno)) (by omega)

private lemma recolor_step_from_unfrozen {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V)
    (hu : IsVertexUnfrozen G L a u) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u ≠ a u ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length = 2 := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  let c := a.recolorVertex u col hcolnbr
  exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hcolnbr hcolL,
    by simpa [c] using hcolne, fun z hz ↦ a.recolorVertex_of_ne u col hcolnbr hz, rfl⟩

private lemma recolor_step_to_target {G : SimpleGraph V}
    {L : V → Finset α} {a : G.Coloring α} (ha : a.RespectsList L) (u : V) (col : α)
    (hcolL : col ∈ L u) (hnbr : ∀ z : V, G.Adj u z → a z ≠ col) :
    ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
      IsListRecoloringSeqFrom L a c seq ∧
      c u = col ∧
      (∀ z : V, z ≠ u → c z = a z) ∧
      seq.length - 1 ≤ 1 := by
  classical
  by_cases hau : a u = col
  · exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, hau, fun _ _ ↦ rfl, by simp⟩
  · let c := a.recolorVertex u col hnbr
    exact ⟨c, [a, c], IsListRecoloringSeqFrom.of_recolorVertex ha u col hnbr hcolL,
      by simp [c], fun z hz ↦ a.recolorVertex_of_ne u col hnbr hz, by simp⟩

private lemma isVertexUnfrozen_of_recolor_self {G : SimpleGraph V} {L : V → Finset α}
    {a c : G.Coloring α} (ha : a.RespectsList L) {u : V}
    (hne : c u ≠ a u) (heq : ∀ z : V, z ≠ u → c z = a z) :
    IsVertexUnfrozen G L c u :=
  ⟨a u, ha u, hne.symm, fun z huz ↦ by
    rw [heq z huz.ne.symm]
    exact a.valid huz.symm⟩

private lemma isVertexUnfrozen_of_neighbor_notMem_list [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} {v u : V} (hv1 : IsPlusListAt G L 1 v)
    (hvu : G.Adj v u) {a : G.Coloring α} (hnot : a u ∉ L v) :
    IsVertexUnfrozen G L a v := by
  classical
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
  have hdeg_pos : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, hu_mem⟩
  let used := insert (a v) (((G.neighborFinset v).erase u).image a)
  have hused : used.card ≤ G.degree v := by
    calc used.card ≤ (((G.neighborFinset v).erase u).image a).card + 1 := Finset.card_insert_le _ _
      _ ≤ ((G.neighborFinset v).erase u).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = (G.degree v - 1) + 1 := by
        rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree]
      _ = G.degree v := Nat.sub_add_cancel hdeg_pos
  have hLv : G.degree v + 1 ≤ (L v).card := hv1
  obtain ⟨c, hcL, hcnot⟩ := exists_mem_notMem_finset (S := L v) (T := used) (by omega)
  refine ⟨c, hcL, fun h ↦ hcnot (h ▸ Finset.mem_insert_self _ _), fun z hvz hcz ↦ ?_⟩
  by_cases hzu : z = u
  · exact hnot (hzu ▸ hcz ▸ hcL)
  · exact hcnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨z, Finset.mem_erase.mpr ⟨hzu, (G.mem_neighborFinset v z).mpr hvz⟩, hcz⟩))

private lemma isPlusList_listRestrict [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {L : V → Finset α} (hplus : IsPlusList G L 1) (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] :
    IsPlusList (G.induce U) (listRestrict G L a U) 1 :=
  fun v ↦ isPlusListAt_listRestrict a U (hplus v.1)

private lemma degree_eq_induce_add_outside [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj] [DecidablePred (· ∈ U)]
    (v : U) :
    G.degree v.1 =
      (G.induce U).degree v + ((G.neighborFinset v.1).filter (· ∉ U)).card := by
  classical
  rw [← G.card_neighborFinset_eq_degree, ← (G.induce U).card_neighborFinset_eq_degree]
  have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v.1) (· ∈ U)
  have hin : ((G.neighborFinset v.1).filter (· ∈ U)).card =
      ((G.induce U).neighborFinset v).card := by
    refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro x hx
      rw [mem_neighborFinset]
      exact (G.mem_neighborFinset v.1 x).mp (Finset.mem_filter.mp hx).1
    · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
    · intro ⟨x, hxU⟩ hx
      refine ⟨x, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 x).mpr ?_, hxU⟩, rfl⟩
      exact (mem_neighborFinset (G.induce U) v ⟨x, hxU⟩).mp hx
  omega

private lemma isPlusListAt_listRestrict_plusTwo_of_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj]
    {v : U} (hv1 : IsPlusListAt G L 1 v.1)
    {u : V} (hvu : G.Adj v.1 u) (huU : u ∉ U) (hnot : a u ∉ L v.1) :
    IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v := by
  classical
  rw [isPlusListAt_iff] at hv1 ⊢
  let out := (G.neighborFinset v.1).filter (· ∉ U)
  have hu_out : u ∈ out := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 u).mpr hvu, huU⟩
  have hout_pos : 1 ≤ out.card := Finset.card_pos.mpr ⟨u, hu_out⟩
  have hdeg := degree_eq_induce_add_outside (G := G) U v
  have hsub : L v.1 \ (out.erase u).image a ⊆ listRestrict G L a U v := by
    intro c hc
    obtain ⟨hcL, hcnot⟩ := Finset.mem_sdiff.mp hc
    rw [mem_listRestrict_iff]
    refine ⟨hcL, fun z hvz hzU hcz ↦ ?_⟩
    by_cases hzu : z = u
    · exact hnot (hzu ▸ hcz ▸ hcL)
    · exact hcnot (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
        ⟨hzu, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 z).mpr hvz, hzU⟩⟩, hcz⟩)
  have hcard1 : (L v.1).card - ((out.erase u).image a).card ≤
      (L v.1 \ (out.erase u).image a).card := Finset.le_card_sdiff _ _
  have hcard2 : ((out.erase u).image a).card ≤ out.card - 1 := by
    calc ((out.erase u).image a).card ≤ (out.erase u).card := Finset.card_image_le
      _ = out.card - 1 := Finset.card_erase_of_mem hu_out
  have hcard3 : (L v.1 \ (out.erase u).image a).card ≤ (listRestrict G L a U v).card :=
    Finset.card_le_card hsub
  have hout_eq : out.card = ((G.neighborFinset v.1).filter (· ∉ U)).card := rfl
  omega

private lemma isPlusListAt_listRestrict_plusTwo_of_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α} (a : G.Coloring α)
    (U : Set V) [Fintype U] [DecidableRel (G.induce U).Adj]
    {v : U} (hv1 : IsPlusListAt G L 1 v.1)
    {u₁ u₂ : V} (hne : u₁ ≠ u₂) (hvu₁ : G.Adj v.1 u₁) (hvu₂ : G.Adj v.1 u₂)
    (hu₁U : u₁ ∉ U) (hu₂U : u₂ ∉ U) (heq : a u₁ = a u₂) :
    IsPlusListAt (G.induce U) (listRestrict G L a U) 2 v := by
  classical
  rw [isPlusListAt_iff] at hv1 ⊢
  let out := (G.neighborFinset v.1).filter (· ∉ U)
  have hu₁_out : u₁ ∈ out := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 u₁).mpr hvu₁, hu₁U⟩
  have hu₂_out : u₂ ∈ out := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 u₂).mpr hvu₂, hu₂U⟩
  have hout_pos : 1 ≤ out.card := Finset.card_pos.mpr ⟨u₁, hu₁_out⟩
  have hdeg := degree_eq_induce_add_outside (G := G) U v
  have hsub : L v.1 \ (out.erase u₁).image a ⊆ listRestrict G L a U v := by
    intro c hc
    obtain ⟨hcL, hcnot⟩ := Finset.mem_sdiff.mp hc
    rw [mem_listRestrict_iff]
    refine ⟨hcL, fun z hvz hzU hcz ↦ ?_⟩
    by_cases hzu : z = u₁
    · exact hcnot (Finset.mem_image.mpr ⟨u₂, Finset.mem_erase.mpr ⟨hne.symm, hu₂_out⟩,
        heq.symm.trans (hzu ▸ hcz)⟩)
    · exact hcnot (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
        ⟨hzu, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v.1 z).mpr hvz, hzU⟩⟩, hcz⟩)
  have hcard1 : (L v.1).card - ((out.erase u₁).image a).card ≤
      (L v.1 \ (out.erase u₁).image a).card := Finset.le_card_sdiff _ _
  have hcard2 : ((out.erase u₁).image a).card ≤ out.card - 1 := by
    calc ((out.erase u₁).image a).card ≤ (out.erase u₁).card := Finset.card_image_le
      _ = out.card - 1 := Finset.card_erase_of_mem hu₁_out
  have hcard3 : (L v.1 \ (out.erase u₁).image a).card ≤ (listRestrict G L a U v).card :=
    Finset.card_le_card hsub
  have hout_eq : out.card = ((G.neighborFinset v.1).filter (· ∉ U)).card := rfl
  omega

private def isoColoring {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : H.Coloring α) : G.Coloring α :=
  Coloring.mk (fun x ↦ c (e x)) fun {_ _} hxy ↦ c.valid (e.map_adj_iff.mpr hxy)

private lemma isoColoring_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : H.Coloring α) (x : V) : isoColoring e c x = c (e x) := rfl

private lemma isoColoring_symm_self {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : H.Coloring α) : isoColoring e.symm (isoColoring e c) = c := by
  ext y; simp [isoColoring_apply]

private lemma isoColoring_respectsList {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {c : H.Coloring α} (hc : c.RespectsList L) :
    (isoColoring e c).RespectsList (fun x ↦ L (e x)) :=
  fun x ↦ hc (e x)

private lemma isoColoring_isVertexUnfrozen {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {c : H.Coloring α} {y : W} (hu : IsVertexUnfrozen H L c y) :
    IsVertexUnfrozen G (fun x ↦ L (e x)) (isoColoring e c) (e.symm y) := by
  obtain ⟨col, hcolL, hcolne, hcolnbr⟩ := hu
  refine ⟨col, by simpa using hcolL, by simpa [isoColoring_apply] using hcolne, fun u hu_adj ↦ ?_⟩
  have hadj : H.Adj y (e u) := by
    have := e.map_adj_iff.mpr hu_adj
    simpa using this
  exact hcolnbr (e u) hadj

private lemma isoColoring_isPlusList [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H)
    {L : W → Finset α} {t : ℕ} (hplus : IsPlusList H L t) :
    IsPlusList G (fun x ↦ L (e x)) t := by
  intro x
  rw [isPlusListAt_iff]
  have hdeg : G.degree x = H.degree (e x) := (e.degree_eq x).symm
  have hx := hplus (e x)
  rw [isPlusListAt_iff] at hx
  omega

private lemma seq_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {L : W → Finset α} {a b : H.Coloring α} {seq : List (G.Coloring α)}
    (hseq : IsListRecoloringSeqFrom (fun x ↦ L (e x))
      (isoColoring e a) (isoColoring e b) seq) :
    IsListRecoloringSeqFrom L a b (seq.map (isoColoring e.symm)) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun d hd ↦ ?_⟩
  · rw [isRecoloringSeq_iff, List.isChain_map]
    exact hseq.1.1.imp fun c₁ c₂ ⟨v, hv⟩ ↦ ⟨e v, fun y hy ↦ by
      have hne : e.symm y ≠ v := fun h ↦ hy (by simpa using congrArg e h)
      exact hv (e.symm y) hne⟩
  · rw [List.head?_map, hseq.1.2.1]; exact congrArg some (isoColoring_symm_self e a)
  · rw [List.getLast?_map, hseq.1.2.2]; exact congrArg some (isoColoring_symm_self e b)
  · obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.mp hd
    intro y
    have hy := hseq.2 c hc_mem (e.symm y)
    simpa [isoColoring_apply] using hy

private noncomputable def fin3EquivOfTriple {U : Set V} {x y z : V}
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z) : Fin 3 ≃ U := by
  classical
  refine
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => ⟨x, hx⟩
        | ⟨1, _⟩ => ⟨y, hy⟩
        | ⟨2, _⟩ => ⟨z, hz⟩
      invFun := fun u ↦ if u.1 = x then 0 else if u.1 = y then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hxy.symm, hxz.symm, hyz.symm]
      right_inv := fun ⟨u, hu⟩ ↦ by
        rcases hcover u hu with rfl | rfl | rfl
        · simp
        · simp [hxy.symm]
        · simp [hxz.symm, hyz.symm] }

private lemma p3_induce_exists_seq {G : SimpleGraph V}
    {U : Set V} [Fintype U] [DecidableRel (G.induce U).Adj]
    {x y z : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hne_xz : x ≠ z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z)
    {L' : U → Finset α} (hplus : IsPlusList (G.induce U) L' 1)
    {a b : (G.induce U).Coloring α} (ha : a.RespectsList L') (hb : b.RespectsList L')
    (hua : IsColoringUnfrozen (G.induce U) L' a)
    (hub : IsColoringUnfrozen (G.induce U) L' b) :
    ∃ seq : List ((G.induce U).Coloring α),
      IsListRecoloringSeqFrom L' a b seq ∧ seq.length - 1 ≤ 12 := by
  classical
  let f := fin3EquivOfTriple hx hy hz hxy.ne hyz.ne hne_xz hcover
  let e : pathGraph 3 ≃g G.induce U :=
    { toEquiv := f
      map_rel_iff' := by
        intro i j
        have hzx : ¬ G.Adj z x := fun h ↦ hxz h.symm
        fin_cases i <;> fin_cases j <;>
          simp [f, fin3EquivOfTriple, pathGraph_adj, hxy, hxy.symm, hyz, hyz.symm, hxz, hzx] }
  have hplus' : IsPlusList (pathGraph 3) (fun i ↦ L' (e i)) 1 :=
    isoColoring_isPlusList e hplus
  obtain ⟨u₁, hu₁⟩ := hua
  obtain ⟨u₂, hu₂⟩ := hub
  obtain ⟨seq, hseq, hlen⟩ := pathGraph_three_exists_seq hplus'
    (isoColoring_respectsList e ha) (isoColoring_respectsList e hb)
    ⟨e.symm u₁, isoColoring_isVertexUnfrozen e hu₁⟩
    ⟨e.symm u₂, isoColoring_isVertexUnfrozen e hu₂⟩
  exact ⟨seq.map (isoColoring e.symm), seq_of_iso e hseq, by simpa using hlen⟩

private lemma k3_induce_exists_seq_of_card_gt {G : SimpleGraph V}
    {U : Set V} [Fintype U] [DecidableRel (G.induce U).Adj]
    {x y z : V} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z)
    (hcover : ∀ u : V, u ∈ U → u = x ∨ u = y ∨ u = z)
    {L' : U → Finset α} (hplus : IsPlusList (G.induce U) L' 1)
    {c : α} {u₁ u₂ : U} (hc1 : c ∈ L' u₁) (hc2 : c ∉ L' u₂)
    {a b : (G.induce U).Coloring α} (ha : a.RespectsList L') (hb : b.RespectsList L') :
    ∃ seq : List ((G.induce U).Coloring α),
      IsListRecoloringSeqFrom L' a b seq ∧ seq.length - 1 ≤ 6 := by
  classical
  let f := fin3EquivOfTriple hx hy hz hxy.ne hyz.ne hxz.ne hcover
  let e : (⊤ : SimpleGraph (Fin 3)) ≃g G.induce U :=
    { toEquiv := f
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [f, fin3EquivOfTriple, hxy, hxy.symm, hyz, hyz.symm, hxz, hxz.symm] }
  have hplus' : IsPlusList (⊤ : SimpleGraph (Fin 3)) (fun i ↦ L' (e i)) 1 :=
    isoColoring_isPlusList e hplus
  have hL2 : 3 ≤ (L' u₂).card := by
    have h2 := hplus' (e.symm u₂)
    rw [isPlusListAt_iff] at h2
    have hdeg : (⊤ : SimpleGraph (Fin 3)).degree (e.symm u₂) = 2 := by
      have := (⊤ : SimpleGraph (Fin 3)).degree_eq_card_sub_one (e.symm u₂)
      simpa using this
    simpa [hdeg] using h2
  have hunion' : 3 < (Finset.univ.biUnion (fun i : Fin 3 ↦ L' (e i))).card := by
    have hsub : insert c (L' u₂) ⊆ Finset.univ.biUnion (fun i : Fin 3 ↦ L' (e i)) := by
      refine Finset.insert_subset ?_ ?_
      · exact Finset.mem_biUnion.mpr ⟨e.symm u₁, Finset.mem_univ _, by simpa using hc1⟩
      · intro d hd
        exact Finset.mem_biUnion.mpr ⟨e.symm u₂, Finset.mem_univ _, by simpa using hd⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hc2] at hle
    omega
  obtain ⟨seq, hseq, hlen⟩ := clique_exists_seq_of_union_card_gt
    (by simp) hplus' (by simpa using hunion')
    (isoColoring_respectsList e ha) (isoColoring_respectsList e hb)
  exact ⟨seq.map (isoColoring e.symm), seq_of_iso e hseq, by simpa using hlen⟩

end SharedHelpers

section TwoConnectedLemma

variable {V α : Type*}

private lemma shortest_walk_length_add_degree_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {z v : V} (P : G.Walk z v) (hP : P.length = G.dist z v) :
    P.length + G.degree v ≤ Fintype.card V := by
  classical
  have hpath := P.isPath_of_length_eq_dist hP
  cases hrev : P.reverse with
  | nil =>
    have hlen : P.length = 0 := by
      have := congrArg Walk.length hrev
      rw [Walk.length_reverse, Walk.length_nil] at this
      exact this
    have hdeg : G.degree z ≤ Fintype.card V := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _
    omega
  | @cons _ u _ hvu Q =>
    have hrev_len : 1 + Q.length = G.dist v z := by
      have := congrArg Walk.length hrev
      rw [Walk.length_reverse, Walk.length_cons, hP, G.dist_comm] at this
      omega
    have hdisj : Disjoint P.support.toFinset ((G.neighborFinset v).erase u) := by
      rw [Finset.disjoint_left]
      intro x hxP hxN
      obtain ⟨hxu, hxadj⟩ := Finset.mem_erase.mp hxN
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hxadj
      have hxrev : x ∈ P.reverse.support := by
        simpa [Walk.support_reverse] using List.mem_toFinset.mp hxP
      rw [hrev, Walk.support_cons, List.mem_cons] at hxrev
      have hxQ : x ∈ Q.support := hxrev.resolve_left hvx.ne.symm
      have hsplit : (Q.takeUntil x hxQ).length + (Q.dropUntil x hxQ).length = Q.length := by
        have happ := Q.take_spec hxQ
        have hlen := congrArg Walk.length happ
        rwa [Walk.length_append] at hlen
      have hpos : 1 ≤ (Q.takeUntil x hxQ).length := by
        by_contra h0
        have hlen0 : (Q.takeUntil x hxQ).length = 0 := by omega
        exact hxu (Walk.eq_of_length_eq_zero hlen0).symm
      have hshort : G.dist v z ≤ (Walk.cons hvx (Q.dropUntil x hxQ)).length :=
        G.dist_le _
      rw [Walk.length_cons] at hshort
      omega
    have hsum : P.support.toFinset.card + ((G.neighborFinset v).erase u).card ≤
        Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hcardP : P.support.toFinset.card = P.length + 1 := by
      rw [List.toFinset_card_of_nodup hpath.support_nodup, Walk.length_support]
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
    have hdeg_pos : 1 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hu_mem⟩
    have hcardN : ((G.neighborFinset v).erase u).card = G.degree v - 1 := by
      rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree]
    omega

private lemma recolor_indep_finset_to_color {G : SimpleGraph V}
    {L : V → Finset α} (col : α) :
    ∀ (S : Finset V) (a : G.Coloring α),
      a.RespectsList L →
      (∀ z ∈ S, col ∈ L z) →
      (∀ z ∈ S, ∀ u : V, G.Adj z u → u ∉ S → a u ≠ col) →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, ¬ G.Adj z₁ z₂) →
      ∃ (c : G.Coloring α) (seq : List (G.Coloring α)),
        IsListRecoloringSeqFrom L a c seq ∧
        (∀ z ∈ S, c z = col) ∧
        (∀ u ∉ S, c u = a u) ∧
        seq.length - 1 ≤ S.card := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro a ha _ _ _
    exact ⟨a, [a], IsListRecoloringSeqFrom.refl ha, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ ↦ rfl, by simp⟩
  | @insert x T hxT ih =>
    intro a ha hL hout hind
    have hx_nbr : ∀ u : V, G.Adj x u → a u ≠ col := by
      intro u hxu
      by_cases huT : u ∈ T
      · exact (hind x (Finset.mem_insert_self _ _) u (Finset.mem_insert_of_mem huT) hxu).elim
      · exact hout x (Finset.mem_insert_self _ _) u hxu
          (fun h ↦ (Finset.mem_insert.mp h).elim (fun h' ↦ hxu.ne h'.symm) huT)
    obtain ⟨a₁, s₁, hs₁, ha₁x, ha₁_o, hl₁⟩ :=
      recolor_step_to_target ha x col (hL x (Finset.mem_insert_self _ _)) hx_nbr
    have ha₁L := hs₁.2 a₁ (List.mem_of_getLast? hs₁.1.2.2)
    have hL' : ∀ z ∈ T, col ∈ L z := fun z hz ↦ hL z (Finset.mem_insert_of_mem hz)
    have hind' : ∀ z₁ ∈ T, ∀ z₂ ∈ T, ¬ G.Adj z₁ z₂ := fun z₁ hz₁ z₂ hz₂ ↦
      hind z₁ (Finset.mem_insert_of_mem hz₁) z₂ (Finset.mem_insert_of_mem hz₂)
    have hout' : ∀ z ∈ T, ∀ u : V, G.Adj z u → u ∉ T → a₁ u ≠ col := by
      intro z hz u hzu huT
      by_cases hux : u = x
      · exact (hind z (Finset.mem_insert_of_mem hz) x (Finset.mem_insert_self _ _)
          (hux ▸ hzu)).elim
      · rw [ha₁_o u hux]
        exact hout z (Finset.mem_insert_of_mem hz) u hzu
          (fun h ↦ (Finset.mem_insert.mp h).elim hux huT)
    obtain ⟨c, s₂, hs₂, hcT, hc_o, hl₂⟩ := ih a₁ ha₁L hL' hout' hind'
    refine ⟨c, s₁ ++ s₂.tail, hs₁.append hs₂, ?_, ?_, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · rw [hc_o _ hxT, ha₁x]
      · exact hcT z hzT
    · intro u hu
      have hux : u ≠ x := fun h ↦ hu (h ▸ Finset.mem_insert_self _ _)
      have huT : u ∉ T := fun h ↦ hu (Finset.mem_insert_of_mem h)
      rw [hc_o u huT, ha₁_o u hux]
    · rw [append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, Finset.card_insert_of_notMem hxT]
      omega

/-- Helper for Lemma `2connected-lem`: when `G.Adj v w`, `a v ∉ L w`, and `G - v` is connected,
any proper `L`-colouring `a` (even without assuming `a` unfrozen) is connected to any unfrozen
proper `L`-colouring `b` by an `L`-recolouring sequence of length at most
`(3 * (n - 1)^2 + 5 * (n - 1)) / 2 + n + 12`. -/
theorem twoConnected_nonId_of_not_mem_exists_seq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w : V} (hvw : G.Adj v w)
    (hconn_v : (G.induce ({v}ᶜ : Set V)).Connected)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hav : a v ∉ L w) (hub : IsColoringUnfrozen G L b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤
        (3 * (Fintype.card V - 1) ^ 2 + 5 * (Fintype.card V - 1)) / 2 + Fintype.card V + 12 := by
  classical
  set n := Fintype.card V
  have hcard_compl : Fintype.card ({v}ᶜ : Set V) = n - 1 := by
    rw [Fintype.card_compl_set ({v} : Set V)]
    have hcard_sing : Fintype.card ({v} : Set V) = 1 := by simp
    omega
  -- Step 1: Unfreeze `v` in `b` along a shortest path `P` (recording `P.length + G.degree v ≤ n`)
  obtain ⟨z_unf, hz_unf⟩ := hub
  obtain ⟨P, hP⟩ := hconn.exists_walk_length_eq_dist z_unf v
  have hP_deg := shortest_walk_length_add_degree_le P hP
  have hP_le : P.length ≤ n - 1 := by
    have hpath := P.isPath_of_length_eq_dist hP
    have hsupp := hpath.support_nodup.length_le_card
    rw [Walk.length_support] at hsupp
    omega
  obtain ⟨b', seq_bb', hseq_bb', hb'v, _, hl_bb'⟩ := unfreeze_along_path hplus hb P hP hz_unf
  have hb'L := hseq_bb'.2 b' (List.mem_of_getLast? hseq_bb'.1.2.2)
  -- Step 2: Obtain `b₀` from `b'` (`b₀ = b'` unless `|S| = 1` and its unique vertex `x` is frozen)
  let S' := (G.neighborFinset v).filter (fun u ↦ b' u = a v)
  have hb0_ex : ∃ (b₀ : G.Coloring α) (seq_b'b0 : List (G.Coloring α)),
      IsListRecoloringSeqFrom L b' b₀ seq_b'b0 ∧
      IsVertexUnfrozen G L b₀ v ∧
      (∀ u : V, u ≠ v → b₀ u = b' u) ∧
      (S'.card = 1 → ∀ x ∈ S', IsVertexUnfrozen G L b₀ x) ∧
      (S'.card ≠ 1 → seq_b'b0.length - 1 = 0) ∧
      seq_b'b0.length - 1 ≤ 1 := by
    by_cases hS1 : S'.card = 1
    · obtain ⟨x, hxS⟩ := Finset.card_eq_one.mp hS1
      have hvx : G.Adj v x := by
        have hxmem : x ∈ S' := hxS ▸ Finset.mem_singleton_self x
        exact (G.mem_neighborFinset v x).mp (Finset.mem_filter.mp hxmem).1
      by_cases hxunf : IsVertexUnfrozen G L b' x
      · refine ⟨b', [b'], IsListRecoloringSeqFrom.refl hb'L, hb'v, fun _ _ ↦ rfl, ?_,
          fun h ↦ (h hS1).elim, by simp⟩
        intro _ y hy
        rw [hxS, Finset.mem_singleton] at hy; exact hy ▸ hxunf
      · obtain ⟨b₀, seq_step, hstep, hb₀v_ne, hb₀_o, hl_step⟩ :=
          recolor_step_from_unfrozen hb'L v hb'v
        have hb₀v_unf : IsVertexUnfrozen G L b₀ v :=
          isVertexUnfrozen_of_recolor_self hb'L hb₀v_ne hb₀_o
        have hb₀x_unf : IsVertexUnfrozen G L b₀ x :=
          isVertexUnfrozen_of_recolor_neighbor (hplus x) hvx hxunf hb₀v_ne hb₀_o
        refine ⟨b₀, seq_step, hstep, hb₀v_unf, hb₀_o, ?_, fun h ↦ (h hS1).elim, by omega⟩
        intro _ y hy
        rw [hxS, Finset.mem_singleton] at hy; exact hy ▸ hb₀x_unf
    · exact ⟨b', [b'], IsListRecoloringSeqFrom.refl hb'L, hb'v, fun _ _ ↦ rfl,
        fun h ↦ (hS1 h).elim, fun _ ↦ by simp, by simp⟩
  obtain ⟨b₀, seq_b'b0, hseq_b'b0, hb₀v_unf, hb₀_eq_b', hb₀x_unf, hl_ne1, hl_b'b0⟩ := hb0_ex
  have hb₀L := hseq_b'b0.2 b₀ (List.mem_of_getLast? hseq_b'b0.1.2.2)
  let S₀ := (G.neighborFinset v).filter (fun u ↦ b₀ u = a v)
  have hS₀_eq : S₀ = S' := by
    ext u
    simp only [S₀, S', Finset.mem_filter, G.mem_neighborFinset]
    exact ⟨fun ⟨hvu, hu⟩ ↦ ⟨hvu, (hb₀_eq_b' u hvu.ne.symm) ▸ hu⟩,
      fun ⟨hvu, hu⟩ ↦ ⟨hvu, (hb₀_eq_b' u hvu.ne.symm).trans hu⟩⟩
  have hw_not_S₀ : w ∉ S₀ := fun h ↦ hav ((Finset.mem_filter.mp h).2 ▸ hb₀L w)
  have hS₀_indep : ∀ z₁ ∈ S₀, ∀ z₂ ∈ S₀, ¬ G.Adj z₁ z₂ := fun z₁ hz₁ z₂ hz₂ hadj ↦
    b₀.valid hadj ((Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm)
  -- Step 3: Build `b₁` from `b₀` by colouring `v` with `a v` and recolouring each `z ∈ S₀`
  have hf_ex : ∀ z ∈ S₀, ∃ c ∈ L z, c ≠ a v ∧ ∀ y : V, G.Adj z y → y ≠ v → b₀ y ≠ c := by
    intro z hz
    have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_filter.mp hz).1
    have hv_mem : v ∈ G.neighborFinset z := (G.mem_neighborFinset z v).mpr hvz.symm
    have hdeg_pos : 1 ≤ G.degree z := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
    let bad := insert (a v) (((G.neighborFinset z).erase v).image b₀)
    have hbad : bad.card ≤ G.degree z := by
      calc bad.card ≤ (((G.neighborFinset z).erase v).image b₀).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ ((G.neighborFinset z).erase v).card + 1 :=
          Nat.add_le_add_right Finset.card_image_le 1
        _ = (G.degree z - 1) + 1 := by
          rw [Finset.card_erase_of_mem hv_mem, G.card_neighborFinset_eq_degree]
        _ = G.degree z := Nat.sub_add_cancel hdeg_pos
    have hLz : G.degree z + 1 ≤ (L z).card := hplus z
    obtain ⟨c, hcL, hcnot⟩ := exists_mem_notMem_finset (S := L z) (T := bad) (by omega)
    exact ⟨c, hcL, fun h ↦ hcnot (h ▸ Finset.mem_insert_self _ _), fun y hzy hyv hby ↦
      hcnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hyv, (G.mem_neighborFinset z y).mpr hzy⟩, hby⟩))⟩
  let f : V → α := fun u ↦ if hu : u ∈ S₀ then (hf_ex u hu).choose else b₀ u
  let b₁ : G.Coloring α := Coloring.mk (fun u ↦ if u = v then a v else f u) (by
    intro u₁ u₂ hadj
    by_cases h1v : u₁ = v
    · subst h1v
      have h2v : u₂ ≠ u₁ := hadj.ne.symm
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2v h).elim)]
      dsimp only [f]
      split_ifs with h2S
      · exact (hf_ex u₂ h2S).choose_spec.2.1.symm
      · intro heq
        exact h2S (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr hadj, heq.symm⟩)
    · by_cases h2v : u₂ = v
      · subst h2v
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1v h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        dsimp only [f]
        split_ifs with h1S
        · exact (hf_ex u₁ h1S).choose_spec.2.1
        · intro heq
          exact h1S (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr hadj.symm, heq⟩)
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1v h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2v h).elim)]
        dsimp only [f]
        by_cases h1S : u₁ ∈ S₀ <;> by_cases h2S : u₂ ∈ S₀
        · simp only [h1S, h2S, ↓reduceDIte]
          exact (hS₀_indep u₁ h1S u₂ h2S hadj).elim
        · simp only [h1S, h2S, ↓reduceDIte]
          exact ((hf_ex u₁ h1S).choose_spec.2.2 u₂ hadj h2v).symm
        · simp only [h1S, h2S, ↓reduceDIte]
          exact (hf_ex u₂ h2S).choose_spec.2.2 u₁ hadj.symm h1v
        · simp only [h1S, h2S, ↓reduceDIte]
          exact b₀.valid hadj)
  have hb₁v : b₁ v = a v := by change (if v = v then a v else f v) = a v; simp
  have hb₁L : b₁.RespectsList L := fun u ↦ by
    by_cases huv : u = v
    · subst huv
      change (if u = u then a u else f u) ∈ L u
      simpa using ha u
    · change (if u = v then a v else f u) ∈ L u
      rw [ite_eq_right_iff.mpr (fun h ↦ (huv h).elim)]
      dsimp only [f]
      split_ifs with huS
      · exact (hf_ex u huS).choose_spec.1
      · exact hb₀L u
  have hb₁_out : ∀ u : V, u ≠ v → u ∉ S₀ → b₁ u = b₀ u := fun u huv huS ↦ by
    change (if u = v then a v else f u) = b₀ u
    rw [ite_eq_right_iff.mpr (fun h ↦ (huv h).elim)]
    dsimp only [f]
    rw [dite_eq_right_iff.mpr (fun h ↦ (huS h).elim)]
  -- Step 4: Recolour `a` to `b₁` on `G - v` via the Key Lemma
  let W : Set V := ({v}ᶜ : Set V)
  have hb₁W : (b₁.induce W).RespectsList (listRestrict G L a W) := fun ⟨u, huW⟩ ↦ by
    rw [mem_listRestrict_iff]
    refine ⟨hb₁L u, fun z huz hzW ↦ ?_⟩
    have hzv : z = v := by_contra fun h ↦ hzW h
    subst hzv
    exact hb₁v ▸ b₁.valid huz.symm
  have hwW : w ∈ W := hvw.ne.symm
  have hw_plus2 : IsPlusListAt (G.induce W) (listRestrict G L a W) 2 ⟨w, hwW⟩ :=
    isPlusListAt_listRestrict_plusTwo_of_notMem a W (hplus w) hvw.symm (by simp [W]) hav
  obtain ⟨seqW, hseqW, hlW⟩ := keyLemma_exists_seq hconn_v (isPlusList_listRestrict hplus a W)
    ⟨⟨w, hwW⟩, hw_plus2⟩ (induce_respectsList_listRestrict ha W) hb₁W
  obtain ⟨hb₁W', seq_ab₁, hseq_ab₁, hl_ab₁, _⟩ := lift_listRecoloringSeq_of_induce ha hseqW
  have hov_eq : overrideColoring a W (b₁.induce W) hb₁W' = b₁ := by
    ext u
    by_cases huv : u = v
    · subst huv
      rw [overrideColoring_apply_notMem a _ hb₁W' (by simp [W]), hb₁v]
    · exact overrideColoring_apply_mem a _ hb₁W' huv
  rw [hov_eq] at hseq_ab₁
  -- Step 5: Recolour `b₁` to `b₀` in three cases on `S₀.card`
  have hb₁_to_b' : ∃ seq_mid : List (G.Coloring α),
      IsListRecoloringSeqFrom L b₁ b' seq_mid ∧
      seq_mid.length - 1 + P.length ≤ n + 12 := by
    have hS₀_card_le : S₀.card + 1 ≤ G.degree v := by
      have hsub : S₀ ⊆ (G.neighborFinset v).erase w := fun u hu ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hw_not_S₀ (h ▸ hu), (Finset.mem_filter.mp hu).1⟩
      have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hvw
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw_mem, G.card_neighborFinset_eq_degree] at hle
      have hdeg_pos : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, hw_mem⟩
      omega
    by_cases hS0 : S₀.card = 0
    · have hS0_empty : S₀ = ∅ := Finset.card_eq_zero.mp hS0
      obtain ⟨c₁, s₁, hs₁, hc₁v, hc₁_o, hl₁⟩ :=
        recolor_step_to_target hb₁L v (b₀ v) (hb₀L v) fun u hvu heq ↦ by
          have hu_not : u ∉ S₀ := hS0_empty ▸ Finset.notMem_empty u
          rw [hb₁_out u hvu.ne.symm hu_not] at heq
          exact b₀.valid hvu heq.symm
      have hc₁_eq : c₁ = b₀ := by
        ext u
        by_cases huv : u = v
        · exact huv ▸ hc₁v
        · rw [hc₁_o u huv, hb₁_out u huv (hS0_empty ▸ Finset.notMem_empty u)]
      rw [hc₁_eq] at hs₁
      have hne1 : S'.card ≠ 1 := by rw [← hS₀_eq]; omega
      refine ⟨s₁ ++ seq_b'b0.reverse.tail, hs₁.append hseq_b'b0.reverse, ?_⟩
      rw [append_length_sub_one hs₁.1.ne_nil hseq_b'b0.reverse.1.ne_nil, List.length_reverse]
      have := hl_ne1 hne1
      omega
    · by_cases hS1 : S₀.card = 1
      · obtain ⟨x, hxS⟩ := Finset.card_eq_one.mp hS1
        have hx_mem : x ∈ S₀ := hxS ▸ Finset.mem_singleton_self x
        have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (Finset.mem_filter.mp hx_mem).1
        have hwx : w ≠ x := fun h ↦ hw_not_S₀ (h ▸ hx_mem)
        have hb₁w_unf : IsVertexUnfrozen G L b₁ w :=
          isVertexUnfrozen_of_neighbor_notMem_list (hplus w) hvw.symm (hb₁v ▸ hav)
        let U : Set V := {v, w, x}
        have hvU : v ∈ U := by simp [U]
        have hwU : w ∈ U := by simp [U]
        have hxU : x ∈ U := by simp [U]
        have hcoverU : ∀ u : V, u ∈ U → u = x ∨ u = v ∨ u = w := fun u hu ↦ by
          simp only [U, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl | rfl <;> tauto
        have hb₁_eq_b₀_out : ∀ u ∉ U, b₁ u = b₀ u := fun u huU ↦ by
          have huv : u ≠ v := fun h ↦ huU (h ▸ hvU)
          have hux : u ≠ x := fun h ↦ huU (h ▸ hxU)
          exact hb₁_out u huv (by rw [hxS, Finset.mem_singleton]; exact hux)
        have hb₀U : (b₀.induce U).RespectsList (listRestrict G L b₁ U) := fun ⟨u, huU⟩ ↦ by
          rw [mem_listRestrict_iff]
          refine ⟨hb₀L u, fun z huz hzU ↦ ?_⟩
          rw [hb₁_eq_b₀_out z hzU]
          exact b₀.valid huz.symm
        have hb₁U := induce_respectsList_listRestrict hb₁L U
        have hplusU := isPlusList_listRestrict hplus b₁ U
        have hseqU_ex : ∃ seqU : List ((G.induce U).Coloring α),
            IsListRecoloringSeqFrom (listRestrict G L b₁ U) (b₁.induce U) (b₀.induce U) seqU ∧
            seqU.length - 1 ≤ 12 := by
          by_cases hadj_wx : G.Adj w x
          · have hav_in : a v ∈ listRestrict G L b₁ U ⟨v, hvU⟩ := hb₁v ▸ hb₁U ⟨v, hvU⟩
            have hav_not : a v ∉ listRestrict G L b₁ U ⟨w, hwU⟩ := fun h ↦
              hav (mem_listRestrict_iff.mp h).1
            obtain ⟨seqU, hseqU, hlU⟩ := k3_induce_exists_seq_of_card_gt
              hxU hvU hwU hvx.symm hvw hadj_wx.symm hcoverU hplusU hav_in hav_not hb₁U hb₀U
            exact ⟨seqU, hseqU, by omega⟩
          · have hu1 : IsColoringUnfrozen (G.induce U) (listRestrict G L b₁ U) (b₁.induce U) :=
              ⟨⟨w, hwU⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hwU hb₁w_unf⟩
            have hu2 : IsColoringUnfrozen (G.induce U) (listRestrict G L b₁ U) (b₀.induce U) := by
              have hreq : listRestrict G L b₁ U = listRestrict G L b₀ U := by
                funext u; ext c
                simp only [mem_listRestrict_iff]
                refine ⟨fun ⟨hcL, hout⟩ ↦ ⟨hcL, fun z huz hzU ↦
                    hb₁_eq_b₀_out z hzU ▸ hout z huz hzU⟩,
                  fun ⟨hcL, hout⟩ ↦ ⟨hcL, fun z huz hzU ↦
                    (hb₁_eq_b₀_out z hzU).symm ▸ hout z huz hzU⟩⟩
              rw [hreq]
              exact ⟨⟨v, hvU⟩, isVertexUnfrozen_induce_of_isVertexUnfrozen hvU hb₀v_unf⟩
            exact p3_induce_exists_seq hxU hvU hwU hvx.symm hvw
              (fun h ↦ hadj_wx h.symm) hwx.symm hcoverU hplusU hb₁U hb₀U hu1 hu2
        obtain ⟨seqU, hseqU, hlU⟩ := hseqU_ex
        obtain ⟨hb₀U', seq₁, hseq₁, hl₁, _⟩ := lift_listRecoloringSeq_of_induce hb₁L hseqU
        have hovU : overrideColoring b₁ U (b₀.induce U) hb₀U' = b₀ := by
          ext u
          by_cases huU : u ∈ U
          · exact overrideColoring_apply_mem b₁ _ hb₀U' huU
          · rw [overrideColoring_apply_notMem b₁ _ hb₀U' huU, hb₁_eq_b₀_out u huU]
        rw [hovU] at hseq₁
        refine ⟨seq₁ ++ seq_b'b0.reverse.tail, hseq₁.append hseq_b'b0.reverse, ?_⟩
        rw [append_length_sub_one hseq₁.1.ne_nil hseq_b'b0.reverse.1.ne_nil, List.length_reverse]
        omega
      · -- Case `2 ≤ S₀.card`
        have hS2 : 2 ≤ S₀.card := by omega
        have hb₁w_unf : IsVertexUnfrozen G L b₁ w :=
          isVertexUnfrozen_of_neighbor_notMem_list (hplus w) hvw.symm (hb₁v ▸ hav)
        -- Step 5a: Ensure `v` is unfrozen by recolouring `w` if needed
        have hc₁_ex : ∃ (c₁ : G.Coloring α) (s₁ : List (G.Coloring α)),
            IsListRecoloringSeqFrom L b₁ c₁ s₁ ∧
            IsVertexUnfrozen G L c₁ v ∧
            (∀ u : V, u ≠ w → c₁ u = b₁ u) ∧
            s₁.length - 1 ≤ 1 := by
          by_cases hvunf : IsVertexUnfrozen G L b₁ v
          · exact ⟨b₁, [b₁], IsListRecoloringSeqFrom.refl hb₁L, hvunf, fun _ _ ↦ rfl, by simp⟩
          · obtain ⟨c₁, s₁, hs₁, hc₁w, hc₁_o, hl₁⟩ := recolor_step_from_unfrozen hb₁L w hb₁w_unf
            exact ⟨c₁, s₁, hs₁,
              isVertexUnfrozen_of_recolor_neighbor (hplus v) hvw.symm hvunf hc₁w hc₁_o,
              hc₁_o, by omega⟩
        obtain ⟨c₁, s₁, hs₁, hc₁v_unf, hc₁_o, hl₁⟩ := hc₁_ex
        have hc₁L := hs₁.2 c₁ (List.mem_of_getLast? hs₁.1.2.2)
        have hc₁v : c₁ v = a v := (hc₁_o v hvw.ne).trans hb₁v
        -- Step 5b: Recolour `v` to a colour `≠ a v`
        obtain ⟨c₂, s₂, hs₂, hc₂v_ne, hc₂_o, hl₂⟩ := recolor_step_from_unfrozen hc₁L v hc₁v_unf
        have hc₂L := hs₂.2 c₂ (List.mem_of_getLast? hs₂.1.2.2)
        -- Step 5c: Recolour every `z ∈ S₀` to `a v`
        have hc₂_out : ∀ z ∈ S₀, ∀ u : V, G.Adj z u → u ∉ S₀ → c₂ u ≠ a v := by
          intro z hz u hzu huS
          by_cases huv : u = v
          · subst huv; rw [← hc₁v]; exact hc₂v_ne
          · by_cases huw : u = w
            · exact fun h ↦ hav (huw ▸ h ▸ hc₂L u)
            · rw [hc₂_o u huv, hc₁_o u huw, hb₁_out u huv huS]
              exact (Finset.mem_filter.mp hz).2 ▸ b₀.valid hzu.symm
        obtain ⟨c₃, s₃, hs₃, hc₃S, hc₃_o, hl₃⟩ :=
          recolor_indep_finset_to_color (a v) S₀ c₂ hc₂L
            (fun z hz ↦ (Finset.mem_filter.mp hz).2 ▸ hb₀L z) hc₂_out hS₀_indep
        have hc₃L := hs₃.2 c₃ (List.mem_of_getLast? hs₃.1.2.2)
        have hc₃_eq_b₀ : ∀ u : V, u ≠ v → u ≠ w → c₃ u = b₀ u := fun u huv huw ↦ by
          by_cases huS : u ∈ S₀
          · exact (hc₃S u huS).trans (Finset.mem_filter.mp huS).2.symm
          · rw [hc₃_o u huS, hc₂_o u huv, hc₁_o u huw, hb₁_out u huv huS]
        -- Step 5d: Recolour `v` to avoid `b₀ w` (possible since `S₀.card ≥ 2`)
        obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
        have hz₁_mem : z₁ ∈ G.neighborFinset v := (Finset.mem_filter.mp hz₁).1
        have hz₂_mem : z₂ ∈ G.neighborFinset v := (Finset.mem_filter.mp hz₂).1
        have hdeg_pos : 1 ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨z₁, hz₁_mem⟩
        have himg_eq :
            (G.neighborFinset v).image c₃ = ((G.neighborFinset v).erase z₁).image c₃ := by
          ext col
          simp only [Finset.mem_image, Finset.mem_erase]
          refine ⟨fun ⟨u, hu, hcu⟩ ↦ ?_, fun ⟨u, ⟨_, hu⟩, hcu⟩ ↦ ⟨u, hu, hcu⟩⟩
          by_cases huz : u = z₁
          · exact ⟨z₂, ⟨hz₁₂.symm, hz₂_mem⟩,
              (hc₃S z₂ hz₂).trans ((hc₃S z₁ hz₁).symm.trans (huz ▸ hcu))⟩
          · exact ⟨u, ⟨huz, hu⟩, hcu⟩
        let bad_v := insert (b₀ w) ((G.neighborFinset v).image c₃)
        have hbad_v : bad_v.card ≤ G.degree v := by
          calc bad_v.card ≤ ((G.neighborFinset v).image c₃).card + 1 := Finset.card_insert_le _ _
            _ = (((G.neighborFinset v).erase z₁).image c₃).card + 1 := by rw [himg_eq]
            _ ≤ ((G.neighborFinset v).erase z₁).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
            _ = (G.degree v - 1) + 1 := by
              rw [Finset.card_erase_of_mem hz₁_mem, G.card_neighborFinset_eq_degree]
            _ = G.degree v := Nat.sub_add_cancel hdeg_pos
        have hLv : G.degree v + 1 ≤ (L v).card := hplus v
        obtain ⟨d₂, hd₂L, hd₂_not⟩ := exists_mem_notMem_finset (S := L v) (T := bad_v) (by omega)
        have hd₂_ne_w : d₂ ≠ b₀ w := fun h ↦ hd₂_not (h ▸ Finset.mem_insert_self _ _)
        obtain ⟨c₄, s₄, hs₄, hc₄v, hc₄_o, hl₄⟩ :=
          recolor_step_to_target hc₃L v d₂ hd₂L fun u hvu hcu ↦
            hd₂_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr
              ⟨u, (G.mem_neighborFinset v u).mpr hvu, hcu⟩))
        have hc₄L := hs₄.2 c₄ (List.mem_of_getLast? hs₄.1.2.2)
        -- Step 5e: Recolour `w` to `b₀ w`
        obtain ⟨c₅, s₅, hs₅, hc₅w, hc₅_o, hl₅⟩ :=
          recolor_step_to_target hc₄L w (b₀ w) (hb₀L w) fun u hwu heq ↦ by
            by_cases huv : u = v
            · exact hd₂_ne_w (hc₄v ▸ huv ▸ heq)
            · rw [hc₄_o u huv, hc₃_eq_b₀ u huv hwu.ne.symm] at heq
              exact b₀.valid hwu heq.symm
        have hc₅L := hs₅.2 c₅ (List.mem_of_getLast? hs₅.1.2.2)
        have hc₅_eq_b₀ : ∀ u : V, u ≠ v → c₅ u = b₀ u := fun u huv ↦ by
          by_cases huw : u = w
          · exact huw ▸ hc₅w
          · rw [hc₅_o u huw, hc₄_o u huv, hc₃_eq_b₀ u huv huw]
        -- Step 5f: Recolour `v` to `b₀ v`
        obtain ⟨c₆, s₆, hs₆, hc₆v, hc₆_o, hl₆⟩ :=
          recolor_step_to_target hc₅L v (b₀ v) (hb₀L v) fun u hvu heq ↦ by
            rw [hc₅_eq_b₀ u hvu.ne.symm] at heq
            exact b₀.valid hvu heq.symm
        have hc₆_eq : c₆ = b₀ := by
          ext u
          by_cases huv : u = v
          · exact huv ▸ hc₆v
          · rw [hc₆_o u huv, hc₅_eq_b₀ u huv]
        rw [hc₆_eq] at hs₆
        have hne1 : S'.card ≠ 1 := by rw [← hS₀_eq]; omega
        have hstep1 := hs₁.append hs₂
        have hstep2 := hstep1.append hs₃
        have hstep3 := hstep2.append hs₄
        have hstep4 := hstep3.append hs₅
        have hstep5 := hstep4.append hs₆
        refine ⟨((((s₁ ++ s₂.tail) ++ s₃.tail) ++ s₄.tail) ++ s₅.tail) ++ s₆.tail ++
            seq_b'b0.reverse.tail, hstep5.append hseq_b'b0.reverse, ?_⟩
        rw [append_length_sub_one hstep5.1.ne_nil hseq_b'b0.reverse.1.ne_nil,
          append_length_sub_one hstep4.1.ne_nil hs₆.1.ne_nil,
          append_length_sub_one hstep3.1.ne_nil hs₅.1.ne_nil,
          append_length_sub_one hstep2.1.ne_nil hs₄.1.ne_nil,
          append_length_sub_one hstep1.1.ne_nil hs₃.1.ne_nil,
          append_length_sub_one hs₁.1.ne_nil hs₂.1.ne_nil, List.length_reverse]
        have := hl_ne1 hne1
        omega
  obtain ⟨seq_mid, hseq_mid, hl_mid⟩ := hb₁_to_b'
  refine ⟨(seq_ab₁ ++ seq_mid.tail) ++ seq_bb'.reverse.tail,
    (hseq_ab₁.append hseq_mid).append hseq_bb'.reverse, ?_⟩
  rw [append_length_sub_one (hseq_ab₁.append hseq_mid).1.ne_nil hseq_bb'.reverse.1.ne_nil,
    append_length_sub_one hseq_ab₁.1.ne_nil hseq_mid.1.ne_nil,
    List.length_reverse, hl_ab₁]
  rw [hcard_compl] at hlW
  omega

/-- Lemma `2connected-lem` (quantitative sequence form): if `G` is connected, `L` is a `+1`-list
assignment, `G.Adj v w`, `¬ L v ⊆ L w`, and `G - v` is connected, then any two unfrozen
`L`-colourings `a, b` are connected by an `L`-recolouring sequence of length at most
`3 * |V|^2 + 2 * |V| + 30`. -/
theorem twoConnected_nonId_exists_seq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w : V} (hvw : G.Adj v w) (hnot : ¬ L v ⊆ L w)
    (hconn_v : (G.induce ({v}ᶜ : Set V)).Connected)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ∃ seq : List (G.Coloring α),
      IsListRecoloringSeqFrom L a b seq ∧
      seq.length - 1 ≤ 3 * Fintype.card V ^ 2 + 2 * Fintype.card V + 30 := by
  classical
  obtain ⟨c₀, hc₀v, hc₀w⟩ := Finset.not_subset.mp hnot
  let c_init : (G.induce (({v} : Finset V) : Set V)).Coloring α :=
    Coloring.mk (fun _ ↦ c₀) fun {u₁ u₂} hadj ↦ by
      have h1 : u₁.1 = v := by simpa using u₁.2
      have h2 : u₂.1 = v := by simpa using u₂.2
      exact (hadj.ne (Subtype.ext (h1.trans h2.symm))).elim
  have hc_init_L : c_init.RespectsList (fun u ↦ L u.1) := fun ⟨u, hu⟩ ↦ by
    have huv : u = v := by simpa using hu
    change c₀ ∈ L u
    simpa [huv] using hc₀v
  obtain ⟨γ, hγL, hγ_ext⟩ := exists_respectsList_extending_all hplus {v} c_init hc_init_L
  have hγv : γ v ∉ L w := by
    have hv_eq : γ v = c₀ := hγ_ext ⟨v, Finset.mem_singleton_self v⟩
    rw [hv_eq]; exact hc₀w
  obtain ⟨seq₁, hseq₁, hl₁⟩ :=
    twoConnected_nonId_of_not_mem_exists_seq hconn hplus hvw hconn_v hγL ha hγv hua
  obtain ⟨seq₂, hseq₂, hl₂⟩ :=
    twoConnected_nonId_of_not_mem_exists_seq hconn hplus hvw hconn_v hγL hb hγv hub
  refine ⟨seq₁.reverse ++ seq₂.tail, hseq₁.reverse.append hseq₂, ?_⟩
  rw [append_length_sub_one hseq₁.reverse.1.ne_nil hseq₂.1.ne_nil, List.length_reverse]
  set n := Fintype.card V
  have hn2 : 2 ≤ n := by
    have hcard : ({v, w} : Finset V).card = 2 := Finset.card_pair hvw.ne
    exact hcard ▸ Finset.card_le_univ _
  have hsq : (n - 1) ^ 2 + 2 * n = n ^ 2 + 1 := by
    have : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    nlinarith
  omega

/-- Lemma `2connected-lem` (equivalence form): under the hypotheses of
`twoConnected_nonId_exists_seq`, `ListRecoloringEquiv G L a b`. -/
theorem twoConnected_nonId_equiv [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {L : V → Finset α}
    (hconn : G.Connected) (hplus : IsPlusList G L 1)
    {v w : V} (hvw : G.Adj v w) (hnot : ¬ L v ⊆ L w)
    (hconn_v : (G.induce ({v}ᶜ : Set V)).Connected)
    {a b : G.Coloring α} (ha : a.RespectsList L) (hb : b.RespectsList L)
    (hua : IsColoringUnfrozen G L a) (hub : IsColoringUnfrozen G L b) :
    ListRecoloringEquiv G L a b :=
  (twoConnected_nonId_exists_seq hconn hplus hvw hnot hconn_v ha hb hua hub).choose_spec.1.equiv

end TwoConnectedLemma

end Papers.arxiv_2505_08020
