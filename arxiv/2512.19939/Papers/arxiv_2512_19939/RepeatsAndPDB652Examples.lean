/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayan Ibrahim, Allison H. Moore, "Methods
   for Analyzing RNA Pseudoknots via Chord Diagrams and Intersection Graphs", arXiv:2512.19939
   (v1), https://arxiv.org/abs/2512.19939v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_19939.MotifAndWeightExamples
public import Papers.arxiv_2512_19939.PairListMatchings

/-!
# Worked Repeat, Zero-Pseudoknot Drop, Large-Gap $\tau_m$, and `PDB_652` Examples

Worked examples and parametric witnesses from Ibrahim and Moore (`arXiv:2512.19939v1`) proved under
standard Lean axioms: nested vs. crossed repeat hairpins (Example 2.12, Fig. 5, Sec. 3.1);
`2 -> 0` pseudoknot drop on `k3ChordDiagram` (Table 2) and unbounded `tauMax (largeGapDiagram g)`
(Sec. 4.1); and tRNA `PDB_652` (Examples 2.10 & 3.3, Figs. 3 & 6).

## Main declarations

- Fig. 5 repeats: `repeatsNestDiagram`, `repeatsNestSegIso`, `repeatsNestTau1Iso`,
  `repeatsNestAugIso`, `numPseudoknotsSeg_repeatsNestDiagram`, `tauMax_repeatsNestDiagram`,
  `numPseudoknotsAug_repeatsNestDiagram`, `repeatsCrossDiagram`, `repeatsCrossSegIso`,
  `repeatsCrossTau1Iso`, `repeatsCrossAugIso`, `numPseudoknotsSeg_repeatsCrossDiagram`,
  `tauMax_repeatsCrossDiagram`, `numPseudoknotsAug_repeatsCrossDiagram`, `repeats_aug_size_one`.
- Table 2 & Sec. 4.1: `tauMax_k3ChordDiagram`, `numPseudoknotsTau_k3ChordDiagram_one`,
  `numPseudoknotsAug_k3ChordDiagram`, `k3ChordDiagram_zeroPK_drop`, `largeGapDiagram`,
  `tauMax_largeGapDiagram`, `isInteriorLoopBase_largeGapDiagram`.
- `PDB_652`: `pdb652Diagram`, `tauMax_pdb652Diagram`, `pdb652SegGraph`, `pdb652SegIso`,
  `numPseudoknotsSeg_pdb652Diagram`, `pdb652MinCover`, `pdb652MinCover_isMinWeightVertexCover`,
  `findPKsSeg_pdb652Diagram`, `isCrossingless_deleteChords_findPKsSeg_pdb652Diagram`,
  `pdb652MaxPKIndepSet`, `pdb652MaxPKIndepSet_isMaxWeightIndepSet`,
  `pdb652_fullDiff_not_minWeightCover`, `pdb652Tau1Iso`, `pdb652Tau2Iso`, `pdb652AugIso`,
  `numPseudoknotsTau_pdb652Diagram_one`, `numPseudoknotsTau_pdb652Diagram_two`,
  `numPseudoknotsTau_pdb652Diagram_three`, `numPseudoknotsAug_pdb652Diagram`.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`): Examples 2.10
  (`L276`), 2.12, 3.3 (`L385`), Figures 3,
  5, 6, Table 2,
  and Sections 3.1 & 4.1.

## Formalization notes

- `Modeling_RNA_arxiv1.tex` (Section 2.2, line 265): states that $P = V(G_{\mathcal{S}}) - I$
  is a minimum-weight vertex cover of $G_{\mathcal{S}}$ for a maximum-weight independent set $I$
  in $H_{\mathcal{S}}$. For `PDB_652`, `V(G_{\mathcal{S}}) \setminus I` retains isolated weight-`7`
  segments `0` and `6`, giving weight `18 ≠ 4` (`pdb652_fullDiff_not_minWeightCover`).
- `Modeling_RNA_arxiv1.tex` (Section 3.1, line 350): prose says $G_{\mathcal{A}}$ gives "two
  structures of size 2" for Example 2.12, whereas Figure 5(C)–(D) depicts
  $G_{\mathcal{A}} = K_2$ (`[3, 7]`), giving augmented pseudoknot count `1` for both structures
  (`repeats_aug_size_one`, `repeatsNestAugIso`, `repeatsCrossAugIso`).
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Finset SimpleGraph TauCeti

/-! ### Shared partition-graph isomorphism and cover-bound helpers -/

section SharedHelpers

/-- Boolean edge-membership test for an undirected edge list `E` on `Fin k`. -/
def edgeListHas {k : ℕ} (E : List (Fin k × Fin k)) (i j : Fin k) : Bool :=
  E.any fun e ↦ (e.1 == i && e.2 == j) || (e.1 == j && e.2 == i)

/-- Simple graph on `Fin k` induced by an irreflexive edge list `E`. -/
def graphOfEdgeList {k : ℕ} (E : List (Fin k × Fin k))
    (hirr : E.all (fun e ↦ e.1 != e.2) = true) : SimpleGraph (Fin k) where
  Adj i j := edgeListHas E i j = true
  symm := ⟨fun _ _ h ↦ by
    simp only [edgeListHas, List.any_eq_true] at h ⊢
    obtain ⟨e, he, h⟩ := h; exact ⟨e, he, Bool.or_comm _ _ ▸ h⟩⟩
  loopless := ⟨fun _ h ↦ by
    simp only [edgeListHas, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true, bne_iff_ne, ne_eq] at h hirr
    obtain ⟨e, he, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ := h <;> exact hirr e he h2.symm⟩

/-- Decidable adjacency instance for `graphOfEdgeList`. -/
instance instDecidableRelGraphOfEdgeList {k : ℕ} (E : List (Fin k × Fin k))
    (hirr : E.all (fun e ↦ e.1 != e.2) = true) : DecidableRel (graphOfEdgeList E hirr).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (edgeListHas E i j = true))

/-- Boolean check whether chord lists `P` and `Q` contain a crossing pair. -/
def partCrossBool {n : ℕ} (P Q : List (Fin n × Fin n)) : Bool :=
  P.any fun c₁ ↦ Q.any fun c₂ ↦ decide (AreCrossing c₁ c₂)

/-- Graph isomorphism from a crossing graph on `F.parts` to a decidable graph on `Fin k`. -/
noncomputable def partGraphIsoOfList {n b k : ℕ} {D : PartialMatching n b}
    {F : Finpartition D.arcs} {G : SimpleGraph F.parts}
    (hG : ∀ S₁ S₂ : F.parts, G.Adj S₁ S₂ ↔
      S₁ ≠ S₂ ∧ ∃ c₁ ∈ S₁.1, ∃ c₂ ∈ S₂.1, AreCrossing c₁ c₂)
    (G' : SimpleGraph (Fin k)) [DecidableRel G'.Adj]
    (Ps : List (List (Fin n × Fin n))) (hk : Ps.length = k)
    (hparts : F.parts = (Ps.map List.toFinset).toFinset) (hnodup : (Ps.map List.toFinset).Nodup)
    (hadj : List.ofFn (fun i : Fin k ↦ List.ofFn (fun j : Fin k ↦ decide (G'.Adj i j))) =
      List.ofFn (fun i : Fin k ↦ List.ofFn (fun j : Fin k ↦
        decide (i.1 ≠ j.1) && partCrossBool (Ps[i.1]'(hk ▸ i.2)) (Ps[j.1]'(hk ▸ j.2))))) :
    G ≃g G' := by
  let Ls := Ps.map List.toFinset
  have hlen : Ls.length = k := (List.length_map _).trans hk
  let invF : Fin k → F.parts := fun i ↦ have hi : i.1 < Ps.length := hk ▸ i.2
    ⟨(Ps[i.1]'hi).toFinset,
      hparts ▸ List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hi))⟩
  let toF : F.parts → Fin k := fun S ↦
    ⟨Ls.idxOf S.1, hlen ▸ List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (hparts ▸ S.2))⟩
  have hleft : Function.LeftInverse invF toF := fun S ↦ Subtype.ext <| by
    have hi : Ls.idxOf S.1 < Ls.length :=
      List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (hparts ▸ S.2))
    change (Ps[Ls.idxOf S.1]'(hk ▸ (hlen ▸ hi))).toFinset = S.1
    rw [← (List.getElem_map (f := List.toFinset) : Ls[Ls.idxOf S.1]'hi = _), List.getElem_idxOf]
  have hright : Function.RightInverse invF toF := fun i ↦ Fin.ext <| by
    have hi : i.1 < Ls.length := by omega
    change Ls.idxOf (Ps[i.1]'(hk ▸ i.2)).toFinset = i.1
    rw [← (List.getElem_map (f := List.toFinset) : Ls[i.1]'hi = _)]
    exact List.Nodup.idxOf_getElem hnodup (i := i.1) (h := hi)
  refine SimpleGraph.Iso.symm
    { toEquiv := ⟨invF, toF, hright, hleft⟩, map_rel_iff' := fun {i j} ↦ ?_ }
  change G.Adj (invF i) (invF j) ↔ G'.Adj i j
  have hne : invF i ≠ invF j ↔ i.1 ≠ j.1 :=
    ⟨fun h he ↦ h (congrArg invF (Fin.ext he)),
      fun h he ↦ h (congrArg Fin.val (hright.injective he))⟩
  have hij := congrFun (List.ofFn_inj.mp (congrFun (List.ofFn_inj.mp hadj) i)) j
  rw [hG, ← decide_eq_true_eq (p := G'.Adj i j), hij, Bool.and_eq_true, decide_eq_true_eq]
  simp only [hne, partCrossBool, List.any_eq_true, decide_eq_true_eq, invF, List.mem_toFinset]

private theorem card_of_iso_symm {n b k : ℕ} {D : PartialMatching n b}
    {F : Finpartition D.arcs} {G : SimpleGraph F.parts} {G' : SimpleGraph (Fin k)}
    (e : G ≃g G') (Ps : List (List (Fin n × Fin n))) (hk : Ps.length = k)
    (hsymm : ∀ i : Fin k, (e.symm i).1 = (Ps[i.1]'(hk ▸ i.2)).toFinset) (w' : Fin k → ℕ)
    (hw' : List.ofFn (fun i : Fin k ↦ (Ps[i.1]'(hk ▸ i.2)).toFinset.card) = List.ofFn w')
    (S : F.parts) : S.1.card = w' (e S) := by
  have h := hsymm (e S); rw [e.symm_apply_apply] at h
  exact (congrArg Finset.card h).trans (congrFun (List.ofFn_inj.mp hw') (e S))

/-- Graph isomorphism between `τ`-segment graphs whose partitions have equal `.parts`. -/
noncomputable def tauSegmentGraphIsoOfPartsEq {n b : ℕ} {D : PartialMatching n b} {τ₁ τ₂ : ℕ}
    (h : (tauSegmentPartition D τ₁).parts = (tauSegmentPartition D τ₂).parts) :
    tauSegmentGraph D τ₁ ≃g tauSegmentGraph D τ₂ where
  toFun S := ⟨S.1, h ▸ S.2⟩; invFun S := ⟨S.1, h.symm ▸ S.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' := fun {_ _} ↦ by
    simp only [Equiv.coe_fn_mk, tauSegmentGraph_adj, ne_eq, Subtype.ext_iff]

private theorem tauSegmentPartition_congr_step {n b : ℕ} {D : PartialMatching n b} {τ₁ τ₂ : ℕ}
    (h : TauStep D τ₁ = TauStep D τ₂) : tauSegmentPartition D τ₁ = tauSegmentPartition D τ₂ := by
  ext S; simp only [mem_tauSegmentPartition_parts_iff_exists]
  refine exists_congr fun a ↦ and_congr_right fun _ ↦ iff_of_eq (congrArg (S = ·) ?_)
  ext c; simp only [Finset.mem_filter, tauSetoid_r_iff, h]

private theorem complete2_tau1_aug {n b : ℕ} {D : PartialMatching n b}
    (e : tauSegmentGraph D 1 ≃g completeGraph (Fin 2))
    (hp : (tauSegmentPartition D 1).parts = (augSegmentPartition D).parts) :
    tauMax D = 1 ∧ numPseudoknotsTau D 1 = 1 ∧ numPseudoknotsAug D = 1 := by
  have htm : tauMax D = 1 := le_antisymm (tauMax_min le_rfl (Finpartition.ext hp)) (one_le_tauMax D)
  have h1 : numPseudoknotsTau D 1 = 1 := by
    rw [numPseudoknotsTau_of_pos Nat.one_pos, SimpleGraph.vertexCoverNum_congr e,
      vertexCoverNum_completeGraph_toNat]
  exact ⟨htm, h1, by rw [← numPseudoknotsTau_eq_numPseudoknotsAug_of_tauMax_le htm.le, h1]⟩

private theorem isVertexCover_fin_iff {k : ℕ} {G : SimpleGraph (Fin k)} {C : Finset (Fin k)} :
    G.IsVertexCover (C : Set (Fin k)) ↔ ∀ i j : Fin k, G.Adj i j → i ∈ C ∨ j ∈ C := Iff.rfl

private theorem vertexSetWeight_le_of_subset {V : Type*} (w : V → ℕ)
    {A B : Finset V} (h : A ⊆ B) : vertexSetWeight w A ≤ vertexSetWeight w B := by
  rw [vertexSetWeight_def, vertexSetWeight_def]; exact Finset.sum_le_sum_of_subset h

private theorem isVertexCover_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {C : Finset V₁} (hC : G₁.IsVertexCover (C : Set V₁)) :
    G₂.IsVertexCover ((C.map e.toEquiv.toEmbedding : Finset V₂) : Set V₂) := fun x y hxy ↦
  (hC (by simpa using e.symm.map_rel_iff.mpr hxy)).imp
    (fun hx ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e.symm x, hx, e.apply_symm_apply x⟩))
    (fun hy ↦ Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e.symm y, hy, e.apply_symm_apply y⟩))

private theorem k2_minWeight_cover_3_7 {n b : ℕ} {D : PartialMatching n b}
    (e : segmentGraph D ≃g completeGraph (Fin 2))
    (hw : ∀ S, segmentWeight S = (![3, 7] : Fin 2 → ℕ) (e S)) :
    minVertexCoverWeight (segmentGraph D) segmentWeight = 3 ∧ numPseudoknotsSeg D = 1 := by
  have hw0 : vertexSetWeight (![3, 7] : Fin 2 → ℕ) {0} = 3 := by rw [vertexSetWeight_def]; decide
  refine iso_minWeight_and_card_ex e hw {0} 3 1 (isVertexCover_fin_iff.mpr (by decide)) hw0 rfl
    (fun C' hC' ↦ (hC' (by decide : (completeGraph (Fin 2)).Adj 0 1)).elim
      (fun h ↦ hw0 ▸ vertexSetWeight_le_of_subset ![3, 7] (Finset.singleton_subset_iff.mpr h))
      (fun h ↦ le_trans (by decide : 3 ≤ 7) ((by rw [vertexSetWeight_def]; decide :
        vertexSetWeight (![3, 7] : Fin 2 → ℕ) {1} = 7) ▸
        vertexSetWeight_le_of_subset _ (by simpa))))
    fun C' hC' _ ↦ Finset.one_le_card.mpr <|
      (hC' (by decide : (completeGraph (Fin 2)).Adj 0 1)).elim (⟨0, ·⟩) (⟨1, ·⟩)

private theorem vertexCoverNum_toNat_eq_two_of_witness {V : Type*} {k : ℕ}
    {G : SimpleGraph V} {G' : SimpleGraph (Fin k)} (e : G ≃g G')
    (C₀ : Finset (Fin k)) (hC₀ : G'.IsVertexCover (C₀ : Set (Fin k))) (hc₀ : C₀.card = 2)
    {u₁ v₁ u₂ v₂ : Fin k} (he₁ : G'.Adj u₁ v₁) (he₂ : G'.Adj u₂ v₂)
    (hdisj : u₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ v₁ ≠ v₂) : G.vertexCoverNum.toNat = 2 := by
  rw [SimpleGraph.vertexCoverNum_congr e]
  refine vertexCoverNum_toNat_eq_of_witness G' C₀ 2 hC₀ hc₀ fun C hC ↦ ?_
  rcases hC he₁ with h1 | h1 <;> rcases hC he₂ with h2 | h2 <;>
    exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, by simp_all⟩

end SharedHelpers

/-! ### Example 2.12 / Figure 5: Nested vs. Crossed Repeat Hairpins -/

section RepeatsExamples

/-- Chord list for the nested repeat hairpin diagram (`3`-nesting and `7`-nesting). -/
def repeatsNestList : List (Fin 20 × Fin 20) :=
  [(0, 12), (1, 11), (2, 10), (3, 19), (4, 18), (5, 17), (6, 16), (7, 15), (8, 14), (9, 13)]
/-- Nested repeat hairpin chord diagram (`n = 20`, `b = 10`). -/
def repeatsNestDiagram : PartialMatching 20 10 :=
  partialMatchingOfPairs repeatsNestList (isValidPairList_of_validPairsAux (by decide)) (by decide)
/-- Explicit 2-segment partition list `[3, 7]` of `repeatsNestDiagram`. -/
def repeatsNestParts : List (List (Fin 20 × Fin 20)) :=
  [[(0, 12), (1, 11), (2, 10)], [(3, 19), (4, 18), (5, 17), (6, 16), (7, 15), (8, 14), (9, 13)]]
/-- Exact segment partition of `repeatsNestDiagram` into parts `[3, 7]`. -/
theorem segmentPartition_repeatsNestDiagram :
    (segmentPartition repeatsNestDiagram).parts = (repeatsNestParts.map List.toFinset).toFinset :=
  segmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact `τ = 1` segment partition of `repeatsNestDiagram`. -/
theorem tauSegmentPartition_repeatsNestDiagram_one : (tauSegmentPartition
    repeatsNestDiagram 1).parts = (repeatsNestParts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact augmented segment partition of `repeatsNestDiagram`. -/
theorem augSegmentPartition_repeatsNestDiagram : (augSegmentPartition
    repeatsNestDiagram).parts = (repeatsNestParts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Graph isomorphism `segmentGraph repeatsNestDiagram ≃g completeGraph (Fin 2)`. -/
noncomputable def repeatsNestSegIso : segmentGraph repeatsNestDiagram ≃g completeGraph (Fin 2) :=
  partGraphIsoOfList (segmentGraph_adj repeatsNestDiagram) (completeGraph (Fin 2))
    repeatsNestParts rfl segmentPartition_repeatsNestDiagram (by decide) (by decide)
/-- Transport of `segmentWeight` along `repeatsNestSegIso` to `![3, 7]`. -/
theorem repeatsNestSegIso_weight (S : (segmentPartition repeatsNestDiagram).parts) :
    segmentWeight S = (![3, 7] : Fin 2 → ℕ) (repeatsNestSegIso S) :=
  (segmentWeight_def S).trans
    (card_of_iso_symm repeatsNestSegIso repeatsNestParts rfl (fun _ ↦ rfl) ![3, 7] (by decide) S)
/-- Minimum vertex-cover weight of `segmentGraph repeatsNestDiagram` is `3`. -/
theorem minVertexCoverWeight_repeatsNestDiagram : minVertexCoverWeight
    (segmentGraph repeatsNestDiagram) segmentWeight = 3 :=
  (k2_minWeight_cover_3_7 repeatsNestSegIso repeatsNestSegIso_weight).1
/-- Segment pseudoknot count of `repeatsNestDiagram` is `1`. -/
theorem numPseudoknotsSeg_repeatsNestDiagram : numPseudoknotsSeg repeatsNestDiagram = 1 :=
  (k2_minWeight_cover_3_7 repeatsNestSegIso repeatsNestSegIso_weight).2
/-- Graph isomorphism `tauSegmentGraph repeatsNestDiagram 1 ≃g completeGraph (Fin 2)`. -/
noncomputable def repeatsNestTau1Iso :
    tauSegmentGraph repeatsNestDiagram 1 ≃g completeGraph (Fin 2) :=
  partGraphIsoOfList (tauSegmentGraph_adj repeatsNestDiagram 1) (completeGraph (Fin 2))
    repeatsNestParts rfl tauSegmentPartition_repeatsNestDiagram_one (by decide) (by decide)
/-- Graph isomorphism `augSegmentGraph repeatsNestDiagram ≃g completeGraph (Fin 2)`. -/
noncomputable def repeatsNestAugIso : augSegmentGraph repeatsNestDiagram ≃g completeGraph (Fin 2) :=
  (tauSegmentGraphIsoOfPartsEq (tauSegmentPartition_repeatsNestDiagram_one.trans
    augSegmentPartition_repeatsNestDiagram.symm)).symm.trans repeatsNestTau1Iso
private theorem repeatsNest_tau1_aug : tauMax repeatsNestDiagram = 1 ∧
    numPseudoknotsTau repeatsNestDiagram 1 = 1 ∧ numPseudoknotsAug repeatsNestDiagram = 1 :=
  complete2_tau1_aug repeatsNestTau1Iso (tauSegmentPartition_repeatsNestDiagram_one.trans
    augSegmentPartition_repeatsNestDiagram.symm)
/-- Persistence threshold `tauMax repeatsNestDiagram = 1`. -/
theorem tauMax_repeatsNestDiagram : tauMax repeatsNestDiagram = 1 := repeatsNest_tau1_aug.1
/-- `τ = 1` pseudoknot count of `repeatsNestDiagram` is `1`. -/
theorem numPseudoknotsTau_repeatsNestDiagram_one :
    numPseudoknotsTau repeatsNestDiagram 1 = 1 := repeatsNest_tau1_aug.2.1
/-- Augmented pseudoknot count of `repeatsNestDiagram` is `1`. -/
theorem numPseudoknotsAug_repeatsNestDiagram :
    numPseudoknotsAug repeatsNestDiagram = 1 := repeatsNest_tau1_aug.2.2

/-- Chord list for the crossed repeat hairpin diagram (`3`-crossing and `7`-nesting). -/
def repeatsCrossList : List (Fin 20 × Fin 20) :=
  [(0, 10), (1, 11), (2, 12), (3, 19), (4, 18), (5, 17), (6, 16), (7, 15), (8, 14), (9, 13)]
/-- Crossed repeat hairpin chord diagram (`n = 20`, `b = 10`). -/
def repeatsCrossDiagram : PartialMatching 20 10 :=
  partialMatchingOfPairs repeatsCrossList (isValidPairList_of_validPairsAux (by decide)) (by decide)
/-- Explicit 4-segment partition list `[1, 1, 1, 7]` of `repeatsCrossDiagram`. -/
def repeatsCrossSegParts : List (List (Fin 20 × Fin 20)) :=
  [[(0, 10)], [(1, 11)], [(2, 12)],
   [(3, 19), (4, 18), (5, 17), (6, 16), (7, 15), (8, 14), (9, 13)]]
/-- Explicit 2-part `τ = 1` and augmented segment partition list `[3, 7]` of `repeatsCrossDiagram`.
-/
def repeatsCrossTauParts : List (List (Fin 20 × Fin 20)) :=
  [[(0, 10), (1, 11), (2, 12)], [(3, 19), (4, 18), (5, 17), (6, 16), (7, 15), (8, 14), (9, 13)]]
/-- Exact segment partition of `repeatsCrossDiagram` into parts `[1, 1, 1, 7]`. -/
theorem segmentPartition_repeatsCrossDiagram : (segmentPartition
    repeatsCrossDiagram).parts = (repeatsCrossSegParts.map List.toFinset).toFinset :=
  segmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact `τ = 1` segment partition of `repeatsCrossDiagram`. -/
theorem tauSegmentPartition_repeatsCrossDiagram_one : (tauSegmentPartition
    repeatsCrossDiagram 1).parts = (repeatsCrossTauParts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact augmented segment partition of `repeatsCrossDiagram`. -/
theorem augSegmentPartition_repeatsCrossDiagram : (augSegmentPartition
    repeatsCrossDiagram).parts = (repeatsCrossTauParts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Graph isomorphism `segmentGraph repeatsCrossDiagram ≃g completeGraph (Fin 4)`. -/
noncomputable def repeatsCrossSegIso : segmentGraph repeatsCrossDiagram ≃g completeGraph (Fin 4) :=
  partGraphIsoOfList (segmentGraph_adj repeatsCrossDiagram) (completeGraph (Fin 4))
    repeatsCrossSegParts rfl segmentPartition_repeatsCrossDiagram (by decide) (by decide)
/-- Transport of `segmentWeight` along `repeatsCrossSegIso` to `![1, 1, 1, 7]`. -/
theorem repeatsCrossSegIso_weight (S : (segmentPartition repeatsCrossDiagram).parts) :
    segmentWeight S = (![1, 1, 1, 7] : Fin 4 → ℕ) (repeatsCrossSegIso S) :=
  (segmentWeight_def S).trans (card_of_iso_symm repeatsCrossSegIso repeatsCrossSegParts rfl
    (fun _ ↦ rfl) ![1, 1, 1, 7] (by decide) S)

private theorem k4_minWeight_cover_1_1_1_7 :
    minVertexCoverWeight (segmentGraph repeatsCrossDiagram) segmentWeight = 3 ∧
      numPseudoknotsSeg repeatsCrossDiagram = 3 := by
  have hw012 : vertexSetWeight (![1, 1, 1, 7] : Fin 4 → ℕ) {0, 1, 2} = 3 := by
    rw [vertexSetWeight_def]; decide
  have h7 {C' : Finset (Fin 4)} (h3 : 3 ∈ C') : 7 ≤ vertexSetWeight ![1, 1, 1, 7] C' :=
    (by rw [vertexSetWeight_def]; decide : 7 ≤ vertexSetWeight ![1, 1, 1, 7] {3}).trans
      (vertexSetWeight_le_of_subset _ (Finset.singleton_subset_iff.mpr h3))
  have hsub {C' : Finset (Fin 4)} (hC' : (completeGraph (Fin 4)).IsVertexCover (C' : Set (Fin 4)))
      (h3 : 3 ∉ C') : ({0, 1, 2} : Finset (Fin 4)) ⊆ C' := fun x hx ↦
    (hC' (id (fun h ↦ absurd (h ▸ hx) (by decide)) :
      (completeGraph (Fin 4)).Adj x 3)).resolve_right h3
  refine iso_minWeight_and_card_ex repeatsCrossSegIso repeatsCrossSegIso_weight {0, 1, 2} 3 3
    (isVertexCover_fin_iff.mpr (by decide)) hw012 (by decide)
    (fun C' hC' ↦ if h3 : 3 ∈ C' then (by decide : 3 ≤ 7).trans (h7 h3)
      else hw012.le.trans (vertexSetWeight_le_of_subset ![1, 1, 1, 7] (hsub hC' h3)))
    (fun C' hC' hw' ↦ if h3 : 3 ∈ C' then absurd (hw' ▸ h7 h3) (by decide)
      else (by decide : ({0, 1, 2} : Finset (Fin 4)).card = 3) ▸ Finset.card_le_card (hsub hC' h3))

/-- Minimum vertex-cover weight of `segmentGraph repeatsCrossDiagram` is `3`. -/
theorem minVertexCoverWeight_repeatsCrossDiagram : minVertexCoverWeight
    (segmentGraph repeatsCrossDiagram) segmentWeight = 3 := k4_minWeight_cover_1_1_1_7.1
/-- Segment pseudoknot count of `repeatsCrossDiagram` is `3`. -/
theorem numPseudoknotsSeg_repeatsCrossDiagram :
    numPseudoknotsSeg repeatsCrossDiagram = 3 := k4_minWeight_cover_1_1_1_7.2
/-- Graph isomorphism `tauSegmentGraph repeatsCrossDiagram 1 ≃g completeGraph (Fin 2)`. -/
noncomputable def repeatsCrossTau1Iso :
    tauSegmentGraph repeatsCrossDiagram 1 ≃g completeGraph (Fin 2) :=
  partGraphIsoOfList (tauSegmentGraph_adj repeatsCrossDiagram 1) (completeGraph (Fin 2))
    repeatsCrossTauParts rfl tauSegmentPartition_repeatsCrossDiagram_one (by decide) (by decide)
/-- Vertex weight transport along `repeatsCrossTau1Iso` to `![3, 7]`. -/
theorem repeatsCrossTau1Iso_weight (S : (tauSegmentPartition repeatsCrossDiagram 1).parts) :
    S.1.card = (![3, 7] : Fin 2 → ℕ) (repeatsCrossTau1Iso S) :=
  card_of_iso_symm repeatsCrossTau1Iso repeatsCrossTauParts rfl (fun _ ↦ rfl) ![3, 7] (by decide) S
/-- Graph isomorphism `augSegmentGraph repeatsCrossDiagram ≃g completeGraph (Fin 2)`. -/
noncomputable def repeatsCrossAugIso :
    augSegmentGraph repeatsCrossDiagram ≃g completeGraph (Fin 2) :=
  (tauSegmentGraphIsoOfPartsEq (tauSegmentPartition_repeatsCrossDiagram_one.trans
    augSegmentPartition_repeatsCrossDiagram.symm)).symm.trans repeatsCrossTau1Iso
private theorem repeatsCross_tau1_aug : tauMax repeatsCrossDiagram = 1 ∧
    numPseudoknotsTau repeatsCrossDiagram 1 = 1 ∧ numPseudoknotsAug repeatsCrossDiagram = 1 :=
  complete2_tau1_aug repeatsCrossTau1Iso (tauSegmentPartition_repeatsCrossDiagram_one.trans
    augSegmentPartition_repeatsCrossDiagram.symm)
/-- Persistence threshold `tauMax repeatsCrossDiagram = 1`. -/
theorem tauMax_repeatsCrossDiagram : tauMax repeatsCrossDiagram = 1 := repeatsCross_tau1_aug.1
/-- `τ = 1` pseudoknot count of `repeatsCrossDiagram` is `1`. -/
theorem numPseudoknotsTau_repeatsCrossDiagram_one :
    numPseudoknotsTau repeatsCrossDiagram 1 = 1 := repeatsCross_tau1_aug.2.1
/-- Augmented pseudoknot count of `repeatsCrossDiagram` is `1`. -/
theorem numPseudoknotsAug_repeatsCrossDiagram :
    numPseudoknotsAug repeatsCrossDiagram = 1 := repeatsCross_tau1_aug.2.2

/-- Both `repeatsNestDiagram` and `repeatsCrossDiagram` have `2` augmented segments (`K_2` with
weights `[3, 7]`) and therefore augmented pseudoknot count `1` (rather than `2`). -/
theorem repeats_aug_size_one :
    numPseudoknotsAug repeatsNestDiagram = 1 ∧
      numPseudoknotsAug repeatsCrossDiagram = 1 ∧
      (augSegmentPartition repeatsNestDiagram).parts.card = 2 ∧
      (augSegmentPartition repeatsCrossDiagram).parts.card = 2 := by
  refine ⟨numPseudoknotsAug_repeatsNestDiagram, numPseudoknotsAug_repeatsCrossDiagram, ?_, ?_⟩
  · rw [augSegmentPartition_repeatsNestDiagram, List.toFinset_card_of_nodup (by decide)]
    decide
  · rw [augSegmentPartition_repeatsCrossDiagram, List.toFinset_card_of_nodup (by decide)]
    decide

end RepeatsExamples

/-! ### Table 2 Zero-Pseudoknot Drop and Section 4.1 Large-Gap $\tau_m$ Family -/

section ZeroPKDropAndLargeGap

private def k3List : List (Fin 6 × Fin 6) := [(0, 3), (1, 4), (2, 5)]
private theorem k3ChordDiagram_arcs_eq_list : k3ChordDiagram.arcs = k3List.toFinset := by
  rw [k3ChordDiagram_arcs]; decide
/-- Single-part `τ = 1` segment partition of `k3ChordDiagram`. -/
theorem tauSegmentPartition_k3ChordDiagram_one :
    (tauSegmentPartition k3ChordDiagram 1).parts = {k3ChordDiagram.arcs} := by
  simpa [k3ChordDiagram_arcs_eq_list] using tauSegmentPartition_parts_of_checkPartList (τ := 1)
    (Ps := [k3List]) k3ChordDiagram_arcs_eq_list (by decide)
/-- Single-part augmented segment partition of `k3ChordDiagram`. -/
theorem augSegmentPartition_k3ChordDiagram :
    (augSegmentPartition k3ChordDiagram).parts = {k3ChordDiagram.arcs} := by
  simpa [augSegmentPartition_def, k3ChordDiagram_arcs_eq_list] using
    tauSegmentPartition_parts_of_checkPartList (τ := 6) (Ps := [k3List])
      k3ChordDiagram_arcs_eq_list (by decide)
/-- Persistence threshold `tauMax k3ChordDiagram = 1`. -/
theorem tauMax_k3ChordDiagram : tauMax k3ChordDiagram = 1 :=
  le_antisymm (tauMax_min le_rfl (Finpartition.ext (tauSegmentPartition_k3ChordDiagram_one.trans
    augSegmentPartition_k3ChordDiagram.symm))) (one_le_tauMax k3ChordDiagram)
/-- `τ = 1` pseudoknot count of `k3ChordDiagram` drops to `0`. -/
theorem numPseudoknotsTau_k3ChordDiagram_one : numPseudoknotsTau k3ChordDiagram 1 = 0 := by
  rw [numPseudoknotsTau_eq_zero_iff]; rintro ⟨S₁, S₂, hadj⟩
  have hm (S : (tauSegmentPartition k3ChordDiagram 1).parts) : S.1 = k3ChordDiagram.arcs :=
    Finset.mem_singleton.mp (tauSegmentPartition_k3ChordDiagram_one ▸ S.2)
  exact hadj.ne (Subtype.ext ((hm S₁).trans (hm S₂).symm))
/-- Augmented pseudoknot count of `k3ChordDiagram` is `0`. -/
theorem numPseudoknotsAug_k3ChordDiagram : numPseudoknotsAug k3ChordDiagram = 0 := by
  rw [← numPseudoknotsTau_eq_numPseudoknotsAug_of_tauMax_le tauMax_k3ChordDiagram.le,
    numPseudoknotsTau_k3ChordDiagram_one]
/-- Complete `2 -> 0` pseudoknot drop on `k3ChordDiagram`. -/
theorem k3ChordDiagram_zeroPK_drop : numPseudoknotsSeg k3ChordDiagram = 2 ∧
    numPseudoknotsTau k3ChordDiagram 1 = 0 ∧ numPseudoknotsAug k3ChordDiagram = 0 :=
  ⟨numPseudoknotsSeg_k3ChordDiagram, numPseudoknotsTau_k3ChordDiagram_one,
    numPseudoknotsAug_k3ChordDiagram⟩

/-- Outer chord `(0, 2 * g + 3)` of the parametric large-gap interior-loop family. -/
def largeGapOuter (g : ℕ) : Fin (2 * g + 4) × Fin (2 * g + 4) :=
  (⟨0, by omega⟩, ⟨2 * g + 3, by omega⟩)
/-- Inner chord `(g + 1, g + 2)` of the parametric large-gap interior-loop family. -/
def largeGapInner (g : ℕ) : Fin (2 * g + 4) × Fin (2 * g + 4) :=
  (⟨g + 1, by omega⟩, ⟨g + 2, by omega⟩)
/-- Two-chord list `[largeGapOuter g, largeGapInner g]`. -/
def largeGapList (g : ℕ) : List (Fin (2 * g + 4) × Fin (2 * g + 4)) :=
  [largeGapOuter g, largeGapInner g]
/-- Validity proof for `largeGapList g`. -/
theorem isValidPairList_largeGapList (g : ℕ) : IsValidPairList (largeGapList g) := by
  refine ⟨fun p hp ↦ (List.mem_cons.mp hp).elim (· ▸ by simp [largeGapOuter, Fin.lt_def])
    fun h ↦ by simp only [List.mem_singleton] at h; subst h; simp [largeGapInner, Fin.lt_def], ?_⟩
  change List.Nodup
    [(largeGapOuter g).1, (largeGapOuter g).2, (largeGapInner g).1, (largeGapInner g).2]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, largeGapOuter, largeGapInner, Fin.ext_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, not_false⟩ <;> omega
/-- Parametric interior-loop chord diagram `largeGapDiagram g` on `2 * g + 4` bases. -/
def largeGapDiagram (g : ℕ) : PartialMatching (2 * g + 4) 2 :=
  partialMatchingOfPairs (largeGapList g) (isValidPairList_largeGapList g) rfl
/-- Exact chord set `{largeGapOuter g, largeGapInner g}` of `largeGapDiagram g`. -/
theorem largeGapDiagram_arcs (g : ℕ) :
    (largeGapDiagram g).arcs = {largeGapOuter g, largeGapInner g} := by
  change (partialMatchingOfPairs (largeGapList g) (isValidPairList_largeGapList g) rfl).arcs = _
  rw [partialMatchingOfPairs_arcs]; simp [largeGapList]
/-- Chord distance between `largeGapOuter g` and `largeGapInner g` is `g + 1`. -/
theorem chordDist_largeGap (g : ℕ) : chordDist (largeGapOuter g) (largeGapInner g) = g + 1 := by
  rw [chordDist_def]; simp only [largeGapOuter, largeGapInner, Nat.dist]; omega

private theorem not_isChordObstructed_largeGap (g : ℕ) :
    ¬ IsChordObstructed (largeGapDiagram g) (largeGapOuter g) (largeGapInner g) := by
  rw [isChordObstructed_def]; rintro ⟨w, hw, hmem⟩
  rw [largeGapDiagram_arcs, Finset.mem_insert, Finset.mem_singleton] at hw
  have h1 : (largeGapOuter g).1 < (largeGapInner g).1 := by
    simp [largeGapOuter, largeGapInner, Fin.lt_def]
  have h2 : (largeGapInner g).2 < (largeGapOuter g).2 := by
    simp [largeGapOuter, largeGapInner, Fin.lt_def]; omega
  simp only [mem_chordBetweenSet_iff, Set.uIoo_of_lt h1, Set.uIoo_of_gt h2, Set.mem_Ioo] at hmem
  rcases hw with rfl | rfl <;> rcases hmem with (⟨a, b⟩ | ⟨a, b⟩) | (⟨a, b⟩ | ⟨a, b⟩) <;>
    simp only [largeGapOuter, largeGapInner, Fin.lt_def] at a b <;> omega

private theorem tauStep_largeGap_iff (g τ : ℕ) (u v : Fin (2 * g + 4) × Fin (2 * g + 4)) :
    TauStep (largeGapDiagram g) τ u v ↔ u = largeGapOuter g ∧ v = largeGapInner g ∧ g + 1 ≤ τ := by
  rw [tauStep_def]; refine ⟨?_, fun ⟨hu, hv, hτ⟩ ↦ ?_⟩
  · rintro ⟨hu, hv, hlt, _, hd, _⟩
    rw [largeGapDiagram_arcs, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> first
      | exact absurd hlt (lt_irrefl _) | exact ⟨rfl, rfl, chordDist_largeGap g ▸ hd⟩
      | (simp only [largeGapOuter, largeGapInner, Fin.lt_def] at hlt; omega)
  · subst hu hv; exact ⟨by rw [largeGapDiagram_arcs]; simp, by rw [largeGapDiagram_arcs]; simp,
      by simp [largeGapOuter, largeGapInner, Fin.lt_def],
      Or.inl (by rw [areNesting_def]; left; simp [largeGapOuter, largeGapInner, Fin.lt_def]; omega),
      (chordDist_largeGap g).le.trans hτ, not_isChordObstructed_largeGap g⟩

/-- Arbitrary-gap persistence theorem: `tauMax (largeGapDiagram g) = g + 1`. -/
theorem tauMax_largeGapDiagram (g : ℕ) : tauMax (largeGapDiagram g) = g + 1 := by
  have hstep : TauStep (largeGapDiagram g) (g + 1) = TauStep (largeGapDiagram g) (2 * g + 4) := by
    ext u v; simp only [tauStep_largeGap_iff]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ le_rfl⟩
  refine le_antisymm (tauMax_min (by omega) ((tauSegmentPartition_congr_step hstep).trans
    (augSegmentPartition_def (largeGapDiagram g)).symm)) ?_
  by_contra! hlt
  obtain ⟨S, hS, hc1⟩ := (augSegmentPartition (largeGapDiagram g)).exists_mem
    (by rw [largeGapDiagram_arcs]; simp : largeGapOuter g ∈ (largeGapDiagram g).arcs)
  have hc2 : largeGapInner g ∈ S := (mem_part_tauSegmentPartition_iff hS hc1 _).mpr
    ⟨by rw [largeGapDiagram_arcs]; simp, Relation.EqvGen.rel _ _
      ((tauStep_largeGap_iff g (2 * g + 4) _ _).mpr ⟨rfl, rfl, by omega⟩)⟩
  have hST : S ∈ (tauSegmentPartition (largeGapDiagram g) (tauMax (largeGapDiagram g))).parts :=
    (congrArg Finpartition.parts (tauSegmentPartition_tauMax (largeGapDiagram g))).symm ▸ hS
  have heq : ∀ x y, Relation.EqvGen (TauStep (largeGapDiagram g) (tauMax (largeGapDiagram g)))
      x y → x = y := fun x y hxy ↦ by
    induction hxy with
    | rel _ _ huv => obtain ⟨_, _, hge⟩ := (tauStep_largeGap_iff g _ _ _).mp huv; omega
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  have h0 := congrArg (fun p ↦ p.1.1)
    (heq _ _ ((mem_part_tauSegmentPartition_iff hST hc1 _).mp hc2).2)
  simp [largeGapOuter, largeGapInner] at h0

/-- For `1 ≤ g`, both gaps `(1)` and `(g + 3)` of `largeGapDiagram g` are interior loop bases. -/
theorem isInteriorLoopBase_largeGapDiagram {g : ℕ} (hg : 1 ≤ g) :
    IsInteriorLoopBase (largeGapDiagram g) ⟨1, by omega⟩ ∧
      IsInteriorLoopBase (largeGapDiagram g) ⟨g + 3, by omega⟩ := by
  have hc1D : largeGapOuter g ∈ (largeGapDiagram g).arcs := by rw [largeGapDiagram_arcs]; simp
  have hc2D : largeGapInner g ∈ (largeGapDiagram g).arcs := by rw [largeGapDiagram_arcs]; simp
  obtain ⟨S, hS, hc1S⟩ := (segmentPartition (largeGapDiagram g)).exists_mem hc1D
  have hc2S : largeGapInner g ∈ S := (mem_part_segmentPartition_iff hS hc1S _).mpr
    ⟨hc2D, Relation.EqvGen.rel _ _ ((segStep_def _ _ _).mpr ⟨hc1D, hc2D,
      by simp [largeGapOuter, largeGapInner, Fin.lt_def],
      by simp [largeGapOuter, largeGapInner, Fin.lt_def]; omega, not_isChordObstructed_largeGap g⟩)⟩
  have hcon : AreConsecutiveInSegment S (largeGapOuter g) (largeGapInner g) :=
    ⟨hc1S, hc2S, by simp [largeGapOuter, largeGapInner, Fin.lt_def], fun c hc ↦ by
      rcases (by simpa [largeGapDiagram_arcs] using
        (segmentPartition (largeGapDiagram g)).le hS hc) with rfl | rfl <;> simp⟩
  have mkB (y : Fin (2 * g + 4)) (hy : y ∈ Set.Ioo (largeGapOuter g).1 (largeGapInner g).1 ∪
      Set.Ioo (largeGapInner g).2 (largeGapOuter g).2) :
      IsInteriorLoopBase (largeGapDiagram g) y :=
    ⟨isUnpairedBase_of_mem_consecutive_gap hS hcon hy, S, hS, _, _, hcon, hy,
      (Ioo_fin_nonempty_iff _ _).mpr (by simp [largeGapOuter, largeGapInner]; omega),
      (Ioo_fin_nonempty_iff _ _).mpr (by simp [largeGapOuter, largeGapInner]; omega)⟩
  exact ⟨mkB ⟨1, by omega⟩ (Or.inl ⟨by simp [largeGapOuter],
      by simp [largeGapInner, Fin.lt_def]; omega⟩),
    mkB ⟨g + 3, by omega⟩ (Or.inr ⟨by simp [largeGapInner, Fin.lt_def],
      by simp [largeGapOuter, Fin.lt_def]; omega⟩)⟩

end ZeroPKDropAndLargeGap

/-! ### Examples 2.10 & 3.3 / Figures 3 & 6: Transfer RNA `PDB_652` -/

section PDB652Examples

/-- The 28 base-pair chords of *Escherichia coli* tRNA `PDB_652` on `Fin 74`. -/
def pdb652List : List (Fin 74 × Fin 74) :=
  [(1, 73), (2, 72), (3, 71), (4, 70), (5, 69), (6, 68), (7, 67), (8, 14),
   (10, 26), (11, 25), (12, 24), (13, 23), (15, 49), (19, 56), (20, 57),
   (27, 45), (28, 44), (29, 43), (30, 42), (31, 41), (32, 40), (33, 39),
   (50, 66), (51, 65), (52, 64), (53, 63), (54, 62), (55, 59)]
/-- Length of `pdb652List` is `28`. -/
theorem pdb652List_length : pdb652List.length = 28 := rfl
/-- Decidable validity check for `pdb652List`. -/
theorem validPairsAux_pdb652List : validPairsAux [] pdb652List = true := by decide
/-- Linear chord diagram `PartialMatching 74 28` for `PDB_652`. -/
def pdb652Diagram : PartialMatching 74 28 :=
  partialMatchingOfPairs pdb652List (isValidPairList_of_validPairsAux validPairsAux_pdb652List)
    pdb652List_length

/-- Explicit 8-segment partition list `[7, 1, 4, 1, 1, 1, 7, 6]` of `pdb652Diagram`. -/
def pdb652SegParts : List (List (Fin 74 × Fin 74)) :=
  [[(1, 73), (2, 72), (3, 71), (4, 70), (5, 69), (6, 68), (7, 67)], [(8, 14)],
   [(10, 26), (11, 25), (12, 24), (13, 23)], [(15, 49)], [(19, 56)], [(20, 57)],
   [(27, 45), (28, 44), (29, 43), (30, 42), (31, 41), (32, 40), (33, 39)],
   [(50, 66), (51, 65), (52, 64), (53, 63), (54, 62), (55, 59)]]
/-- Explicit 8-part `τ = 1, 2` segment partition list of `pdb652Diagram`. -/
def pdb652Tau1Parts : List (List (Fin 74 × Fin 74)) :=
  [[(1, 73), (2, 72), (3, 71), (4, 70), (5, 69), (6, 68), (7, 67)], [(8, 14)],
   [(10, 26), (11, 25), (12, 24), (13, 23)], [(15, 49)], [(19, 56), (20, 57)],
   [(27, 45), (28, 44), (29, 43), (30, 42), (31, 41), (32, 40), (33, 39)],
   [(50, 66), (51, 65), (52, 64), (53, 63), (54, 62)], [(55, 59)]]
/-- Explicit 7-part augmented (`τ ≥ 3`) segment partition list of `pdb652Diagram`. -/
def pdb652AugParts : List (List (Fin 74 × Fin 74)) :=
  [[(1, 73), (2, 72), (3, 71), (4, 70), (5, 69), (6, 68), (7, 67)], [(8, 14)],
   [(10, 26), (11, 25), (12, 24), (13, 23)], [(15, 49)], [(19, 56), (20, 57)],
   [(27, 45), (28, 44), (29, 43), (30, 42), (31, 41), (32, 40), (33, 39)],
   [(50, 66), (51, 65), (52, 64), (53, 63), (54, 62), (55, 59)]]
/-- Exact 8-segment partition of `pdb652Diagram`. -/
theorem segmentPartition_pdb652Diagram :
    (segmentPartition pdb652Diagram).parts = (pdb652SegParts.map List.toFinset).toFinset :=
  segmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact `τ = 1` segment partition of `pdb652Diagram`. -/
theorem tauSegmentPartition_pdb652Diagram_one :
    (tauSegmentPartition pdb652Diagram 1).parts = (pdb652Tau1Parts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact `τ = 2` segment partition of `pdb652Diagram`. -/
theorem tauSegmentPartition_pdb652Diagram_two :
    (tauSegmentPartition pdb652Diagram 2).parts = (pdb652Tau1Parts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact `τ = 3` segment partition of `pdb652Diagram`. -/
theorem tauSegmentPartition_pdb652Diagram_three :
    (tauSegmentPartition pdb652Diagram 3).parts = (pdb652AugParts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Exact augmented segment partition of `pdb652Diagram`. -/
theorem augSegmentPartition_pdb652Diagram :
    (augSegmentPartition pdb652Diagram).parts = (pdb652AugParts.map List.toFinset).toFinset :=
  tauSegmentPartition_parts_of_checkPartList (partialMatchingOfPairs_arcs _ _ _) (by decide)
/-- Equality between the `τ = 3` and augmented segment partitions of `pdb652Diagram`. -/
theorem tauSegmentPartition_pdb652Diagram_three_eq_aug :
    tauSegmentPartition pdb652Diagram 3 = augSegmentPartition pdb652Diagram :=
  Finpartition.ext
    (tauSegmentPartition_pdb652Diagram_three.trans augSegmentPartition_pdb652Diagram.symm)
/-- Persistence threshold `tauMax pdb652Diagram = 3`. -/
theorem tauMax_pdb652Diagram : tauMax pdb652Diagram = 3 := by
  refine le_antisymm (tauMax_min (by decide) tauSegmentPartition_pdb652Diagram_three_eq_aug) ?_
  by_contra! hlt
  have heq := congrArg (fun F ↦ F.parts.card)
    (tauSegmentPartition_eq_augSegmentPartition_of_tauMax_le (D := pdb652Diagram) (τ := 2)
      (by have := one_le_tauMax pdb652Diagram; omega))
  rw [tauSegmentPartition_pdb652Diagram_two, augSegmentPartition_pdb652Diagram,
    List.toFinset_card_of_nodup (by decide), List.toFinset_card_of_nodup (by decide)] at heq
  exact absurd heq (by decide)

/-- 8-vertex segment graph of `pdb652Diagram`. -/
def pdb652SegGraph : SimpleGraph (Fin 8) :=
  graphOfEdgeList [(1, 2), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (4, 7), (5, 7)]
    (by decide)
/-- Decidable adjacency instance for `pdb652SegGraph`. -/
instance instDecidableRelPdb652SegGraphAdj : DecidableRel pdb652SegGraph.Adj :=
  instDecidableRelGraphOfEdgeList _ _
/-- Segment weight vector `![7, 1, 4, 1, 1, 1, 7, 6]` of `pdb652Diagram`. -/
def pdb652SegWeights : Fin 8 → ℕ := ![7, 1, 4, 1, 1, 1, 7, 6]
/-- Graph isomorphism `segmentGraph pdb652Diagram ≃g pdb652SegGraph`. -/
noncomputable def pdb652SegIso : segmentGraph pdb652Diagram ≃g pdb652SegGraph :=
  partGraphIsoOfList (segmentGraph_adj pdb652Diagram) pdb652SegGraph pdb652SegParts rfl
    segmentPartition_pdb652Diagram (by decide) (by decide)
/-- Transport of `segmentWeight` along `pdb652SegIso` to `pdb652SegWeights`. -/
theorem pdb652SegIso_weight (S : (segmentPartition pdb652Diagram).parts) :
    segmentWeight S = pdb652SegWeights (pdb652SegIso S) :=
  (segmentWeight_def S).trans
    (card_of_iso_symm pdb652SegIso pdb652SegParts rfl (fun _ ↦ rfl) pdb652SegWeights (by decide) S)

/-- Vertex covers of `pdb652SegGraph` have weight `≥ 4`, with equality only at `{1, 3, 4, 5}`. -/
theorem pdb652SegGraph_cover_lower_bound (C : Finset (Fin 8))
    (hC : pdb652SegGraph.IsVertexCover (C : Set (Fin 8))) :
    4 ≤ vertexSetWeight pdb652SegWeights C ∧
      (vertexSetWeight pdb652SegWeights C = 4 → C = {1, 3, 4, 5}) := by
  have h3w {a b c : Fin 8} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
      (hw : 6 ≤ vertexSetWeight pdb652SegWeights {a, b, c}) :
      6 ≤ vertexSetWeight pdb652SegWeights C :=
    hw.trans (vertexSetWeight_le_of_subset _ (by simp [Finset.insert_subset_iff, ha, hb, hc]))
  by_cases h2 : (2 : Fin 8) ∈ C
  · have hw6 : 6 ≤ vertexSetWeight pdb652SegWeights C := by
      by_cases h3 : (3 : Fin 8) ∈ C
      · exact (hC (by decide : pdb652SegGraph.Adj 4 5)).elim
          (fun h4 ↦ h3w h2 h3 h4 (by rw [vertexSetWeight_def]; decide))
          (fun h5 ↦ h3w h2 h3 h5 (by rw [vertexSetWeight_def]; decide))
      · exact h3w h2 ((hC (by decide : pdb652SegGraph.Adj 3 4)).resolve_left h3)
          ((hC (by decide : pdb652SegGraph.Adj 3 5)).resolve_left h3)
          (by rw [vertexSetWeight_def]; decide)
    exact ⟨by omega, fun _ ↦ by omega⟩
  · have hsub : ({1, 3, 4, 5} : Finset (Fin 8)) ⊆ C := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, ← Finset.mem_coe]
      exact ⟨(hC (by decide : pdb652SegGraph.Adj 1 2)).resolve_right h2,
        (hC (by decide : pdb652SegGraph.Adj 2 3)).resolve_left h2,
        (hC (by decide : pdb652SegGraph.Adj 2 4)).resolve_left h2,
        (hC (by decide : pdb652SegGraph.Adj 2 5)).resolve_left h2⟩
    refine ⟨(by rw [vertexSetWeight_def]; decide :
        4 ≤ vertexSetWeight pdb652SegWeights {1, 3, 4, 5}).trans
        (vertexSetWeight_le_of_subset pdb652SegWeights hsub), fun hweq ↦ ?_⟩
    have hcard : C.card ≤ vertexSetWeight pdb652SegWeights C := by
      rw [vertexSetWeight_def]; simpa using Finset.sum_le_sum (s := C) fun i _ ↦
        (by fin_cases i <;> decide : 1 ≤ pdb652SegWeights i)
    have hc4 : ({1, 3, 4, 5} : Finset (Fin 8)).card = 4 := by decide
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private theorem pdb652_minWeight_cover_4 :
    minVertexCoverWeight (segmentGraph pdb652Diagram) segmentWeight = 4 ∧
      numPseudoknotsSeg pdb652Diagram = 4 :=
  iso_minWeight_and_card_ex pdb652SegIso pdb652SegIso_weight {1, 3, 4, 5} 4 4
    (isVertexCover_fin_iff.mpr (by decide)) (by rw [vertexSetWeight_def]; decide) (by decide)
    (fun C' hC' ↦ (pdb652SegGraph_cover_lower_bound C' hC').1)
    (fun C' hC' hw' ↦ by rw [(pdb652SegGraph_cover_lower_bound C' hC').2 hw']; decide)
/-- Minimum vertex-cover weight of `segmentGraph pdb652Diagram` is `4`. -/
theorem minVertexCoverWeight_pdb652Diagram :
    minVertexCoverWeight (segmentGraph pdb652Diagram) segmentWeight = 4 :=
  pdb652_minWeight_cover_4.1
/-- Segment pseudoknot count of `pdb652Diagram` is `4`. -/
theorem numPseudoknotsSeg_pdb652Diagram :
    numPseudoknotsSeg pdb652Diagram = 4 := pdb652_minWeight_cover_4.2

/-- The unique minimum-weight vertex cover `{1, 3, 4, 5}` (1-based `{2, 4, 5, 6}`) of `PDB_652`. -/
noncomputable def pdb652MinCover : Finset (segmentPartition pdb652Diagram).parts :=
  ({1, 3, 4, 5} : Finset (Fin 8)).map pdb652SegIso.symm.toEquiv.toEmbedding
private theorem pdb652_sum_map_weight (A : Finset (Fin 8)) :
    vertexSetWeight segmentWeight (A.map pdb652SegIso.symm.toEquiv.toEmbedding) =
      vertexSetWeight pdb652SegWeights A := by
  rw [vertexSetWeight_def, vertexSetWeight_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, pdb652SegIso_weight,
      pdb652SegIso.apply_symm_apply]
/-- `pdb652MinCover` is the unique minimum-weight vertex cover of `segmentGraph pdb652Diagram`. -/
theorem pdb652MinCover_isMinWeightVertexCover :
    (segmentGraph pdb652Diagram).IsVertexCover (pdb652MinCover : Set _) ∧
      vertexSetWeight segmentWeight pdb652MinCover = 4 ∧ pdb652MinCover.card = 4 ∧
      ∀ C' : Finset (segmentPartition pdb652Diagram).parts,
        (segmentGraph pdb652Diagram).IsVertexCover (C' : Set _) →
        4 ≤ vertexSetWeight segmentWeight C' ∧
          (vertexSetWeight segmentWeight C' = 4 → C' = pdb652MinCover) := by
  refine ⟨isVertexCover_map_iso pdb652SegIso.symm (isVertexCover_fin_iff.mpr (by decide)),
    by rw [pdb652MinCover, pdb652_sum_map_weight, vertexSetWeight_def]; decide,
    (Finset.card_map _).trans (by decide), fun C' hC' ↦ ?_⟩
  let D' : Finset (Fin 8) := C'.map pdb652SegIso.toEquiv.toEmbedding
  have hwt : vertexSetWeight pdb652SegWeights D' = vertexSetWeight segmentWeight C' := by
    rw [vertexSetWeight_def, vertexSetWeight_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun S _ ↦ (pdb652SegIso_weight S).symm
  obtain ⟨hlb, huniq⟩ :=
    pdb652SegGraph_cover_lower_bound D' (isVertexCover_map_iso pdb652SegIso hC')
  refine ⟨hwt ▸ hlb, fun hw4 ↦ ?_⟩
  simpa [D', Finset.map_map, pdb652MinCover] using
    congrArg (Finset.map pdb652SegIso.symm.toEquiv.toEmbedding) (huniq (hwt.trans hw4))
/-- `findPKsSeg` selects the unique minimum-weight cover `pdb652MinCover` on `PDB_652`. -/
theorem findPKsSeg_pdb652Diagram : findPKsSeg pdb652Diagram = pdb652MinCover := by
  obtain ⟨hvc, hw, _⟩ :=
    (mem_findPKsSegCandidates_iff pdb652Diagram (findPKsSeg pdb652Diagram)).mp
      (findPKsSeg_mem_candidates pdb652Diagram)
  exact (pdb652MinCover_isMinWeightVertexCover.2.2.2 (findPKsSeg pdb652Diagram) hvc).2
    (hw.trans minVertexCoverWeight_pdb652Diagram)

/-- Deleting the chords of `findPKsSeg pdb652Diagram` yields a crossingless chord diagram. -/
theorem isCrossingless_deleteChords_findPKsSeg_pdb652Diagram :
    IsCrossingless
      (deleteChords pdb652Diagram ((findPKsSeg pdb652Diagram).biUnion Subtype.val)) :=
  isCrossingless_deleteChords_of_isVertexCover_segmentGraph
    ((mem_findPKsSegCandidates_iff pdb652Diagram (findPKsSeg pdb652Diagram)).mp
      (findPKsSeg_mem_candidates pdb652Diagram)).1

/-- Complementary PK-segment independent set `{2, 7}` (1-based `{3, 8}`) of `PDB_652`. -/
noncomputable def pdb652MaxPKIndepSet : Finset {S : (segmentPartition pdb652Diagram).parts //
    IsPKSegment pdb652Diagram S} := Finset.univ.filter fun S ↦ S.1 ∉ pdb652MinCover
/-- Underlying segment set of `pdb652MaxPKIndepSet` corresponds to `{2, 7}`. -/
theorem pdb652MaxPKIndepSet_eq_pair :
    pdb652MaxPKIndepSet.image Subtype.val =
      ({2, 7} : Finset (Fin 8)).map pdb652SegIso.symm.toEquiv.toEmbedding := by
  ext S; simp only [pdb652MaxPKIndepSet, pdb652MinCover, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨⟨S', T, hT⟩, hnot, rfl⟩
    exact ⟨pdb652SegIso S', (by decide : ∀ i j : Fin 8, pdb652SegGraph.Adj i j →
        i ∉ ({1, 3, 4, 5} : Finset (Fin 8)) → i ∈ ({2, 7} : Finset (Fin 8)))
      _ _ (pdb652SegIso.map_rel_iff.mpr hT)
      fun hm ↦ hnot ⟨pdb652SegIso S', hm, pdb652SegIso.symm_apply_apply S'⟩,
      pdb652SegIso.symm_apply_apply S'⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hij⟩ :=
      (by decide : ∀ i ∈ ({2, 7} : Finset (Fin 8)), ∃ j : Fin 8, pdb652SegGraph.Adj i j) i hi
    refine ⟨⟨pdb652SegIso.symm i, ⟨pdb652SegIso.symm j, pdb652SegIso.symm.map_rel_iff.mpr hij⟩⟩,
      fun ⟨k, hk, hki⟩ ↦ ?_, rfl⟩
    obtain rfl : k = i := pdb652SegIso.symm.injective hki
    exact (by decide : ∀ k ∈ ({2, 7} : Finset (Fin 8)),
      k ∉ ({1, 3, 4, 5} : Finset (Fin 8))) k hi hk
/-- `pdb652MaxPKIndepSet` is a maximum-weight independent set (weight `10`, card `2`) in
`pkSegmentGraph pdb652Diagram`. -/
theorem pdb652MaxPKIndepSet_isMaxWeightIndepSet :
    (pkSegmentGraph pdb652Diagram).IsIndepSet (pdb652MaxPKIndepSet : Set _) ∧
      vertexSetWeight pkSegmentWeight pdb652MaxPKIndepSet = 10 ∧
      pdb652MaxPKIndepSet.card = 2 ∧
      ∀ I' : Finset {S : (segmentPartition pdb652Diagram).parts // IsPKSegment pdb652Diagram S},
        (pkSegmentGraph pdb652Diagram).IsIndepSet (I' : Set _) →
        vertexSetWeight pkSegmentWeight I' ≤ 10 := by
  obtain ⟨hvc, hw4, _, hmin⟩ := pdb652MinCover_isMinWeightVertexCover
  have hdual := (isMinWeightVertexCover_segmentGraph_iff_compl_pkIndepSet
    pdb652Diagram pdb652MinCover).mp ⟨hvc, fun C' hC' ↦ hw4.symm ▸ (hmin C' hC').1⟩
  have hwt : vertexSetWeight pkSegmentWeight pdb652MaxPKIndepSet = 10 := by
    have hsum : vertexSetWeight pkSegmentWeight pdb652MaxPKIndepSet =
        vertexSetWeight segmentWeight (pdb652MaxPKIndepSet.image Subtype.val) := by
      rw [vertexSetWeight_def, vertexSetWeight_def, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
      rfl
    rw [hsum, pdb652MaxPKIndepSet_eq_pair, pdb652_sum_map_weight, vertexSetWeight_def]; decide
  refine ⟨hdual.2.1, hwt, ?_, fun I' hI' ↦ (hdual.2.2 I' hI').trans_eq hwt⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, pdb652MaxPKIndepSet_eq_pair,
    Finset.card_map]; decide

/-- For `PDB_652`, taking `V(G_S) \ I` instead of `V(H_S) \ I` retains the two isolated
weight-`7` segments (`0` and `6`), giving vertex-cover weight `18 ≠ 4` (witnessing the
Line 265 `V(G_S) - I` vs. `V(H_S) - I` discrepancy). -/
theorem pdb652_fullDiff_not_minWeightCover :
    vertexSetWeight segmentWeight
      (Finset.univ \ (pdb652MaxPKIndepSet.image Subtype.val)) = 18 ∧
      minVertexCoverWeight (segmentGraph pdb652Diagram) segmentWeight = 4 ∧
      vertexSetWeight segmentWeight
        (Finset.univ \ (pdb652MaxPKIndepSet.image Subtype.val)) ≠
        minVertexCoverWeight (segmentGraph pdb652Diagram) segmentWeight := by
  have heq : Finset.univ \ (pdb652MaxPKIndepSet.image Subtype.val) =
      ({0, 1, 3, 4, 5, 6} : Finset (Fin 8)).map
        pdb652SegIso.symm.toEquiv.toEmbedding := by
    rw [pdb652MaxPKIndepSet_eq_pair]
    ext S
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · intro hnot
      refine ⟨pdb652SegIso S, ?_, pdb652SegIso.symm_apply_apply S⟩
      have hne : pdb652SegIso S ∉ ({2, 7} : Finset (Fin 8)) := fun hm ↦
        hnot ⟨pdb652SegIso S, hm, pdb652SegIso.symm_apply_apply S⟩
      exact (by decide : ∀ i : Fin 8, i ∉ ({2, 7} : Finset (Fin 8)) →
        i ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 8))) (pdb652SegIso S) hne
    · rintro ⟨i, hi, rfl⟩ ⟨j, hj, hij⟩
      obtain rfl : j = i := pdb652SegIso.symm.injective hij
      exact (by decide : ∀ k ∈ ({0, 1, 3, 4, 5, 6} : Finset (Fin 8)),
        k ∉ ({2, 7} : Finset (Fin 8))) j hi hj
  have hwt : vertexSetWeight segmentWeight
      (Finset.univ \ (pdb652MaxPKIndepSet.image Subtype.val)) = 18 := by
    rw [heq, pdb652_sum_map_weight, vertexSetWeight_def]; decide
  exact ⟨hwt, minVertexCoverWeight_pdb652Diagram,
    by rw [hwt, minVertexCoverWeight_pdb652Diagram]; decide⟩

/-- `τ = 1, 2` segment graph of `pdb652Diagram`. -/
def pdb652Tau1Graph : SimpleGraph (Fin 8) :=
  graphOfEdgeList [(1, 2), (2, 3), (2, 4), (3, 4), (4, 6), (4, 7)] (by decide)
/-- Decidable adjacency instance for `pdb652Tau1Graph`. -/
instance instDecidableRelPdb652Tau1GraphAdj : DecidableRel pdb652Tau1Graph.Adj :=
  instDecidableRelGraphOfEdgeList _ _
/-- Augmented (`τ ≥ 3`) segment graph of `pdb652Diagram`. -/
def pdb652AugGraph : SimpleGraph (Fin 7) :=
  graphOfEdgeList [(1, 2), (2, 3), (2, 4), (3, 4), (4, 6)] (by decide)
/-- Decidable adjacency instance for `pdb652AugGraph`. -/
instance instDecidableRelPdb652AugGraphAdj : DecidableRel pdb652AugGraph.Adj :=
  instDecidableRelGraphOfEdgeList _ _
/-- Graph isomorphism `tauSegmentGraph pdb652Diagram 1 ≃g pdb652Tau1Graph`. -/
noncomputable def pdb652Tau1Iso : tauSegmentGraph pdb652Diagram 1 ≃g pdb652Tau1Graph :=
  partGraphIsoOfList (tauSegmentGraph_adj pdb652Diagram 1) pdb652Tau1Graph pdb652Tau1Parts rfl
    tauSegmentPartition_pdb652Diagram_one (by decide) (by decide)
/-- Graph isomorphism `tauSegmentGraph pdb652Diagram 2 ≃g pdb652Tau1Graph`. -/
noncomputable def pdb652Tau2Iso : tauSegmentGraph pdb652Diagram 2 ≃g pdb652Tau1Graph :=
  (tauSegmentGraphIsoOfPartsEq (tauSegmentPartition_pdb652Diagram_two.trans
    tauSegmentPartition_pdb652Diagram_one.symm)).trans pdb652Tau1Iso
/-- Graph isomorphism `augSegmentGraph pdb652Diagram ≃g pdb652AugGraph`. -/
noncomputable def pdb652AugIso : augSegmentGraph pdb652Diagram ≃g pdb652AugGraph :=
  partGraphIsoOfList (tauSegmentGraph_adj pdb652Diagram 74) pdb652AugGraph pdb652AugParts rfl
    augSegmentPartition_pdb652Diagram (by decide) (by decide)
/-- Augmented pseudoknot count of `pdb652Diagram` is `2`. -/
theorem numPseudoknotsAug_pdb652Diagram : numPseudoknotsAug pdb652Diagram = 2 := by
  rw [numPseudoknotsAug_def]
  exact vertexCoverNum_toNat_eq_two_of_witness pdb652AugIso ({2, 4} : Finset (Fin 7))
    (isVertexCover_fin_iff.mpr (by decide)) (by decide) (u₁ := 1) (v₁ := 2) (u₂ := 4) (v₂ := 6)
    (by decide) (by decide) (by decide)
/-- `τ = 3` pseudoknot count of `pdb652Diagram` is `2`. -/
theorem numPseudoknotsTau_pdb652Diagram_three : numPseudoknotsTau pdb652Diagram 3 = 2 :=
  (numPseudoknotsTau_eq_numPseudoknotsAug_of_tauMax_le tauMax_pdb652Diagram.le).trans
    numPseudoknotsAug_pdb652Diagram
/-- `τ = 1` pseudoknot count of `pdb652Diagram` is `2`. -/
theorem numPseudoknotsTau_pdb652Diagram_one : numPseudoknotsTau pdb652Diagram 1 = 2 := by
  refine le_antisymm ?_ (le_trans numPseudoknotsTau_pdb652Diagram_three.symm.le
    (numPseudoknotsTau_anti_of_pos (D := pdb652Diagram) Nat.one_pos (by decide)))
  rw [numPseudoknotsTau_of_pos Nat.one_pos, SimpleGraph.vertexCoverNum_congr pdb652Tau1Iso]
  have hle := (isVertexCover_fin_iff.mpr (by decide) :
    pdb652Tau1Graph.IsVertexCover (({2, 4} : Finset (Fin 8)) : Set (Fin 8))).vertexCoverNum_le
  rw [Set.encard_coe_eq_coe_finsetCard, (by decide : ({2, 4} : Finset (Fin 8)).card = 2)] at hle
  simpa using ENat.toNat_le_toNat hle (ENat.natCast_ne_top 2)
/-- `τ = 2` pseudoknot count of `pdb652Diagram` is `2`. -/
theorem numPseudoknotsTau_pdb652Diagram_two : numPseudoknotsTau pdb652Diagram 2 = 2 :=
  le_antisymm ((numPseudoknotsTau_anti_of_pos Nat.one_pos (by decide : 1 ≤ 2)).trans
    numPseudoknotsTau_pdb652Diagram_one.le) (le_trans numPseudoknotsTau_pdb652Diagram_three.symm.le
      (numPseudoknotsTau_anti_of_pos (D := pdb652Diagram) (by decide : 1 ≤ 2) (by decide)))

end PDB652Examples

end Papers.arxiv_2512_19939
