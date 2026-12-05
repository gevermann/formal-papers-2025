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

public import Papers.arxiv_2512_19939.PairListMatchings

/-!
# PDB 3DIG (`PDB_455`) Lexicographical Tie-Breaking Example

Formalization of Example 3.4 and Figure 7 (`pdb455.pdf`, Protein Data Bank entry `3DIG`, bpRNA
reference `PDB_455`) from Ibrahim and Moore (`arXiv:2512.19939v1`) under standard Lean axioms.
The 57-chord RNA linear chord diagram on `Fin 141` decomposes into `9` segments of weights
`[11, 12, 1, 1, 1, 6, 1, 12, 12]`. Its segment graph has minimum vertex-cover weight `8` and
minimum-weight vertex-cover cardinality `3` (`numPseudoknotsSeg = 3`), achieved by exactly two
candidate covers: `{2, 5, 6}` (containing `{(40, 52)}`, lex key `[40, 44, 68]`) and `{3, 5, 6}`
(containing `{(41, 54)}`, lex key `[41, 44, 68]`). Lexicographical ordering selects the cover
containing `{(40, 52)}`, whose removal yields a crossingless diagram where `(40, 52)` connects a
bulge (`40`) to a bulge (`52`), whereas removing the alternative cover yields a crossingless
diagram where `(41, 54)` connects an interior loop (`41`) to an interior loop (`54`).

## Main declarations

- `Papers.arxiv_2512_19939.pdb455List`, `Papers.arxiv_2512_19939.pdb455Diagram`,
  `Papers.arxiv_2512_19939.pdb455Diagram_arcs`:
  the 57-chord linear chord diagram of `3DIG` (`PDB_455`) on `Fin 141`.
- `Papers.arxiv_2512_19939.pdb455SegList`, `Papers.arxiv_2512_19939.pdb455SegSet`,
  `Papers.arxiv_2512_19939.pdb455SegLists`, `Papers.arxiv_2512_19939.pdb455Rep`,
  `Papers.arxiv_2512_19939.pdb455Weights`,
  `Papers.arxiv_2512_19939.segmentPartition_parts_pdb455Diagram`,
  `Papers.arxiv_2512_19939.pdb455SegSet_mem_parts`, `Papers.arxiv_2512_19939.pdb455SegPart`,
  `Papers.arxiv_2512_19939.pdb455SegSet_card`:
  the exact 9-segment partition of `pdb455Diagram` with weights `[11, 12, 1, 1, 1, 6, 1, 12, 12]`.
- `Papers.arxiv_2512_19939.pdb455SegEdge`, `Papers.arxiv_2512_19939.pdb455SegGraph`,
  `Papers.arxiv_2512_19939.pdb455SegIndex`, `Papers.arxiv_2512_19939.pdb455SegIndex_segSet`,
  `Papers.arxiv_2512_19939.pdb455SegIso`, `Papers.arxiv_2512_19939.segmentWeight_pdb455SegIso`:
  explicit 9-vertex segment graph and weight-preserving isomorphism from
  `segmentGraph pdb455Diagram`.
- `Papers.arxiv_2512_19939.pdb455SegGraph_vertexCover_bound`,
  `Papers.arxiv_2512_19939.minVertexCoverWeight_pdb455Diagram`,
  `Papers.arxiv_2512_19939.numPseudoknotsSeg_pdb455Diagram`,
  `Papers.arxiv_2512_19939.pdb455Cover1`, `Papers.arxiv_2512_19939.pdb455Cover2`,
  `Papers.arxiv_2512_19939.findPKsSegCandidates_pdb455Diagram`,
  `Papers.arxiv_2512_19939.segCoverLexKey_pdb455Cover1`,
  `Papers.arxiv_2512_19939.segCoverLexKey_pdb455Cover2`,
  `Papers.arxiv_2512_19939.findPKsSeg_pdb455Diagram`:
  structural vertex-cover lower bound (`8`), characterization of the two optimal covers of
  cardinality `3`, representative left-endpoint lex keys, and `findPKsSeg` selection.
- `Papers.arxiv_2512_19939.pdb455Deleted1`, `Papers.arxiv_2512_19939.pdb455Deleted2`,
  `Papers.arxiv_2512_19939.isCrossingless_pdb455Deleted1`,
  `Papers.arxiv_2512_19939.isCrossingless_pdb455Deleted2`,
  `Papers.arxiv_2512_19939.pdb455List1`, `Papers.arxiv_2512_19939.pdb455List2`,
  `Papers.arxiv_2512_19939.pdb455Deleted1_arcs`, `Papers.arxiv_2512_19939.pdb455Deleted2_arcs`,
  `Papers.arxiv_2512_19939.segmentPartition_parts_pdb455Deleted1`,
  `Papers.arxiv_2512_19939.segmentPartition_parts_pdb455Deleted2`,
  `Papers.arxiv_2512_19939.isBulgeBase_pdb455Deleted1_40`,
  `Papers.arxiv_2512_19939.isBulgeBase_pdb455Deleted1_52`,
  `Papers.arxiv_2512_19939.isInteriorLoopBase_pdb455Deleted2_41`,
  `Papers.arxiv_2512_19939.isInteriorLoopBase_pdb455Deleted2_54`,
  `Papers.arxiv_2512_19939.pdb455_lex_tiebreak_summary`:
  crossingless post-deletion secondary structures and bulge-to-bulge vs.
  interior-loop-to-interior-loop classification.

## Source correspondence

- `Modeling_RNA_arxiv1.tex` (`arXiv:2512.19939v1`, Section 3.2):
  - Example 3.4 (`\label{ex:lex}`, lines 460–469) and Figure 7 (`\label{fig:pdb455}`, `pdb455.pdf`,
    PDB `3DIG` / `PDB_455`): `pdb455Diagram`, `segmentPartition_parts_pdb455Diagram`,
    `pdb455SegIso`, `minVertexCoverWeight_pdb455Diagram`, `numPseudoknotsSeg_pdb455Diagram`,
    `findPKsSegCandidates_pdb455Diagram`, `segCoverLexKey_pdb455Cover1`,
    `segCoverLexKey_pdb455Cover2`, `findPKsSeg_pdb455Diagram`, `isCrossingless_pdb455Deleted1`,
    `isCrossingless_pdb455Deleted2`, `isBulgeBase_pdb455Deleted1_40`,
    `isBulgeBase_pdb455Deleted1_52`, `isInteriorLoopBase_pdb455Deleted2_41`,
    `isInteriorLoopBase_pdb455Deleted2_54`, `pdb455_lex_tiebreak_summary`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_19939

open Finset SimpleGraph TauCeti

/-! ### 57-chord diagram of PDB `3DIG` (`PDB_455`) on `Fin 141` -/

section PDB455ChordDiagram

/-- The 57 base-pair chords of RNA structure `3DIG` (`PDB_455`) on `Fin 141`. -/
def pdb455List : List (Fin 141 × Fin 141) :=
  [(12, 79), (14, 78), (15, 77), (16, 76), (17, 75), (18, 74), (19, 73), (20, 72), (21, 71),
   (22, 70), (23, 69), (25, 67), (26, 66), (28, 65), (29, 64), (30, 63), (31, 62), (32, 61),
   (34, 59), (35, 58), (36, 57), (37, 56), (38, 55), (40, 52), (41, 54), (42, 50), (44, 100),
   (45, 99), (46, 98), (47, 97), (48, 96), (49, 95), (68, 126), (82, 113), (83, 112), (84, 111),
   (85, 109), (86, 108), (87, 107), (88, 106), (89, 105), (90, 104), (91, 103), (92, 102),
   (93, 101), (114, 140), (115, 139), (116, 138), (117, 137), (118, 136), (119, 135), (120, 134),
   (121, 133), (122, 132), (123, 131), (124, 130), (125, 129)]

/-- Linear chord diagram `PartialMatching 141 57` for `3DIG` (`PDB_455`). -/
def pdb455Diagram : PartialMatching 141 57 :=
  partialMatchingOfPairs pdb455List (isValidPairList_of_validPairsAux (by decide)) (by decide)

/-- The chord set of `pdb455Diagram` equals `pdb455List.toFinset`. -/
theorem pdb455Diagram_arcs : pdb455Diagram.arcs = pdb455List.toFinset :=
  partialMatchingOfPairs_arcs _ _ _

end PDB455ChordDiagram

/-! ### Exact 9-segment partition and weights -/

section PDB455SegmentPartition

/-- The 9 segment chord lists of `pdb455Diagram` indexed by `Fin 9`. -/
def pdb455SegList : Fin 9 → List (Fin 141 × Fin 141)
  | 0 => [(12, 79), (14, 78), (15, 77), (16, 76), (17, 75), (18, 74), (19, 73), (20, 72),
      (21, 71), (22, 70), (23, 69)]
  | 1 => [(25, 67), (26, 66), (28, 65), (29, 64), (30, 63), (31, 62), (32, 61), (34, 59),
      (35, 58), (36, 57), (37, 56), (38, 55)]
  | 2 => [(40, 52)]
  | 3 => [(41, 54)]
  | 4 => [(42, 50)]
  | 5 => [(44, 100), (45, 99), (46, 98), (47, 97), (48, 96), (49, 95)]
  | 6 => [(68, 126)]
  | 7 => [(82, 113), (83, 112), (84, 111), (85, 109), (86, 108), (87, 107), (88, 106), (89, 105),
      (90, 104), (91, 103), (92, 102), (93, 101)]
  | 8 => [(114, 140), (115, 139), (116, 138), (117, 137), (118, 136), (119, 135), (120, 134),
      (121, 133), (122, 132), (123, 131), (124, 130), (125, 129)]

/-- Finset of chords in the `i`-th segment of `pdb455Diagram`. -/
def pdb455SegSet (i : Fin 9) : Finset (Fin 141 × Fin 141) :=
  (pdb455SegList i).toFinset

/-- List of all 9 segment chord lists of `pdb455Diagram`. -/
def pdb455SegLists : List (List (Fin 141 × Fin 141)) :=
  (List.finRange 9).map pdb455SegList

/-- Outermost representative chord of each of the 9 segments of `pdb455Diagram`. -/
def pdb455Rep : Fin 9 → Fin 141 × Fin 141
  | 0 => (12, 79) | 1 => (25, 67) | 2 => (40, 52)
  | 3 => (41, 54) | 4 => (42, 50) | 5 => (44, 100)
  | 6 => (68, 126) | 7 => (82, 113) | 8 => (114, 140)

/-- Segment weights `[11, 12, 1, 1, 1, 6, 1, 12, 12]` of `pdb455Diagram`. -/
def pdb455Weights : Fin 9 → ℕ :=
  ![11, 12, 1, 1, 1, 6, 1, 12, 12]

private theorem pdb455_checkPartList :
    checkPartListBool pdb455List (segStepBool pdb455List) pdb455SegLists = true := by
  decide

/-- The segment partition of `pdb455Diagram` consists of the 9 sets `pdb455SegSet i` (`i : Fin 9`).
-/
theorem segmentPartition_parts_pdb455Diagram :
    (segmentPartition pdb455Diagram).parts = Finset.univ.image pdb455SegSet := by
  rw [segmentPartition_parts_of_checkPartList pdb455Diagram_arcs pdb455_checkPartList]
  ext S
  simp [pdb455SegLists, pdb455SegSet]

/-- Each `pdb455SegSet i` is a part of `segmentPartition pdb455Diagram`. -/
theorem pdb455SegSet_mem_parts (i : Fin 9) :
    pdb455SegSet i ∈ (segmentPartition pdb455Diagram).parts := by
  rw [segmentPartition_parts_pdb455Diagram]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- The `i`-th segment of `pdb455Diagram` as an element of `(segmentPartition pdb455Diagram).parts`.
-/
noncomputable def pdb455SegPart (i : Fin 9) : (segmentPartition pdb455Diagram).parts :=
  ⟨pdb455SegSet i, pdb455SegSet_mem_parts i⟩

private theorem pdb455Rep_mem_iff (i j : Fin 9) :
    pdb455Rep i ∈ pdb455SegSet j ↔ i = j := by
  have h : ∀ a b : Fin 9, pdb455Rep a ∈ pdb455SegList b ↔ a = b := by decide
  rw [pdb455SegSet, List.mem_toFinset]
  exact h i j

/-- Each segment `pdb455SegSet i` has cardinality `pdb455Weights i`. -/
theorem pdb455SegSet_card (i : Fin 9) : (pdb455SegSet i).card = pdb455Weights i := by
  have hnd : ∀ k : Fin 9, (pdb455SegList k).Nodup := by
    intro k; fin_cases k <;> decide
  have hlen : ∀ k : Fin 9, (pdb455SegList k).length = pdb455Weights k := by
    intro k; fin_cases k <;> rfl
  rw [pdb455SegSet, List.toFinset_card_of_nodup (hnd i), hlen i]

private theorem pdb455_segmentRepChord (i : Fin 9) :
    segmentRepChord (pdb455SegPart i) = pdb455Rep i := by
  have hmem : segmentRepChord (pdb455SegPart i) ∈ pdb455SegList i :=
    List.mem_toFinset.mp (segmentRepChord_mem (pdb455SegPart i))
  have hle1 : (segmentRepChord (pdb455SegPart i)).1 ≤ (pdb455Rep i).1 :=
    segmentRepChord_fst_le (pdb455SegPart i) ((pdb455Rep_mem_iff i i).mpr rfl)
  have hmin : ∀ k : Fin 9,
      (pdb455SegList k).all (fun c ↦ decide ((pdb455Rep k).1 ≤ c.1)) = true := by
    intro k; fin_cases k <;> decide
  have huniq : ∀ k : Fin 9,
      (pdb455SegList k).all (fun c ↦ decide (c.1 ≠ (pdb455Rep k).1) || decide (c = pdb455Rep k)) =
        true := by
    intro k; fin_cases k <;> decide
  have hle2 : (pdb455Rep i).1 ≤ (segmentRepChord (pdb455SegPart i)).1 :=
    decide_eq_true_eq.mp (List.all_eq_true.mp (hmin i) _ hmem)
  have hu := List.all_eq_true.mp (huniq i) _ hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq] at hu
  exact hu.resolve_left (not_not.mpr (le_antisymm hle1 hle2))

end PDB455SegmentPartition

/-! ### 9-vertex segment graph and weight-preserving isomorphism -/

section PDB455SegmentGraph

/-- Symmetric boolean adjacency relation on `Fin 9` for the segment graph of `pdb455Diagram`. -/
def pdb455SegEdge (i j : Fin 9) : Bool :=
  match min i.1 j.1, max i.1 j.1 with
  | 0, 5 | 0, 6 | 1, 5 | 2, 3 | 2, 5 | 3, 5 | 4, 5 | 5, 6 | 5, 7 | 6, 8 => true
  | _, _ => false

/-- The 9-vertex segment graph of `pdb455Diagram` with edges `{0,5},{0,6},{1,5},{2,3},{2,5},
{3,5},{4,5},{5,6},{5,7},{6,8}`. -/
def pdb455SegGraph : SimpleGraph (Fin 9) where
  Adj i j := pdb455SegEdge i j = true
  symm := ⟨fun i j h ↦ by
    simpa only [pdb455SegEdge, Nat.min_comm i.1 j.1, Nat.max_comm i.1 j.1] using h⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp [pdb455SegEdge] at h⟩

/-- Decidable adjacency instance for `pdb455SegGraph`. -/
instance instDecidableRelPdb455SegGraphAdj : DecidableRel pdb455SegGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (pdb455SegEdge i j = true))

/-- Adjacency characterization for `pdb455SegGraph`. -/
@[simp]
theorem pdb455SegGraph_adj (i j : Fin 9) :
    pdb455SegGraph.Adj i j ↔ pdb455SegEdge i j = true :=
  Iff.rfl

private theorem pdb455Rep_crossing_iff :
    ∀ i j : Fin 9, AreCrossing (pdb455Rep i) (pdb455Rep j) ↔ pdb455SegGraph.Adj i j := by
  decide

/-- Index lookup identifying which of the 9 segments of `pdb455Diagram` contains a given chord set.
-/
def pdb455SegIndex (S : Finset (Fin 141 × Fin 141)) : Fin 9 :=
  if pdb455Rep 0 ∈ S then 0 else if pdb455Rep 1 ∈ S then 1
  else if pdb455Rep 2 ∈ S then 2 else if pdb455Rep 3 ∈ S then 3
  else if pdb455Rep 4 ∈ S then 4 else if pdb455Rep 5 ∈ S then 5
  else if pdb455Rep 6 ∈ S then 6 else if pdb455Rep 7 ∈ S then 7 else 8

/-- `pdb455SegIndex` recovers `i` on `pdb455SegSet i`. -/
theorem pdb455SegIndex_segSet (i : Fin 9) : pdb455SegIndex (pdb455SegSet i) = i := by
  fin_cases i <;> simp [pdb455SegIndex, pdb455Rep_mem_iff]

private theorem pdb455_exists_segPart (S : (segmentPartition pdb455Diagram).parts) :
    ∃ i : Fin 9, S = pdb455SegPart i := by
  rcases S with ⟨S, hS⟩
  rw [segmentPartition_parts_pdb455Diagram, Finset.mem_image] at hS
  obtain ⟨i, _, rfl⟩ := hS
  exact ⟨i, rfl⟩

/-- Graph isomorphism between `segmentGraph pdb455Diagram` and `pdb455SegGraph`. -/
noncomputable def pdb455SegIso : segmentGraph pdb455Diagram ≃g pdb455SegGraph where
  toFun S := pdb455SegIndex S.1
  invFun := pdb455SegPart
  left_inv S := by
    obtain ⟨i, rfl⟩ := pdb455_exists_segPart S
    exact Subtype.ext (congrArg pdb455SegSet (pdb455SegIndex_segSet i))
  right_inv := pdb455SegIndex_segSet
  map_rel_iff' {S₁ S₂} := by
    obtain ⟨i, rfl⟩ := pdb455_exists_segPart S₁
    obtain ⟨j, rfl⟩ := pdb455_exists_segPart S₂
    change pdb455SegGraph.Adj (pdb455SegIndex (pdb455SegSet i))
        (pdb455SegIndex (pdb455SegSet j)) ↔
      (segmentGraph pdb455Diagram).Adj (pdb455SegPart i) (pdb455SegPart j)
    rw [pdb455SegIndex_segSet, pdb455SegIndex_segSet, ← pdb455Rep_crossing_iff]
    refine ⟨fun hcr ↦ segmentGraph_adj_iff_forall.mpr
      ((exists_areCrossing_segments_iff_forall (pdb455SegPart i).2 (pdb455SegPart j).2).mp
        ⟨pdb455Rep i, (pdb455Rep_mem_iff i i).mpr rfl,
         pdb455Rep j, (pdb455Rep_mem_iff j j).mpr rfl, hcr⟩),
      fun hadj ↦ segmentGraph_adj_iff_forall.mp hadj
        (pdb455Rep i) ((pdb455Rep_mem_iff i i).mpr rfl)
        (pdb455Rep j) ((pdb455Rep_mem_iff j j).mpr rfl)⟩

/-- `pdb455SegIso` maps `segmentWeight` on `pdb455Diagram` to `pdb455Weights`. -/
theorem segmentWeight_pdb455SegIso (S : (segmentPartition pdb455Diagram).parts) :
    segmentWeight S = pdb455Weights (pdb455SegIso S) := by
  obtain ⟨i, rfl⟩ := pdb455_exists_segPart S
  have hval : pdb455SegIso (pdb455SegPart i) = i := pdb455SegIndex_segSet i
  rw [hval, segmentWeight_def]
  exact pdb455SegSet_card i

end PDB455SegmentGraph

/-! ### Minimum-weight vertex covers and lexicographical tie-breaking -/

section PDB455VertexCovers

private theorem pdb455_weight_le_of_subset {S C : Finset (Fin 9)} (hSC : S ⊆ C) :
    vertexSetWeight pdb455Weights S ≤ vertexSetWeight pdb455Weights C := by
  rw [vertexSetWeight_def, vertexSetWeight_def]
  exact Finset.sum_le_sum_of_subset hSC

private theorem pdb455_eq_of_subset_of_weight_le {S C : Finset (Fin 9)} (hSC : S ⊆ C)
    (hle : vertexSetWeight pdb455Weights C ≤ vertexSetWeight pdb455Weights S) :
    C = S := by
  have hpos : ∀ x : Fin 9, 1 ≤ pdb455Weights x := by decide
  have hsdiff := Finset.sum_sdiff hSC (f := pdb455Weights)
  rw [vertexSetWeight_def, vertexSetWeight_def] at hle
  have hzero : ∑ x ∈ C \ S, pdb455Weights x = 0 := by omega
  refine Finset.Subset.antisymm (fun x hxC ↦ ?_) hSC
  by_contra hxS
  have hx_mem : x ∈ C \ S := Finset.mem_sdiff.mpr ⟨hxC, hxS⟩
  have h1 := hpos x
  have h2 := Finset.single_le_sum (f := pdb455Weights) (fun _ _ ↦ Nat.zero_le _) hx_mem
  omega

private theorem subset_triple_of_mem {α : Type*} [DecidableEq α] {a b c : α} {C : Finset α}
    (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) : ({a, b, c} : Finset α) ⊆ C := by
  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private theorem pdb455_optimal_triple_branch {a : Fin 9} {C : Finset (Fin 9)}
    (hsub : ({a, 5, 6} : Finset (Fin 9)) ⊆ C)
    (hw₀ : vertexSetWeight pdb455Weights {a, 5, 6} = 8)
    (hc₀ : ({a, 5, 6} : Finset (Fin 9)).card = 3)
    (hor : ({a, 5, 6} : Finset (Fin 9)) = {2, 5, 6} ∨ ({a, 5, 6} : Finset (Fin 9)) = {3, 5, 6}) :
    8 ≤ vertexSetWeight pdb455Weights C ∧
      (vertexSetWeight pdb455Weights C = 8 →
        3 ≤ C.card ∧ (C.card = 3 ↔ C = {2, 5, 6} ∨ C = {3, 5, 6})) := by
  refine ⟨hw₀ ▸ pdb455_weight_le_of_subset hsub, fun hw ↦ ?_⟩
  have hC_eq : C = {a, 5, 6} := pdb455_eq_of_subset_of_weight_le hsub (by omega)
  subst hC_eq; exact ⟨by omega, ⟨fun _ ↦ hor, fun _ ↦ hc₀⟩⟩

/-- `{2, 5, 6}` is a vertex cover of `pdb455SegGraph`. -/
theorem pdb455SegGraph_isVertexCover_256 :
    pdb455SegGraph.IsVertexCover (({2, 5, 6} : Finset (Fin 9)) : Set (Fin 9)) := by
  have h : ∀ u v : Fin 9, pdb455SegGraph.Adj u v →
      u ∈ ({2, 5, 6} : Finset (Fin 9)) ∨ v ∈ ({2, 5, 6} : Finset (Fin 9)) := by decide
  intro u v huv; simpa using h u v huv

/-- `{3, 5, 6}` is a vertex cover of `pdb455SegGraph`. -/
theorem pdb455SegGraph_isVertexCover_356 :
    pdb455SegGraph.IsVertexCover (({3, 5, 6} : Finset (Fin 9)) : Set (Fin 9)) := by
  have h : ∀ u v : Fin 9, pdb455SegGraph.Adj u v →
      u ∈ ({3, 5, 6} : Finset (Fin 9)) ∨ v ∈ ({3, 5, 6} : Finset (Fin 9)) := by decide
  intro u v huv; simpa using h u v huv

/-- Elementary structural characterization of minimum-weight vertex covers of `pdb455SegGraph`:
every vertex cover `C` has weight at least `8`, and any cover of weight `8` has cardinality `3`
and equals `{2, 5, 6}` or `{3, 5, 6}`. -/
theorem pdb455SegGraph_vertexCover_bound {C : Finset (Fin 9)}
    (hC : pdb455SegGraph.IsVertexCover (C : Set (Fin 9))) :
    8 ≤ vertexSetWeight pdb455Weights C ∧
      (vertexSetWeight pdb455Weights C = 8 →
        3 ≤ C.card ∧ (C.card = 3 ↔ C = {2, 5, 6} ∨ C = {3, 5, 6})) := by
  by_cases h5 : (5 : Fin 9) ∈ C
  · by_cases h6 : (6 : Fin 9) ∈ C
    · have h23 : (2 : Fin 9) ∈ C ∨ (3 : Fin 9) ∈ C := by
        simpa using hC (by decide : pdb455SegGraph.Adj 2 3)
      rcases h23 with h2 | h3
      · exact pdb455_optimal_triple_branch (subset_triple_of_mem h2 h5 h6)
          (by decide) (by decide) (Or.inl rfl)
      · exact pdb455_optimal_triple_branch (subset_triple_of_mem h3 h5 h6)
          (by decide) (by decide) (Or.inr rfl)
    · have h0 : (0 : Fin 9) ∈ C := by
        simpa [h6] using hC (by decide : pdb455SegGraph.Adj 0 6)
      have h8 : (8 : Fin 9) ∈ C := by
        simpa [h6] using hC (by decide : pdb455SegGraph.Adj 6 8)
      have hsub : ({0, 8} : Finset (Fin 9)) ⊆ C := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0
        · exact Finset.mem_singleton.mp hx' ▸ h8
      have hge := (by decide : vertexSetWeight pdb455Weights {0, 8} = 23) ▸
        pdb455_weight_le_of_subset hsub
      exact ⟨by omega, fun hw ↦ by omega⟩
  · have h1 : (1 : Fin 9) ∈ C := by
      simpa [h5] using hC (by decide : pdb455SegGraph.Adj 1 5)
    have h4 : (4 : Fin 9) ∈ C := by
      simpa [h5] using hC (by decide : pdb455SegGraph.Adj 4 5)
    have h7 : (7 : Fin 9) ∈ C := by
      simpa [h5] using hC (by decide : pdb455SegGraph.Adj 5 7)
    have hge := (by decide : vertexSetWeight pdb455Weights {1, 4, 7} = 25) ▸
      pdb455_weight_le_of_subset (subset_triple_of_mem h1 h4 h7)
    exact ⟨by omega, fun hw ↦ by omega⟩

/-- Simultaneous determination of `minVertexCoverWeight` (`8`) and `numPseudoknotsSeg` (`3`) for
`pdb455Diagram`. -/
theorem minVertexCoverWeight_and_numPseudoknotsSeg_pdb455Diagram :
    minVertexCoverWeight (segmentGraph pdb455Diagram) segmentWeight = 8 ∧
      numPseudoknotsSeg pdb455Diagram = 3 :=
  iso_minWeight_and_card_ex pdb455SegIso segmentWeight_pdb455SegIso {2, 5, 6} 8 3
    pdb455SegGraph_isVertexCover_256 (by decide) (by decide)
    (fun _ hC ↦ (pdb455SegGraph_vertexCover_bound hC).1)
    (fun _ hC hw ↦ ((pdb455SegGraph_vertexCover_bound hC).2 hw).1)

/-- The minimum-weight vertex cover of `segmentGraph pdb455Diagram` has weight `8`. -/
theorem minVertexCoverWeight_pdb455Diagram :
    minVertexCoverWeight (segmentGraph pdb455Diagram) segmentWeight = 8 :=
  minVertexCoverWeight_and_numPseudoknotsSeg_pdb455Diagram.1

/-- Under the segment graph method, `pdb455Diagram` has `3` pseudoknots. -/
theorem numPseudoknotsSeg_pdb455Diagram :
    numPseudoknotsSeg pdb455Diagram = 3 :=
  minVertexCoverWeight_and_numPseudoknotsSeg_pdb455Diagram.2

/-- First minimum-weight minimum-cardinality vertex cover `{2, 5, 6}` of `pdb455Diagram`
(containing `{(40, 52)}` and the two red segments `{(44, 100)..(49, 95)}` and `{(68, 126)}`). -/
noncomputable def pdb455Cover1 : Finset (segmentPartition pdb455Diagram).parts :=
  ({2, 5, 6} : Finset (Fin 9)).map pdb455SegIso.symm.toEquiv.toEmbedding

/-- Second minimum-weight minimum-cardinality vertex cover `{3, 5, 6}` of `pdb455Diagram`
(containing `{(41, 54)}` and the two red segments `{(44, 100)..(49, 95)}` and `{(68, 126)}`). -/
noncomputable def pdb455Cover2 : Finset (segmentPartition pdb455Diagram).parts :=
  ({3, 5, 6} : Finset (Fin 9)).map pdb455SegIso.symm.toEquiv.toEmbedding

/-- The two optimal vertex covers `pdb455Cover1` and `pdb455Cover2` are distinct. -/
theorem pdb455Cover1_ne_pdb455Cover2 : pdb455Cover1 ≠ pdb455Cover2 := by
  intro heq
  have hmem : pdb455SegIso.symm 2 ∈ pdb455Cover1 := Finset.mem_map.mpr ⟨2, by decide, rfl⟩
  rw [heq] at hmem
  obtain ⟨i, hi, hiu⟩ := Finset.mem_map.mp hmem
  have hid : i = 2 := pdb455SegIso.symm.injective hiu
  subst hid; exact absurd hi (by decide)

private theorem isVertexCover_map_pdb455_iff (P : Finset (segmentPartition pdb455Diagram).parts) :
    (segmentGraph pdb455Diagram).IsVertexCover (P : Set (segmentPartition pdb455Diagram).parts) ↔
      pdb455SegGraph.IsVertexCover
        ((P.map pdb455SegIso.toEquiv.toEmbedding : Finset (Fin 9)) : Set (Fin 9)) := by
  refine ⟨fun hvc x y hxy ↦ ?_, fun hvc S₁ S₂ hadj ↦ ?_⟩
  · have hadj : (segmentGraph pdb455Diagram).Adj (pdb455SegIso.symm x) (pdb455SegIso.symm y) := by
      simpa using pdb455SegIso.symm.map_rel_iff.mpr hxy
    exact (hvc hadj).imp
      (fun hx ↦ Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨pdb455SegIso.symm x, hx, pdb455SegIso.apply_symm_apply x⟩))
      (fun hy ↦ Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨pdb455SegIso.symm y, hy, pdb455SegIso.apply_symm_apply y⟩))
  · rcases hvc (pdb455SegIso.map_rel_iff.mpr hadj) with h1 | h2
    · obtain ⟨A, hA, hAe⟩ := Finset.mem_map.mp h1
      exact Or.inl (pdb455SegIso.injective hAe ▸ hA)
    · obtain ⟨B, hB, hBe⟩ := Finset.mem_map.mp h2
      exact Or.inr (pdb455SegIso.injective hBe ▸ hB)

private theorem pdb455_map_symm_map (P : Finset (segmentPartition pdb455Diagram).parts) :
    (P.map pdb455SegIso.toEquiv.toEmbedding).map pdb455SegIso.symm.toEquiv.toEmbedding = P := by
  ext S
  rw [Finset.mem_map]
  refine ⟨?_, fun hS ↦ ⟨pdb455SegIso S, Finset.mem_map.mpr ⟨S, hS, rfl⟩,
    pdb455SegIso.symm_apply_apply S⟩⟩
  rintro ⟨i, hi, rfl⟩
  obtain ⟨S', hS', rfl⟩ := Finset.mem_map.mp hi
  change pdb455SegIso.symm (pdb455SegIso S') ∈ P
  rwa [pdb455SegIso.symm_apply_apply]

/-- `findPKsSegCandidates pdb455Diagram` consists of precisely `pdb455Cover1` and `pdb455Cover2`.
-/
theorem findPKsSegCandidates_pdb455Diagram :
    findPKsSegCandidates pdb455Diagram = {pdb455Cover1, pdb455Cover2} := by
  ext P
  rw [mem_findPKsSegCandidates_iff, minVertexCoverWeight_pdb455Diagram,
    numPseudoknotsSeg_pdb455Diagram, Finset.mem_insert, Finset.mem_singleton]
  let Q := P.map pdb455SegIso.toEquiv.toEmbedding
  have hwt : vertexSetWeight segmentWeight P = vertexSetWeight pdb455Weights Q := by
    rw [vertexSetWeight_def, vertexSetWeight_def, Finset.sum_map]
    exact Finset.sum_congr rfl fun S _ ↦ segmentWeight_pdb455SegIso S
  have hcard : P.card = Q.card := (Finset.card_map _).symm
  rw [isVertexCover_map_pdb455_iff P, hwt, hcard]
  constructor
  · rintro ⟨hvc, hw, hc⟩
    rcases ((pdb455SegGraph_vertexCover_bound hvc).2 hw).2.mp hc with hQ | hQ
    · exact Or.inl ((pdb455_map_symm_map P).symm.trans (congrArg _ hQ))
    · exact Or.inr ((pdb455_map_symm_map P).symm.trans (congrArg _ hQ))
  · rintro (rfl | rfl)
    · have hQ : Q = {2, 5, 6} := by ext i; simp [Q, pdb455Cover1]
      rw [hQ]; exact ⟨pdb455SegGraph_isVertexCover_256, by decide, by decide⟩
    · have hQ : Q = {3, 5, 6} := by ext i; simp [Q, pdb455Cover2]
      rw [hQ]; exact ⟨pdb455SegGraph_isVertexCover_356, by decide, by decide⟩

private theorem cover_image_fst_eq {i j k : Fin 9} {x y z : Fin 141}
    (hx : (pdb455Rep i).1 = x) (hy : (pdb455Rep j).1 = y) (hz : (pdb455Rep k).1 = z) :
    (({i, j, k} : Finset (Fin 9)).map pdb455SegIso.symm.toEquiv.toEmbedding).image
      (fun S ↦ (segmentRepChord S).1) = ([x, y, z] : List (Fin 141)).toFinset := by
  have hrep : ∀ m : Fin 9, (segmentRepChord (pdb455SegIso.symm m)).1 = (pdb455Rep m).1 := by
    intro m
    have h : segmentRepChord (pdb455SegIso.symm m) = pdb455Rep m := pdb455_segmentRepChord m
    exact congrArg Prod.fst h
  ext w
  simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨_, ⟨m, hm | hm | hm, rfl⟩, rfl⟩ <;> rw [hm]
    · exact Or.inl ((hrep i).trans hx)
    · exact Or.inr (Or.inl ((hrep j).trans hy))
    · exact Or.inr (Or.inr ((hrep k).trans hz))
  · rintro (rfl | rfl | rfl)
    · exact ⟨pdb455SegIso.symm i, ⟨i, Or.inl rfl, rfl⟩, (hrep i).trans hx⟩
    · exact ⟨pdb455SegIso.symm j, ⟨j, Or.inr (Or.inl rfl), rfl⟩, (hrep j).trans hy⟩
    · exact ⟨pdb455SegIso.symm k, ⟨k, Or.inr (Or.inr rfl), rfl⟩, (hrep k).trans hz⟩

private theorem segCoverLexKey_of_image_eq {P : Finset (segmentPartition pdb455Diagram).parts}
    {l : List (Fin 141)} (himg : P.image (fun S ↦ (segmentRepChord S).1) = l.toFinset)
    (hnodup : l.Nodup) (hpair : l.Pairwise (· ≤ ·)) :
    segCoverLexKey P = l := by
  change (P.image (fun S ↦ (segmentRepChord S).1)).sort (· ≤ ·) = l
  rw [himg]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

/-- The lexicographical representative left-endpoint key of `pdb455Cover1` is `[40, 44, 68]`. -/
theorem segCoverLexKey_pdb455Cover1 : segCoverLexKey pdb455Cover1 = [40, 44, 68] :=
  segCoverLexKey_of_image_eq (cover_image_fst_eq rfl rfl rfl) (by decide) (by decide)

/-- The lexicographical representative left-endpoint key of `pdb455Cover2` is `[41, 44, 68]`. -/
theorem segCoverLexKey_pdb455Cover2 : segCoverLexKey pdb455Cover2 = [41, 44, 68] :=
  segCoverLexKey_of_image_eq (cover_image_fst_eq rfl rfl rfl) (by decide) (by decide)

/-- Lexicographical tie-breaking in `findPKsSeg` selects `pdb455Cover1` over `pdb455Cover2`. -/
theorem findPKsSeg_pdb455Diagram : findPKsSeg pdb455Diagram = pdb455Cover1 := by
  refine (findPKsSeg_unique ?_ ?_).symm
  · rw [findPKsSegCandidates_pdb455Diagram]; exact Finset.mem_insert_self _ _
  · intro Q hQ
    rw [findPKsSegCandidates_pdb455Diagram, Finset.mem_insert, Finset.mem_singleton] at hQ
    rcases hQ with rfl | rfl
    · exact le_rfl
    · rw [segCoverLexKey_pdb455Cover1, segCoverLexKey_pdb455Cover2]; decide

end PDB455VertexCovers

/-! ### Post-deletion crossingless diagrams and bulge vs. interior-loop motifs -/

section PDB455PostDeletionMotifs

/-- Post-deletion chord diagram obtained by removing `pdb455Cover1` (segments `2, 5, 6`). -/
noncomputable def pdb455Deleted1 :
    PartialMatching 141 (pdb455Diagram.arcs \ pdb455Cover1.biUnion Subtype.val).card :=
  deleteChords pdb455Diagram (pdb455Cover1.biUnion Subtype.val)

/-- Post-deletion chord diagram obtained by removing `pdb455Cover2` (segments `3, 5, 6`). -/
noncomputable def pdb455Deleted2 :
    PartialMatching 141 (pdb455Diagram.arcs \ pdb455Cover2.biUnion Subtype.val).card :=
  deleteChords pdb455Diagram (pdb455Cover2.biUnion Subtype.val)

private theorem isCrossingless_delete_of_mem_candidates
    {P : Finset (segmentPartition pdb455Diagram).parts}
    (hP : P ∈ findPKsSegCandidates pdb455Diagram) :
    IsCrossingless (deleteChords pdb455Diagram (P.biUnion Subtype.val)) :=
  isCrossingless_deleteChords_of_isVertexCover_segmentGraph
    ((mem_findPKsSegCandidates_iff pdb455Diagram P).mp hP).1

/-- Deleting `pdb455Cover1` yields a crossingless chord diagram. -/
theorem isCrossingless_pdb455Deleted1 : IsCrossingless pdb455Deleted1 :=
  isCrossingless_delete_of_mem_candidates
    (findPKsSegCandidates_pdb455Diagram ▸ Finset.mem_insert_self _ _)

/-- Deleting `pdb455Cover2` yields a crossingless chord diagram. -/
theorem isCrossingless_pdb455Deleted2 : IsCrossingless pdb455Deleted2 :=
  isCrossingless_delete_of_mem_candidates (by rw [findPKsSegCandidates_pdb455Diagram]; simp)

/-- The 49 chords remaining in `pdb455Deleted1` (omitting segments `2, 5, 6`). -/
def pdb455List1 : List (Fin 141 × Fin 141) :=
  pdb455SegList 0 ++ pdb455SegList 1 ++ pdb455SegList 3 ++
    pdb455SegList 4 ++ pdb455SegList 7 ++ pdb455SegList 8

/-- The 49 chords remaining in `pdb455Deleted2` (omitting segments `3, 5, 6`). -/
def pdb455List2 : List (Fin 141 × Fin 141) :=
  pdb455SegList 0 ++ pdb455SegList 1 ++ pdb455SegList 2 ++
    pdb455SegList 4 ++ pdb455SegList 7 ++ pdb455SegList 8

private theorem biUnion_cover_eq_append {i j k : Fin 9} :
    (({i, j, k} : Finset (Fin 9)).map pdb455SegIso.symm.toEquiv.toEmbedding).biUnion
      Subtype.val = (pdb455SegList i ++ pdb455SegList j ++ pdb455SegList k).toFinset := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
    Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_append]
  constructor
  · rintro ⟨_, ⟨m, hm | hm | hm, rfl⟩, hc⟩ <;> rw [hm] at hc
    · have hc' : c ∈ pdb455SegSet i := hc
      exact Or.inl (Or.inl (List.mem_toFinset.mp hc'))
    · have hc' : c ∈ pdb455SegSet j := hc
      exact Or.inl (Or.inr (List.mem_toFinset.mp hc'))
    · have hc' : c ∈ pdb455SegSet k := hc
      exact Or.inr (List.mem_toFinset.mp hc')
  · rintro ((hc | hc) | hc)
    · exact ⟨pdb455SegIso.symm i, ⟨i, Or.inl rfl, rfl⟩, List.mem_toFinset.mpr hc⟩
    · exact ⟨pdb455SegIso.symm j, ⟨j, Or.inr (Or.inl rfl), rfl⟩, List.mem_toFinset.mpr hc⟩
    · exact ⟨pdb455SegIso.symm k, ⟨k, Or.inr (Or.inr rfl), rfl⟩, List.mem_toFinset.mpr hc⟩

private theorem toFinset_sdiff_eq_of_bool {α : Type*} [DecidableEq α] {L R L₁ : List α}
    (h₁ : L.all (fun c ↦ if decide (c ∈ R) then !decide (c ∈ L₁) else decide (c ∈ L₁)) = true)
    (h₂ : L₁.all (fun c ↦ decide (c ∈ L) && !decide (c ∈ R)) = true) :
    L.toFinset \ R.toFinset = L₁.toFinset := by
  rw [List.all_eq_true] at h₁ h₂
  ext c
  simp only [Finset.mem_sdiff, List.mem_toFinset]
  constructor
  · rintro ⟨hcL, hcR⟩
    have hc1 := h₁ c hcL
    simp only [decide_eq_false hcR, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc1
    exact hc1
  · intro hcL₁
    have hc2 := h₂ c hcL₁
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hc2
    exact hc2

/-- The chord set of `pdb455Deleted1` equals `pdb455List1.toFinset`. -/
theorem pdb455Deleted1_arcs : pdb455Deleted1.arcs = pdb455List1.toFinset := by
  change (deleteChords pdb455Diagram (pdb455Cover1.biUnion Subtype.val)).arcs = pdb455List1.toFinset
  rw [arcs_deleteChords, pdb455Cover1, biUnion_cover_eq_append, pdb455Diagram_arcs]
  exact toFinset_sdiff_eq_of_bool (by decide) (by decide)

/-- The chord set of `pdb455Deleted2` equals `pdb455List2.toFinset`. -/
theorem pdb455Deleted2_arcs : pdb455Deleted2.arcs = pdb455List2.toFinset := by
  change (deleteChords pdb455Diagram (pdb455Cover2.biUnion Subtype.val)).arcs = pdb455List2.toFinset
  rw [arcs_deleteChords, pdb455Cover2, biUnion_cover_eq_append, pdb455Diagram_arcs]
  exact toFinset_sdiff_eq_of_bool (by decide) (by decide)

/-- Merged 25-chord outer-left segment of `pdb455Deleted1` containing `(38, 55)`, `(41, 54)`,
and `(42, 50)`. -/
def pdb455Del1Seg0 : List (Fin 141 × Fin 141) :=
  pdb455SegList 0 ++ pdb455SegList 1 ++ [(41, 54), (42, 50)]

/-- Merged 25-chord outer-left segment of `pdb455Deleted2` containing `(38, 55)`, `(40, 52)`,
and `(42, 50)`. -/
def pdb455Del2Seg0 : List (Fin 141 × Fin 141) :=
  pdb455SegList 0 ++ pdb455SegList 1 ++ [(40, 52), (42, 50)]

/-- The 3 segment chord lists of `pdb455Deleted1`. -/
def pdb455Del1SegLists : List (List (Fin 141 × Fin 141)) :=
  [pdb455Del1Seg0, pdb455SegList 7, pdb455SegList 8]

/-- The 3 segment chord lists of `pdb455Deleted2`. -/
def pdb455Del2SegLists : List (List (Fin 141 × Fin 141)) :=
  [pdb455Del2Seg0, pdb455SegList 7, pdb455SegList 8]

/-- Segment partition of `pdb455Deleted1` into 3 segments of weights `[25, 12, 12]`. -/
theorem segmentPartition_parts_pdb455Deleted1 :
    (segmentPartition pdb455Deleted1).parts = (pdb455Del1SegLists.map List.toFinset).toFinset :=
  segmentPartition_parts_of_checkPartList pdb455Deleted1_arcs (by decide)

/-- Segment partition of `pdb455Deleted2` into 3 segments of weights `[25, 12, 12]`. -/
theorem segmentPartition_parts_pdb455Deleted2 :
    (segmentPartition pdb455Deleted2).parts = (pdb455Del2SegLists.map List.toFinset).toFinset :=
  segmentPartition_parts_of_checkPartList pdb455Deleted2_arcs (by decide)

private theorem areConsecutive_of_list {n : ℕ} {L : List (Fin n × Fin n)}
    (c₁ c₂ : Fin n × Fin n) (hc₁ : c₁ ∈ L) (hc₂ : c₂ ∈ L) (hlt : c₁.1 < c₂.1)
    (hall : L.all (fun c ↦ decide (c.1 ≤ c₁.1) || decide (c₂.1 ≤ c.1)) = true) :
    AreConsecutiveInSegment L.toFinset c₁ c₂ := by
  refine ⟨List.mem_toFinset.mpr hc₁, List.mem_toFinset.mpr hc₂, hlt, fun c hc ↦ ?_⟩
  have h := List.all_eq_true.mp hall c (List.mem_toFinset.mp hc)
  simpa only [Bool.or_eq_true, decide_eq_true_eq] using h

private theorem isBulgeBase_of_consec_gap {n b : ℕ} {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts)
    (c₁ c₂ : Fin n × Fin n) (hcon : AreConsecutiveInSegment S c₁ c₂)
    {x : Fin n} (hx : x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2)
    (hxor : Xor (Set.Ioo c₁.1 c₂.1).Nonempty (Set.Ioo c₂.2 c₁.2).Nonempty) :
    IsBulgeBase D x :=
  ⟨isUnpairedBase_of_mem_consecutive_gap hS hcon hx, S, hS, c₁, c₂, hcon, hx, hxor⟩

private theorem isInteriorLoopBase_of_consec_gap {n b : ℕ} {D : PartialMatching n b}
    {S : Finset (Fin n × Fin n)} (hS : S ∈ (segmentPartition D).parts)
    (c₁ c₂ : Fin n × Fin n) (hcon : AreConsecutiveInSegment S c₁ c₂)
    {x : Fin n} (hx : x ∈ Set.Ioo c₁.1 c₂.1 ∪ Set.Ioo c₂.2 c₁.2)
    (hL : (Set.Ioo c₁.1 c₂.1).Nonempty) (hR : (Set.Ioo c₂.2 c₁.2).Nonempty) :
    IsInteriorLoopBase D x :=
  ⟨isUnpairedBase_of_mem_consecutive_gap hS hcon hx, S, hS, c₁, c₂, hcon, hx, hL, hR⟩

private theorem pdb455Del1Seg0_mem_parts :
    pdb455Del1Seg0.toFinset ∈ (segmentPartition pdb455Deleted1).parts := by
  rw [segmentPartition_parts_pdb455Deleted1]; simp [pdb455Del1SegLists]

private theorem pdb455Del2Seg0_mem_parts :
    pdb455Del2Seg0.toFinset ∈ (segmentPartition pdb455Deleted2).parts := by
  rw [segmentPartition_parts_pdb455Deleted2]; simp [pdb455Del2SegLists]

/-- In `pdb455Deleted1` (obtained by removing `{(40, 52)}`), base `40` lies in the single-sided
bulge gap `(38, 41)` between consecutive chords `(38, 55)` and `(41, 54)`. -/
theorem isBulgeBase_pdb455Deleted1_40 : IsBulgeBase pdb455Deleted1 40 :=
  isBulgeBase_of_consec_gap pdb455Del1Seg0_mem_parts (38, 55) (41, 54)
    (areConsecutive_of_list (38, 55) (41, 54) (by decide) (by decide) (by decide) (by decide))
    (Or.inl ⟨by decide, by decide⟩)
    (Or.inl ⟨(Ioo_fin_nonempty_iff 38 41).mpr (by decide),
      fun h ↦ absurd ((Ioo_fin_nonempty_iff 54 55).mp h) (by decide)⟩)

/-- In `pdb455Deleted1` (obtained by removing `{(40, 52)}`), base `52` lies in the single-sided
bulge gap `(50, 54)` between consecutive chords `(41, 54)` and `(42, 50)`. -/
theorem isBulgeBase_pdb455Deleted1_52 : IsBulgeBase pdb455Deleted1 52 :=
  isBulgeBase_of_consec_gap pdb455Del1Seg0_mem_parts (41, 54) (42, 50)
    (areConsecutive_of_list (41, 54) (42, 50) (by decide) (by decide) (by decide) (by decide))
    (Or.inr ⟨by decide, by decide⟩)
    (Or.inr ⟨(Ioo_fin_nonempty_iff 50 54).mpr (by decide),
      fun h ↦ absurd ((Ioo_fin_nonempty_iff 41 42).mp h) (by decide)⟩)

/-- In `pdb455Deleted2` (obtained by removing `{(41, 54)}`), base `41` lies in the two-sided
interior-loop gap `(40, 42) ∪ (50, 52)` between consecutive chords `(40, 52)` and `(42, 50)`. -/
theorem isInteriorLoopBase_pdb455Deleted2_41 : IsInteriorLoopBase pdb455Deleted2 41 :=
  isInteriorLoopBase_of_consec_gap pdb455Del2Seg0_mem_parts (40, 52) (42, 50)
    (areConsecutive_of_list (40, 52) (42, 50) (by decide) (by decide) (by decide) (by decide))
    (Or.inl ⟨by decide, by decide⟩)
    ((Ioo_fin_nonempty_iff 40 42).mpr (by decide))
    ((Ioo_fin_nonempty_iff 50 52).mpr (by decide))

/-- In `pdb455Deleted2` (obtained by removing `{(41, 54)}`), base `54` lies in the two-sided
interior-loop gap `(38, 40) ∪ (52, 55)` between consecutive chords `(38, 55)` and `(40, 52)`. -/
theorem isInteriorLoopBase_pdb455Deleted2_54 : IsInteriorLoopBase pdb455Deleted2 54 :=
  isInteriorLoopBase_of_consec_gap pdb455Del2Seg0_mem_parts (38, 55) (40, 52)
    (areConsecutive_of_list (38, 55) (40, 52) (by decide) (by decide) (by decide) (by decide))
    (Or.inr ⟨by decide, by decide⟩)
    ((Ioo_fin_nonempty_iff 38 40).mpr (by decide))
    ((Ioo_fin_nonempty_iff 52 55).mpr (by decide))

/-- Complete summary for `pdb455Diagram` (`3DIG` / `PDB_455`): minimum cover weight `8`,
pseudoknot count `3`, two optimal covers `pdb455Cover1 ≠ pdb455Cover2` with lex keys `[40, 44, 68]`
and `[41, 44, 68]`, `findPKsSeg` selecting `pdb455Cover1`, and distinct post-deletion motif
classifications (bulges at `40, 52` vs. interior loops at `41, 54`). -/
theorem pdb455_lex_tiebreak_summary :
    minVertexCoverWeight (segmentGraph pdb455Diagram) segmentWeight = 8 ∧
    numPseudoknotsSeg pdb455Diagram = 3 ∧
    findPKsSegCandidates pdb455Diagram = {pdb455Cover1, pdb455Cover2} ∧
    pdb455Cover1 ≠ pdb455Cover2 ∧
    segCoverLexKey pdb455Cover1 = [40, 44, 68] ∧
    segCoverLexKey pdb455Cover2 = [41, 44, 68] ∧
    findPKsSeg pdb455Diagram = pdb455Cover1 ∧
    IsCrossingless pdb455Deleted1 ∧
    IsCrossingless pdb455Deleted2 ∧
    (IsBulgeBase pdb455Deleted1 40 ∧ IsBulgeBase pdb455Deleted1 52) ∧
    (IsInteriorLoopBase pdb455Deleted2 41 ∧ IsInteriorLoopBase pdb455Deleted2 54) :=
  ⟨minVertexCoverWeight_pdb455Diagram, numPseudoknotsSeg_pdb455Diagram,
   findPKsSegCandidates_pdb455Diagram, pdb455Cover1_ne_pdb455Cover2,
   segCoverLexKey_pdb455Cover1, segCoverLexKey_pdb455Cover2, findPKsSeg_pdb455Diagram,
   isCrossingless_pdb455Deleted1, isCrossingless_pdb455Deleted2,
   ⟨isBulgeBase_pdb455Deleted1_40, isBulgeBase_pdb455Deleted1_52⟩,
   ⟨isInteriorLoopBase_pdb455Deleted2_41, isInteriorLoopBase_pdb455Deleted2_54⟩⟩

end PDB455PostDeletionMotifs

end Papers.arxiv_2512_19939
