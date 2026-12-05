module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Civino and Valerio Fedele,
   "Classification of small binary bibraces via bilinear maps", arXiv:2510.05848 (v1),
   https://arxiv.org/abs/2510.05848v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05848.OrbitCounting

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import Papers.arxiv_2510_05848.SmallOrbitClassification

/-!
# Classification of $3$-Dimensional Nondegenerate Subspaces of $\Lambda_5$ ($m = 5, d = 3$)

This module proves the complete $\mathrm{GL}(5, \mathbb{F}_2)$-congruence classification of
$3$-dimensional nondegenerate subspaces of $\Lambda_5$ (`m = 5, d = 3`) from Table `tab:class`
of Civino–Fedele (`arXiv:2510.05848` v1):

* There are exactly $16$ pairwise non-congruent $3$-dimensional nondegenerate subspaces
  `dimFiveSubspace i` (`i : Fin 16`), with self-congruence orders `dimFiveSCBound i` and
  congruence orbit cardinalities `9999360 / dimFiveSCBound i` summing to
  `nondegAltSubspaceCount 5 3 = 6304780`.
* Consequently, `nondegOrbitCount 5 3 = 16`, there are $16$ isomorphism classes of primitive
  nondegenerate binary alternating algebras on $\mathbb{F}_2^5 \oplus \mathbb{F}_2^3$
  (`natCard_primitiveAlgIso_five_three`), and the total number of isomorphism classes satisfies
  `natCard_algIso_five_three_formula` (giving `natCard_algIso_five_three`).

## Main declarations

* `dimFiveRep`, `dimFiveSubspace`, `dimFiveSCBound`: the $16$ canonical $3$-tuples of
  $5 \times 5$ alternating matrices, their spans, and their self-congruence bounds.
* `natCard_generalLinearGroup_five`: $|\mathrm{GL}(5, \mathbb{F}_2)| = 9{,}999{,}360$.
* `dimFive_orbit_classification`: exact orbit sizes, completeness of the $16$-orbit partition,
  and `nondegOrbitCount 5 3 = 16`.
* `nondegOrbitCount_five_three`, `natCard_primitiveAlgIso_five_three`,
  `natCard_algIso_five_three_formula`, `natCard_algIso_five_three`: Table `tab:class`
  $(m, d) = (5, 3)$ classification counts.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

/-! ### 1. The $16$ Representatives and Stabilizer Bounds for $(m, d) = (5, 3)$ -/

/-- The $16$ canonical $3$-tuples in $\Lambda_5^3$ ($0$-based indices on `Fin 5`) representing the
$16$ congruence orbits of $3$-dimensional nondegenerate subspaces of $\Lambda_5$. -/
@[expose] def dimFiveRep (i : Fin 16) : Fin 3 → AltMatrixF2 5 :=
  let E := stdAltBasisF2 (m := 5)
  match i.1 with
  | 0 => ![E 0 3 + E 1 2, E 0 2 + E 3 4, E 2 3]
  | 1 => ![E 1 2 + E 3 4, E 1 3, E 0 3]
  | 2 => ![E 0 1 + E 1 4 + E 2 3, E 0 1, E 0 2]
  | 3 => ![E 0 2 + E 1 3, E 1 4 + E 2 3 + E 2 4, E 0 1 + E 1 3 + E 2 4]
  | 4 => ![E 0 4, E 1 4, E 2 3]
  | 5 => ![E 0 1 + E 3 4, E 2 4, E 2 3]
  | 6 => ![E 0 1 + E 2 4, E 0 4 + E 1 4 + E 2 3, E 1 2]
  | 7 => ![E 0 2, E 1 4 + E 2 4, E 1 3 + E 3 4]
  | 8 => ![E 0 3 + E 1 2 + E 2 4, E 0 2 + E 1 2, E 0 2 + E 3 4]
  | 9 => ![E 0 3 + E 1 2 + E 1 3, E 0 3 + E 2 4, E 0 1 + E 2 3 + E 2 4]
  | 10 => ![E 0 3 + E 2 4, E 0 4 + E 1 3, E 1 2 + E 1 3]
  | 11 => ![E 1 4, E 0 4 + E 1 2, E 2 3]
  | 12 => ![E 0 1 + E 2 3 + E 2 4, E 0 3, E 0 4 + E 1 4]
  | 13 => ![E 0 3, E 0 2 + E 1 4 + E 2 3, E 0 1 + E 2 3]
  | 14 => ![E 1 4, E 0 4 + E 1 2 + E 2 3, E 0 3 + E 2 4]
  | _ => ![E 1 3 + E 2 4, E 0 4 + E 2 3, E 0 2 + E 1 4]

/-- The $3$-dimensional subspace of $\Lambda_5$ spanned by `dimFiveRep i`. -/
@[expose] def dimFiveSubspace (i : Fin 16) : Submodule (ZMod 2) (AltMatrixF2 5) :=
  Submodule.span (ZMod 2) (Set.range (dimFiveRep i))

/-- Definitional unfolding of `dimFiveSubspace`. -/
theorem dimFiveSubspace_def (i : Fin 16) :
    dimFiveSubspace i = Submodule.span (ZMod 2) (Set.range (dimFiveRep i)) :=
  rfl

/-- Self-congruence group order bounds for the $16$ orbit representatives in $\Lambda_5$. -/
@[expose] def dimFiveSCBound (i : Fin 16) : ℕ :=
  match i.1 with
  | 0 => 384 | 1 => 256 | 2 => 192 | 3 => 168
  | 4 => 144 | 5 => 144 | 6 => 64 | 7 => 48
  | 8 => 48 | 9 => 48 | 10 => 24 | 11 => 16
  | 12 => 16 | 13 => 16 | 14 => 8 | _ => 6

/-- Cardinality of $\mathrm{GL}(5, \mathbb{F}_2)$:
$|\mathrm{GL}(5, \mathbb{F}_2)| = \prod_{j=0}^4 (2^5 - 2^j) = 9{,}999{,}360$. -/
theorem natCard_generalLinearGroup_five :
    Nat.card (Matrix.GeneralLinearGroup (Fin 5) (ZMod 2)) = 9999360 := by
  rw [Matrix.card_GL_field]
  decide

/-! ### 2. Bitmask Reductions and Linear Independence -/

private def dimFiveRowBits (i : Fin 16) : List (List ℕ) :=
  match i.1 with
  | 0 => [[8, 4, 2, 1, 0], [4, 0, 1, 16, 8], [0, 0, 8, 4, 0]]
  | 1 => [[0, 4, 2, 16, 8], [0, 8, 0, 2, 0], [8, 0, 0, 1, 0]]
  | 2 => [[2, 17, 8, 4, 2], [2, 1, 0, 0, 0], [4, 0, 1, 0, 0]]
  | 3 => [[4, 8, 1, 2, 0], [0, 16, 24, 4, 6], [2, 9, 16, 2, 4]]
  | 4 => [[16, 0, 0, 0, 1], [0, 16, 0, 0, 2], [0, 0, 8, 4, 0]]
  | 5 => [[2, 1, 0, 16, 8], [0, 0, 16, 0, 4], [0, 0, 8, 4, 0]]
  | 6 => [[2, 1, 16, 0, 4], [16, 16, 8, 4, 3], [0, 4, 2, 0, 0]]
  | 7 => [[4, 0, 1, 0, 0], [0, 16, 16, 0, 6], [0, 8, 0, 18, 8]]
  | 8 => [[8, 4, 18, 1, 4], [4, 4, 3, 0, 0], [4, 0, 1, 16, 8]]
  | 9 => [[8, 12, 2, 3, 0], [8, 0, 16, 1, 4], [2, 1, 24, 4, 4]]
  | 10 => [[8, 0, 16, 1, 4], [16, 8, 0, 2, 1], [0, 12, 2, 2, 0]]
  | 11 => [[0, 16, 0, 0, 2], [16, 4, 2, 0, 1], [0, 0, 8, 4, 0]]
  | 12 => [[2, 1, 24, 4, 4], [8, 0, 0, 1, 0], [16, 16, 0, 0, 3]]
  | 13 => [[8, 0, 0, 1, 0], [4, 16, 9, 4, 2], [2, 1, 8, 4, 0]]
  | 14 => [[0, 16, 0, 0, 2], [16, 4, 10, 4, 1], [8, 0, 16, 1, 4]]
  | _ => [[0, 8, 16, 2, 4], [16, 0, 8, 4, 1], [4, 16, 1, 0, 2]]

private lemma toSeqRows_dimFiveRep (i : Fin 16) : toSeqRows (dimFiveRep i) = dimFiveRowBits i := by
  fin_cases i <;> dsimp only [dimFiveRep, dimFiveRowBits] <;> decide

private lemma linearIndependent_of_linComb_ne {B : Fin 3 → AltMatrixF2 5}
    (h : ((List.range 8).tail.all fun c ↦
      linCombRowsBits 5 (toSeqRows B) c != [0, 0, 0, 0, 0]) = true) :
    LinearIndependent (ZMod 2) B := by
  rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hg0; push Not at hg0
  have hne : g ≠ 0 := fun h0 ↦ let ⟨i, hi⟩ := hg0; hi (congrFun h0 i)
  have hc : vecBits g ∈ (List.range 8).tail :=
    mem_tail_range_iff.mpr ⟨Nat.pos_of_ne_zero ((vecBits_ne_zero_iff g).mpr hne), vecBits_lt g⟩
  have hneq := bne_iff_ne.mp (List.all_eq_true.mp h (vecBits g) hc)
  have hsum0 : (∑ r : Fin 3, g r • (B r).1) = 0 := by
    have hv := congrArg Subtype.val hg; simpa [Submodule.coe_sum, SetLike.val_smul] using hv
  rw [linCombRowsBits_matRowsBits, hsum0] at hneq
  exact hneq (by decide : matRowsBits (0 : Matrix (Fin 5) (Fin 5) (ZMod 2)) = [0, 0, 0, 0, 0])

private lemma dimFiveRep_linearIndependent (i : Fin 16) :
    LinearIndependent (ZMod 2) (dimFiveRep i) := by
  refine linearIndependent_of_linComb_ne ?_
  rw [toSeqRows_dimFiveRep]
  fin_cases i <;> decide

private lemma dimFiveSubspace_finrank (i : Fin 16) :
    Module.finrank (ZMod 2) (dimFiveSubspace i) = 3 := by
  rw [dimFiveSubspace_def, finrank_span_eq_card (dimFiveRep_linearIndependent i), Fintype.card_fin]

private lemma dimFiveSubspace_nondegenerate (i : Fin 16) :
    IsNondegenerateAltSubspace (dimFiveSubspace i) := by
  refine (isNondegenerateAltSubspace_span_range_iff (dimFiveRep i)).mpr ?_
  refine isNondegenerate_of_radCountBits (by decide : 5 ≤ 6) (dimFiveRep i) ?_
  rw [toSeqRows_dimFiveRep]
  fin_cases i <;> decide

private lemma dimFiveSubspace_sc_le (i : Fin 16) :
    Nat.card (selfCongruenceGroup (dimFiveSubspace i)) ≤ dimFiveSCBound i := by
  refine (natCard_selfCongruenceGroup_le_countSCBound (by decide : 5 ≤ 6)
    (dimFiveRep_linearIndependent i)).trans_eq ?_
  rw [toSeqRows_dimFiveRep]
  fin_cases i <;> dsimp only [dimFiveRowBits, dimFiveSCBound] <;> decide +kernel

/-! ### 3. Pairwise Non-Congruence of All $16$ Orbit Representatives -/

private def seqRankCount2 (i : Fin 16) : ℕ :=
  match i.1 with
  | 0 | 6 | 8 | 10 | 13 | 14 => 1
  | 1 | 2 | 5 | 7 => 3
  | 4 => 4
  | 11 | 12 => 2
  | _ => 0

private def seqRankRaw (Brows : List (List ℕ)) : List ℕ :=
  (List.range 8).tail.map fun c ↦ 5 - Nat.log2 (kerCountBits 5 (linCombRowsBits 5 Brows c))

private lemma seqRankListBits_count2 (i : Fin 16) :
    (seqRankListBits 5 3 (dimFiveRowBits i)).count 2 = seqRankCount2 i := by
  refine ((List.mergeSort_perm (seqRankRaw (dimFiveRowBits i)) _).count_eq 2).trans ?_
  fin_cases i <;> dsimp only [seqRankRaw, dimFiveRowBits, seqRankCount2] <;> decide +kernel

private def subplaneRaw (Brows : List (List ℕ)) (w : ℕ) : List ℕ :=
  let ranks := (List.range 8).tail.map fun c ↦
    5 - Nat.log2 (kerCountBits 5 (linCombRowsBits 5 Brows c))
  ((List.range 8).tail.zip ranks).filterMap fun (c, r) ↦ if dotBits w c then none else some r

private def subplaneOuter (Brows : List (List ℕ)) : List (List ℕ) :=
  (List.range 8).tail.map fun w ↦ (subplaneRaw Brows w).mergeSort

private lemma mem_subplaneRankMultiset_222_of {Brows : List (List ℕ)} {w : ℕ}
    (hw : w ∈ (List.range 8).tail) (hraw : subplaneRaw Brows w = [2, 2, 2]) :
    [2, 2, 2] ∈ subplaneRankMultiset 5 Brows := by
  refine ((List.mergeSort_perm (subplaneOuter Brows) listLe).mem_iff).mpr
    (List.mem_map.mpr ⟨w, hw, ?_⟩)
  rw [hraw]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h1 h2)
    ((List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
      (fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b ↦ by rcases Nat.le_total a b with h | h <;> simp [h]) _).imp fun h ↦
        of_decide_eq_true h)
    (by decide) (List.mergeSort_perm _ _)

private lemma not_mem_subplaneRankMultiset_222_of {Brows : List (List ℕ)}
    (h : ((List.range 8).tail.all fun w ↦ (subplaneRaw Brows w).count 2 < 3) = true) :
    [2, 2, 2] ∉ subplaneRankMultiset 5 Brows := by
  intro hmem
  obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp
    (((List.mergeSort_perm (subplaneOuter Brows) listLe).mem_iff).mp hmem)
  have hlt := of_decide_eq_true (List.all_eq_true.mp h w hw)
  have hcnt : (([2, 2, 2] : List ℕ)).count 2 = 3 := rfl
  rw [← hw_eq, (List.mergeSort_perm _ _).count_eq 2] at hcnt
  omega

private lemma subplane_222_1257 :
    [2, 2, 2] ∈ subplaneRankMultiset 5 (dimFiveRowBits 1) ∧
      [2, 2, 2] ∈ subplaneRankMultiset 5 (dimFiveRowBits 2) ∧
      [2, 2, 2] ∈ subplaneRankMultiset 5 (dimFiveRowBits 5) ∧
      [2, 2, 2] ∉ subplaneRankMultiset 5 (dimFiveRowBits 7) :=
  ⟨mem_subplaneRankMultiset_222_of (w := 1) (by decide) (by decide +kernel),
   mem_subplaneRankMultiset_222_of (w := 1) (by decide) (by decide +kernel),
   mem_subplaneRankMultiset_222_of (w := 1) (by decide) (by decide +kernel),
   not_mem_subplaneRankMultiset_222_of (by decide +kernel)⟩

private lemma ne_congr_of_seqRank {i j : Fin 16} (h : seqRankCount2 i ≠ seqRankCount2 j) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  rintro ⟨A, hA⟩; apply h
  rw [← seqRankListBits_count2 i, ← seqRankListBits_count2 j]
  have hs := ascendantRankSeq_map_altMatrixCongrEquiv A (dimFiveSubspace j)
  rw [hA] at hs
  rw [dimFiveSubspace_def, dimFiveSubspace_def,
    ascendantRankSeq_eq_seqRankListBits (by decide : 5 ≤ 6) (dimFiveRep i)
      (dimFiveRep_linearIndependent i),
    ascendantRankSeq_eq_seqRankListBits (by decide : 5 ≤ 6) (dimFiveRep j)
      (dimFiveRep_linearIndependent j)] at hs
  simpa only [← toSeqRows_eq_map, toSeqRows_dimFiveRep] using congrArg (List.count 2) hs

private lemma ne_congr_of_subplane_222 {i j : Fin 16}
    (hi : [2, 2, 2] ∈ subplaneRankMultiset 5 (dimFiveRowBits i))
    (hj : [2, 2, 2] ∉ subplaneRankMultiset 5 (dimFiveRowBits j)) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  intro hc; apply hj
  have hs := subplaneRankMultiset_eq_of_congr (by decide : 5 ≤ 6)
    (dimFiveRep_linearIndependent i) (dimFiveRep_linearIndependent j) hc
  simp only [← toSeqRows_eq_map, toSeqRows_dimFiveRep] at hs
  rwa [← hs]

private lemma ne_congr_of_check {i j : Fin 16}
    (h : notCongrCheck 5 3 (dimFiveRowBits i) (dimFiveRowBits j) = true) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  refine not_areCongruentAltSubspaces_of_notCongrCheck (by decide : 5 ≤ 6)
    (dimFiveRep_linearIndependent i) (dimFiveRep_linearIndependent j) ?_
  simpa only [toSeqRows_dimFiveRep] using h

private lemma not_congr_bucketA_0 :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace 0) (dimFiveSubspace 6) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 0) (dimFiveSubspace 8) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 0) (dimFiveSubspace 10) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 0) (dimFiveSubspace 13) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 0) (dimFiveSubspace 14) :=
  ⟨ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel)⟩

private lemma not_congr_bucketA_6 :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace 6) (dimFiveSubspace 8) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 6) (dimFiveSubspace 10) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 6) (dimFiveSubspace 13) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 6) (dimFiveSubspace 14) :=
  ⟨ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel)⟩

private lemma not_congr_bucketA_8 :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace 8) (dimFiveSubspace 10) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 8) (dimFiveSubspace 13) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 8) (dimFiveSubspace 14) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 10) (dimFiveSubspace 13) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 10) (dimFiveSubspace 14) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 13) (dimFiveSubspace 14) :=
  ⟨ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel)⟩

private lemma not_congr_other_buckets :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace 1) (dimFiveSubspace 2) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 1) (dimFiveSubspace 5) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 2) (dimFiveSubspace 5) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 3) (dimFiveSubspace 9) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 3) (dimFiveSubspace 15) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 9) (dimFiveSubspace 15) ∧
      ¬ AreCongruentAltSubspaces (dimFiveSubspace 11) (dimFiveSubspace 12) :=
  ⟨ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel), ne_congr_of_check (by decide +kernel),
   ne_congr_of_check (by decide +kernel)⟩

private lemma bucket_cases_of_seqRankCount2 (i : Fin 16) :
    (seqRankCount2 i = 0 ∧ (i = 3 ∨ i = 9 ∨ i = 15)) ∨
    (seqRankCount2 i = 1 ∧ (i = 0 ∨ i = 6 ∨ i = 8 ∨ i = 10 ∨ i = 13 ∨ i = 14)) ∨
    (seqRankCount2 i = 2 ∧ (i = 11 ∨ i = 12)) ∨
    (seqRankCount2 i = 3 ∧ (i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 7)) ∨
    (seqRankCount2 i = 4 ∧ i = 4) := by
  fin_cases i <;> decide

private lemma not_congr_bucket0 {i j : Fin 16} (hlt : i < j)
    (hi : i = 3 ∨ i = 9 ∨ i = 15) (hj : j = 3 ∨ j = 9 ∨ j = 15) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  have hO := not_congr_other_buckets
  rcases hi with rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact hO.2.2.2.1
    · exact hO.2.2.2.2.1
  · rcases hj with rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact hO.2.2.2.2.2.1
  · exact absurd hlt (by rcases hj with rfl | rfl | rfl <;> decide)

private lemma not_congr_bucket1 {i j : Fin 16} (hlt : i < j)
    (hi : i = 0 ∨ i = 6 ∨ i = 8 ∨ i = 10 ∨ i = 13 ∨ i = 14)
    (hj : j = 0 ∨ j = 6 ∨ j = 8 ∨ j = 10 ∨ j = 13 ∨ j = 14) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  have hA0 := not_congr_bucketA_0
  have hA6 := not_congr_bucketA_6
  have hA8 := not_congr_bucketA_8
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact hA0.1
    · exact hA0.2.1
    · exact hA0.2.2.1
    · exact hA0.2.2.2.1
    · exact hA0.2.2.2.2
  · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact hA6.1
    · exact hA6.2.1
    · exact hA6.2.2.1
    · exact hA6.2.2.2
  · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact hA8.1
    · exact hA8.2.1
    · exact hA8.2.2.1
  · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact hA8.2.2.2.1
    · exact hA8.2.2.2.2.1
  · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact hA8.2.2.2.2.2
  · exact absurd hlt (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

private lemma not_congr_bucket2 {i j : Fin 16} (hlt : i < j)
    (hi : i = 11 ∨ i = 12) (hj : j = 11 ∨ j = 12) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd hlt (by decide)
  · exact not_congr_other_buckets.2.2.2.2.2.2
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)

private lemma not_congr_bucket3 {i j : Fin 16} (hlt : i < j)
    (hi : i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 7) (hj : j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 7) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  have h1257 := subplane_222_1257
  have hO := not_congr_other_buckets
  rcases hi with rfl | rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact hO.1
    · exact hO.2.1
    · exact ne_congr_of_subplane_222 h1257.1 h1257.2.2.2
  · rcases hj with rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact hO.2.2.1
    · exact ne_congr_of_subplane_222 h1257.2.1 h1257.2.2.2
  · rcases hj with rfl | rfl | rfl | rfl
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact absurd hlt (by decide)
    · exact ne_congr_of_subplane_222 h1257.2.2.1 h1257.2.2.2
  · exact absurd hlt (by rcases hj with rfl | rfl | rfl | rfl <;> decide)

private lemma not_congr_from_lt {i j : Fin 16} (hlt : i < j)
    (heq : seqRankCount2 i = seqRankCount2 j) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  rcases bucket_cases_of_seqRankCount2 i with
    ⟨hi0, hi⟩ | ⟨hi1, hi⟩ | ⟨hi2, hi⟩ | ⟨hi3, hi⟩ | ⟨hi4, rfl⟩ <;>
  rcases bucket_cases_of_seqRankCount2 j with
    ⟨hj0, hj⟩ | ⟨hj1, hj⟩ | ⟨hj2, hj⟩ | ⟨hj3, hj⟩ | ⟨hj4, rfl⟩
  · exact not_congr_bucket0 hlt hi hj
  · exact absurd heq (by rw [hi0, hj1]; decide)
  · exact absurd heq (by rw [hi0, hj2]; decide)
  · exact absurd heq (by rw [hi0, hj3]; decide)
  · exact absurd heq (by rw [hi0, hj4]; decide)
  · exact absurd heq (by rw [hi1, hj0]; decide)
  · exact not_congr_bucket1 hlt hi hj
  · exact absurd heq (by rw [hi1, hj2]; decide)
  · exact absurd heq (by rw [hi1, hj3]; decide)
  · exact absurd heq (by rw [hi1, hj4]; decide)
  · exact absurd heq (by rw [hi2, hj0]; decide)
  · exact absurd heq (by rw [hi2, hj1]; decide)
  · exact not_congr_bucket2 hlt hi hj
  · exact absurd heq (by rw [hi2, hj3]; decide)
  · exact absurd heq (by rw [hi2, hj4]; decide)
  · exact absurd heq (by rw [hi3, hj0]; decide)
  · exact absurd heq (by rw [hi3, hj1]; decide)
  · exact absurd heq (by rw [hi3, hj2]; decide)
  · exact not_congr_bucket3 hlt hi hj
  · exact absurd heq (by rw [hi3, hj4]; decide)
  · exact absurd heq (by rw [hi4, hj0]; decide)
  · exact absurd heq (by rw [hi4, hj1]; decide)
  · exact absurd heq (by rw [hi4, hj2]; decide)
  · exact absurd heq (by rw [hi4, hj3]; decide)
  · exact absurd hlt (by decide)

private lemma not_congr_lt {i j : Fin 16} (hlt : i < j) :
    ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) := by
  by_cases hseq : seqRankCount2 i = seqRankCount2 j
  · exact not_congr_from_lt hlt hseq
  · exact ne_congr_of_seqRank hseq

private lemma dimFiveSubspace_pairwise_not_congr :
    Pairwise fun i j : Fin 16 ↦
      ¬ AreCongruentAltSubspaces (dimFiveSubspace i) (dimFiveSubspace j) :=
  fun _ _ hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h
    · exact not_congr_lt h
    · exact fun hc ↦ not_congr_lt h (areCongruentAltSubspaces_symm hc)

/-! ### 4. Complete Classification for $(m, d) = (5, 3)$ (Table `tab:class`) -/

/-- **Complete Orbit Classification for $(m, d) = (5, 3)$ (Table `tab:class`)**:
the $16$ representatives `dimFiveSubspace i` (`i : Fin 16`) have exact orbit cardinalities
`9999360 / dimFiveSCBound i`, partition all $3$-dimensional nondegenerate subspaces of
$\Lambda_5$, and yield `nondegOrbitCount 5 3 = 16`. -/
theorem dimFive_orbit_classification :
    (∀ i : Fin 16, Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 5) //
        AreCongruentAltSubspaces 𝒞 (dimFiveSubspace i)} = 9999360 / dimFiveSCBound i) ∧
    (∀ 𝒞 : Submodule (ZMod 2) (AltMatrixF2 5), Module.finrank (ZMod 2) 𝒞 = 3 →
      IsNondegenerateAltSubspace 𝒞 →
        ∃! i : Fin 16, AreCongruentAltSubspaces 𝒞 (dimFiveSubspace i)) ∧
    nondegOrbitCount 5 3 = 16 := by
  have h := complete_orbit_partition_of_sum_eq dimFiveSubspace dimFiveSubspace_finrank
    dimFiveSubspace_nondegenerate dimFiveSubspace_pairwise_not_congr dimFiveSCBound
    dimFiveSubspace_sc_le
    (fun i ↦ by
      rw [natCard_generalLinearGroup_five]
      fin_cases i <;> dsimp only [dimFiveSCBound] <;> norm_num)
    (by
      rw [natCard_generalLinearGroup_five, nondegAltSubspaceCount_five_three]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      dsimp only [dimFiveSCBound]
      norm_num)
  refine ⟨fun i ↦ ?_, h.2.1, h.2.2⟩
  have hi := h.1 i
  rw [natCard_generalLinearGroup_five] at hi
  exact hi

/-- There are exactly $16$ congruence orbits of $3$-dimensional nondegenerate subspaces in
$\Lambda_5$. -/
theorem nondegOrbitCount_five_three : nondegOrbitCount 5 3 = 16 :=
  dimFive_orbit_classification.2.2

/-- **Table `tab:class`, $(m, d) = (5, 3)$ primitive count**: there are exactly $16$ isomorphism
classes of primitive nondegenerate binary alternating algebras on $\mathbb{F}_2^5 \oplus
\mathbb{F}_2^3$. -/
theorem natCard_primitiveAlgIso_five_three :
    Nat.card (Quotient (primitiveAlgIsoSetoid 5 3)) = 16 :=
  (natCard_primitiveAlgIso_eq_nondegOrbitCount 5 3).trans nondegOrbitCount_five_three

/-- **Table `tab:class`, $(m, d) = (5, 3)$ total count formula**: the number of isomorphism classes
of all nondegenerate binary alternating algebras on $\mathbb{F}_2^5 \oplus \mathbb{F}_2^3$ equals
`nondegOrbitCount 5 1 + nondegOrbitCount 5 2 + 16`. -/
theorem natCard_algIso_five_three_formula :
    Nat.card (Quotient (algIsoSetoid 5 3)) =
      nondegOrbitCount 5 1 + nondegOrbitCount 5 2 + 16 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 5 3 (by decide)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    nondegOrbitCount_five_three]
  ring

/-- **Table `tab:class`, $(m, d) = (5, 3)$ total count**: there are exactly $18$ isomorphism
classes of nondegenerate binary alternating algebras on $\mathbb{F}_2^5 \oplus \mathbb{F}_2^3$. -/
theorem natCard_algIso_five_three : Nat.card (Quotient (algIsoSetoid 5 3)) = 18 := by
  rw [natCard_algIso_five_three_formula, nondegOrbitCount_five_one, nondegOrbitCount_five_two]

end Papers.arxiv_2510_05848
