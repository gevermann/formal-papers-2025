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
# Orbit Classification of $2$-Dimensional Nondegenerate Subspaces of $\Lambda_6$

This module formalizes the complete classification of the $8$ congruence orbits
$C_1, \dots, C_8$ of $2$-dimensional nondegenerate subspaces of $\Lambda_6$ (Table
`\label{tab:nondeg}`) and proves the `(8, 6, 2)` row of Table `\label{tab:class}` from
`SmallBibracesClassification.tex` (`arXiv:2510.05848` v1):

1. Explicit representatives `repTuple i : Fin 2 → AltMatrixF2 6` and subspaces
   `lambdaSixNondegOrbitRep i : Submodule (ZMod 2) (AltMatrixF2 6)` for $i \in \mathrm{Fin}\,8$.
2. Exact ascendant rank sequences (`lambdaSixNondegOrbit_rankSeq`) and pairwise non-congruence,
   separating distinct rank sequences via `ascendantRankSeq_map_altMatrixCongrEquiv` and the two
   iso-rank pairs $(C_2, C_3)$ and $(C_7, C_8)$ via
   `not_areCongruentAltSubspaces_of_notCongrCheck`.
3. Application of `complete_orbit_partition_of_sum_eq` with `nondegAltSubspaceCount_six_two` and
   `natCard_generalLinearGroup_six` to obtain exact orbit sizes (`lambdaSixNondegOrbit_card`),
   the complete orbit partition (`lambdaSixNondegOrbit_partition`), `nondegOrbitCount 6 2 = 8`,
   `Nat.card (Quotient (primitiveAlgIsoSetoid 6 2)) = 8`, and
   `Nat.card (Quotient (algIsoSetoid 6 2)) = 9` (`natCard_algIso_six_two`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2510_05848

open Matrix

section Helpers

private lemma stdAltBasisF2_apply {m : ℕ} (a b i j : Fin m) :
    (stdAltBasisF2 a b).1 i j =
      (if a = i ∧ b = j then 1 else 0) + (if b = i ∧ a = j then 1 else 0) := by
  simp [coe_stdAltBasisF2, Matrix.single_apply]

private lemma linearIndependent_two_of_coords {B : Fin 2 → AltMatrixF2 6}
    (a b c d : Fin 6) (hB0ab : (B 0).1 a b = 1) (hB1ab : (B 1).1 a b = 0)
    (hB0cd : (B 0).1 c d = 0) (hB1cd : (B 1).1 c d = 1) :
    LinearIndependent (ZMod 2) B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hab := congrFun (congrFun (congrArg Subtype.val hg) a) b
  have hcd := congrFun (congrFun (congrArg Subtype.val hg) c) d
  simp only [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Submodule.coe_zero, Matrix.zero_apply,
    hB0ab, hB1ab, hB0cd, hB1cd, mul_one, mul_zero, add_zero, zero_add] at hab hcd
  intro i
  fin_cases i <;> assumption

private def repTuple : Fin 8 → Fin 2 → AltMatrixF2 6
  | 0 => ![stdAltBasisF2 0 3 + stdAltBasisF2 1 4 + stdAltBasisF2 2 5,
      stdAltBasisF2 0 4 + stdAltBasisF2 0 5 + stdAltBasisF2 1 5 + stdAltBasisF2 2 3]
  | 1 => ![stdAltBasisF2 0 1 + stdAltBasisF2 2 3,
      stdAltBasisF2 0 1 + stdAltBasisF2 0 2 + stdAltBasisF2 1 3 + stdAltBasisF2 4 5]
  | 2 => ![stdAltBasisF2 0 1 + stdAltBasisF2 2 3,
      stdAltBasisF2 0 2 + stdAltBasisF2 1 4 + stdAltBasisF2 3 5]
  | 3 => ![stdAltBasisF2 0 1,
      stdAltBasisF2 0 3 + stdAltBasisF2 1 4 + stdAltBasisF2 2 5]
  | 4 => ![stdAltBasisF2 0 1 + stdAltBasisF2 2 3,
      stdAltBasisF2 0 2 + stdAltBasisF2 4 5]
  | 5 => ![stdAltBasisF2 0 1,
      stdAltBasisF2 2 3 + stdAltBasisF2 4 5]
  | 6 => ![stdAltBasisF2 0 1 + stdAltBasisF2 2 3,
      stdAltBasisF2 0 1 + stdAltBasisF2 4 5]
  | 7 => ![stdAltBasisF2 0 1 + stdAltBasisF2 2 3,
      stdAltBasisF2 0 4 + stdAltBasisF2 2 5]

private def repRows : Fin 8 → List (List ℕ)
  | 0 => [[8, 16, 32, 1, 2, 4], [48, 32, 8, 4, 1, 3]]
  | 1 => [[2, 1, 8, 4, 0, 0], [6, 9, 1, 2, 32, 16]]
  | 2 => [[2, 1, 8, 4, 0, 0], [4, 16, 1, 32, 2, 8]]
  | 3 => [[2, 1, 0, 0, 0, 0], [8, 16, 32, 1, 2, 4]]
  | 4 => [[2, 1, 8, 4, 0, 0], [4, 0, 1, 0, 32, 16]]
  | 5 => [[2, 1, 0, 0, 0, 0], [0, 0, 8, 4, 32, 16]]
  | 6 => [[2, 1, 8, 4, 0, 0], [2, 1, 0, 0, 32, 16]]
  | 7 => [[2, 1, 8, 4, 0, 0], [16, 0, 32, 0, 1, 4]]

private lemma toSeqRows_repTuple_eq (i : Fin 8) : toSeqRows (repTuple i) = repRows i := by
  fin_cases i <;>
    · simp only [toSeqRows_eq_map, List.finRange_succ, List.finRange_zero, List.map_cons,
        List.map_nil, Fin.val_zero, repTuple, repRows, Matrix.cons_val_zero, matRowsBits_eq_map,
        vecBits_eq_sum, Fin.sum_univ_six, Submodule.coe_add, Matrix.add_apply, stdAltBasisF2_apply]
      decide

private lemma repTuple_li (i : Fin 8) : LinearIndependent (ZMod 2) (repTuple i) := by
  fin_cases i
  · exact linearIndependent_two_of_coords 0 3 0 4
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])
  · exact linearIndependent_two_of_coords 2 3 4 5
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])
  · exact linearIndependent_two_of_coords 0 1 0 2
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])
  · exact linearIndependent_two_of_coords 0 1 0 3
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])
  · exact linearIndependent_two_of_coords 0 1 4 5
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])
  · exact linearIndependent_two_of_coords 0 1 2 3
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])
  · exact linearIndependent_two_of_coords 2 3 4 5
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])
  · exact linearIndependent_two_of_coords 0 1 0 4
      (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple]) (by simp [repTuple])

private lemma repTuple_nondeg (i : Fin 8) :
    IsNondegenerateAltSubspace (Submodule.span (ZMod 2) (Set.range (repTuple i))) := by
  refine (isNondegenerateAltSubspace_span_range_iff (repTuple i)).mpr ?_
  refine isNondegenerate_of_radCountBits (by decide : 6 ≤ 6) (repTuple i) ?_
  rw [toSeqRows_repTuple_eq]
  fin_cases i <;> decide +kernel

private def expectedRanks : Fin 8 → List ℕ
  | 0 => [6, 6, 6]
  | 1 => [4, 6, 6]
  | 2 => [4, 6, 6]
  | 3 => [2, 6, 6]
  | 4 => [4, 4, 6]
  | 5 => [2, 4, 6]
  | 6 => [4, 4, 4]
  | 7 => [4, 4, 4]

private def expectedSC : Fin 8 → ℕ
  | 0 => 1512
  | 1 => 720
  | 2 => 768
  | 3 => 9216
  | 4 => 288
  | 5 => 4320
  | 6 => 1296
  | 7 => 2304

private lemma repRows_rankSeq_aux (rows : List (List ℕ)) (raw exp : List ℕ)
    (hraw : (List.range 4).tail.map (fun c ↦
        6 - Nat.log2 (kerCountBits 6 (linCombRowsBits 6 rows c))) = raw)
    (hp : raw.Perm exp) (hs : exp.Pairwise (· ≤ ·)) :
    seqRankListBits 6 2 rows = exp :=
  seqRankListBits_eq_of_perm (show (List.range (2 ^ 2)).tail.map _ = raw from hraw) hp hs

private lemma repRows_rankSeq (i : Fin 8) : seqRankListBits 6 2 (repRows i) = expectedRanks i := by
  fin_cases i
  · exact repRows_rankSeq_aux (repRows 0) [6, 6, 6] [6, 6, 6] (by decide +kernel) (by decide)
      (by decide)
  · exact repRows_rankSeq_aux (repRows 1) [4, 6, 6] [4, 6, 6] (by decide +kernel) (by decide)
      (by decide)
  · exact repRows_rankSeq_aux (repRows 2) [4, 6, 6] [4, 6, 6] (by decide +kernel) (by decide)
      (by decide)
  · exact repRows_rankSeq_aux (repRows 3) [2, 6, 6] [2, 6, 6] (by decide +kernel) (by decide)
      (by decide)
  · exact repRows_rankSeq_aux (repRows 4) [4, 4, 6] [4, 4, 6] (by decide +kernel) (by decide)
      (by decide)
  · exact repRows_rankSeq_aux (repRows 5) [2, 4, 6] [2, 4, 6] (by decide +kernel) (by decide)
      (by decide)
  · exact repRows_rankSeq_aux (repRows 6) [4, 4, 4] [4, 4, 4] (by decide +kernel) (by decide)
      (by decide)
  · exact repRows_rankSeq_aux (repRows 7) [4, 4, 4] [4, 4, 4] (by decide +kernel) (by decide)
      (by decide)

private def countCongrSlice (Brows Crows : List (List ℕ)) (p : ℕ) (bs : List ℕ) : ℕ :=
  match initRemBits 6 Brows Crows with
  | none => 0
  | some rem => match pickMinRem rem with
    | none => 0
    | some ((j, _, _, _), rest) => foldNonzeroAff (fun y ↦
        let vecs := Brows.map fun rows ↦ matMulVecBitsFast rows y
        match updateRem j vecs rest with
        | none => 0
        | some rest' => countGo Brows rest' 5) p bs 0

private lemma countCongrSlice_cons (Brows Crows : List (List ℕ)) (p b : ℕ) (bs : List ℕ) :
    countCongrSlice Brows Crows p (b :: bs) =
      countCongrSlice Brows Crows p bs + countCongrSlice Brows Crows (p ^^^ b) bs := by
  unfold countCongrSlice
  cases h1 : initRemBits 6 Brows Crows with
  | none => simp
  | some rem => cases h2 : pickMinRem rem with
    | none => simp [h2]
    | some _ =>
      simp only [h2]
      exact foldNonzeroAff_add _ (p ^^^ b) bs _

private lemma countCongrBits_eq_slice (Brows Crows : List (List ℕ))
    (rem rest : List (ℕ × List ℕ × ℕ × List ℕ)) (j : ℕ) (b'j : List ℕ)
    (p0 : ℕ) (bs0 : List ℕ)
    (hinit : initRemBits 6 Brows Crows = some rem)
    (hpick : pickMinRem rem = some ((j, b'j, p0, bs0), rest))
    (hne : rest ≠ []) :
    countCongrBits 6 Brows Crows = countCongrSlice Brows Crows p0 bs0 := by
  cases rem with
  | nil => rw [pickMinRem_nil] at hpick; cases hpick
  | cons r₁ rs₁ => cases rest with
    | nil => exact absurd rfl hne
    | cons r₀ rs =>
      rw [countCongrBits_of_initRemBits_some hinit,
        countGo_eq_foldNonzeroAff_of_pickMinRem hpick hne, countCongrSlice, hinit]
      dsimp only
      rw [hpick]
      rfl

private lemma countCongrBits_eq_slice_of_check (Brows Crows : List (List ℕ))
    (j0 p0 : ℕ) (bs0 : List ℕ)
    (h : (match initRemBits 6 Brows Crows with
      | none => false
      | some rem => match pickMinRem rem with
        | none => false
        | some ((j, _, p, bs), rest) =>
          j == j0 && p == p0 && bs == bs0 && !rest.isEmpty) = true) :
    countCongrBits 6 Brows Crows = countCongrSlice Brows Crows p0 bs0 := by
  cases hi : initRemBits 6 Brows Crows with
  | none => simp [hi] at h
  | some rem => cases hp : pickMinRem rem with
    | none => simp [hi, hp] at h
    | some x =>
      rcases x with ⟨⟨j, b'j, p, bs⟩, rest⟩
      simp only [hi, hp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩
      exact countCongrBits_eq_slice Brows Crows rem rest j b'j p bs hi hp
        (fun h0 ↦ by simp [h0] at hne)

private lemma countCongrSlice_split4 (Brows Crows : List (List ℕ)) (p0 b0 b1 : ℕ) (bs : List ℕ) :
    countCongrSlice Brows Crows p0 (b0 :: b1 :: bs) =
      countCongrSlice Brows Crows p0 bs +
      countCongrSlice Brows Crows (p0 ^^^ b1) bs +
      countCongrSlice Brows Crows (p0 ^^^ b0) bs +
      countCongrSlice Brows Crows ((p0 ^^^ b0) ^^^ b1) bs := by
  rw [countCongrSlice_cons, countCongrSlice_cons, countCongrSlice_cons]
  omega

private lemma countCongrSlice_split8 (Brows Crows : List (List ℕ)) :
    countCongrSlice Brows Crows 0 [1, 2, 4, 8, 16, 32] =
      countCongrSlice Brows Crows 0 [8, 16, 32] +
      countCongrSlice Brows Crows 4 [8, 16, 32] +
      countCongrSlice Brows Crows 2 [8, 16, 32] +
      countCongrSlice Brows Crows 6 [8, 16, 32] +
      countCongrSlice Brows Crows 1 [8, 16, 32] +
      countCongrSlice Brows Crows 5 [8, 16, 32] +
      countCongrSlice Brows Crows 3 [8, 16, 32] +
      countCongrSlice Brows Crows 7 [8, 16, 32] := by
  rw [countCongrSlice_cons, Nat.zero_xor, countCongrSlice_split4 (p0 := 0),
    countCongrSlice_split4 (p0 := 1)]
  simp only [Nat.zero_xor, show (2 : ℕ) ^^^ 4 = 6 from rfl,
    show (1 : ℕ) ^^^ 4 = 5 from rfl, show (1 : ℕ) ^^^ 2 = 3 from rfl,
    show (3 : ℕ) ^^^ 4 = 7 from rfl]
  omega

private lemma countSCBound_two_eq (rows : List (List ℕ)) :
    countSCBound 6 2 rows =
      ([([1, 2] : List ℕ), [1, 3], [2, 1], [2, 3], [3, 1], [3, 2]].map fun Mrows ↦
        let Crows := applyMatRowsBits 6 Mrows rows
        if rankCompatBits 6 rows Crows then countCongrBits 6 rows Crows else 0).sum := by
  have hgl : glkRows 2 = [[1, 2], [1, 3], [2, 1], [2, 3], [3, 1], [3, 2]] := by decide
  rw [countSCBound_eq_sum, hgl]

private lemma countSCBound_two_of (rows : List (List ℕ)) (b12 b13 b21 b23 b31 b32 : Bool)
    (hb : ([([1, 2] : List ℕ), [1, 3], [2, 1], [2, 3], [3, 1], [3, 2]].map fun Mrows ↦
      rankCompatBits 6 rows (applyMatRowsBits 6 Mrows rows)) =
      [b12, b13, b21, b23, b31, b32]) :
    countSCBound 6 2 rows =
      (if b12 then countCongrBits 6 rows (applyMatRowsBits 6 [1, 2] rows) else 0) +
      (if b13 then countCongrBits 6 rows (applyMatRowsBits 6 [1, 3] rows) else 0) +
      (if b21 then countCongrBits 6 rows (applyMatRowsBits 6 [2, 1] rows) else 0) +
      (if b23 then countCongrBits 6 rows (applyMatRowsBits 6 [2, 3] rows) else 0) +
      (if b31 then countCongrBits 6 rows (applyMatRowsBits 6 [3, 1] rows) else 0) +
      (if b32 then countCongrBits 6 rows (applyMatRowsBits 6 [3, 2] rows) else 0) := by
  rw [countSCBound_two_eq]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hb
  rcases hb with ⟨h12, h13, h21, h23, h31, h32⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h12, h13, h21, h23, h31, h32]
  omega

private lemma sc0_12_0 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 0 [8, 16, 32] = 56 := by
  decide +kernel
private lemma sc0_12_1 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 1 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_12_2 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 2 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_12_3 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 3 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_12_4 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 4 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_12_5 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 5 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_12_6 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 6 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_12_7 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) 7 [8, 16, 32] = 64 := by
  decide +kernel

private lemma sc0_13_0 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 0 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_13_1 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 1 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_13_2 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 2 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_13_3 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 3 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_13_4 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 4 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_13_5 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 5 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_13_6 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 6 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_13_7 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) 7 [8, 16, 32] = 0 := by
  decide +kernel

private lemma sc0_21_0 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 0 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_21_1 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 1 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_21_2 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 2 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_21_3 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 3 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_21_4 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 4 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_21_5 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 5 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_21_6 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 6 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_21_7 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) 7 [8, 16, 32] = 0 := by
  decide +kernel

private lemma sc0_23_0 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 0 [8, 16, 32] = 56 := by
  decide +kernel
private lemma sc0_23_1 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 1 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_23_2 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 2 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_23_3 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 3 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_23_4 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 4 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_23_5 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 5 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_23_6 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 6 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_23_7 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) 7 [8, 16, 32] = 64 := by
  decide +kernel

private lemma sc0_31_0 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 0 [8, 16, 32] = 56 := by
  decide +kernel
private lemma sc0_31_1 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 1 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_31_2 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 2 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_31_3 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 3 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_31_4 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 4 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_31_5 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 5 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_31_6 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 6 [8, 16, 32] = 64 := by
  decide +kernel
private lemma sc0_31_7 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) 7 [8, 16, 32] = 64 := by
  decide +kernel

private lemma sc0_32_0 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 0 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_32_1 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 1 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_32_2 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 2 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_32_3 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 3 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_32_4 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 4 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_32_5 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 5 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_32_6 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 6 [8, 16, 32] = 0 := by
  decide +kernel
private lemma sc0_32_7 :
    countCongrSlice (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) 7 [8, 16, 32] = 0 := by
  decide +kernel

private lemma sc0_eq_of_init (M : List ℕ)
    (h : (match initRemBits 6 (repRows 0) (applyMatRowsBits 6 M (repRows 0)) with
      | none => false
      | some rem => match pickMinRem rem with
        | none => false
        | some ((j, _, p0, bs0), rest) =>
          j == 0 && p0 == 0 && bs0 == [1, 2, 4, 8, 16, 32] && !rest.isEmpty) = true) :
    countCongrBits 6 (repRows 0) (applyMatRowsBits 6 M (repRows 0)) =
      countCongrSlice (repRows 0) (applyMatRowsBits 6 M (repRows 0)) 0 [1, 2, 4, 8, 16, 32] :=
  countCongrBits_eq_slice_of_check _ _ 0 0 [1, 2, 4, 8, 16, 32] h

private lemma sc0_c12 :
    countCongrBits 6 (repRows 0) (applyMatRowsBits 6 [1, 2] (repRows 0)) = 504 := by
  rw [sc0_eq_of_init [1, 2] (by decide +kernel), countCongrSlice_split8,
    sc0_12_0, sc0_12_4, sc0_12_2, sc0_12_6, sc0_12_1, sc0_12_5, sc0_12_3, sc0_12_7]

private lemma sc0_c13 :
    countCongrBits 6 (repRows 0) (applyMatRowsBits 6 [1, 3] (repRows 0)) = 0 := by
  rw [sc0_eq_of_init [1, 3] (by decide +kernel), countCongrSlice_split8,
    sc0_13_0, sc0_13_4, sc0_13_2, sc0_13_6, sc0_13_1, sc0_13_5, sc0_13_3, sc0_13_7]

private lemma sc0_c21 :
    countCongrBits 6 (repRows 0) (applyMatRowsBits 6 [2, 1] (repRows 0)) = 0 := by
  rw [sc0_eq_of_init [2, 1] (by decide +kernel), countCongrSlice_split8,
    sc0_21_0, sc0_21_4, sc0_21_2, sc0_21_6, sc0_21_1, sc0_21_5, sc0_21_3, sc0_21_7]

private lemma sc0_c23 :
    countCongrBits 6 (repRows 0) (applyMatRowsBits 6 [2, 3] (repRows 0)) = 504 := by
  rw [sc0_eq_of_init [2, 3] (by decide +kernel), countCongrSlice_split8,
    sc0_23_0, sc0_23_4, sc0_23_2, sc0_23_6, sc0_23_1, sc0_23_5, sc0_23_3, sc0_23_7]

private lemma sc0_c31 :
    countCongrBits 6 (repRows 0) (applyMatRowsBits 6 [3, 1] (repRows 0)) = 504 := by
  rw [sc0_eq_of_init [3, 1] (by decide +kernel), countCongrSlice_split8,
    sc0_31_0, sc0_31_4, sc0_31_2, sc0_31_6, sc0_31_1, sc0_31_5, sc0_31_3, sc0_31_7]

private lemma sc0_c32 :
    countCongrBits 6 (repRows 0) (applyMatRowsBits 6 [3, 2] (repRows 0)) = 0 := by
  rw [sc0_eq_of_init [3, 2] (by decide +kernel), countCongrSlice_split8,
    sc0_32_0, sc0_32_4, sc0_32_2, sc0_32_6, sc0_32_1, sc0_32_5, sc0_32_3, sc0_32_7]

private lemma scBound_0 : countSCBound 6 2 (repRows 0) = 1512 := by
  rw [countSCBound_two_of (repRows 0) true true true true true true (by decide +kernel),
    sc0_c12, sc0_c13, sc0_c21, sc0_c23, sc0_c31, sc0_c32]
  rfl

private lemma sc_eq_of_init4 (idx : Fin 8) (M : List ℕ)
    (h : (match initRemBits 6 (repRows idx) (applyMatRowsBits 6 M (repRows idx)) with
      | none => false
      | some rem => match pickMinRem rem with
        | none => false
        | some ((j, _, p0, bs0), rest) =>
          j == 4 && p0 == 0 && bs0 == [16, 32] && !rest.isEmpty) = true) :
    countCongrBits 6 (repRows idx) (applyMatRowsBits 6 M (repRows idx)) =
      countCongrSlice (repRows idx) (applyMatRowsBits 6 M (repRows idx)) 0 [16, 32] :=
  countCongrBits_eq_slice_of_check _ _ 4 0 [16, 32] h

private lemma sc1_12_0 :
    countCongrSlice (repRows 1) (applyMatRowsBits 6 [1, 2] (repRows 1)) 0 [32] = 120 := by
  decide +kernel
private lemma sc1_12_16 :
    countCongrSlice (repRows 1) (applyMatRowsBits 6 [1, 2] (repRows 1)) 16 [32] = 240 := by
  decide +kernel
private lemma sc1_13_0 :
    countCongrSlice (repRows 1) (applyMatRowsBits 6 [1, 3] (repRows 1)) 0 [32] = 120 := by
  decide +kernel
private lemma sc1_13_16 :
    countCongrSlice (repRows 1) (applyMatRowsBits 6 [1, 3] (repRows 1)) 16 [32] = 240 := by
  decide +kernel

private lemma scBound_1 : countSCBound 6 2 (repRows 1) = 720 := by
  have c12 : countCongrBits 6 (repRows 1) (applyMatRowsBits 6 [1, 2] (repRows 1)) = 360 := by
    rw [sc_eq_of_init4 1 [1, 2] (by decide +kernel), countCongrSlice_cons,
      show (0 : ℕ) ^^^ 16 = 16 from rfl, sc1_12_0, sc1_12_16]
  have c13 : countCongrBits 6 (repRows 1) (applyMatRowsBits 6 [1, 3] (repRows 1)) = 360 := by
    rw [sc_eq_of_init4 1 [1, 3] (by decide +kernel), countCongrSlice_cons,
      show (0 : ℕ) ^^^ 16 = 16 from rfl, sc1_13_0, sc1_13_16]
  rw [countSCBound_two_of (repRows 1) true true false false false false (by decide +kernel),
    c12, c13]
  rfl

private lemma sc2_12_0 :
    countCongrSlice (repRows 2) (applyMatRowsBits 6 [1, 2] (repRows 2)) 0 [32] = 128 := by
  decide +kernel
private lemma sc2_12_16 :
    countCongrSlice (repRows 2) (applyMatRowsBits 6 [1, 2] (repRows 2)) 16 [32] = 256 := by
  decide +kernel
private lemma sc2_13_0 :
    countCongrSlice (repRows 2) (applyMatRowsBits 6 [1, 3] (repRows 2)) 0 [32] = 128 := by
  decide +kernel
private lemma sc2_13_16 :
    countCongrSlice (repRows 2) (applyMatRowsBits 6 [1, 3] (repRows 2)) 16 [32] = 256 := by
  decide +kernel

private lemma scBound_2 : countSCBound 6 2 (repRows 2) = 768 := by
  have c12 : countCongrBits 6 (repRows 2) (applyMatRowsBits 6 [1, 2] (repRows 2)) = 384 := by
    rw [sc_eq_of_init4 2 [1, 2] (by decide +kernel), countCongrSlice_cons,
      show (0 : ℕ) ^^^ 16 = 16 from rfl, sc2_12_0, sc2_12_16]
  have c13 : countCongrBits 6 (repRows 2) (applyMatRowsBits 6 [1, 3] (repRows 2)) = 384 := by
    rw [sc_eq_of_init4 2 [1, 3] (by decide +kernel), countCongrSlice_cons,
      show (0 : ℕ) ^^^ 16 = 16 from rfl, sc2_13_0, sc2_13_16]
  rw [countSCBound_two_of (repRows 2) true true false false false false (by decide +kernel),
    c12, c13]
  rfl

private lemma sc3_12_0 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 0 [32] = 384 := by
  decide +kernel
private lemma sc3_12_4 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 4 [32] = 768 := by
  decide +kernel
private lemma sc3_12_8 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 8 [32] = 384 := by
  decide +kernel
private lemma sc3_12_12 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 12 [32] = 768 := by
  decide +kernel
private lemma sc3_12_16 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 16 [32] = 384 := by
  decide +kernel
private lemma sc3_12_20 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 20 [32] = 768 := by
  decide +kernel
private lemma sc3_12_24 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 24 [32] = 384 := by
  decide +kernel
private lemma sc3_12_28 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) 28 [32] = 768 := by
  decide +kernel

private lemma sc3_13_0 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 0 [32] = 384 := by
  decide +kernel
private lemma sc3_13_4 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 4 [32] = 768 := by
  decide +kernel
private lemma sc3_13_8 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 8 [32] = 384 := by
  decide +kernel
private lemma sc3_13_12 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 12 [32] = 768 := by
  decide +kernel
private lemma sc3_13_16 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 16 [32] = 384 := by
  decide +kernel
private lemma sc3_13_20 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 20 [32] = 768 := by
  decide +kernel
private lemma sc3_13_24 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 24 [32] = 384 := by
  decide +kernel
private lemma sc3_13_28 :
    countCongrSlice (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) 28 [32] = 768 := by
  decide +kernel

private lemma countCongrSlice_split8_c4 (Brows Crows : List (List ℕ)) :
    countCongrSlice Brows Crows 0 [4, 8, 16, 32] =
      countCongrSlice Brows Crows 0 [32] + countCongrSlice Brows Crows 16 [32] +
      countCongrSlice Brows Crows 8 [32] + countCongrSlice Brows Crows 24 [32] +
      countCongrSlice Brows Crows 4 [32] + countCongrSlice Brows Crows 20 [32] +
      countCongrSlice Brows Crows 12 [32] + countCongrSlice Brows Crows 28 [32] := by
  rw [countCongrSlice_cons, Nat.zero_xor, countCongrSlice_split4 (p0 := 0),
    countCongrSlice_split4 (p0 := 4)]
  simp only [Nat.zero_xor, show (8 : ℕ) ^^^ 16 = 24 from rfl,
    show (4 : ℕ) ^^^ 16 = 20 from rfl, show (4 : ℕ) ^^^ 8 = 12 from rfl,
    show (12 : ℕ) ^^^ 16 = 28 from rfl]
  omega

private lemma sc3_eq_of_init (M : List ℕ)
    (h : (match initRemBits 6 (repRows 3) (applyMatRowsBits 6 M (repRows 3)) with
      | none => false
      | some rem => match pickMinRem rem with
        | none => false
        | some ((j, _, p0, bs0), rest) =>
          j == 2 && p0 == 0 && bs0 == [4, 8, 16, 32] && !rest.isEmpty) = true) :
    countCongrBits 6 (repRows 3) (applyMatRowsBits 6 M (repRows 3)) =
      countCongrSlice (repRows 3) (applyMatRowsBits 6 M (repRows 3)) 0 [4, 8, 16, 32] :=
  countCongrBits_eq_slice_of_check _ _ 2 0 [4, 8, 16, 32] h

private lemma scBound_3 : countSCBound 6 2 (repRows 3) = 9216 := by
  have c12 : countCongrBits 6 (repRows 3) (applyMatRowsBits 6 [1, 2] (repRows 3)) = 4608 := by
    rw [sc3_eq_of_init [1, 2] (by decide +kernel), countCongrSlice_split8_c4,
      sc3_12_0, sc3_12_16, sc3_12_8, sc3_12_24, sc3_12_4, sc3_12_20, sc3_12_12, sc3_12_28]
  have c13 : countCongrBits 6 (repRows 3) (applyMatRowsBits 6 [1, 3] (repRows 3)) = 4608 := by
    rw [sc3_eq_of_init [1, 3] (by decide +kernel), countCongrSlice_split8_c4,
      sc3_13_0, sc3_13_16, sc3_13_8, sc3_13_24, sc3_13_4, sc3_13_20, sc3_13_12, sc3_13_28]
  rw [countSCBound_two_of (repRows 3) true true false false false false (by decide +kernel),
    c12, c13]
  rfl

private lemma scBound_4 : countSCBound 6 2 (repRows 4) = 288 := by decide +kernel

private lemma sc5_0 :
    countCongrSlice (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) 0 [] = 0 := by
  decide +kernel
private lemma sc5_1 :
    countCongrSlice (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) 1 [] = 1440 := by
  decide +kernel
private lemma sc5_2 :
    countCongrSlice (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) 2 [] = 1440 := by
  decide +kernel
private lemma sc5_3 :
    countCongrSlice (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) 3 [] = 1440 := by
  decide +kernel

private lemma sc5_eq_of_init
    (h : (match initRemBits 6 (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) with
      | none => false
      | some rem => match pickMinRem rem with
        | none => false
        | some ((j, _, p0, bs0), rest) =>
          j == 0 && p0 == 0 && bs0 == [1, 2] && !rest.isEmpty) = true) :
    countCongrBits 6 (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) =
      countCongrSlice (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) 0 [1, 2] :=
  countCongrBits_eq_slice_of_check _ _ 0 0 [1, 2] h

private lemma scBound_5 : countSCBound 6 2 (repRows 5) = 4320 := by
  have c12 : countCongrBits 6 (repRows 5) (applyMatRowsBits 6 [1, 2] (repRows 5)) = 4320 := by
    rw [sc5_eq_of_init (by decide +kernel), countCongrSlice_split4,
      show (0 : ℕ) ^^^ 2 = 2 from rfl, show (0 : ℕ) ^^^ 1 = 1 from rfl,
      show (1 : ℕ) ^^^ 2 = 3 from rfl, sc5_0, sc5_2, sc5_1, sc5_3]
  rw [countSCBound_two_of (repRows 5) true false false false false false (by decide +kernel), c12]
  rfl

private lemma sc6_12 :
    countCongrBits 6 (repRows 6) (applyMatRowsBits 6 [1, 2] (repRows 6)) = 216 := by
  decide +kernel
private lemma sc6_13 :
    countCongrBits 6 (repRows 6) (applyMatRowsBits 6 [1, 3] (repRows 6)) = 216 := by
  decide +kernel
private lemma sc6_21 :
    countCongrBits 6 (repRows 6) (applyMatRowsBits 6 [2, 1] (repRows 6)) = 216 := by
  decide +kernel
private lemma sc6_23 :
    countCongrBits 6 (repRows 6) (applyMatRowsBits 6 [2, 3] (repRows 6)) = 216 := by
  decide +kernel
private lemma sc6_31 :
    countCongrBits 6 (repRows 6) (applyMatRowsBits 6 [3, 1] (repRows 6)) = 216 := by
  decide +kernel
private lemma sc6_32 :
    countCongrBits 6 (repRows 6) (applyMatRowsBits 6 [3, 2] (repRows 6)) = 216 := by
  decide +kernel

private lemma scBound_6 : countSCBound 6 2 (repRows 6) = 1296 := by
  rw [countSCBound_two_of (repRows 6) true true true true true true (by decide +kernel),
    sc6_12, sc6_13, sc6_21, sc6_23, sc6_31, sc6_32]
  rfl

private lemma sc7_12 :
    countCongrBits 6 (repRows 7) (applyMatRowsBits 6 [1, 2] (repRows 7)) = 384 := by
  decide +kernel
private lemma sc7_13 :
    countCongrBits 6 (repRows 7) (applyMatRowsBits 6 [1, 3] (repRows 7)) = 384 := by
  decide +kernel
private lemma sc7_21 :
    countCongrBits 6 (repRows 7) (applyMatRowsBits 6 [2, 1] (repRows 7)) = 384 := by
  decide +kernel
private lemma sc7_23 :
    countCongrBits 6 (repRows 7) (applyMatRowsBits 6 [2, 3] (repRows 7)) = 384 := by
  decide +kernel
private lemma sc7_31 :
    countCongrBits 6 (repRows 7) (applyMatRowsBits 6 [3, 1] (repRows 7)) = 384 := by
  decide +kernel
private lemma sc7_32 :
    countCongrBits 6 (repRows 7) (applyMatRowsBits 6 [3, 2] (repRows 7)) = 384 := by
  decide +kernel

private lemma scBound_7 : countSCBound 6 2 (repRows 7) = 2304 := by
  rw [countSCBound_two_of (repRows 7) true true true true true true (by decide +kernel),
    sc7_12, sc7_13, sc7_21, sc7_23, sc7_31, sc7_32]
  rfl

private lemma repRows_scBound (i : Fin 8) : countSCBound 6 2 (repRows i) = expectedSC i := by
  fin_cases i
  · exact scBound_0
  · exact scBound_1
  · exact scBound_2
  · exact scBound_3
  · exact scBound_4
  · exact scBound_5
  · exact scBound_6
  · exact scBound_7

private lemma notCongr_1_2 : notCongrCheck 6 2 (repRows 1) (repRows 2) = true := by decide +kernel
private lemma notCongr_6_7 : notCongrCheck 6 2 (repRows 6) (repRows 7) = true := by decide +kernel

end Helpers

/-- Explicit representatives of the $8$ congruence orbits $C_1, \dots, C_8$ of $2$-dimensional
nondegenerate subspaces of $\Lambda_6$ (Table `\label{tab:nondeg}`). -/
def lambdaSixNondegOrbitRep (i : Fin 8) : Submodule (ZMod 2) (AltMatrixF2 6) :=
  Submodule.span (ZMod 2) (Set.range (repTuple i))

/-- Exact ascendant rank sequences of the $8$ nondegenerate orbits $C_1, \dots, C_8$ in
$\Lambda_6$ (Table `\label{tab:nondeg}`). -/
theorem lambdaSixNondegOrbit_rankSeq :
    ascendantRankSeq (lambdaSixNondegOrbitRep 0) = [6, 6, 6] ∧
      ascendantRankSeq (lambdaSixNondegOrbitRep 1) = [4, 6, 6] ∧
      ascendantRankSeq (lambdaSixNondegOrbitRep 2) = [4, 6, 6] ∧
      ascendantRankSeq (lambdaSixNondegOrbitRep 3) = [2, 6, 6] ∧
      ascendantRankSeq (lambdaSixNondegOrbitRep 4) = [4, 4, 6] ∧
      ascendantRankSeq (lambdaSixNondegOrbitRep 5) = [2, 4, 6] ∧
      ascendantRankSeq (lambdaSixNondegOrbitRep 6) = [4, 4, 4] ∧
      ascendantRankSeq (lambdaSixNondegOrbitRep 7) = [4, 4, 4] := by
  have h (i : Fin 8) : ascendantRankSeq (lambdaSixNondegOrbitRep i) = expectedRanks i := by
    rw [lambdaSixNondegOrbitRep, ascendantRankSeq_eq_seqRankListBits (by decide) _ (repTuple_li i)]
    change seqRankListBits 6 2 (toSeqRows (repTuple i)) = expectedRanks i
    rw [toSeqRows_repTuple_eq, repRows_rankSeq]
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩

private lemma lambdaSixNondegOrbit_pairwise_not_congr :
    Pairwise fun i j : Fin 8 ↦
      ¬ AreCongruentAltSubspaces (lambdaSixNondegOrbitRep i) (lambdaSixNondegOrbitRep j) := by
  have hr : ∀ i : Fin 8, ascendantRankSeq (lambdaSixNondegOrbitRep i) = expectedRanks i := by
    intro i
    rw [lambdaSixNondegOrbitRep, ascendantRankSeq_eq_seqRankListBits (by decide) _ (repTuple_li i)]
    change seqRankListBits 6 2 (toSeqRows (repTuple i)) = expectedRanks i
    rw [toSeqRows_repTuple_eq, repRows_rankSeq]
  have h12 : ¬ AreCongruentAltSubspaces (lambdaSixNondegOrbitRep 1)
      (lambdaSixNondegOrbitRep 2) := by
    refine not_areCongruentAltSubspaces_of_notCongrCheck (by decide) (repTuple_li 1)
      (repTuple_li 2) ?_
    rw [toSeqRows_repTuple_eq, toSeqRows_repTuple_eq]
    exact notCongr_1_2
  have h67 : ¬ AreCongruentAltSubspaces (lambdaSixNondegOrbitRep 6)
      (lambdaSixNondegOrbitRep 7) := by
    refine not_areCongruentAltSubspaces_of_notCongrCheck (by decide) (repTuple_li 6)
      (repTuple_li 7) ?_
    rw [toSeqRows_repTuple_eq, toSeqRows_repTuple_eq]
    exact notCongr_6_7
  intro i j hij ⟨A, hA⟩
  have hrank : expectedRanks i = expectedRanks j := by
    rw [← hr i, ← hr j, ← hA, ascendantRankSeq_map_altMatrixCongrEquiv]
  have hdiff : ∀ i j : Fin 8, i ≠ j → expectedRanks i = expectedRanks j →
      i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1 ∨ i = 6 ∧ j = 7 ∨ i = 7 ∧ j = 6 := by decide
  rcases hdiff i j hij hrank with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h12 ⟨A, hA⟩
  · exact h12 (areCongruentAltSubspaces_symm ⟨A, hA⟩)
  · exact h67 ⟨A, hA⟩
  · exact h67 (areCongruentAltSubspaces_symm ⟨A, hA⟩)

private lemma lambdaSixNondegOrbit_partition_aux :
    (∀ i : Fin 8, Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep i)} =
      Nat.card (Matrix.GeneralLinearGroup (Fin 6) (ZMod 2)) / expectedSC i) ∧
    (∀ 𝒞 : Submodule (ZMod 2) (AltMatrixF2 6), Module.finrank (ZMod 2) 𝒞 = 2 →
      IsNondegenerateAltSubspace 𝒞 →
      ∃! i : Fin 8, AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep i)) ∧
    nondegOrbitCount 6 2 = 8 := by
  refine complete_orbit_partition_of_sum_eq lambdaSixNondegOrbitRep
    (fun i ↦ by rw [lambdaSixNondegOrbitRep, finrank_span_eq_card (repTuple_li i),
      Fintype.card_fin])
    repTuple_nondeg lambdaSixNondegOrbit_pairwise_not_congr expectedSC
    (fun i ↦ by
      have hle := natCard_selfCongruenceGroup_le_countSCBound (by decide : 6 ≤ 6) (repTuple_li i)
      rw [toSeqRows_repTuple_eq, repRows_scBound] at hle
      exact hle)
    (fun i ↦ by
      rw [natCard_generalLinearGroup_six]
      fin_cases i <;> decide)
    (by
      rw [natCard_generalLinearGroup_six, nondegAltSubspaceCount_six_two]
      decide)

/-- Exact orbit cardinalities of the $8$ nondegenerate $2$-dimensional congruence classes
$C_1, \dots, C_8$ in $\Lambda_6$, matching Table `\label{tab:nondeg}`. -/
theorem lambdaSixNondegOrbit_card :
    Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 0)} = 13332480 ∧
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 1)} = 27998208 ∧
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 2)} = 26248320 ∧
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 3)} = 2187360 ∧
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 4)} = 69995520 ∧
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 5)} = 4666368 ∧
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 6)} = 15554560 ∧
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep 7)} = 8749440 := by
  have h (i : Fin 8) (n : ℕ) (hn : 20158709760 / expectedSC i = n) :
      Nat.card {𝒞 : Submodule (ZMod 2) (AltMatrixF2 6) //
        AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep i)} = n := by
    rw [lambdaSixNondegOrbit_partition_aux.1 i, natCard_generalLinearGroup_six, hn]
  exact ⟨h 0 _ (by decide), h 1 _ (by decide), h 2 _ (by decide), h 3 _ (by decide),
    h 4 _ (by decide), h 5 _ (by decide), h 6 _ (by decide), h 7 _ (by decide)⟩

/-- Every $2$-dimensional nondegenerate subspace of $\Lambda_6$ is congruent to a unique
representative `lambdaSixNondegOrbitRep i`. -/
theorem lambdaSixNondegOrbit_partition (𝒞 : Submodule (ZMod 2) (AltMatrixF2 6))
    (hdim : Module.finrank (ZMod 2) 𝒞 = 2) (hnd : IsNondegenerateAltSubspace 𝒞) :
    ∃! i : Fin 8, AreCongruentAltSubspaces 𝒞 (lambdaSixNondegOrbitRep i) :=
  lambdaSixNondegOrbit_partition_aux.2.1 𝒞 hdim hnd

/-- There are exactly $8$ $\mathrm{GL}(6, \mathbb{F}_2)$-congruence orbits of $2$-dimensional
nondegenerate subspaces of $\Lambda_6$. -/
theorem nondegOrbitCount_six_two : nondegOrbitCount 6 2 = 8 :=
  lambdaSixNondegOrbit_partition_aux.2.2

/-- Row `(8, 6, 2)` of Table `\label{tab:class}`: there are exactly $8$ isomorphism classes of
primitive nondegenerate binary alternating algebras on $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$. -/
theorem natCard_primitiveAlgIso_six_two :
    Nat.card (Quotient (primitiveAlgIsoSetoid 6 2)) = 8 := by
  rw [natCard_primitiveAlgIso_eq_nondegOrbitCount, nondegOrbitCount_six_two]

/-- Row `(8, 6, 2)` of Table `\label{tab:class}`: there are exactly $9$ isomorphism classes of
nondegenerate binary alternating algebras on $\mathbb{F}_2^6 \oplus \mathbb{F}_2^2$. -/
theorem natCard_algIso_six_two : Nat.card (Quotient (algIsoSetoid 6 2)) = 9 := by
  rw [natCard_algIso_eq_sum_nondegOrbitCount 6 2 (by decide),
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton, nondegOrbitCount_six_one, nondegOrbitCount_six_two]

end Papers.arxiv_2510_05848
