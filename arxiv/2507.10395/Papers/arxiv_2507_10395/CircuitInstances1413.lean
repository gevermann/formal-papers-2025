module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Yi Lai, Pei-Hao Liou, Yingkai Ouyang,
   "Fault-Tolerant Quantum Error Correction for Constant-Excitation Stabilizer Codes under
   Coherent Noise", arXiv:2507.10395 (v2), https://arxiv.org/abs/2507.10395v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2507_10395.CoherentNoiseTwirling
public import Papers.arxiv_2507_10395.DualRailConcatenation
public import Papers.arxiv_2507_10395.ModifiedShor
public import Papers.arxiv_2507_10395.ModifiedShorCircuit
public import Papers.arxiv_2507_10395.PauliGroup
public import Papers.arxiv_2507_10395.SmallCEConstructions
public import Papers.arxiv_2507_10395.StabilizerCSSCodes

import Mathlib.Tactic.FinCases

/-!
# Concrete Extraction Circuit for `[[14, 1, 3]]` (`ceCSS1413`)

Formalization of Section V.D (`Fig. 4`, `Fig3.pdf`) and Appendix A.13: the 6-slot modified Shor
syndrome extraction schedule for the `[[14, 1, 3]]`
`7`-CE Steane CSS code `ceCSS1413` (`g_1, \dots, g_{13}` with `g_5' = g_5 g_9 g_{13}`), pairwise
data-support disjointness within Slots 1, 2, and 3, stabilizer subgroup membership, projective
soundness, and exact `ccErrorOp` immunity across all 6 time slots.

## Main declarations

- `ce1413Slot1Z4aEmb`, `ce1413Slot1Z4bEmb`, `ce1413Slot2Z4Emb`, `ce1413Slot2PairEmb`,
  `ce1413Slot3PairEmb`, `ce1413Slot4X8Emb`, `ce1413Slot5X8Emb`, `ce1413Slot6X8Emb`: 6-slot
  embeddings realizing all 13 generators of `ceCSS1413` in Fig. 4.
- `ce1413Slot1_disjoint`, `ce1413Slot2Z4_pair_disjoint`, `ce1413Slot2Pair_disjoint`,
  `ce1413Slot3Pair_disjoint`: pairwise data-support disjointness for Slots 1, 2, and 3 of Fig. 4.
- `ce1413_g5Prime_eq_g5_mul_g9_mul_g13`, `ce1413Slot1Z4a_mem_subgroup`,
  `ce1413Slot1Z4b_mem_subgroup`, `ce1413Slot2Z4_mem_subgroup`, `ce1413Slot2Pair_mem_subgroup`,
  `ce1413Slot3Pair_mem_subgroup`, `ce1413Slot4X8_mem_subgroup`, `ce1413Slot5X8_mem_subgroup`,
  `ce1413Slot6X8_mem_subgroup`: verification of `g_5' = g_5 g_9 g_{13}` and membership in
  `ceCSS1413.toStabilizerCode.subgroup`.
- `fig3_ceCSS1413_circuit_sound`: projective probability-1 soundness and exact `ccErrorOp`
  invariance across all 6 time slots and 13 generators of Fig. 4 (`Fig3.pdf`, Section V.D and
  Appendix A.13 `\label{app:1413}`).

## Source correspondence

- `arXiv:2507.10395v2`, Section V.D (`Fig. 4`, `Fig3.pdf`) and Appendix
  A.13 (`\label{app:1413}`, `ceCSS1413` 6-slot extraction table).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2507_10395

local notation "QS" => QuantumInformation.QubitSpace

section FourteenOneThreeCircuit

/-- Slot 1a support embedding `(0, 4, 8, 12)` in `Fin 14` for `g_4 = Z_0 Z_4 Z_8 Z_{12}` of
`ceCSS1413` (`Fig. 4`). -/
def ce1413Slot1Z4aEmb : Fin (2 * 2) ↪ Fin 14 where
  toFun k := ⟨4 * k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 1b support embedding `(2, 5, 10, 13)` in `Fin 14` for `g_5' = Z_2 Z_5 Z_{10} Z_{13}` of
`ceCSS1413` (`Fig. 4`). -/
def ce1413Slot1Z4bEmb : Fin (2 * 2) ↪ Fin 14 where
  toFun k :=
    ⟨if k.1 = 0 then 2 else if k.1 = 1 then 5 else if k.1 = 2 then 10 else 13,
      by split_ifs <;> omega⟩
  inj' a b h := by
    have ha := a.isLt
    have hb := b.isLt
    have hv := congrArg Fin.val h
    dsimp at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

/-- Slot 2 weight-4 support embedding `(6, 8, 10, 12)` in `Fin 14` for
`g_6 = Z_6 Z_8 Z_{10} Z_{12}` of `ceCSS1413` (`Fig. 4`). -/
def ce1413Slot2Z4Emb : Fin (2 * 2) ↪ Fin 14 where
  toFun k := ⟨6 + 2 * k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 2 pair support embedding `(2j, 2j+1)` in `Fin 14` for pair stabilizer
`-Z_{2j} Z_{2j+1}` (`j : Fin 3`) of `ceCSS1413` (`Fig. 4`). -/
def ce1413Slot2PairEmb (j : Fin 3) : Fin (2 * 1) ↪ Fin 14 where
  toFun k := ⟨2 * j.1 + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 3 pair support embedding `(6+2j, 6+2j+1)` in `Fin 14` for pair stabilizer
`-Z_{6+2j} Z_{6+2j+1}` (`j : Fin 4`) of `ceCSS1413` (`Fig. 4`). -/
def ce1413Slot3PairEmb (j : Fin 4) : Fin (2 * 1) ↪ Fin 14 where
  toFun k := ⟨6 + 2 * j.1 + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 4 support embedding `(0, 1, 4, 5, 8, 9, 12, 13)` in `Fin 14` for
`g_1 = X_0 X_1 X_4 X_5 X_8 X_9 X_{12} X_{13}` of `ceCSS1413`. -/
def ce1413Slot4X8Emb : Fin (2 * 4) ↪ Fin 14 where
  toFun k := ⟨4 * (k.1 / 2) + k.1 % 2, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 5 support embedding `(2, 3, 4, 5, 10, 11, 12, 13)` in `Fin 14` for
`g_2 = X_2 X_3 X_4 X_5 X_{10} X_{11} X_{12} X_{13}` of `ceCSS1413`. -/
def ce1413Slot5X8Emb : Fin (2 * 4) ↪ Fin 14 where
  toFun k := ⟨2 + 4 * (k.1 / 4) + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

/-- Slot 6 support embedding `(6, 7, 8, 9, 10, 11, 12, 13)` in `Fin 14` for
`g_3 = X_6 X_7 X_8 X_9 X_{10} X_{11} X_{12} X_{13}` of `ceCSS1413`. -/
def ce1413Slot6X8Emb : Fin (2 * 4) ↪ Fin 14 where
  toFun k := ⟨6 + k.1, by omega⟩
  inj' a b h := by have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)

@[simp] lemma ce1413Slot1Z4aEmb_apply (k : Fin (2 * 2)) :
    ce1413Slot1Z4aEmb k = ⟨4 * k.1, by omega⟩ := by rfl

@[simp] lemma ce1413Slot1Z4bEmb_apply (k : Fin (2 * 2)) :
    ce1413Slot1Z4bEmb k =
      ⟨if k.1 = 0 then 2 else if k.1 = 1 then 5 else if k.1 = 2 then 10 else 13,
        by split_ifs <;> omega⟩ := by rfl

@[simp] lemma ce1413Slot2Z4Emb_apply (k : Fin (2 * 2)) :
    ce1413Slot2Z4Emb k = ⟨6 + 2 * k.1, by omega⟩ := by rfl

@[simp] lemma ce1413Slot2PairEmb_apply (j : Fin 3) (k : Fin (2 * 1)) :
    ce1413Slot2PairEmb j k = ⟨2 * j.1 + k.1, by omega⟩ := by rfl

@[simp] lemma ce1413Slot3PairEmb_apply (j : Fin 4) (k : Fin (2 * 1)) :
    ce1413Slot3PairEmb j k = ⟨6 + 2 * j.1 + k.1, by omega⟩ := by rfl

@[simp] lemma ce1413Slot4X8Emb_apply (k : Fin (2 * 4)) :
    ce1413Slot4X8Emb k = ⟨4 * (k.1 / 2) + k.1 % 2, by omega⟩ := by rfl

@[simp] lemma ce1413Slot5X8Emb_apply (k : Fin (2 * 4)) :
    ce1413Slot5X8Emb k = ⟨2 + 4 * (k.1 / 4) + k.1, by omega⟩ := by rfl

@[simp] lemma ce1413Slot6X8Emb_apply (k : Fin (2 * 4)) :
    ce1413Slot6X8Emb k = ⟨6 + k.1, by omega⟩ := by rfl

/-- In Slot 1 of Fig. 4, `g_4` (`{0,4,8,12}`) and `g_5'`
(`{2,5,10,13}`) have disjoint data-qubit supports. -/
theorem ce1413Slot1_disjoint (a b : Fin (2 * 2)) :
    ce1413Slot1Z4aEmb a ≠ ce1413Slot1Z4bEmb b := by
  intro h
  have hv := congrArg Fin.val h
  rw [ce1413Slot1Z4aEmb_apply, ce1413Slot1Z4bEmb_apply] at hv
  dsimp at hv
  split_ifs at hv <;> omega

/-- In Slot 2 of Fig. 4, `g_6` (`{6,8,10,12}`) is disjoint from each
pair stabilizer `-Z_{2j} Z_{2j+1}` (`j : Fin 3`, `{0,1}, {2,3}, {4,5}`). -/
theorem ce1413Slot2Z4_pair_disjoint (j : Fin 3) (a : Fin (2 * 2)) (b : Fin (2 * 1)) :
    ce1413Slot2Z4Emb a ≠ ce1413Slot2PairEmb j b := by
  intro h
  have hv : 6 + 2 * a.1 = 2 * j.1 + b.1 := congrArg Fin.val h
  omega

/-- In Slot 2 of Fig. 4, the three pair stabilizers
`-Z_{2j} Z_{2j+1}` (`j : Fin 3`) act on pairwise disjoint data-qubit pairs. -/
theorem ce1413Slot2Pair_disjoint {i j : Fin 3} (hij : i ≠ j) (a b : Fin (2 * 1)) :
    ce1413Slot2PairEmb i a ≠ ce1413Slot2PairEmb j b := by
  intro h
  have hv : 2 * i.1 + a.1 = 2 * j.1 + b.1 := congrArg Fin.val h
  apply hij
  exact Fin.ext (by omega)

/-- In Slot 3 of Fig. 4, the four pair stabilizers
`-Z_{6+2j} Z_{6+2j+1}` (`j : Fin 4`) act on pairwise disjoint data-qubit pairs. -/
theorem ce1413Slot3Pair_disjoint {i j : Fin 4} (hij : i ≠ j) (a b : Fin (2 * 1)) :
    ce1413Slot3PairEmb i a ≠ ce1413Slot3PairEmb j b := by
  intro h
  have hv : 6 + 2 * i.1 + a.1 = 6 + 2 * j.1 + b.1 := congrArg Fin.val h
  apply hij
  exact Fin.ext (by omega)

lemma signedSupportPauli_ce1413Slot1Z4a :
    signedSupportPauli ce1413Slot1Z4aEmb (fun _ ↦ false) (fun _ ↦ true) false =
      dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen 0)) := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailTau_def, simplex73Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_false_true, ce1413Slot1Z4aEmb_apply, Fin.val_zero, Fin.val_succ]
  ext m
  · decide
  · revert m; decide
  · revert m; decide

/-- Verification of $g_5' = g_5 g_9 g_{13}$ (Appendix A.13 `\label{app:1413}`):
$Z_2 Z_5 Z_{10} Z_{13} = (Z_2 Z_4 Z_{10} Z_{12}) (-Z_4 Z_5) (-Z_{12} Z_{13})$. -/
theorem ce1413_g5Prime_eq_g5_mul_g9_mul_g13 :
    signedSupportPauli ce1413Slot1Z4bEmb (fun _ ↦ false) (fun _ ↦ true) false =
      dualRailTau 7 (shiftedPauliZVec 0 ![0, 1, 1, 0, 0, 1, 1]) *
        dualRailPairZ 2 * dualRailPairZ 6 := by
  rw [signedSupportPauli_def, supportPauliProd_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_false_true, ce1413Slot1Z4bEmb_apply, Fin.val_zero, Fin.val_succ,
    dualRailTau_def, dualRailPairZ_def, evenIdx_def, oddIdx_def]
  ext m
  · decide
  · revert m; decide
  · revert m; decide

lemma signedSupportPauli_ce1413Slot2Z4 :
    signedSupportPauli ce1413Slot2Z4Emb (fun _ ↦ false) (fun _ ↦ true) false =
      dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen 2)) := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailTau_def, simplex73Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_false_true, ce1413Slot2Z4Emb_apply, Fin.val_zero, Fin.val_succ]
  ext m
  · decide
  · revert m; decide
  · revert m; decide

lemma signedSupportPauli_ce1413Slot2Pair (j : Fin 3) :
    signedSupportPauli (ce1413Slot2PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true =
      dualRailPairZ (n := 7) ⟨j.1, by omega⟩ := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailPairZ_def, evenIdx_def, oddIdx_def]
  simp only [↓reduceIte]
  change negOne * (singleSitePauli (ce1413Slot2PairEmb j 0) false true *
    (singleSitePauli (ce1413Slot2PairEmb j 1) false true * 1)) = _
  have h0 : ce1413Slot2PairEmb j 0 = ⟨2 * j.1, by omega⟩ := by
    rw [ce1413Slot2PairEmb_apply]; simp
  have h1 : ce1413Slot2PairEmb j 1 = ⟨2 * j.1 + 1, by omega⟩ := by
    rw [ce1413Slot2PairEmb_apply]; simp
  simp only [singleSitePauli_false_true, h0, h1]
  fin_cases j <;>
    · ext m
      · decide
      · revert m; decide
      · revert m; decide

lemma signedSupportPauli_ce1413Slot3Pair (j : Fin 4) :
    signedSupportPauli (ce1413Slot3PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true =
      dualRailPairZ (n := 7) ⟨3 + j.1, by omega⟩ := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailPairZ_def, evenIdx_def, oddIdx_def]
  simp only [↓reduceIte]
  change negOne * (singleSitePauli (ce1413Slot3PairEmb j 0) false true *
    (singleSitePauli (ce1413Slot3PairEmb j 1) false true * 1)) = _
  have h0 : ce1413Slot3PairEmb j 0 = ⟨6 + 2 * j.1, by omega⟩ := by
    rw [ce1413Slot3PairEmb_apply]; simp
  have h1 : ce1413Slot3PairEmb j 1 = ⟨6 + 2 * j.1 + 1, by omega⟩ := by
    rw [ce1413Slot3PairEmb_apply]; simp
  simp only [singleSitePauli_false_true, h0, h1]
  fin_cases j <;>
    · ext m
      · decide
      · revert m; decide
      · revert m; decide

lemma signedSupportPauli_ce1413Slot4X8 :
    signedSupportPauli ce1413Slot4X8Emb (fun _ ↦ true) (fun _ ↦ false) false =
      dualRailTau 7 (pauliXVec (simplex73Gen 0)) := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailTau_def, simplex73Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ,
    pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false, ce1413Slot4X8Emb_apply, Fin.val_zero, Fin.val_succ]
  ext m
  · decide
  · revert m; decide
  · revert m; decide

lemma signedSupportPauli_ce1413Slot5X8 :
    signedSupportPauli ce1413Slot5X8Emb (fun _ ↦ true) (fun _ ↦ false) false =
      dualRailTau 7 (pauliXVec (simplex73Gen 1)) := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailTau_def, simplex73Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ,
    pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false, ce1413Slot5X8Emb_apply, Fin.val_zero, Fin.val_succ]
  ext m
  · decide
  · revert m; decide
  · revert m; decide

lemma signedSupportPauli_ce1413Slot6X8 :
    signedSupportPauli ce1413Slot6X8Emb (fun _ ↦ true) (fun _ ↦ false) false =
      dualRailTau 7 (pauliXVec (simplex73Gen 2)) := by
  rw [signedSupportPauli_def, supportPauliProd_def, dualRailTau_def, simplex73Gen_def]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  rw [pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ,
    pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_succ, pauliProd_zero, mul_one]
  simp only [singleSitePauli_true_false, ce1413Slot6X8Emb_apply, Fin.val_zero, Fin.val_succ]
  ext m
  · decide
  · revert m; decide
  · revert m; decide

private lemma dualRailTau_pauliXVec_simplex73Gen_mem (i : Fin 3) :
    dualRailTau 7 (pauliXVec (simplex73Gen i)) ∈ ceCSS1413.toStabilizerCode.subgroup := by
  rw [ceCSS1413_def, dualRailCSS_toStabilizerCode]
  refine dualRailTau_mem_dualRailStabilizer steaneBaseCSS713.toStabilizerCode ?_
  rw [CSSCode.mem_toStabilizerCode_iff]
  refine ⟨simplex73Gen i, ?_, 0, (Submodule.euclideanDual _).zero_mem, by simp⟩
  rw [steaneBaseCSS713_C2, simplex73_def]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma dualRailTau_shiftedPauliZVec_simplex73Gen_mem (i : Fin 3) :
    dualRailTau 7 (shiftedPauliZVec 0 (simplex73Gen i)) ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [ceCSS1413_def, dualRailCSS_toStabilizerCode]
  refine dualRailTau_mem_dualRailStabilizer steaneBaseCSS713.toStabilizerCode ?_
  rw [CSSCode.mem_toStabilizerCode_iff]
  refine ⟨0, steaneBaseCSS713.C₂.zero_mem, simplex73Gen i, ?_, by simp⟩
  rw [steaneBaseCSS713_C1, Submodule.euclideanDual_euclideanDual, simplex73_def]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma dualRailPairZ_mem_ceCSS1413 (j : Fin 7) :
    dualRailPairZ j ∈ ceCSS1413.toStabilizerCode.subgroup := by
  rw [ceCSS1413_def, dualRailCSS_toStabilizerCode]
  exact dualRailPairZ_mem_dualRailStabilizer steaneBaseCSS713.toStabilizerCode j

/-- Slot 1a stabilizer `g_4 = Z_0 Z_4 Z_8 Z_{12}` belongs to
`ceCSS1413.toStabilizerCode.subgroup`. -/
theorem ce1413Slot1Z4a_mem_subgroup :
    signedSupportPauli ce1413Slot1Z4aEmb (fun _ ↦ false) (fun _ ↦ true) false ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [signedSupportPauli_ce1413Slot1Z4a]
  exact dualRailTau_shiftedPauliZVec_simplex73Gen_mem 0

/-- Slot 1b stabilizer `g_5' = Z_2 Z_5 Z_{10} Z_{13}` belongs to
`ceCSS1413.toStabilizerCode.subgroup` (via `g_5' = g_5 * g_9 * g_{13}`). -/
theorem ce1413Slot1Z4b_mem_subgroup :
    signedSupportPauli ce1413Slot1Z4bEmb (fun _ ↦ false) (fun _ ↦ true) false ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [ce1413_g5Prime_eq_g5_mul_g9_mul_g13]
  have h5 : dualRailTau 7 (shiftedPauliZVec 0 ![0, 1, 1, 0, 0, 1, 1]) ∈
      ceCSS1413.toStabilizerCode.subgroup := by
    have hrow : (![0, 1, 1, 0, 0, 1, 1] : Fin 7 → ZMod 2) = simplex73Gen 1 := by
      rw [simplex73Gen_def]; ext j; revert j; decide
    rw [hrow]
    exact dualRailTau_shiftedPauliZVec_simplex73Gen_mem 1
  exact ceCSS1413.toStabilizerCode.subgroup.mul_mem
    (ceCSS1413.toStabilizerCode.subgroup.mul_mem h5 (dualRailPairZ_mem_ceCSS1413 2))
    (dualRailPairZ_mem_ceCSS1413 6)

/-- Slot 2 weight-4 stabilizer `g_6 = Z_6 Z_8 Z_{10} Z_{12}` belongs to
`ceCSS1413.toStabilizerCode.subgroup`. -/
theorem ce1413Slot2Z4_mem_subgroup :
    signedSupportPauli ce1413Slot2Z4Emb (fun _ ↦ false) (fun _ ↦ true) false ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [signedSupportPauli_ce1413Slot2Z4]
  exact dualRailTau_shiftedPauliZVec_simplex73Gen_mem 2

/-- Slot 2 pair stabilizers `-Z_{2j} Z_{2j+1}` (`j : Fin 3`) belong to
`ceCSS1413.toStabilizerCode.subgroup`. -/
theorem ce1413Slot2Pair_mem_subgroup (j : Fin 3) :
    signedSupportPauli (ce1413Slot2PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [signedSupportPauli_ce1413Slot2Pair]
  exact dualRailPairZ_mem_ceCSS1413 ⟨j.1, by omega⟩

/-- Slot 3 pair stabilizers `-Z_{6+2j} Z_{6+2j+1}` (`j : Fin 4`) belong to
`ceCSS1413.toStabilizerCode.subgroup`. -/
theorem ce1413Slot3Pair_mem_subgroup (j : Fin 4) :
    signedSupportPauli (ce1413Slot3PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [signedSupportPauli_ce1413Slot3Pair]
  exact dualRailPairZ_mem_ceCSS1413 ⟨3 + j.1, by omega⟩

/-- Slot 4 weight-8 stabilizer `g_1 = X_0 X_1 X_4 X_5 X_8 X_9 X_{12} X_{13}` belongs to
`ceCSS1413.toStabilizerCode.subgroup`. -/
theorem ce1413Slot4X8_mem_subgroup :
    signedSupportPauli ce1413Slot4X8Emb (fun _ ↦ true) (fun _ ↦ false) false ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [signedSupportPauli_ce1413Slot4X8]
  exact dualRailTau_pauliXVec_simplex73Gen_mem 0

/-- Slot 5 weight-8 stabilizer `g_2 = X_2 X_3 X_4 X_5 X_{10} X_{11} X_{12} X_{13}` belongs to
`ceCSS1413.toStabilizerCode.subgroup`. -/
theorem ce1413Slot5X8_mem_subgroup :
    signedSupportPauli ce1413Slot5X8Emb (fun _ ↦ true) (fun _ ↦ false) false ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [signedSupportPauli_ce1413Slot5X8]
  exact dualRailTau_pauliXVec_simplex73Gen_mem 1

/-- Slot 6 weight-8 stabilizer `g_3 = X_6 X_7 X_8 X_9 X_{10} X_{11} X_{12} X_{13}` belongs to
`ceCSS1413.toStabilizerCode.subgroup`. -/
theorem ce1413Slot6X8_mem_subgroup :
    signedSupportPauli ce1413Slot6X8Emb (fun _ ↦ true) (fun _ ↦ false) false ∈
      ceCSS1413.toStabilizerCode.subgroup := by
  rw [signedSupportPauli_ce1413Slot6X8]
  exact dualRailTau_pauliXVec_simplex73Gen_mem 2

/-- Complete Fig. 4 (`\label{fig:1413_circuit}`, `Fig3.pdf`, `arXiv:2507.10395v2` Section V.D
and Appendix A.13 `\label{app:1413}`) soundness and collective coherent noise immunity for all 6
time slots and all 13 generators of `ceCSS1413`: every codeword
`ψ ∈ ceCSS1413.toStabilizerCode.codespace` lies in `QuantumInformation.fixedWeightSubspace 14 7`
(`7`-CE, `ccErrorOp 14 θ ψ = ψ`), all 13 modified Shor generator circuits across Slots 1–6 return
syndrome `0` (`false`) with probability `1`, and `ccErrorOp (14 + 2 * w) θ` acts as the exact
identity (`exp 0 = 1`) on every slot's `fig3ExtractionLayer` post-extraction joint state (`18`
qubits for weight-4 checks, `16` qubits for weight-2 pair checks, and `22` qubits for weight-8
$X$ checks). -/
theorem fig3_ceCSS1413_circuit_sound (θ : ℝ) {ψ : QS 14}
    (hψ : ψ ∈ ceCSS1413.toStabilizerCode.codespace)
    (hnorm : QuantumInformation.IsNormalizedState ψ) :
    ψ ∈ QuantumInformation.fixedWeightSubspace 14 7 ∧
      ccErrorOp 14 θ ψ = ψ ∧
      ((syndromeProb ce1413Slot1Z4aEmb (fun _ ↦ false) (fun _ ↦ true) false ψ false = 1 ∧
        syndromeProb ce1413Slot1Z4bEmb (fun _ ↦ false) (fun _ ↦ true) false ψ false = 1) ∧
        ccErrorOp 18 θ (fig3ExtractionLayer ce1413Slot1Z4aEmb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 2))) =
          fig3ExtractionLayer ce1413Slot1Z4aEmb (fun _ ↦ false) (fun _ ↦ true)
            (tensorDataAnc ψ (ceCatState 2)) ∧
        ccErrorOp 18 θ (fig3ExtractionLayer ce1413Slot1Z4bEmb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 2))) =
          fig3ExtractionLayer ce1413Slot1Z4bEmb (fun _ ↦ false) (fun _ ↦ true)
            (tensorDataAnc ψ (ceCatState 2))) ∧
      ((syndromeProb ce1413Slot2Z4Emb (fun _ ↦ false) (fun _ ↦ true) false ψ false = 1 ∧
        ccErrorOp 18 θ (fig3ExtractionLayer ce1413Slot2Z4Emb (fun _ ↦ false) (fun _ ↦ true)
          (tensorDataAnc ψ (ceCatState 2))) =
          fig3ExtractionLayer ce1413Slot2Z4Emb (fun _ ↦ false) (fun _ ↦ true)
            (tensorDataAnc ψ (ceCatState 2))) ∧
        (∀ j : Fin 3,
          syndromeProb (ce1413Slot2PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true ψ false = 1 ∧
          ccErrorOp 16 θ
            (fig3ExtractionLayer (ce1413Slot2PairEmb j) (fun _ ↦ false) (fun _ ↦ true)
              (tensorDataAnc ψ (ceCatState 1))) =
            fig3ExtractionLayer (ce1413Slot2PairEmb j) (fun _ ↦ false) (fun _ ↦ true)
              (tensorDataAnc ψ (ceCatState 1)))) ∧
      (∀ j : Fin 4,
        syndromeProb (ce1413Slot3PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true ψ false = 1 ∧
        ccErrorOp 16 θ
          (fig3ExtractionLayer (ce1413Slot3PairEmb j) (fun _ ↦ false) (fun _ ↦ true)
            (tensorDataAnc ψ (ceCatState 1))) =
          fig3ExtractionLayer (ce1413Slot3PairEmb j) (fun _ ↦ false) (fun _ ↦ true)
            (tensorDataAnc ψ (ceCatState 1))) ∧
      (syndromeProb ce1413Slot4X8Emb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1 ∧
        ccErrorOp 22 θ (fig3ExtractionLayer ce1413Slot4X8Emb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 4))) =
          fig3ExtractionLayer ce1413Slot4X8Emb (fun _ ↦ true) (fun _ ↦ false)
            (tensorDataAnc ψ (ceCatState 4))) ∧
      (syndromeProb ce1413Slot5X8Emb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1 ∧
        ccErrorOp 22 θ (fig3ExtractionLayer ce1413Slot5X8Emb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 4))) =
          fig3ExtractionLayer ce1413Slot5X8Emb (fun _ ↦ true) (fun _ ↦ false)
            (tensorDataAnc ψ (ceCatState 4))) ∧
      (syndromeProb ce1413Slot6X8Emb (fun _ ↦ true) (fun _ ↦ false) false ψ false = 1 ∧
        ccErrorOp 22 θ (fig3ExtractionLayer ce1413Slot6X8Emb (fun _ ↦ true) (fun _ ↦ false)
          (tensorDataAnc ψ (ceCatState 4))) =
          fig3ExtractionLayer ce1413Slot6X8Emb (fun _ ↦ true) (fun _ ↦ false)
            (tensorDataAnc ψ (ceCatState 4))) := by
  have hce : ψ ∈ QuantumInformation.fixedWeightSubspace 14 7 := isCECSSCode_ceCSS1413 hψ
  have hcc14 : ccErrorOp 14 θ ψ = ψ := by
    have h := ccErrorOp_eq_smul_of_mem_fixedWeightSubspace θ hce
    have h0 : (((14 : ℕ) : ℤ) - 2 * ((7 : ℕ) : ℤ) : ℂ) = 0 := by norm_num
    rw [h0, mul_zero, Complex.exp_zero, one_smul] at h; exact h
  have h1a : (signedSupportPauli ce1413Slot1Z4aEmb (fun _ ↦ false) (fun _ ↦ true)
      false).toLinearMap ψ = ψ := hψ _ ce1413Slot1Z4a_mem_subgroup
  have h1b : (signedSupportPauli ce1413Slot1Z4bEmb (fun _ ↦ false) (fun _ ↦ true)
      false).toLinearMap ψ = ψ := hψ _ ce1413Slot1Z4b_mem_subgroup
  have h2z : (signedSupportPauli ce1413Slot2Z4Emb (fun _ ↦ false) (fun _ ↦ true)
      false).toLinearMap ψ = ψ := hψ _ ce1413Slot2Z4_mem_subgroup
  have h2p : ∀ j : Fin 3, (signedSupportPauli (ce1413Slot2PairEmb j)
      (fun _ ↦ false) (fun _ ↦ true) true).toLinearMap ψ = ψ := fun j ↦
    hψ _ (ce1413Slot2Pair_mem_subgroup j)
  have h3p : ∀ j : Fin 4, (signedSupportPauli (ce1413Slot3PairEmb j)
      (fun _ ↦ false) (fun _ ↦ true) true).toLinearMap ψ = ψ := fun j ↦
    hψ _ (ce1413Slot3Pair_mem_subgroup j)
  have h4 : (signedSupportPauli ce1413Slot4X8Emb (fun _ ↦ true) (fun _ ↦ false)
      false).toLinearMap ψ = ψ := hψ _ ce1413Slot4X8_mem_subgroup
  have h5 : (signedSupportPauli ce1413Slot5X8Emb (fun _ ↦ true) (fun _ ↦ false)
      false).toLinearMap ψ = ψ := hψ _ ce1413Slot5X8_mem_subgroup
  have h6 : (signedSupportPauli ce1413Slot6X8Emb (fun _ ↦ true) (fun _ ↦ false)
      false).toLinearMap ψ = ψ := hψ _ ce1413Slot6X8_mem_subgroup
  have hcc1a := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1413Slot1Z4aEmb
    (fun _ ↦ false) (fun _ ↦ true) false hce (h1a.symm ▸ hce)
  have hcc1b := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1413Slot1Z4bEmb
    (fun _ ↦ false) (fun _ ↦ true) false hce (h1b.symm ▸ hce)
  have hcc2z := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1413Slot2Z4Emb
    (fun _ ↦ false) (fun _ ↦ true) false hce (h2z.symm ▸ hce)
  have hcc4 := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1413Slot4X8Emb
    (fun _ ↦ true) (fun _ ↦ false) false hce (h4.symm ▸ hce)
  have hcc5 := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1413Slot5X8Emb
    (fun _ ↦ true) (fun _ ↦ false) false hce (h5.symm ▸ hce)
  have hcc6 := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ ce1413Slot6X8Emb
    (fun _ ↦ true) (fun _ ↦ false) false hce (h6.symm ▸ hce)
  simp only [show (((14 + 2 * 2 : ℕ) : ℤ) - 2 * ((7 + 2 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
    mul_zero, Complex.exp_zero, one_smul] at hcc1a hcc1b hcc2z
  simp only [show (((14 + 2 * 4 : ℕ) : ℤ) - 2 * ((7 + 4 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
    mul_zero, Complex.exp_zero, one_smul] at hcc4 hcc5 hcc6
  refine ⟨hce, hcc14,
    ⟨⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h1a hnorm).1,
      (syndromeProb_false_of_fix (by decide) _ _ _ _ h1b hnorm).1⟩, hcc1a, hcc1b⟩,
    ⟨⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h2z hnorm).1, hcc2z⟩, fun j ↦ ?_⟩,
    fun j ↦ ?_,
    ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h4 hnorm).1, hcc4⟩,
    ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h5 hnorm).1, hcc5⟩,
    ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ h6 hnorm).1, hcc6⟩⟩
  · have hcc2p := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ
      (ce1413Slot2PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true hce ((h2p j).symm ▸ hce)
    simp only [show (((14 + 2 * 1 : ℕ) : ℤ) - 2 * ((7 + 1 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
      mul_zero, Complex.exp_zero, one_smul] at hcc2p
    exact ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ (h2p j) hnorm).1, hcc2p⟩
  · have hcc3p := ccErrorOp_fig3ExtractionLayer_tensorDataAnc_ceCatState θ
      (ce1413Slot3PairEmb j) (fun _ ↦ false) (fun _ ↦ true) true hce ((h3p j).symm ▸ hce)
    simp only [show (((14 + 2 * 1 : ℕ) : ℤ) - 2 * ((7 + 1 : ℕ) : ℤ) : ℂ) = 0 by norm_num,
      mul_zero, Complex.exp_zero, one_smul] at hcc3p
    exact ⟨(syndromeProb_false_of_fix (by decide) _ _ _ _ (h3p j) hnorm).1, hcc3p⟩

end FourteenOneThreeCircuit

end Papers.arxiv_2507_10395
