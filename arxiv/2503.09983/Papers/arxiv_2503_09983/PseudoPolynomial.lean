module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Buchinskiy, M. V. Kotov, A. V.
   Treier, "On tropical knapsack-type problems", arXiv:2503.09983,
   https://arxiv.org/abs/2503.09983, DOI: https://doi.org/10.1142/S021819672650027X. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import Papers.arxiv_2503_09983.TropicalDP

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryStream

/-!
# Unary Polynomial-Time and Binary Pseudo-Polynomial-Time Algorithms for Tropical DP

This module formalizes the unary polynomial-time (`Computability.InP`) and binary
pseudo-polynomial-time (`HasPseudoPolyTimeAlg`) complexity bounds from Section 4 (Lemmas 11–12
and Theorem 2) of Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems*
(`arXiv:2503.09983`), under standard Lean axioms.

## Main declarations

- **Unary polynomial-time decidability**: `sspMaxPlus_unary_inP`, `sspMaxTimes_unary_inP`,
  `kpMaxPlus_unary_inP`, `kpMaxTimes_unary_inP`.
- **Binary pseudo-polynomial-time solvability**: `sspMaxPlus_hasPseudoPolyTimeAlg`,
  `sspMaxTimes_hasPseudoPolyTimeAlg`, `kpMaxPlus_hasPseudoPolyTimeAlg`,
  `kpMaxTimes_hasPseudoPolyTimeAlg`.

## Source correspondence

- Section 4, Lemma 11 (`\label{LemmaAlgo1}`, lines 668–680): `sspMaxPlus_unary_inP`,
  `sspMaxTimes_unary_inP`, `sspMaxPlus_hasPseudoPolyTimeAlg`, `sspMaxTimes_hasPseudoPolyTimeAlg`.
- Section 4, Lemma 12 (`\label{LemmaAlgo2}`, lines 713–718): `kpMaxPlus_unary_inP`,
  `kpMaxTimes_unary_inP`, `kpMaxPlus_hasPseudoPolyTimeAlg`, `kpMaxTimes_hasPseudoPolyTimeAlg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09983

open Computability Turing

/-! ### Part 1: Unary Polynomial-Time Parsing and Memo-Table Evaluation (Lemmas 11 & 12) -/

private lemma joinSep_nil {α : Type*} (sep : α) : joinSep sep ([] : List (List α)) = [] := rfl
private lemma joinSep_singleton {α : Type*} (sep : α) (b : List α) : joinSep sep [b] = b := rfl
private lemma joinSep_cons_cons {α : Type*} (sep : α) (b b' : List α) (bs : List (List α)) :
    joinSep sep (b :: b' :: bs) = b ++ sep :: joinSep sep (b' :: bs) := rfl

private lemma matRowMajorList_eq {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α) :
    matRowMajorList A = (List.finRange k).flatMap fun i ↦ (List.finRange k).map fun j ↦ A i j :=
  rfl

private def toMaxPlusInst {k : ℕ} (I : TropInst (MaxTimesMat k)) : TropInst (MaxPlusMat k) :=
  ⟨I.weights.map toMaxPlusMat, toMaxPlusMat I.target⟩

private lemma matRowMajorList_toMaxPlusMat {k : ℕ} (A : MaxTimesMat k) :
    matRowMajorList (toMaxPlusMat A) = (matRowMajorList A).map PNat.val := by
  rw [matRowMajorList_eq, matRowMajorList_eq, List.map_flatMap]
  congr 1; ext i; simp [List.map_map, toMaxPlusMat_apply]

private lemma encodeUnaryMaxTimesInst_eq_toMaxPlus {k : ℕ} (I : TropInst (MaxTimesMat k)) :
    encodeUnaryMaxTimesInst k I = encodeUnaryMaxPlusInst k (toMaxPlusInst I) := by
  have hmat : ∀ A : MaxTimesMat k,
      encodeUnaryMatMaxTimes A = encodeUnaryMatMaxPlus (toMaxPlusMat A) := fun A ↦ by
    rw [encodeUnaryMatMaxTimes_def, encodeUnaryMatMaxPlus_def, matRowMajorList_toMaxPlusMat,
      List.map_map]; rfl
  rw [encodeUnaryMaxTimesInst_def, encodeUnaryMaxPlusInst_def]
  congr 1; simp [toMaxPlusInst, List.map_append, List.map_map, Function.comp_def, hmat]

private lemma encodeBinMaxTimesInst_eq_toMaxPlus {k : ℕ} (I : TropInst (MaxTimesMat k)) :
    encodeBinMaxTimesInst k I = encodeBinMaxPlusInst k (toMaxPlusInst I) := by
  have hmat : ∀ A : MaxTimesMat k,
      encodeBinMatMaxTimes A = encodeBinMatMaxPlus (toMaxPlusMat A) := fun A ↦ by
    rw [encodeBinMatMaxTimes_def, encodeBinMatMaxPlus_def, matRowMajorList_toMaxPlusMat,
      List.map_map]; rfl
  rw [encodeBinMaxTimesInst_def, encodeBinMaxPlusInst_def]
  congr 1; simp [toMaxPlusInst, List.map_append, List.map_map, Function.comp_def, hmat]

private def matIdxAt (L : List TropUnarySym) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ (L.map (· == .matSep)).getD q false).length
private def entryIdxAt (L : List TropUnarySym) (m p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦
    (L.map (· == .entrySep)).getD q false && decide (matIdxAt L q = m)).length
private def readUnaryEntry (L : List TropUnarySym) (m r : ℕ) : ℕ :=
  ((List.range L.length).filter fun p ↦
    (L.map (· == .unit)).getD p false &&
      decide (matIdxAt L p = m) && decide (entryIdxAt L m p = r)).length
private def readNumWeights (L : List TropUnarySym) : ℕ := matIdxAt L L.length

private lemma filter_range_getD_eq_count_take (bs : List Bool) (p : ℕ) :
    ((List.range p).filter fun q ↦ bs.getD q false).length = (bs.take p).count true := by
  induction p generalizing bs with
  | zero => simp
  | succ p ih =>
    cases bs with
    | nil =>
      have h0 : ((List.range (p + 1)).filter fun q ↦ ([] : List Bool).getD q false) = [] := by
        rw [List.filter_eq_nil_iff]; simp
      rw [h0]; simp
    | cons b bs =>
      rw [List.range_succ_eq_map, List.filter_cons, List.filter_map, List.take_succ_cons]
      have htl : ((fun q ↦ (b :: bs).getD q false) ∘ Nat.succ) = fun q ↦ bs.getD q false :=
        funext fun _ ↦ rfl
      rw [htl]
      cases b
      · simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, List.length_map, ih bs,
          List.count_cons, beq_iff_eq, add_zero]
      · simp only [List.getD_cons_zero, ↓reduceIte, List.length_cons, List.length_map, ih bs,
          List.count_cons, beq_self_eq_true]

private lemma matIdxAt_eq_count (L : List TropUnarySym) (p : ℕ) :
    matIdxAt L p = ((L.take p).map (· == .matSep)).count true := by
  rw [matIdxAt, filter_range_getD_eq_count_take, List.map_take]

private lemma matIdxAt_prefix (u v : List TropUnarySym) {p : ℕ} (hp : p ≤ u.length) :
    matIdxAt (u ++ v) p = matIdxAt u p := by
  rw [matIdxAt_eq_count, matIdxAt_eq_count, List.take_append_of_le_length hp]

private lemma entryIdxAt_prefix (u v : List TropUnarySym) (m : ℕ) {p : ℕ} (hp : p ≤ u.length) :
    entryIdxAt (u ++ v) m p = entryIdxAt u m p := by
  rw [entryIdxAt, entryIdxAt]; congr 1; refine List.filter_congr fun q hq ↦ ?_
  have hq' : q < u.length := lt_of_lt_of_le (List.mem_range.mp hq) hp
  rw [matIdxAt_prefix u v (le_of_lt hq'), List.map_append, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hq'])]

private lemma matIdxAt_snoc (u : List TropUnarySym) (x : TropUnarySym) :
    matIdxAt (u ++ [x]) (u.length + 1) =
      matIdxAt u u.length + if x == .matSep then 1 else 0 := by
  have hlen : u.length + 1 = (u ++ [x]).length := by simp
  rw [hlen, matIdxAt_eq_count, matIdxAt_eq_count, List.take_length, List.take_length,
    List.map_append, List.count_append, List.map_singleton]
  cases (x == .matSep) <;> simp

private lemma entryIdxAt_snoc (u : List TropUnarySym) (x : TropUnarySym) (m : ℕ) :
    entryIdxAt (u ++ [x]) m (u.length + 1) =
      entryIdxAt u m u.length +
        if (x == .entrySep) && decide (matIdxAt u u.length = m) then 1 else 0 := by
  rw [entryIdxAt, List.range_succ, List.filter_append, List.length_append, List.filter_cons,
    List.filter_nil]
  have hpref : ((List.range u.length).filter fun q ↦
      ((u ++ [x]).map (· == .entrySep)).getD q false &&
        decide (matIdxAt (u ++ [x]) q = m)).length = entryIdxAt u m u.length := by
    have := entryIdxAt_prefix u [x] m le_rfl; rwa [entryIdxAt] at this
  have hlast : (((u ++ [x]).map (· == .entrySep)).getD u.length false &&
      decide (matIdxAt (u ++ [x]) u.length = m)) =
      ((x == .entrySep) && decide (matIdxAt u u.length = m)) := by
    rw [matIdxAt_prefix u [x] le_rfl, List.map_append, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]; simp
  rw [hpref, hlast]; cases ((x == .entrySep) && decide (matIdxAt u u.length = m)) <;> simp

private def scanCount (m r cm ce : ℕ) : List TropUnarySym → ℕ
  | [] => 0
  | .unit :: xs => (if cm = m ∧ ce = r then 1 else 0) + scanCount m r cm ce xs
  | .entrySep :: xs => scanCount m r cm (if cm = m then ce + 1 else ce) xs
  | .matSep :: xs => scanCount m r (cm + 1) ce xs

private lemma readUnaryEntry_eq_scanCount (L : List TropUnarySym) (m r : ℕ) :
    readUnaryEntry L m r = scanCount m r 0 0 L := by
  have hgen : ∀ (xs pref : List TropUnarySym),
      ((List.range xs.length).filter fun k ↦
        ((pref ++ xs).map (· == .unit)).getD (pref.length + k) false &&
          decide (matIdxAt (pref ++ xs) (pref.length + k) = m) &&
          decide (entryIdxAt (pref ++ xs) m (pref.length + k) = r)).length =
      scanCount m r (matIdxAt pref pref.length) (entryIdxAt pref m pref.length) xs := by
    intro xs; induction xs with
    | nil => intro _; simp [scanCount]
    | cons x xs ih =>
      intro pref
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have h0_u : ((pref ++ x :: xs).map (· == .unit)).getD (pref.length + 0) false =
          (x == .unit) := by
        rw [Nat.add_zero, List.map_append, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp)]; simp
      have h0_m : matIdxAt (pref ++ x :: xs) (pref.length + 0) = matIdxAt pref pref.length := by
        rw [Nat.add_zero]; exact matIdxAt_prefix pref (x :: xs) le_rfl
      have h0_e : entryIdxAt (pref ++ x :: xs) m (pref.length + 0) =
          entryIdxAt pref m pref.length := by
        rw [Nat.add_zero]; exact entryIdxAt_prefix pref (x :: xs) m le_rfl
      have htail_eq : ((List.range xs.length).filter
          ((fun k ↦ ((pref ++ x :: xs).map (· == .unit)).getD (pref.length + k) false &&
            decide (matIdxAt (pref ++ x :: xs) (pref.length + k) = m) &&
            decide (entryIdxAt (pref ++ x :: xs) m (pref.length + k) = r)) ∘ Nat.succ)).length =
          scanCount m r (matIdxAt (pref ++ [x]) (pref ++ [x]).length)
            (entryIdxAt (pref ++ [x]) m (pref ++ [x]).length) xs := by
        have hfn : ((fun k ↦ ((pref ++ x :: xs).map (· == .unit)).getD (pref.length + k) false &&
            decide (matIdxAt (pref ++ x :: xs) (pref.length + k) = m) &&
            decide (entryIdxAt (pref ++ x :: xs) m (pref.length + k) = r)) ∘ Nat.succ) =
            fun k ↦ (((pref ++ [x]) ++ xs).map (· == .unit)).getD
                ((pref ++ [x]).length + k) false &&
              decide (matIdxAt ((pref ++ [x]) ++ xs) ((pref ++ [x]).length + k) = m) &&
              decide (entryIdxAt ((pref ++ [x]) ++ xs) m ((pref ++ [x]).length + k) = r) :=
          funext fun k ↦ by
            dsimp only [Function.comp_apply]
            rw [show pref ++ x :: xs = (pref ++ [x]) ++ xs by simp,
              show pref.length + (k + 1) = (pref ++ [x]).length + k by simp; omega]
        rw [hfn]; exact ih (pref ++ [x])
      have hlen1 : (pref ++ [x]).length = pref.length + 1 := by simp
      rw [h0_u, h0_m, h0_e]
      cases x with
      | unit =>
        by_cases hc : matIdxAt pref pref.length = m ∧ entryIdxAt pref m pref.length = r
        · simp only [hc.1, hc.2, decide_true, Bool.and_self, beq_self_eq_true, ↓reduceIte,
            List.length_cons, List.length_map, htail_eq, hlen1, matIdxAt_snoc, entryIdxAt_snoc,
            scanCount, and_self]
          simp [Nat.add_comm]
        · have hfalse : (decide (matIdxAt pref pref.length = m) &&
              decide (entryIdxAt pref m pref.length = r)) = false := by
            rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]; omega
          simp only [beq_self_eq_true, Bool.true_and, hfalse, Bool.false_eq_true, ↓reduceIte,
            List.length_map, htail_eq, hlen1, matIdxAt_snoc, entryIdxAt_snoc, scanCount, hc]; simp
      | entrySep =>
        have hu : (TropUnarySym.entrySep == .unit) = false := rfl
        simp only [hu, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_map, htail_eq,
          hlen1, matIdxAt_snoc, entryIdxAt_snoc, scanCount]
        by_cases hcm : matIdxAt pref pref.length = m <;> simp [hcm]
      | matSep =>
        have hu : (TropUnarySym.matSep == .unit) = false := rfl
        simp only [hu, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_map, htail_eq,
          hlen1, matIdxAt_snoc, entryIdxAt_snoc, scanCount]; simp
  simpa [readUnaryEntry, matIdxAt, entryIdxAt] using hgen L []

private lemma scanCount_mat_gt {m r cm ce : ℕ} (hgt : m < cm) (u : List TropUnarySym) :
    scanCount m r cm ce u = 0 := by
  induction u generalizing cm ce with
  | nil => rfl
  | cons x _ ih =>
    cases x with
    | unit => simp [scanCount, show cm ≠ m by omega, ih hgt]
    | entrySep => simp [scanCount, ih hgt]
    | matSep => exact ih (by omega)

private lemma scanCount_mat_shift (m r cm ce : ℕ) (u : List TropUnarySym) :
    scanCount (m + 1) r (cm + 1) ce u = scanCount m r cm ce u := by
  induction u generalizing cm ce with
  | nil => rfl
  | cons x _ ih => cases x <;> simp [scanCount, ih]

private lemma scanCount_skip_no_matSep {m r cm ce : ℕ} (hne : cm ≠ m) {B : List TropUnarySym}
    (hno : TropUnarySym.matSep ∉ B) (xs : List TropUnarySym) :
    scanCount m r cm ce (B ++ xs) = scanCount m r cm ce xs := by
  induction B generalizing ce with
  | nil => rfl
  | cons x B ih =>
    have hx : x ≠ .matSep := fun h ↦ hno (h ▸ List.mem_cons_self)
    have hB : TropUnarySym.matSep ∉ B := fun hm ↦ hno (List.mem_cons_of_mem _ hm)
    cases x with
    | unit => simp [scanCount, hne, ih hB]
    | entrySep => simp [scanCount, hne, ih hB]
    | matSep => exact absurd rfl hx

private lemma scanCount_entry_gt {m r ce : ℕ} (hgt : r < ce) {B : List TropUnarySym}
    (hno : TropUnarySym.matSep ∉ B) : scanCount m r m ce B = 0 := by
  induction B generalizing ce with
  | nil => rfl
  | cons x B ih =>
    have hx : x ≠ .matSep := fun h ↦ hno (h ▸ List.mem_cons_self)
    have hB : TropUnarySym.matSep ∉ B := fun hm ↦ hno (List.mem_cons_of_mem _ hm)
    cases x with
    | unit => simp [scanCount, show ce ≠ r by omega, ih hgt hB]
    | entrySep =>
      simp only [scanCount, ↓reduceIte]
      exact ih (by omega) hB
    | matSep => exact absurd rfl hx

private lemma scanCount_entry_shift (m r : ℕ) {B : List TropUnarySym}
    (hno : TropUnarySym.matSep ∉ B) :
    ∀ ce : ℕ, scanCount m (r + 1) m (ce + 1) B = scanCount m r m ce B := by
  induction B with
  | nil => intro _; rfl
  | cons x B ih =>
    intro ce
    have hx : x ≠ .matSep := fun h ↦ hno (h ▸ List.mem_cons_self)
    have hB : TropUnarySym.matSep ∉ B := fun hm ↦ hno (List.mem_cons_of_mem _ hm)
    cases x with
    | unit => simp [scanCount, ih hB ce]
    | entrySep => simp [scanCount, ih hB (ce + 1)]
    | matSep => exact absurd rfl hx

private lemma scanCount_replicate_unit (m r cm ce a : ℕ) (xs : List TropUnarySym) :
    scanCount m r cm ce (List.replicate a .unit ++ xs) =
      (if cm = m ∧ ce = r then a else 0) + scanCount m r cm ce xs := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, scanCount, ih]
    by_cases h : cm = m ∧ ce = r
    · simp [h]; omega
    · simp [h]

private lemma matSep_not_mem_joinSep_entrySep :
    ∀ as : List ℕ, TropUnarySym.matSep ∉ joinSep .entrySep (as.map encodeUnaryNatSym)
  | [] => by simp [joinSep_nil]
  | [a] => by
    rw [List.map_singleton, joinSep_singleton, encodeUnaryNatSym_def, List.mem_replicate]
    rintro ⟨_, h⟩; cases h
  | a :: a' :: as => by
    rw [List.map_cons, List.map_cons, joinSep_cons_cons, List.mem_append, List.mem_cons]
    rintro (ha | hsep | hrest)
    · rw [encodeUnaryNatSym_def, List.mem_replicate] at ha; cases ha.2
    · cases hsep
    · exact matSep_not_mem_joinSep_entrySep (a' :: as) hrest

private lemma scanCount_joinSep_entrySep :
    ∀ (as : List ℕ) (r : ℕ) (hr : r < as.length),
      scanCount 0 r 0 0 (joinSep .entrySep (as.map encodeUnaryNatSym)) = as[r]
  | [], _, hr => by simp at hr
  | [a], r, hr => by
    obtain rfl : r = 0 := Nat.lt_one_iff.mp (by simpa using hr)
    simpa [joinSep_singleton, encodeUnaryNatSym_def, scanCount] using
      scanCount_replicate_unit 0 0 0 0 a []
  | a :: a' :: as, r, hr => by
    rw [List.map_cons, List.map_cons, joinSep_cons_cons, encodeUnaryNatSym_def,
      scanCount_replicate_unit, scanCount]
    cases r with
    | zero =>
      have h0 := scanCount_entry_gt (m := 0) (r := 0) (ce := 1) (by omega)
        (matSep_not_mem_joinSep_entrySep (a' :: as))
      simp only [and_self, ↓reduceIte, zero_add, List.getElem_cons_zero, Nat.add_eq_left,
        List.map_cons] at h0 ⊢
      exact h0
    | succ r' =>
      have hsh := scanCount_entry_shift 0 r' (matSep_not_mem_joinSep_entrySep (a' :: as)) 0
      simp only [Nat.reduceEqDiff, and_false, ↓reduceIte, zero_add]
      rw [show joinSep .entrySep (encodeUnaryNatSym a' :: as.map encodeUnaryNatSym) =
        joinSep .entrySep ((a' :: as).map encodeUnaryNatSym) from rfl, hsh]
      exact scanCount_joinSep_entrySep (a' :: as) r' (by simpa using hr)

private lemma scanCount_joinSep_matSep :
    ∀ (Bs : List (List TropUnarySym)) (m r : ℕ) (hm : m < Bs.length),
      (∀ B ∈ Bs, TropUnarySym.matSep ∉ B) →
      scanCount m r 0 0 (joinSep .matSep Bs) = scanCount 0 r 0 0 Bs[m]
  | [], _, _, hm, _ => by simp at hm
  | [B], m, r, hm, _ => by obtain rfl : m = 0 := Nat.lt_one_iff.mp (by simpa using hm); rfl
  | B₀ :: B₁ :: Bs, m, r, hm, hno => by
    have hno0 : TropUnarySym.matSep ∉ B₀ := hno B₀ List.mem_cons_self
    rw [joinSep_cons_cons]
    cases m with
    | zero =>
      have htail0 : ∀ (u : List TropUnarySym) (ce : ℕ), TropUnarySym.matSep ∉ u →
          scanCount 0 r 0 ce (u ++ .matSep :: joinSep .matSep (B₁ :: Bs)) =
            scanCount 0 r 0 ce u := by
        intro u; induction u with
        | nil => intro ce _; simp [scanCount, scanCount_mat_gt (m := 0) (cm := 1) (by omega)]
        | cons x u ih =>
          intro ce hnu
          have hx : x ≠ .matSep := fun h ↦ hnu (h ▸ List.mem_cons_self)
          have hu : TropUnarySym.matSep ∉ u := fun h ↦ hnu (List.mem_cons_of_mem _ h)
          cases x with
          | unit => simp [scanCount, ih ce hu]
          | entrySep => exact ih (ce + 1) hu
          | matSep => exact absurd rfl hx
      exact htail0 B₀ 0 hno0
    | succ m' =>
      rw [scanCount_skip_no_matSep (by omega) hno0, scanCount, scanCount_mat_shift]
      exact scanCount_joinSep_matSep (B₁ :: Bs) m' r (by simpa using hm)
        (fun B hB ↦ hno B (List.mem_cons_of_mem _ hB))

private lemma count_matSep_joinSep :
    ∀ Bs : List (List TropUnarySym), Bs ≠ [] → (∀ B ∈ Bs, TropUnarySym.matSep ∉ B) →
      ((joinSep .matSep Bs).map (· == .matSep)).count true = Bs.length - 1
  | [], h, _ => absurd rfl h
  | [B], _, hno => by
    rw [joinSep_singleton, List.count_eq_zero.mpr]; · simp
    simp only [List.mem_map]; rintro ⟨x, hx, heq⟩
    exact hno B List.mem_cons_self (beq_iff_eq.mp heq ▸ hx)
  | B₀ :: B₁ :: Bs, _, hno => by
    have h0 : (B₀.map (· == .matSep)).count true = 0 := List.count_eq_zero.mpr (by
      simp only [List.mem_map]; rintro ⟨x, hx, heq⟩
      exact hno B₀ List.mem_cons_self (beq_iff_eq.mp heq ▸ hx))
    rw [joinSep_cons_cons, List.map_append, List.map_cons, List.count_append, h0, zero_add,
      beq_self_eq_true, List.count_cons_self,
      count_matSep_joinSep (B₁ :: Bs) (List.cons_ne_nil _ _)
        (fun B hB ↦ hno B (List.mem_cons_of_mem _ hB))]
    simp

private lemma readNumWeights_encodeUnaryMaxPlusInst {k : ℕ} (I : TropInst (MaxPlusMat k)) :
    readNumWeights (encodeUnaryMaxPlusInst k I) = I.weights.length := by
  rw [readNumWeights, matIdxAt_eq_count, List.take_length, encodeUnaryMaxPlusInst_def,
    count_matSep_joinSep _ (by simp) (fun B hB ↦ by
      simp only [List.mem_map] at hB; rcases hB with ⟨_, _, rfl⟩
      rw [encodeUnaryMatMaxPlus_def]; exact matSep_not_mem_joinSep_entrySep _)]
  simp

private lemma matRowMajorList_getElem {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α)
    (i j : Fin k) (hr : i.1 * k + j.1 < (matRowMajorList A).length) :
    (matRowMajorList A)[i.1 * k + j.1]'hr = A i j := by
  have hchunks : ∀ (rows : List (List α)) (u v : ℕ) (hlen : ∀ row ∈ rows, row.length = k)
      (hu : u < rows.length) (hv : v < k) (huv : u * k + v < rows.flatten.length),
      rows.flatten[u * k + v]'huv =
        rows[u][v]'(by rw [hlen _ (List.getElem_mem hu)]; exact hv) := by
    intro rows; induction rows with
    | nil => intro _ _ _ hu; simp at hu
    | cons r₀ rs ih =>
      intro u v hlen hu hv huv
      have hr₀ : r₀.length = k := hlen r₀ List.mem_cons_self
      cases u with
      | zero =>
        simp only [zero_mul, zero_add, List.flatten_cons, List.getElem_cons_zero] at huv ⊢
        exact List.getElem_append_left (hr₀ ▸ hv)
      | succ u' =>
        simp only [List.flatten_cons, List.getElem_cons_succ] at huv ⊢
        have hge : r₀.length ≤ (u' + 1) * k + v := by rw [hr₀, Nat.add_one_mul]; omega
        rw [List.getElem_append_right hge]
        have hidx : (u' + 1) * k + v - r₀.length = u' * k + v := by rw [hr₀, Nat.add_one_mul]; omega
        have huv' : u' * k + v < rs.flatten.length := by
          simp only [List.length_append] at huv; omega
        simpa [hidx] using ih u' v (fun row hm ↦ hlen row (List.mem_cons_of_mem _ hm))
          (by simpa using hu) hv huv'
  have hfm : ∀ (l : List (Fin k)) (g : Fin k → List α), l.flatMap g = (l.map g).flatten := by
    intro l g; induction l with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih]
  have hflat : matRowMajorList A =
      ((List.finRange k).map fun i' ↦ (List.finRange k).map fun j' ↦ A i' j').flatten := by
    rw [matRowMajorList_eq, hfm]
  simpa [hflat] using hchunks
    ((List.finRange k).map fun i' ↦ (List.finRange k).map fun j' ↦ A i' j') i.1 j.1
    (fun row hm ↦ by simp only [List.mem_map] at hm; rcases hm with ⟨_, _, rfl⟩; simp)
    (by simp [i.2]) j.2 (hflat ▸ hr)

private lemma readUnaryEntry_encodeUnaryMaxPlusInst {k : ℕ} (I : TropInst (MaxPlusMat k))
    (m : ℕ) (hm : m < I.weights.length + 1) (i j : Fin k) :
    readUnaryEntry (encodeUnaryMaxPlusInst k I) m (i.1 * k + j.1) =
      ((I.weights ++ [I.target]).getD m I.target) i j := by
  let mats := I.weights ++ [I.target]
  let blocks := mats.map (encodeUnaryMatMaxPlus (k := k))
  have hm_mats : m < mats.length := by simp [mats]; omega
  have hm_blk : m < blocks.length := by simp [blocks, hm_mats]
  rw [readUnaryEntry_eq_scanCount, encodeUnaryMaxPlusInst_def,
    scanCount_joinSep_matSep blocks m (i.1 * k + j.1) hm_blk (fun B hB ↦ by
      simp only [blocks, List.mem_map] at hB; rcases hB with ⟨_, _, rfl⟩
      rw [encodeUnaryMatMaxPlus_def]; exact matSep_not_mem_joinSep_entrySep _)]
  have hbm : blocks[m] = encodeUnaryMatMaxPlus mats[m] := by simp [blocks]
  have hlen_rm : (matRowMajorList mats[m]).length = k ^ 2 := by
    rw [matRowMajorList_eq, List.length_flatMap]; simp [List.map_const', sq]
  have hgetD : mats.getD m I.target = mats[m] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_mats, Option.getD_some]
  rw [hbm, encodeUnaryMatMaxPlus_def, hgetD,
    scanCount_joinSep_entrySep (matRowMajorList mats[m]) (i.1 * k + j.1)
      (hlen_rm ▸ flat_idx_lt_sq i j),
    matRowMajorList_getElem mats[m] i j (hlen_rm ▸ flat_idx_lt_sq i j)]

section PolyTimeDP

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pmax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [h, Nat.max_def]
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma ppowConst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ∀ m : ℕ, ComputableInPolyTime ea unaryUnit (fun x ↦ f x ^ m)
  | 0 => (pconst 1).of_eq fun _ ↦ by simp
  | m + 1 => (pmul (ppowConst hf m) hf).of_eq fun _ ↦ by rw [pow_succ]

private lemma pfoldMax {α αΓ ι : Type} [Finite αΓ] {ea : α → List αΓ} (g : α → ι → ℕ) :
    ∀ (is : List ι), (∀ i ∈ is, ComputableInPolyTime ea unaryUnit (fun x ↦ g x i)) →
      ComputableInPolyTime ea unaryUnit (fun x ↦ is.foldr (fun i acc ↦ max (g x i) acc) 0)
  | [], _ => pconst 0
  | i :: is, hg =>
    pmax (hg i List.mem_cons_self) (pfoldMax g is fun j hj ↦ hg j (List.mem_cons_of_mem _ hj))

private lemma pfoldAdd {α αΓ ι : Type} [Finite αΓ] {ea : α → List αΓ} (g : α → ι → ℕ) :
    ∀ (is : List ι), (∀ i ∈ is, ComputableInPolyTime ea unaryUnit (fun x ↦ g x i)) →
      ComputableInPolyTime ea unaryUnit (fun x ↦ (is.map (fun i ↦ g x i)).sum)
  | [], _ => pconst 0
  | i :: is, hg =>
    padd (hg i List.mem_cons_self) (pfoldAdd g is fun j hj ↦ hg j (List.mem_cons_of_mem _ hj))

private lemma pfoldAll {α αΓ ι : Type} [Finite αΓ] {ea : α → List αΓ} (P : α → ι → Bool) :
    ∀ (is : List ι), (∀ i ∈ is, ComputableInPolyTime ea encodeBool (fun x ↦ P x i)) →
      ComputableInPolyTime ea encodeBool (fun x ↦ is.all (fun i ↦ P x i))
  | [], _ => pconst true
  | i :: is, hP =>
    (hP i List.mem_cons_self).and (pfoldAll P is fun j hj ↦ hP j (List.mem_cons_of_mem _ hj))

private lemma sup'_fin_eq_foldr_max {k : ℕ} [NeZero k] (f : Fin k → ℕ) :
    Finset.univ.sup' Finset.univ_nonempty f =
      (List.finRange k).foldr (fun i acc ↦ max (f i) acc) 0 := by
  have hle_fold : ∀ (is : List (Fin k)) (i : Fin k), i ∈ is →
      f i ≤ is.foldr (fun j acc ↦ max (f j) acc) 0 := fun is ↦ by
    induction is with
    | nil => intro _ h; simp at h
    | cons j js ih =>
      intro i hi; rcases List.mem_cons.mp hi with rfl | hm
      · exact le_max_left _ _
      · exact (ih i hm).trans (le_max_right _ _)
  have hfold_le : ∀ is : List (Fin k),
      is.foldr (fun j acc ↦ max (f j) acc) 0 ≤ Finset.univ.sup' Finset.univ_nonempty f :=
    fun is ↦ by
      induction is with
      | nil =>
        exact (Nat.zero_le (f ⟨0, NeZero.pos k⟩)).trans (Finset.le_sup' f (Finset.mem_univ _))
      | cons j _ ih => exact max_le (Finset.le_sup' f (Finset.mem_univ j)) ih
  exact le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hle_fold _ i (List.mem_finRange i))
    (hfold_le _)

private lemma pfinSup {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {k : ℕ} [NeZero k]
    {g : α → Fin k → ℕ}
    (hg : ∀ i : Fin k, ComputableInPolyTime ea unaryUnit (fun x ↦ g x i)) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin k ↦ g x i)) :=
  (pfoldMax g (List.finRange k) fun i _ ↦ hg i).of_eq fun x ↦ (sup'_fin_eq_foldr_max (g x)).symm

private lemma sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℕ) :
    (∑ r ∈ Finset.range n, f r) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

private lemma pencodeMatMaxPlus {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {k : ℕ}
    {M : α → ℕ} {Y : α → MaxPlusMat k}
    (hM : ComputableInPolyTime ea unaryUnit M)
    (hY : ∀ i j : Fin k, ComputableInPolyTime ea unaryUnit (fun x ↦ Y x i j)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ encodeMatMaxPlus (M x) (Y x)) := by
  have hdig : ∀ r : ℕ, ComputableInPolyTime ea unaryUnit (fun x ↦ matDigitMaxPlus (Y x) r) :=
    fun r ↦ by
      by_cases h : r / k < k ∧ r % k < k
      · exact (hY ⟨r / k, h.1⟩ ⟨r % k, h.2⟩).of_eq fun x ↦ by simp [matDigitMaxPlus_def, h]
      · exact (pconst 0).of_eq fun x ↦ by simp [matDigitMaxPlus_def, h]
  refine (pfoldAdd (fun x r ↦ matDigitMaxPlus (Y x) r * (M x + 1) ^ r) (List.range (k ^ 2))
    fun r _ ↦ pmul (hdig r) (ppowConst (padd hM (pconst 1)) r)).of_eq fun _ ↦
      (sum_range_eq_list_sum (k ^ 2) _).symm

private lemma preadUnaryStream {α : Type} {ea : α → List TropUnarySym} :
    ComputableInPolyTime ea unaryUnit (fun x ↦ readNumWeights (ea x)) ∧
      ∀ r : ℕ, ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit
        (fun p : α × ℕ ↦ readUnaryEntry (ea p.1) p.2 r) := by
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hUnit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (ea x).map (· == .unit)) :=
    (computableInPolyTime_map (· == TropUnarySym.unit)).reencode fun _ ↦ rfl
  have hESep : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (ea x).map (· == .entrySep)) :=
    (computableInPolyTime_map (· == TropUnarySym.entrySep)).reencode fun _ ↦ rfl
  have hMSep : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (ea x).map (· == .matSep)) :=
    (computableInPolyTime_map (· == TropUnarySym.matSep)).reencode fun _ ↦ rfl
  have hLen := computableInPolyTime_length ea
  have hMatIdx : ComputableInPolyTime enc1 unaryUnit (fun p : α × ℕ ↦ matIdxAt (ea p.1) p.2) :=
    psnd.count_lt (pgetD ((pfst.comp pfst).comp hMSep) psnd)
  have hNumW : ComputableInPolyTime ea unaryUnit (fun x ↦ readNumWeights (ea x)) :=
    ((computableInPolyTime_id ea).prodMk hLen).comp hMatIdx
  have hEntryIdx : ComputableInPolyTime enc2 unaryUnit
      (fun q : (α × ℕ) × ℕ ↦ entryIdxAt (ea q.1.1) q.1.2 q.2) :=
    psnd.count_lt
      ((pgetD (((pfst.comp pfst).comp pfst).comp hESep) psnd).and
        (peq ((((pfst.comp pfst).comp pfst).prodMk psnd).comp hMatIdx)
          ((pfst.comp pfst).comp psnd)))
  refine ⟨hNumW, fun r ↦ (pfst.comp hLen).count_lt
    (((pgetD ((pfst.comp pfst).comp hUnit) psnd).and
      (peq (((pfst.comp pfst).prodMk psnd).comp hMatIdx) (pfst.comp psnd))).and
      (peq hEntryIdx (pconst r)))⟩

private lemma getD_map_append_singleton {α β : Type*} (f : α → β) (ws : List α) (t : α) (m : ℕ) :
    (ws.map f ++ [f t]).getD (if decide (m < ws.length) = true then m else ws.length) (f t) =
      f (ws.getD m t) := by
  by_cases hm : m < ws.length
  · have hm' : m < (ws.map f).length := by simpa using hm
    simp only [hm, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hm', List.getElem?_eq_getElem hm', List.getElem?_eq_getElem hm,
      List.getElem_map, Option.getD_some]
  · have hge : (ws.map f).length ≤ ws.length := by simp
    simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hge, List.length_map, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_eq_none (Nat.not_lt.mp hm), Option.getD_some, Option.getD_none]

private def mapInstNat {S : Type} {k : ℕ} (entryNat : S → MaxPlusMat k)
    (I : TropInst S) : TropInst (MaxPlusMat k) :=
  ⟨I.weights.map entryNat, entryNat I.target⟩

private theorem polyTime_dpEvalGeneric {S : Type} [DecidableEq S] (k : ℕ) [NeZero k]
    (mul : S → S → S) (entryNat : S → MaxPlusMat k)
    (hinj : ∀ A B : S, (∀ i j : Fin k, entryNat A i j = entryNat B i j) → A = B)
    (ea : TropInst S → List TropUnarySym)
    (Mfn Rfn : TropInst S → ℕ) (dec : ℕ → ℕ → S) (enc : ℕ → S → ℕ)
    (hEA_eq : ∀ I : TropInst S, ea I = encodeUnaryMaxPlusInst k (mapInstNat entryNat I))
    (hM_eq : ∀ I : TropInst S, Mfn I = maxEntryMaxPlus (entryNat I.target))
    (hM_le : ∀ I : TropInst S, Mfn I ≤ (ea I).length)
    (hR : ComputableInPolyTime ea unaryUnit Rfn)
    (hEnc_eq : ∀ I : TropInst S,
      enc (Mfn I) I.target = encodeMatMaxPlus (Mfn I) (entryNat I.target))
    (hDecP : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ} {fM fIdx : γ → ℕ},
      ComputableInPolyTime eg unaryUnit fM → ComputableInPolyTime eg unaryUnit fIdx →
      ∀ i j : Fin k, ComputableInPolyTime eg unaryUnit
        (fun x ↦ entryNat (dec (fM x) (fIdx x)) i j))
    (hMulP : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ} {fA fB : γ → S},
      (∀ i j : Fin k, ComputableInPolyTime eg unaryUnit (fun x ↦ entryNat (fA x) i j)) →
      (∀ i j : Fin k, ComputableInPolyTime eg unaryUnit (fun x ↦ entryNat (fB x) i j)) →
      ∀ i j : Fin k, ComputableInPolyTime eg unaryUnit
        (fun x ↦ entryNat (mul (fA x) (fB x)) i j)) :
    ComputableInPolyTime ea encodeBool
      (dpEvalKP mul (fun I ↦ (Mfn I + 1) ^ (k ^ 2)) Rfn (fun I ↦ dec (Mfn I))
        (fun I ↦ enc (Mfn I))) := by
  let Bfn (I : TropInst S) : ℕ := (Mfn I + 1) ^ (k ^ 2)
  have hMatEq : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ} {fA fB : γ → S},
      (∀ i j : Fin k, ComputableInPolyTime eg unaryUnit (fun x ↦ entryNat (fA x) i j)) →
      (∀ i j : Fin k, ComputableInPolyTime eg unaryUnit (fun x ↦ entryNat (fB x) i j)) →
      ComputableInPolyTime eg encodeBool (fun x ↦ decide (fA x = fB x)) := by
    intro γ γΓ _ eg fA fB hA hB
    refine (pfoldAll (fun x i ↦ (List.finRange k).all fun j ↦
        decide (entryNat (fA x) i j = entryNat (fB x) i j))
      (List.finRange k) fun i _ ↦
        pfoldAll (fun x j ↦ decide (entryNat (fA x) i j = entryNat (fB x) i j))
          (List.finRange k) fun j _ ↦ peq (hA i j) (hB i j)).of_eq fun x ↦ ?_
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h ↦ hinj _ _ fun i j ↦ h i (List.mem_finRange i) j (List.mem_finRange j),
      fun h _ _ _ _ ↦ h ▸ rfl⟩
  obtain ⟨hNumW_raw, hRead_raw⟩ := preadUnaryStream (ea := ea)
  have hN : ComputableInPolyTime ea unaryUnit (fun I ↦ I.weights.length) :=
    hNumW_raw.of_eq fun I ↦ by
      rw [hEA_eq I, readNumWeights_encodeUnaryMaxPlusInst]; exact List.length_map _
  have hWeightGetD : ∀ {γ γΓ : Type} [Finite γΓ] {eg : γ → List γΓ}
      (fI : γ → TropInst S) (fm : γ → ℕ),
      ComputableInPolyTime eg ea fI → ComputableInPolyTime eg unaryUnit fm →
      ∀ i j : Fin k, ComputableInPolyTime eg unaryUnit
        (fun x ↦ entryNat ((fI x).weights.getD (fm x) (fI x).target) i j) := by
    intro γ γΓ _ eg fI fm hfI hfm i j
    have hN_x := hfI.comp hN
    have hidx := ComputableInPolyTime.ite ((hfm.prodMk hN_x).comp computableInPolyTime_lt_unary)
      hfm hN_x
    refine ((hfI.prodMk hidx).comp (hRead_raw (i.1 * k + j.1))).of_eq fun x ↦ ?_
    dsimp only [Function.comp_apply]
    have hlt : (if decide (fm x < (fI x).weights.length) = true
        then fm x else (fI x).weights.length) <
        (mapInstNat entryNat (fI x)).weights.length + 1 := by
      simp only [mapInstNat, List.length_map]
      by_cases h : fm x < (fI x).weights.length
      · simp [h]; omega
      · simp [h]
    rw [hEA_eq (fI x), readUnaryEntry_encodeUnaryMaxPlusInst _ _ hlt i j]
    exact congrFun (congrFun (getD_map_append_singleton entryNat (fI x).weights
      (fI x).target (fm x)) i) j
  have hTarget : ∀ i j : Fin k,
      ComputableInPolyTime ea unaryUnit (fun I ↦ entryNat I.target i j) :=
    fun i j ↦ (hWeightGetD id (fun I ↦ I.weights.length) (computableInPolyTime_id ea) hN i j).of_eq
      fun I ↦ by simp [List.getD_eq_getElem?_getD]
  have hM : ComputableInPolyTime ea unaryUnit Mfn :=
    (pfinSup fun i ↦ pfinSup fun j ↦ hTarget i j).of_eq fun I ↦
      (maxEntryMaxPlus_def _).symm.trans (hM_eq I).symm
  have hB : ComputableInPolyTime ea unaryUnit Bfn := ppowConst (padd hM (pconst 1)) (k ^ 2)
  have hEncT : ComputableInPolyTime ea unaryUnit (fun I ↦ enc (Mfn I) I.target) :=
    (pencodeMatMaxPlus hM hTarget).of_eq fun I ↦ (hEnc_eq I).symm
  have hInit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun I ↦ List.replicate (Bfn I) false) :=
    (hB.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  let Pbound : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) ^ (k ^ 2)
  have hB_le_S : ∀ I : TropInst S, Bfn I ≤ Pbound.eval (ea I).length := fun I ↦ by
    simp only [Bfn, Pbound, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (hM_le I) 1) _
  let encOut := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let stepSSPFn : (TropInst S × ℕ) × List Bool → List Bool := fun p ↦
    dpStepSSP mul (p.1.1.weights.getD (p.1.1.weights.length - 1 - p.1.2) p.1.1.target)
      (Bfn p.1.1) (dec (Mfn p.1.1)) p.2
  have hStepSSP : ComputableInPolyTime encOut (id : List Bool → List Bool) stepSSPFn := by
    let encIdx := encodeProdList encOut unaryUnit
    let encIdx2 := encodeProdList encIdx unaryUnit
    have hI0 : ComputableInPolyTime encOut ea (fun p ↦ p.1.1) := pfst.comp pfst
    have hW_idx : ComputableInPolyTime encOut unaryUnit
        (fun p ↦ p.1.1.weights.length - 1 - p.1.2) :=
      psub (psub (hI0.comp hN) (pconst 1)) (pfst.comp psnd)
    have hp1 : ComputableInPolyTime encIdx encOut Prod.fst := pfst
    have hp2 : ComputableInPolyTime encIdx2 encIdx Prod.fst := pfst
    have hW1 := hWeightGetD (fun q : ((TropInst S × ℕ) × List Bool) × ℕ ↦ q.1.1.1)
      (fun q ↦ q.1.1.1.weights.length - 1 - q.1.1.2)
      ((hp1.comp hI0).of_eq fun _ ↦ rfl) ((hp1.comp hW_idx).of_eq fun _ ↦ rfl)
    have hY1 : ∀ i j, ComputableInPolyTime encIdx unaryUnit
        (fun q : ((TropInst S × ℕ) × List Bool) × ℕ ↦ entryNat (dec (Mfn q.1.1.1) q.2) i j) :=
      hDecP ((hp1.comp hI0).comp hM) psnd
    have hW2 : ∀ i j, ComputableInPolyTime encIdx2 unaryUnit
        (fun u : (((TropInst S × ℕ) × List Bool) × ℕ) × ℕ ↦
          entryNat (u.1.1.1.1.weights.getD (u.1.1.1.1.weights.length - 1 - u.1.1.1.2)
            u.1.1.1.1.target) i j) := fun i j ↦ (hp2.comp (hW1 i j)).of_eq fun _ ↦ rfl
    have hX2 : ∀ i j, ComputableInPolyTime encIdx2 unaryUnit
        (fun u : (((TropInst S × ℕ) × List Bool) × ℕ) × ℕ ↦
          entryNat (dec (Mfn u.1.1.1.1) u.2) i j) :=
      hDecP (((hp2.comp hp1).comp hI0).comp hM) psnd
    have hY2 : ∀ i j, ComputableInPolyTime encIdx2 unaryUnit
        (fun u : (((TropInst S × ℕ) × List Bool) × ℕ) × ℕ ↦
          entryNat (dec (Mfn u.1.1.1.1) u.1.2) i j) :=
      fun i j ↦ (hp2.comp (hY1 i j)).of_eq fun _ ↦ rfl
    have hMul2 := hMulP
      (fA := fun u : (((TropInst S × ℕ) × List Bool) × ℕ) × ℕ ↦
        u.1.1.1.1.weights.getD (u.1.1.1.1.weights.length - 1 - u.1.1.1.2) u.1.1.1.1.target)
      (fB := fun u ↦ dec (Mfn u.1.1.1.1) u.2) hW2 hX2
    have hAny := ((hp1.comp hI0).comp hB).exists_lt
      ((hMatEq hMul2 hY2).and (pgetD ((hp2.comp hp1).comp psnd) psnd))
    have hCell := ((hMatEq hW1 hY1).or (pgetD (hp1.comp psnd) psnd)).or hAny
    exact (hI0.comp hB).build_bool_list hCell
  let encRelax := encodeProdList (encodeProdList encOut unaryUnit) (id : List Bool → List Bool)
  let relaxStepFn : (((TropInst S × ℕ) × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    dpRelaxKP mul
      (q.1.1.1.1.weights.getD (q.1.1.1.1.weights.length - 1 - q.1.1.1.2) q.1.1.1.1.target)
      (Bfn q.1.1.1.1) (dec (Mfn q.1.1.1.1)) q.2
  have hRelaxStep : ComputableInPolyTime encRelax (id : List Bool → List Bool) relaxStepFn := by
    let encR1 := encodeProdList encRelax unaryUnit
    let encR2 := encodeProdList encR1 unaryUnit
    have hIr : ComputableInPolyTime encRelax ea (fun q ↦ q.1.1.1.1) :=
      ((pfst.comp pfst).comp pfst).comp pfst
    have hWr_idx : ComputableInPolyTime encRelax unaryUnit
        (fun q ↦ q.1.1.1.1.weights.length - 1 - q.1.1.1.2) :=
      psub (psub (hIr.comp hN) (pconst 1)) (((pfst.comp pfst).comp pfst).comp psnd)
    have hr1 : ComputableInPolyTime encR1 encRelax Prod.fst := pfst
    have hr2 : ComputableInPolyTime encR2 encR1 Prod.fst := pfst
    have hY1 : ∀ i j, ComputableInPolyTime encR1 unaryUnit
        (fun u : ((((TropInst S × ℕ) × List Bool) × ℕ) × List Bool) × ℕ ↦
          entryNat (dec (Mfn u.1.1.1.1.1) u.2) i j) :=
      hDecP ((hr1.comp hIr).comp hM) psnd
    have hW2 := hWeightGetD
      (fun v : (((((TropInst S × ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦ v.1.1.1.1.1.1)
      (fun v ↦ v.1.1.1.1.1.1.weights.length - 1 - v.1.1.1.1.1.2)
      (((hr2.comp hr1).comp hIr).of_eq fun _ ↦ rfl)
      (((hr2.comp hr1).comp hWr_idx).of_eq fun _ ↦ rfl)
    have hX2 : ∀ i j, ComputableInPolyTime encR2 unaryUnit
        (fun v : (((((TropInst S × ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
          entryNat (dec (Mfn v.1.1.1.1.1.1) v.2) i j) :=
      hDecP (((hr2.comp hr1).comp hIr).comp hM) psnd
    have hY2 : ∀ i j, ComputableInPolyTime encR2 unaryUnit
        (fun v : (((((TropInst S × ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
          entryNat (dec (Mfn v.1.1.1.1.1.1) v.1.2) i j) :=
      fun i j ↦ (hr2.comp (hY1 i j)).of_eq fun _ ↦ rfl
    have hMulR := hMulP
      (fA := fun v : (((((TropInst S × ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ ↦
        v.1.1.1.1.1.1.weights.getD
          (v.1.1.1.1.1.1.weights.length - 1 - v.1.1.1.1.1.2) v.1.1.1.1.1.1.target)
      (fB := fun v ↦ dec (Mfn v.1.1.1.1.1.1) v.2) hW2 hX2
    have hAny := ((hr1.comp hIr).comp hB).exists_lt
      (((hMatEq hMulR hY2).and (hMatEq hX2 hY2).not).and
        (pgetD ((hr2.comp hr1).comp psnd) psnd))
    exact (hIr.comp hB).build_bool_list ((pgetD (hr1.comp psnd) psnd).or hAny)
  let outerStepKPFn : (TropInst S × ℕ) × List Bool → List Bool := fun p ↦
    iterUnary relaxStepFn stepSSPFn p (Rfn p.1.1)
  have hStepKP : ComputableInPolyTime encOut (id : List Bool → List Bool) outerStepKPFn :=
    (((pfst.comp pfst).comp hR).iterate_unary hStepSSP hRelaxStep Pbound fun p j _ ↦ by
      rw [length_iterUnary_eq relaxStepFn stepSSPFn (fun p' ↦ Bfn p'.1.1)
        (fun _ ↦ by simp [stepSSPFn]) (fun _ _ _ ↦ by simp [relaxStepFn]) p j]
      exact (hB_le_S p.1.1).trans
        (Pbound.monotone_eval_nat (by simp [length_encodeProdList]; omega))).of_eq
      fun _ ↦ rfl
  have hIterKP := hN.iterate_unary hInit hStepKP Pbound fun I j _ ↦ by
    rw [length_iterUnary_eq outerStepKPFn (fun J ↦ List.replicate (Bfn J) false) Bfn
      (fun _ ↦ by simp)
      (fun x k s ↦ length_iterUnary_eq relaxStepFn stepSSPFn (fun p' ↦ Bfn p'.1.1)
        (fun _ ↦ by simp [stepSSPFn]) (fun _ _ _ ↦ by simp [relaxStepFn]) ((x, k), s) (Rfn x)) I j]
    exact hB_le_S I
  exact pgetD hIterKP hEncT

private lemma maxEntryMaxPlus_le_size1Inst {k : ℕ} [NeZero k] (I : TropInst (MaxPlusMat k)) :
    maxEntryMaxPlus I.target ≤ size1InstMaxPlus I := by
  have hk2 : 1 ≤ k ^ 2 := by have := NeZero.pos k; nlinarith
  rw [maxEntryMaxPlus_le_iff]; intro i j
  have h1 := Finset.single_le_sum (f := fun j' : Fin k ↦ I.target i j')
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i' : Fin k ↦ ∑ j' : Fin k, I.target i' j')
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h3 := size1MatMaxPlus_apply I.target; rw [size1InstMaxPlus_def]; omega

private lemma maxEntryMaxTimes_le_size1Inst {k : ℕ} [NeZero k] (I : TropInst (MaxTimesMat k)) :
    maxEntryMaxTimes I.target ≤ size1InstMaxTimes I := by
  have hk2 : 1 ≤ k ^ 2 := by have := NeZero.pos k; nlinarith
  rw [maxEntryMaxTimes_le_iff]; intro i j
  have h1 := Finset.single_le_sum (f := fun j' : Fin k ↦ (I.target i j' : ℕ))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h2 := Finset.single_le_sum (f := fun i' : Fin k ↦ ∑ j' : Fin k, (I.target i' j' : ℕ))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have h3 := size1MatMaxTimes_apply I.target; rw [size1InstMaxTimes_def]; omega

private theorem polyTime_dpEvalMaxPlus (k : ℕ) [NeZero k] {Rfn : TropInst (MaxPlusMat k) → ℕ}
    (hR : ComputableInPolyTime (encodeUnaryMaxPlusInst k) unaryUnit Rfn) :
    ComputableInPolyTime (encodeUnaryMaxPlusInst k) encodeBool
      (dpEvalKP mulMaxPlus (fun I ↦ (maxEntryMaxPlus I.target + 1) ^ (k ^ 2)) Rfn
        (fun I ↦ decodeMatMaxPlus k (maxEntryMaxPlus I.target))
        (fun I ↦ encodeMatMaxPlus (maxEntryMaxPlus I.target))) :=
  polyTime_dpEvalGeneric k mulMaxPlus id (fun _ _ h ↦ funext fun i ↦ funext fun j ↦ h i j)
    (encodeUnaryMaxPlusInst k) (fun I ↦ maxEntryMaxPlus I.target) Rfn
    (decodeMatMaxPlus k) encodeMatMaxPlus (fun I ↦ by cases I; simp [mapInstNat])
    (fun _ ↦ rfl)
    (fun I ↦ (maxEntryMaxPlus_le_size1Inst I).trans (length_encodeUnaryMaxPlusInst k I).symm.le)
    hR (fun _ ↦ rfl)
    (fun hM hIdx i j ↦
      pmod (pdiv hIdx (ppowConst (padd hM (pconst 1)) (i.1 * k + j.1))) (padd hM (pconst 1)))
    (fun hA hB i j ↦ pfinSup fun l ↦ padd (hA i l) (hB l j))

private theorem polyTime_dpEvalMaxTimes (k : ℕ) [NeZero k] {Rfn : TropInst (MaxTimesMat k) → ℕ}
    (hR : ComputableInPolyTime (encodeUnaryMaxTimesInst k) unaryUnit Rfn) :
    ComputableInPolyTime (encodeUnaryMaxTimesInst k) encodeBool
      (dpEvalKP mulMaxTimes (fun I ↦ (maxEntryMaxTimes I.target + 1) ^ (k ^ 2)) Rfn
        (fun I ↦ decodeMatMaxTimes k (maxEntryMaxTimes I.target))
        (fun I ↦ encodeMatMaxTimes (maxEntryMaxTimes I.target))) :=
  polyTime_dpEvalGeneric k mulMaxTimes toMaxPlusMat
    (fun _ _ h ↦ funext fun i ↦ funext fun j ↦ PNat.eq (h i j))
    (encodeUnaryMaxTimesInst k) (fun I ↦ maxEntryMaxTimes I.target) Rfn
    (decodeMatMaxTimes k) encodeMatMaxTimes encodeUnaryMaxTimesInst_eq_toMaxPlus
    (fun _ ↦ rfl)
    (fun I ↦ (maxEntryMaxTimes_le_size1Inst I).trans (length_encodeUnaryMaxTimesInst k I).symm.le)
    hR (fun _ ↦ rfl)
    (fun hM hIdx i j ↦ pmax (pconst 1)
      (pmod (pdiv hIdx (ppowConst (padd hM (pconst 1)) (i.1 * k + j.1))) (padd hM (pconst 1))))
    (fun hA hB i j ↦
      (pfinSup fun l ↦ pmul (hA i l) (hB l j)).of_eq fun _ ↦ (coe_mulMaxTimes_apply _ _ i j).symm)

private lemma polyTime_maxEntryMaxPlus (k : ℕ) [NeZero k] :
    ComputableInPolyTime (encodeUnaryMaxPlusInst k) unaryUnit
      (fun I ↦ maxEntryMaxPlus I.target) := by
  obtain ⟨hNumW, hRead⟩ := preadUnaryStream (ea := encodeUnaryMaxPlusInst k)
  have hN : ComputableInPolyTime (encodeUnaryMaxPlusInst k) unaryUnit (fun I ↦ I.weights.length) :=
    hNumW.of_eq readNumWeights_encodeUnaryMaxPlusInst
  refine (pfinSup fun i ↦ pfinSup fun j ↦
    (((computableInPolyTime_id _).prodMk hN).comp (hRead (i.1 * k + j.1))).of_eq fun I ↦ ?_).of_eq
    fun _ ↦ rfl
  dsimp only [Function.comp_apply, id_eq]
  rw [readUnaryEntry_encodeUnaryMaxPlusInst I I.weights.length (by omega) i j]
  simp [List.getD_eq_getElem?_getD]

private lemma polyTime_maxEntryMaxTimes (k : ℕ) [NeZero k] :
    ComputableInPolyTime (encodeUnaryMaxTimesInst k) unaryUnit
      (fun I ↦ maxEntryMaxTimes I.target) := by
  obtain ⟨hNumW, hRead⟩ := preadUnaryStream (ea := encodeUnaryMaxTimesInst k)
  have hN : ComputableInPolyTime (encodeUnaryMaxTimesInst k) unaryUnit (fun I ↦ I.weights.length) :=
    hNumW.of_eq fun I ↦ by
      rw [encodeUnaryMaxTimesInst_eq_toMaxPlus, readNumWeights_encodeUnaryMaxPlusInst]
      exact List.length_map _
  refine (pfinSup fun i ↦ pfinSup fun j ↦
    (((computableInPolyTime_id _).prodMk hN).comp (hRead (i.1 * k + j.1))).of_eq fun I ↦ ?_).of_eq
    fun _ ↦ rfl
  dsimp only [Function.comp_apply, id_eq]
  have hlt : I.weights.length < (toMaxPlusInst I).weights.length + 1 := by
    simp [toMaxPlusInst]
  rw [encodeUnaryMaxTimesInst_eq_toMaxPlus,
    readUnaryEntry_encodeUnaryMaxPlusInst (toMaxPlusInst I) I.weights.length hlt i j]
  simp [toMaxPlusInst, toMaxPlusMat_apply, List.getD_eq_getElem?_getD]

end PolyTimeDP

/-- Unary polynomial-time decidability of $\mathbf{SSP}(\mathcal{M}_{\max,+}^k)$. -/
theorem sspMaxPlus_unary_inP (k : ℕ) [NeZero k] :
    Computability.InP (encodeUnaryMaxPlusInst k) (sspMaxPlus k) :=
  Computability.inP_iff.mpr ⟨solveSSPMaxPlus, fun I ↦ (solveSSPMaxPlus_eq_true_iff I).symm,
    (polyTime_dpEvalMaxPlus k (pconst 0)).of_eq
      (dpEval_eq_solve false mulMaxPlus (fun _ ↦ 0)
        (fun J Y ↦ ∀ i j, Y i j ≤ maxEntryMaxPlus J.target)
        _ (fun _ ↦ 0) _ _ solveSSPMaxPlus solveSSPMaxPlus_nil
        (fun W ws C ↦ by simpa using solveSSPMaxPlus_cons_iff W ws C)
        (fun _ _ ↦ rfl) (fun J ↦ entry_le_maxEntryMaxPlus J.target)
        (fun _ _ _ i j ↦ decodeMatMaxPlus_le k _ _ i j)
        (fun _ _ hY ↦ encodeMatMaxPlus_spec _ hY)
        (fun _ _ _ _ hY hmul i j ↦ (hmul ▸ entry_le_mulMaxPlus_right _ _ i j).trans (hY i j))
        (by simp) (fun _ _ _ ↦ le_rfl))⟩

/-- Unary polynomial-time decidability of $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$. -/
theorem sspMaxTimes_unary_inP (k : ℕ) [NeZero k] :
    Computability.InP (encodeUnaryMaxTimesInst k) (sspMaxTimes k) :=
  Computability.inP_iff.mpr ⟨solveSSPMaxTimes, fun I ↦ (solveSSPMaxTimes_eq_true_iff I).symm,
    (polyTime_dpEvalMaxTimes k (pconst 0)).of_eq
      (dpEval_eq_solve false mulMaxTimes (fun _ ↦ 0)
        (fun J Y ↦ ∀ i j, (Y i j : ℕ) ≤ maxEntryMaxTimes J.target)
        _ (fun _ ↦ 0) _ _ solveSSPMaxTimes solveSSPMaxTimes_nil
        (fun W ws C ↦ by simpa using solveSSPMaxTimes_cons_iff W ws C)
        (fun _ _ ↦ rfl) (fun J ↦ entry_le_maxEntryMaxTimes J.target)
        (fun J _ _ i j ↦ decodeMatMaxTimes_le (one_le_maxEntryMaxTimes J.target) _ i j)
        (fun _ _ hY ↦ encodeMatMaxTimes_spec _ hY)
        (fun _ _ _ _ hY hm i j ↦
          (hm ▸ (PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_right _ _ i j)).trans (hY i j))
        (by simp) (fun _ _ _ ↦ le_rfl))⟩

/-- Unary polynomial-time decidability of $\mathbf{KP}(\mathcal{M}_{\max,+}^k)$. -/
theorem kpMaxPlus_unary_inP (k : ℕ) [NeZero k] :
    Computability.InP (encodeUnaryMaxPlusInst k) (kpMaxPlus k) :=
  Computability.inP_iff.mpr ⟨solveKPMaxPlus, fun I ↦ (solveKPMaxPlus_eq_true_iff I).symm,
    (polyTime_dpEvalMaxPlus k (pmul (pconst (k ^ 2)) (polyTime_maxEntryMaxPlus k))).of_eq
      (dpEval_eq_solve true mulMaxPlus entrySumMaxPlus
        (fun J Y ↦ ∀ i j, Y i j ≤ maxEntryMaxPlus J.target)
        _ _ _ _ solveKPMaxPlus solveKPMaxPlus_nil
        (fun W ws C ↦ by simpa using solveKPMaxPlus_cons_iff W ws C)
        (by simp) (fun J ↦ entry_le_maxEntryMaxPlus J.target)
        (fun _ _ _ i j ↦ decodeMatMaxPlus_le k _ _ i j)
        (fun _ _ hY ↦ encodeMatMaxPlus_spec _ hY)
        (fun _ _ _ _ hY hmul i j ↦ (hmul ▸ entry_le_mulMaxPlus_right _ _ i j).trans (hY i j))
        (fun _ ↦ entrySumMaxPlus_lt_of_mul_eq)
        (fun J idx _ ↦ by
          have hle : (∑ i : Fin k, ∑ j : Fin k,
              decodeMatMaxPlus k (maxEntryMaxPlus J.target) idx i j) ≤
              ∑ _i : Fin k, ∑ _j : Fin k, maxEntryMaxPlus J.target :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ decodeMatMaxPlus_le k _ idx i j
          simpa [entrySumMaxPlus_def, sq, Nat.mul_assoc] using hle))⟩

/-- Unary polynomial-time decidability of $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$. -/
theorem kpMaxTimes_unary_inP (k : ℕ) [NeZero k] :
    Computability.InP (encodeUnaryMaxTimesInst k) (kpMaxTimes k) :=
  Computability.inP_iff.mpr ⟨solveKPMaxTimes, fun I ↦ (solveKPMaxTimes_eq_true_iff I).symm,
    (polyTime_dpEvalMaxTimes k (pmul (pconst (k ^ 2)) (polyTime_maxEntryMaxTimes k))).of_eq
      (dpEval_eq_solve true mulMaxTimes entrySumMaxTimes
        (fun J Y ↦ ∀ i j, (Y i j : ℕ) ≤ maxEntryMaxTimes J.target)
        _ _ _ _ solveKPMaxTimes solveKPMaxTimes_nil
        (fun W ws C ↦ by simpa using solveKPMaxTimes_cons_iff W ws C)
        (by simp) (fun J ↦ entry_le_maxEntryMaxTimes J.target)
        (fun J _ _ i j ↦ decodeMatMaxTimes_le (one_le_maxEntryMaxTimes J.target) _ i j)
        (fun _ _ hY ↦ encodeMatMaxTimes_spec _ hY)
        (fun _ _ _ _ hY hm i j ↦
          (hm ▸ (PNat.coe_le_coe _ _).mpr (entry_le_mulMaxTimes_right _ _ i j)).trans (hY i j))
        (fun _ ↦ entrySumMaxTimes_lt_of_mul_eq)
        (fun J idx _ ↦ by
          have hle : (∑ i : Fin k, ∑ j : Fin k,
              (decodeMatMaxTimes k (maxEntryMaxTimes J.target) idx i j : ℕ)) ≤
              ∑ _i : Fin k, ∑ _j : Fin k, maxEntryMaxTimes J.target :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
              decodeMatMaxTimes_le (one_le_maxEntryMaxTimes J.target) idx i j
          simpa [entrySumMaxTimes_def, sq, Nat.mul_assoc] using hle))⟩

/-! ### Part 2: Binary-Input Pseudo-Polynomial Runtime Transfer (`HasPseudoPolyTimeAlg`) -/

private def binSymToStream : TropBinSym → Bool ⊕ Bool
  | .bit0 => .inl false | .bit1 => .inl true | .entrySep => .inr false | .matSep => .inr true
private def unarySymToStream : TropUnarySym → Unit ⊕ Bool
  | .unit => .inl () | .entrySep => .inr false | .matSep => .inr true
private def streamToUnarySym : Unit ⊕ Bool → TropUnarySym
  | .inl () => .unit | .inr false => .entrySep | .inr true => .matSep

private lemma streamToUnarySym_unarySymToStream (s : TropUnarySym) :
    streamToUnarySym (unarySymToStream s) = s := by cases s <;> rfl

private lemma streamBinToUnary_joinSep {α : Type*} (sepB : TropBinSym) (sepU : TropUnarySym)
    (d : Bool) (hB : binSymToStream sepB = .inr d) (hU : unarySymToStream sepU = .inr d)
    (f : α → List TropBinSym) (g : α → List TropUnarySym)
    (hfg : ∀ x : α, streamBinToUnary ((f x).map binSymToStream) = (g x).map unarySymToStream) :
    ∀ xs : List α,
      streamBinToUnary ((joinSep sepB (xs.map f)).map binSymToStream) =
        (joinSep sepU (xs.map g)).map unarySymToStream
  | [] => by simp [joinSep_nil]
  | [x] => hfg x
  | x :: x' :: xs => by
    have ih := streamBinToUnary_joinSep sepB sepU d hB hU f g hfg (x' :: xs)
    simp only [List.map_cons] at ih ⊢
    rw [joinSep_cons_cons, joinSep_cons_cons, List.map_append, List.map_append, List.map_cons,
      List.map_cons, hB, hU, streamBinToUnary_append_inr, hfg x, ih]

private lemma streamBinToUnary_encodeBinNatSym (a : ℕ) :
    streamBinToUnary ((encodeBinNatSym a).map binSymToStream) =
      (encodeUnaryNatSym a).map unarySymToStream := by
  have hmap : (encodeBinNatSym a).map binSymToStream = (encodeBinaryNat a).map Sum.inl := by
    rw [encodeBinNatSym_def, List.map_map]; congr 1; ext b; cases b <;> rfl
  rw [hmap, streamBinToUnary_encodeBinaryNat, unaryUnit_def, encodeUnaryNatSym_def,
    List.map_replicate, List.map_replicate]; rfl

private lemma streamBinToUnary_encodeBinMaxPlusInst (k : ℕ) (I : TropInst (MaxPlusMat k)) :
    streamBinToUnary ((encodeBinMaxPlusInst k I).map binSymToStream) =
      (encodeUnaryMaxPlusInst k I).map unarySymToStream := by
  have hmat : ∀ A : MaxPlusMat k,
      streamBinToUnary ((encodeBinMatMaxPlus A).map binSymToStream) =
        (encodeUnaryMatMaxPlus A).map unarySymToStream := fun A ↦ by
    rw [encodeBinMatMaxPlus_def, encodeUnaryMatMaxPlus_def]
    exact streamBinToUnary_joinSep .entrySep .entrySep false rfl rfl
      encodeBinNatSym encodeUnaryNatSym streamBinToUnary_encodeBinNatSym (matRowMajorList A)
  rw [encodeBinMaxPlusInst_def, encodeUnaryMaxPlusInst_def]
  exact streamBinToUnary_joinSep .matSep .matSep true rfl rfl
    encodeBinMatMaxPlus encodeUnaryMatMaxPlus hmat (I.weights ++ [I.target])

private lemma streamBinToUnary_encodeBinMaxTimesInst (k : ℕ) (I : TropInst (MaxTimesMat k)) :
    streamBinToUnary ((encodeBinMaxTimesInst k I).map binSymToStream) =
      (encodeUnaryMaxTimesInst k I).map unarySymToStream := by
  rw [encodeBinMaxTimesInst_eq_toMaxPlus, encodeUnaryMaxTimesInst_eq_toMaxPlus]
  exact streamBinToUnary_encodeBinMaxPlusInst k (toMaxPlusInst I)

private theorem hasPseudoPolyTimeAlg_of_unary_inP {α : Type}
    {ebin : α → List TropBinSym} {eunary : α → List TropUnarySym} {size1 : α → ℕ} {L : Set α}
    (hstream : ∀ I : α, streamBinToUnary ((ebin I).map binSymToStream) =
      (eunary I).map unarySymToStream)
    (hlen_bin : ∀ I : α, (ebin I).length ≤ size1 I)
    (hlen_un : ∀ I : α, (eunary I).length = size1 I)
    (hInP : Computability.InP eunary L) : HasPseudoPolyTimeAlg ebin size1 L := by
  rcases Computability.inP_iff.mp hInP with ⟨d, hdL, hdP⟩
  let eu : α → List (Unit ⊕ Bool) := fun I ↦ (eunary I).map unarySymToStream
  have hparse : ComputableInPolyTime ebin (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))
      (fun I ↦ (ebin I).map binSymToStream) :=
    (computableInPolyTime_map binSymToStream).reencode fun _ ↦ rfl
  have hre_u : ComputableInPolyTime eu eunary id :=
    (computableInPolyTime_map streamToUnarySym).reencode fun I ↦ by
      simp [eu, List.map_map, Function.comp_def, streamToUnarySym_unarySymToStream]
  rcases exists_finTM2_outputsInPolyValue_of_streamBinToUnary hparse (hre_u.comp hdP)
    (mid := id) (f := d) hstream (fun _ ↦ rfl) with ⟨M, P, hM⟩
  rw [hasPseudoPolyTimeAlg_iff]
  refine ⟨d, P.comp (Polynomial.C 2 * Polynomial.X), M.tm,
    M.inputAlphabet.symm, M.outputAlphabet.symm, hdL, ⟨fun I ↦ ?_⟩⟩
  refine (Classical.choice (hM I)).mono ?_
  rw [Polynomial.eval_comp]; refine P.monotone_eval_nat ?_
  have h1 := hlen_bin I
  have h2 : (eu I).length = size1 I := by simp [eu, hlen_un I]
  simp only [id_eq, h2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega

/-- Deterministic pseudo-polynomial-time solvability of $\mathbf{SSP}(\mathcal{M}_{\max,+}^k)$ on
binary-encoded instances relative to $\mathrm{size}_1(I)$. -/
theorem sspMaxPlus_hasPseudoPolyTimeAlg (k : ℕ) [NeZero k] :
    HasPseudoPolyTimeAlg (encodeBinMaxPlusInst k) size1InstMaxPlus (sspMaxPlus k) :=
  hasPseudoPolyTimeAlg_of_unary_inP (streamBinToUnary_encodeBinMaxPlusInst k)
    (fun I ↦ (length_encodeBinMaxPlusInst k I).le.trans (size2InstMaxPlus_le_size1InstMaxPlus I))
    (length_encodeUnaryMaxPlusInst k) (sspMaxPlus_unary_inP k)

/-- Deterministic pseudo-polynomial-time solvability of
$\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ on binary-encoded instances relative to
$\mathrm{size}_1(I)$. -/
theorem sspMaxTimes_hasPseudoPolyTimeAlg (k : ℕ) [NeZero k] :
    HasPseudoPolyTimeAlg (encodeBinMaxTimesInst k) size1InstMaxTimes (sspMaxTimes k) :=
  hasPseudoPolyTimeAlg_of_unary_inP (streamBinToUnary_encodeBinMaxTimesInst k)
    (fun I ↦ (length_encodeBinMaxTimesInst k I).le.trans (size2InstMaxTimes_le_size1InstMaxTimes I))
    (length_encodeUnaryMaxTimesInst k) (sspMaxTimes_unary_inP k)

/-- Deterministic pseudo-polynomial-time solvability of $\mathbf{KP}(\mathcal{M}_{\max,+}^k)$ on
binary-encoded instances relative to $\mathrm{size}_1(I)$. -/
theorem kpMaxPlus_hasPseudoPolyTimeAlg (k : ℕ) [NeZero k] :
    HasPseudoPolyTimeAlg (encodeBinMaxPlusInst k) size1InstMaxPlus (kpMaxPlus k) :=
  hasPseudoPolyTimeAlg_of_unary_inP (streamBinToUnary_encodeBinMaxPlusInst k)
    (fun I ↦ (length_encodeBinMaxPlusInst k I).le.trans (size2InstMaxPlus_le_size1InstMaxPlus I))
    (length_encodeUnaryMaxPlusInst k) (kpMaxPlus_unary_inP k)

/-- Deterministic pseudo-polynomial-time solvability of $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$
on binary-encoded instances relative to $\mathrm{size}_1(I)$. -/
theorem kpMaxTimes_hasPseudoPolyTimeAlg (k : ℕ) [NeZero k] :
    HasPseudoPolyTimeAlg (encodeBinMaxTimesInst k) size1InstMaxTimes (kpMaxTimes k) :=
  hasPseudoPolyTimeAlg_of_unary_inP (streamBinToUnary_encodeBinMaxTimesInst k)
    (fun I ↦ (length_encodeBinMaxTimesInst k I).le.trans (size2InstMaxTimes_le_size1InstMaxTimes I))
    (length_encodeUnaryMaxTimesInst k) (kpMaxTimes_unary_inP k)

end Papers.arxiv_2503_09983
