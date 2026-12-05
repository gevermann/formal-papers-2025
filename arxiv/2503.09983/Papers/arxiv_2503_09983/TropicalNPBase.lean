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

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import Papers.arxiv_2503_09983.BinaryStream
public import Papers.arxiv_2503_09983.Encodings
public import Papers.arxiv_2503_09983.Languages
public import Papers.arxiv_2503_09983.TropicalNP
public import Papers.arxiv_2503_09983.TropicalNP2

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime
import Papers.arxiv_2503_09983.ScalarNP

/-!
# Binary Matrix Extraction and List Equality Helpers for Tropical $\mathrm{NP}$

This module provides polynomial-time `List Bool` equality, instance matrix counting, matrix
entry extraction (`computableInPolyTime_matEntry_maxPlus`,
`computableInPolyTime_matEntry_maxTimes`), and target maximum entry extraction
(`computableInPolyTime_maxEntryMaxPlus`, `computableInPolyTime_maxEntryMaxTimes`) supporting
`Papers.arxiv_2503_09983.TropicalNP3`.

## Main declarations

- `Papers.arxiv_2503_09983.computableInPolyTime_boolList_eq`,
  `Papers.arxiv_2503_09983.tropInstMatCount_maxPlus`,
  `Papers.arxiv_2503_09983.tropInstMatCount_maxTimes`,
  `Papers.arxiv_2503_09983.computableInPolyTime_matEntry_maxPlus`,
  `Papers.arxiv_2503_09983.computableInPolyTime_matEntry_maxTimes`,
  `Papers.arxiv_2503_09983.computableInPolyTime_maxEntryMaxPlus`,
  `Papers.arxiv_2503_09983.computableInPolyTime_maxEntryMaxTimes`.

## Source correspondence

- Infrastructure for Section 3, Lemmas 2--5 (`\label{Lemma11}`--`\label{Lemma14}`,
  lines 362--422).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability Turing

section LocalDSL

private lemma npb_pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma npb_psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma npb_pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma npb_pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma npb_peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma npb_pbinMax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ max (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMax
private lemma npb_reencodeOutBin {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (h : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeBinaryNat (f x))) :
    ComputableInPolyTime ea encodeBinaryNat f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x }⟩

end LocalDSL

/-! ### General Helpers & `List Bool` Equality -/

lemma rowMajorList_getElem_flat {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α)
    (i j : Fin k) (h : i.1 * k + j.1 < (rowMajorList A).length) :
    (rowMajorList A)[i.1 * k + j.1]'h = A i j := by
  have hkpos : 0 < k := Nat.zero_lt_of_lt i.2
  let _ : NeZero k := ⟨hkpos.ne'⟩
  let _ : Inhabited α := ⟨A i j⟩
  rw [← List.getD_eq_getElem _ (A i j) h]
  exact getD_rowMajorList A i j

lemma rowMajorList_injective {k : ℕ} {α : Type*} :
    Function.Injective (rowMajorList (k := k) (α := α)) := by
  intro A B h
  ext i j
  have hlen : i.1 * k + j.1 < (rowMajorList A).length := by
    rw [length_rowMajorList]
    have hi : i.1 + 1 ≤ k := i.2
    have hj : j.1 + 1 ≤ k := j.2
    nlinarith [sq k]
  have hlenB : i.1 * k + j.1 < (rowMajorList B).length := by rw [← h]; exact hlen
  rw [← rowMajorList_getElem_flat A i j hlen, ← rowMajorList_getElem_flat B i j hlenB]
  congr 1

lemma matBitsPack_injective {W : ℕ} {L₁ L₂ : List ℕ}
    (hlen : L₁.length = L₂.length)
    (h1 : ∀ x ∈ L₁, (encodeBinaryNat x).length ≤ W)
    (h2 : ∀ x ∈ L₂, (encodeBinaryNat x).length ≤ W)
    (heq : matBitsPack W L₁ = matBitsPack W L₂) : L₁ = L₂ := by
  apply List.ext_getElem hlen
  intro idx hi1 hi2
  have hread := congrArg (fun s ↦ matCellRead W s idx) heq
  rw [matCellRead_matBitsPack W L₁ h1 hi1, matCellRead_matBitsPack W L₂ h2 hi2] at hread
  exact hread

lemma clampMaxPlus_eq_iff {k : ℕ} (B : ℕ) (A C : MaxPlusMat k)
    (hC : ∀ i j : Fin k, C i j ≤ B) :
    clampMaxPlus B A = clampMaxPlus B C ↔ A = C := by
  constructor
  · intro h; ext i j
    have hij := congrFun (congrFun h i) j
    have hc : C i j ≤ B := hC i j
    change min (B + 1) (A i j) = min (B + 1) (C i j) at hij
    rw [min_eq_right (by omega)] at hij
    omega
  · intro h; subst h; rfl

lemma clampMaxTimes_eq_iff {k : ℕ} (B : ℕ) (A C : MaxTimesMat k)
    (hC : ∀ i j : Fin k, (C i j : ℕ) ≤ B) :
    clampMaxTimes B A = clampMaxTimes B C ↔ A = C := by
  constructor
  · intro h; ext i j; apply PNat.eq
    have hij := congrFun (congrFun h i) j
    have hc : (C i j : ℕ) ≤ B := hC i j
    change min (B + 1) (A i j : ℕ) = min (B + 1) (C i j : ℕ) at hij
    rw [min_eq_right (by omega)] at hij
    omega
  · intro h; subst h; rfl

lemma clampMaxPlus_mem_len {k : ℕ} (B W : ℕ) (A : MaxPlusMat k)
    (hB1 : (encodeBinaryNat (B + 1)).length ≤ W) :
    ∀ x ∈ rowMajorList (clampMaxPlus B A), (encodeBinaryNat x).length ≤ W := by
  intro x hx
  have hle : x ≤ B + 1 := by
    have : ∀ (l : List (Fin k)),
        ∀ y ∈ l.flatMap (fun i ↦ (List.finRange k).map fun j ↦ clampMaxPlus B A i j),
          y ≤ B + 1 := fun l y hy ↦ by
      simp only [List.mem_flatMap, List.mem_map] at hy
      rcases hy with ⟨i, _, j, _, rfl⟩; exact min_le_left _ _
    exact this (List.finRange k) x hx
  rw [length_encodeBinaryNat_eq_size2Nat]
  exact (size2Nat_mono hle).trans (by rwa [← length_encodeBinaryNat_eq_size2Nat])

lemma clampMaxTimes_mem_len {k : ℕ} (B W : ℕ) (A : MaxTimesMat k)
    (hB1 : (encodeBinaryNat (B + 1)).length ≤ W) :
    ∀ x ∈ rowMajorList (clampMaxTimes B A), (encodeBinaryNat x).length ≤ W := by
  intro x hx
  have hle : x ≤ B + 1 := by
    have : ∀ (l : List (Fin k)),
        ∀ y ∈ l.flatMap (fun i ↦ (List.finRange k).map fun j ↦ clampMaxTimes B A i j),
          y ≤ B + 1 := fun l y hy ↦ by
      simp only [List.mem_flatMap, List.mem_map] at hy
      rcases hy with ⟨i, _, j, _, rfl⟩; exact min_le_left _ _
    exact this (List.finRange k) x hx
  rw [length_encodeBinaryNat_eq_size2Nat]
  exact (size2Nat_mono hle).trans (by rwa [← length_encodeBinaryNat_eq_size2Nat])

lemma length_encodeBinaryNat_pos {n : ℕ} (hn : 0 < n) :
    0 < (encodeBinaryNat n).length := by
  have h2 := lt_two_pow_length_encodeBinaryNat n
  by_contra h0
  have hlen : (encodeBinaryNat n).length = 0 := by omega
  rw [hlen, pow_zero] at h2
  omega

lemma encodeBinaryNat_succ_length_le (n : ℕ) :
    (encodeBinaryNat (n + 1)).length ≤ (encodeBinaryNat n).length + 1 := by
  rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinaryNat_eq_size2Nat]
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [size2Nat_of_pos (Nat.pos_of_ne_zero hn0), size2Nat_of_pos (Nat.succ_pos _)]
    have h1 : n + 1 ≤ n * 2 := by omega
    have hlog := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_mul_base (by decide) hn0] at hlog
    change Nat.log 2 (n + 1) + 1 ≤ Nat.log 2 n + 1 + 1
    omega

lemma computableInPolyTime_boolList_eq :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool
      (fun p : List Bool × List Bool ↦ decide (p.1 = p.2)) := by
  let enc := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  have hlen1 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.length) :=
    npb_pfst.comp (computableInPolyTime_length id)
  have hlen2 : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2.length) :=
    npb_psnd.comp (computableInPolyTime_length id)
  have hlenEq : ComputableInPolyTime enc encodeBool (fun p ↦ decide (p.1.length = p.2.length)) :=
    npb_peq hlen1 hlen2
  have hentEq : ComputableInPolyTime enc encodeBool
      (fun p ↦ (List.range p.1.length).all fun i ↦
        p.1.getD i false == p.2.getD i false) :=
    hlen1.forall_lt (((npb_pgetD (npb_pfst.comp npb_pfst) npb_psnd).beq_bool
      (npb_pgetD (npb_pfst.comp npb_psnd) npb_psnd)).of_eq fun _ ↦ rfl)
  refine (hlenEq.and hentEq).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases heq : a = b
  · subst heq; simp
  · rw [decide_eq_false heq, Bool.and_eq_false_iff]
    by_cases hlen : a.length = b.length
    · right
      rw [List.all_eq_false]
      by_contra hall
      push Not at hall
      apply heq
      apply List.ext_getElem hlen
      intro i hi1 hi2
      have h := hall i (List.mem_range.mpr hi1)
      rw [beq_iff_eq, List.getD_eq_getElem _ false hi1, List.getD_eq_getElem _ false hi2] at h
      exact h
    · left; exact decide_eq_false hlen

/-! ### Bit-Packed Matrix Extraction & `encodeBinMaxTimesInst` Lemma -/

private lemma encodeBinMatMaxTimes_eq_joinSep {k : ℕ} (A : MaxTimesMat k) :
    encodeBinMatMaxTimes A =
      joinSep .entrySep (((rowMajorList A).map PNat.val).map encodeBinNatSym) := by
  rw [encodeBinMatMaxTimes_def, rowMajorList_eq_matRowMajorList, List.map_map]
  rfl

private def toNatMat {k : ℕ} (A : MaxTimesMat k) : MaxPlusMat k :=
  fun i j ↦ (A i j : ℕ)

private lemma rowMajorList_toNatMat {k : ℕ} (A : MaxTimesMat k) :
    rowMajorList (toNatMat A) = (rowMajorList A).map PNat.val := by
  apply List.ext_getElem (by simp [length_rowMajorList])
  intro idx h1 h2
  rw [length_rowMajorList] at h1
  have hkpos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    subst hk0; simp at h1
  have hi : idx / k < k := by rw [sq] at h1; exact Nat.div_lt_of_lt_mul h1
  have hj : idx % k < k := Nat.mod_lt idx hkpos
  have h1' := rowMajorList_getElem_flat (toNatMat A) ⟨idx / k, hi⟩ ⟨idx % k, hj⟩
  have h2' := rowMajorList_getElem_flat A ⟨idx / k, hi⟩ ⟨idx % k, hj⟩
  have hidx : (idx / k) * k + idx % k = idx := Nat.div_add_mod' idx k
  simp only [hidx] at h1' h2'
  rw [List.getElem_map, h1' (by rwa [length_rowMajorList]),
    h2' (by rwa [length_rowMajorList])]
  rfl

lemma nthMatEntryBits_encodeBinMaxTimesInst {k : ℕ} [NeZero k]
    (I : TropInst (MaxTimesMat k)) (m r : ℕ) :
    nthMatEntryBits (encodeBinMaxTimesInst k I) m r =
      encodeBinaryNat (if m ≤ I.weights.length then
        ((rowMajorList ((I.weights ++ [I.target]).getD m I.target)).map PNat.val).getD r 0
      else 0) := by
  have hmat_eq : ∀ A : MaxTimesMat k,
      encodeBinMatMaxTimes A = encodeBinMatMaxPlus (toNatMat A) := fun A ↦ by
    rw [encodeBinMatMaxTimes_def, encodeBinMatMaxPlus_def,
      ← rowMajorList_eq_matRowMajorList, ← rowMajorList_eq_matRowMajorList]
    congr 1
    rw [rowMajorList_toNatMat, List.map_map]
    rfl
  have hconv : encodeBinMaxTimesInst k I =
      encodeBinMaxPlusInst k ⟨I.weights.map toNatMat, toNatMat I.target⟩ := by
    rw [encodeBinMaxTimesInst_def, encodeBinMaxPlusInst_def]
    congr 1
    simp only [List.map_append, List.map_singleton, List.map_map, Function.comp_def]
    congr 1
    · exact List.map_congr_left fun A _ ↦ hmat_eq A
    · rw [hmat_eq]
  rw [hconv, nthMatEntryBits_encodeBinMaxPlusInst]
  dsimp only
  rw [List.length_map]
  congr 1
  by_cases hm : m ≤ I.weights.length
  · rw [ite_eq_left hm, ite_eq_left hm]
    have hlt : m < (I.weights ++ [I.target]).length := by simp; omega
    have hmat : (I.weights.map toNatMat ++ [toNatMat I.target]).getD m (toNatMat I.target) =
        toNatMat ((I.weights ++ [I.target]).getD m I.target) := by
      rw [show [toNatMat I.target] = [I.target].map toNatMat from rfl, ← List.map_append,
        List.getD_eq_getElem _ _ (by simpa using hlt),
        List.getD_eq_getElem _ _ hlt, List.getElem_map]
    rw [hmat]
    congr 1
    exact rowMajorList_toNatMat _
  · rw [ite_eq_right hm, ite_eq_right hm]

private lemma matSep_not_mem_joinSep_entrySep {bs : List (List TropBinSym)}
    (hbs : ∀ b ∈ bs, TropBinSym.matSep ∉ b) :
    TropBinSym.matSep ∉ joinSep .entrySep bs := by
  intro hm
  cases bs with
  | nil => simp [show joinSep TropBinSym.entrySep [] = [] from rfl] at hm
  | cons b bs =>
    have hsplit : ∃ pre last, b :: bs = pre ++ [last] := by
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      exact ⟨(b :: bs).dropLast, (b :: bs).getLast hne, (List.dropLast_append_getLast hne).symm⟩
    rcases hsplit with ⟨pre, last, heq⟩
    rw [heq, joinSep_append_singleton, List.mem_append, List.mem_flatMap] at hm
    rcases hm with ⟨u, hu, hmu⟩ | hm
    · rw [List.mem_append, List.mem_singleton] at hmu
      rcases hmu with hmu | hEq
      · have humem : u ∈ b :: bs := by rw [heq]; exact List.mem_append_left _ hu
        exact hbs u humem hmu
      · cases hEq
    · have hlmem : last ∈ b :: bs := by
        rw [heq]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      exact hbs last hlmem hm

private lemma matSep_not_mem_encodeBinNatSym''' (a : ℕ) :
    TropBinSym.matSep ∉ encodeBinNatSym a := by
  rw [encodeBinNatSym_def, List.mem_map]
  rintro ⟨b, _, h⟩
  cases b <;> cases h

private lemma matSep_not_mem_encodeBinMatMaxPlus''' {k : ℕ} (A : MaxPlusMat k) :
    TropBinSym.matSep ∉ encodeBinMatMaxPlus A := by
  rw [encodeBinMatMaxPlus_def]
  exact matSep_not_mem_joinSep_entrySep fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
    exact matSep_not_mem_encodeBinNatSym''' a

private lemma matSep_not_mem_encodeBinMatMaxTimes''' {k : ℕ} (A : MaxTimesMat k) :
    TropBinSym.matSep ∉ encodeBinMatMaxTimes A := by
  rw [encodeBinMatMaxTimes_def]
  exact matSep_not_mem_joinSep_entrySep fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨a, _, rfl⟩
    exact matSep_not_mem_encodeBinNatSym''' (a : ℕ)

lemma tropInstMatCount_maxPlus (k : ℕ) :
    ComputableInPolyTime (encodeBinMaxPlusInst k) unaryUnit
      (fun I : TropInst (MaxPlusMat k) ↦ I.weights.length) := by
  refine (computableInPolyTime_filterMap
    (fun c : TropBinSym ↦ if c = .matSep then some () else none)).reencode fun I ↦ ?_
  have hno : ∀ u : List TropBinSym, TropBinSym.matSep ∉ u →
      u.filterMap (fun c ↦ if c = .matSep then some () else none) = [] := fun u hu ↦ by
    induction u with
    | nil => rfl
    | cons x xs ih =>
      simp [show x ≠ .matSep from fun h ↦ hu (h ▸ List.mem_cons_self),
        ih fun hm ↦ hu (List.mem_cons_of_mem _ hm)]
  rw [encodeBinMaxPlusInst_def, List.map_append, List.map_singleton, joinSep_append_singleton,
    List.filterMap_append, hno _ (matSep_not_mem_encodeBinMatMaxPlus''' I.target), List.append_nil]
  suffices h : ((I.weights.map (encodeBinMatMaxPlus (k := k))).flatMap fun b ↦
      b ++ [.matSep]).filterMap (fun c ↦ if c = .matSep then some () else none) =
      unaryUnit I.weights.length by
    exact h.symm
  induction I.weights with
  | nil => simp [unaryUnit_zero]
  | cons W ws ih =>
    rw [List.map_cons, List.flatMap_cons, List.filterMap_append, List.filterMap_append,
      hno _ (matSep_not_mem_encodeBinMatMaxPlus''' W), List.nil_append]
    simpa [unaryUnit_succ] using congrArg (·.cons ()) ih

lemma tropInstMatCount_maxTimes (k : ℕ) :
    ComputableInPolyTime (encodeBinMaxTimesInst k) unaryUnit
      (fun I : TropInst (MaxTimesMat k) ↦ I.weights.length) := by
  refine (computableInPolyTime_filterMap
    (fun c : TropBinSym ↦ if c = .matSep then some () else none)).reencode fun I ↦ ?_
  have hno : ∀ u : List TropBinSym, TropBinSym.matSep ∉ u →
      u.filterMap (fun c ↦ if c = .matSep then some () else none) = [] := fun u hu ↦ by
    induction u with
    | nil => rfl
    | cons x xs ih =>
      simp [show x ≠ .matSep from fun h ↦ hu (h ▸ List.mem_cons_self),
        ih fun hm ↦ hu (List.mem_cons_of_mem _ hm)]
  rw [encodeBinMaxTimesInst_def, List.map_append, List.map_singleton, joinSep_append_singleton,
    List.filterMap_append, hno _ (matSep_not_mem_encodeBinMatMaxTimes''' I.target), List.append_nil]
  suffices h : ((I.weights.map (encodeBinMatMaxTimes (k := k))).flatMap fun b ↦
      b ++ [.matSep]).filterMap (fun c ↦ if c = .matSep then some () else none) =
      unaryUnit I.weights.length by
    exact h.symm
  induction I.weights with
  | nil => simp [unaryUnit_zero]
  | cons W ws ih =>
    rw [List.map_cons, List.flatMap_cons, List.filterMap_append, List.filterMap_append,
      hno _ (matSep_not_mem_encodeBinMatMaxTimes''' W), List.nil_append]
    simpa [unaryUnit_succ] using congrArg (·.cons ()) ih

lemma computableInPolyTime_matEntry_maxPlus (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBinMaxPlusInst k) unaryUnit) unaryUnit)
      encodeBinaryNat
      (fun w : (TropInst (MaxPlusMat k) × ℕ) × ℕ ↦
        if w.1.2 ≤ w.1.1.weights.length then
          (rowMajorList ((w.1.1.weights ++ [w.1.1.target]).getD w.1.2 w.1.1.target)).getD w.2 0
        else 0) := by
  let enc := encodeProdList (encodeProdList (encodeBinMaxPlusInst k) unaryUnit) unaryUnit
  have hraw : ComputableInPolyTime enc (id : List TropBinSym → List TropBinSym)
      (fun w : (TropInst (MaxPlusMat k) × ℕ) × ℕ ↦ encodeBinMaxPlusInst k w.1.1) :=
    (npb_pfst.comp npb_pfst).comp
      ((computableInPolyTime_id (id : List TropBinSym → List TropBinSym)).reencode fun _ ↦ rfl)
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun w : (TropInst (MaxPlusMat k) × ℕ) × ℕ ↦
        nthMatEntryBits (encodeBinMaxPlusInst k w.1.1) w.1.2 w.2) :=
    ((hraw.prodMk (npb_pfst.comp npb_psnd)).prodMk npb_psnd).comp
      computableInPolyTime_extractMatEntryBits
  exact npb_reencodeOutBin
    (hbits.of_eq fun ⟨⟨I, m⟩, r⟩ ↦ nthMatEntryBits_encodeBinMaxPlusInst I m r)

lemma computableInPolyTime_matEntry_maxTimes (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBinMaxTimesInst k) unaryUnit) unaryUnit)
      encodeBinaryNat
      (fun w : (TropInst (MaxTimesMat k) × ℕ) × ℕ ↦
        if w.1.2 ≤ w.1.1.weights.length then
          ((rowMajorList ((w.1.1.weights ++ [w.1.1.target]).getD w.1.2 w.1.1.target)).map
            PNat.val).getD w.2 0
        else 0) := by
  let enc := encodeProdList (encodeProdList (encodeBinMaxTimesInst k) unaryUnit) unaryUnit
  have hraw : ComputableInPolyTime enc (id : List TropBinSym → List TropBinSym)
      (fun w : (TropInst (MaxTimesMat k) × ℕ) × ℕ ↦ encodeBinMaxTimesInst k w.1.1) :=
    (npb_pfst.comp npb_pfst).comp
      ((computableInPolyTime_id (id : List TropBinSym → List TropBinSym)).reencode fun _ ↦ rfl)
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun w : (TropInst (MaxTimesMat k) × ℕ) × ℕ ↦
        nthMatEntryBits (encodeBinMaxTimesInst k w.1.1) w.1.2 w.2) :=
    ((hraw.prodMk (npb_pfst.comp npb_psnd)).prodMk npb_psnd).comp
      computableInPolyTime_extractMatEntryBits
  exact npb_reencodeOutBin
    (hbits.of_eq fun ⟨⟨I, m⟩, r⟩ ↦ nthMatEntryBits_encodeBinMaxTimesInst I m r)

lemma computableInPolyTime_maxEntryMaxPlus (k : ℕ) [NeZero k] :
    ComputableInPolyTime (encodeBinMaxPlusInst k) encodeBinaryNat
      (fun I : TropInst (MaxPlusMat k) ↦ maxEntryMaxPlus I.target) := by
  let enc := encodeBinMaxPlusInst k
  let encI := encodeProdList enc unaryUnit
  let encS := encodeProdList encI encodeBinaryNat
  have hlen : ComputableInPolyTime enc unaryUnit
      (fun I : TropInst (MaxPlusMat k) ↦ I.weights.length) :=
    tropInstMatCount_maxPlus k
  have hent : ComputableInPolyTime encI encodeBinaryNat
      (fun p : TropInst (MaxPlusMat k) × ℕ ↦ (rowMajorList p.1.target).getD p.2 0) := by
    refine (((npb_pfst.prodMk (npb_pfst.comp hlen)).prodMk npb_psnd).comp
      (computableInPolyTime_matEntry_maxPlus k)).of_eq fun ⟨I, r⟩ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  have hstep : ComputableInPolyTime encS encodeBinaryNat
      (fun q : (TropInst (MaxPlusMat k) × ℕ) × ℕ ↦
        max q.2 ((rowMajorList q.1.1.target).getD q.1.2 0)) :=
    npb_pbinMax npb_psnd (npb_pfst.comp hent)
  have hinv : ∀ (I : TropInst (MaxPlusMat k)) (m : ℕ), m ≤ k ^ 2 →
      iterNat (fun q : (TropInst (MaxPlusMat k) × ℕ) × ℕ ↦
          max q.2 ((rowMajorList q.1.1.target).getD q.1.2 0))
        (fun _ ↦ 0) I m =
        (List.range m).foldl (fun acc r ↦ max acc ((rowMajorList I.target).getD r 0)) 0 := by
    intro I m _
    induction m with
    | zero => simp [iterNat_zero]
    | succ m ih =>
      rw [iterNat_succ, ih (by omega), List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
  have hle_max : ∀ (I : TropInst (MaxPlusMat k)) (m : ℕ),
      (List.range m).foldl (fun acc r ↦ max acc ((rowMajorList I.target).getD r 0)) 0 ≤
        maxEntryMaxPlus I.target := by
    intro I m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine max_le ih ?_
      by_cases hm : m < k ^ 2
      · have hkpos : 0 < k := NeZero.pos k
        have hi : m / k < k := by rw [sq] at hm; exact Nat.div_lt_of_lt_mul hm
        have hj : m % k < k := Nat.mod_lt m hkpos
        have hget := getD_rowMajorList I.target ⟨m / k, hi⟩ ⟨m % k, hj⟩
        change (rowMajorList I.target).getD ((m / k) * k + m % k) 0 =
            I.target ⟨m / k, hi⟩ ⟨m % k, hj⟩ at hget
        rw [Nat.div_add_mod'] at hget
        rw [hget]
        exact entry_le_maxEntryMaxPlus I.target ⟨m / k, hi⟩ ⟨m % k, hj⟩
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [length_rowMajorList]; omega), Option.getD_none]
        exact Nat.zero_le _
  have hiter := computableInPolyTime_iterNat (npb_pconst (k ^ 2)) (npb_pconst 0) hstep
    (Polynomial.X + Polynomial.C 1) fun I j hj ↦ by
      rw [hinv I j hj]
      have hmax_lt : maxEntryMaxPlus I.target < 2 ^ ((encodeBinMaxPlusInst k I).length + 1) := by
        have hlt := lt_two_pow_length_encodeBinaryNat (maxEntryMaxPlus I.target)
        refine hlt.trans_le (Nat.pow_le_pow_right (by decide) ?_)
        rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinMaxPlusInst]
        obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : Fin k, maxEntryMaxPlus I.target = I.target i₀ j₀ := by
          simp only [maxEntryMaxPlus_def]
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ I.target i j))
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j ↦ I.target i₀ j)
          exact ⟨i₀, j₀, hi₀.trans hj₀⟩
        have h1 : size2Nat (I.target i₀ j₀) ≤ size2MatMaxPlus I.target := by
          rw [size2MatMaxPlus_def]
          have hs1 : size2Nat (I.target i₀ j₀) ≤ ∑ j : Fin k, size2Nat (I.target i₀ j) :=
            Finset.single_le_sum (f := fun j ↦ size2Nat (I.target i₀ j))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
          have hs2 : (∑ j : Fin k, size2Nat (I.target i₀ j)) ≤
              ∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j) :=
            Finset.single_le_sum (f := fun i ↦ ∑ j : Fin k, size2Nat (I.target i j))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
          have hkpos : 0 < k := NeZero.pos k
          have hk2 : 1 ≤ k ^ 2 := by nlinarith
          omega
        have h2 : size2MatMaxPlus I.target ≤ size2InstMaxPlus I := by
          rw [size2InstMaxPlus_def]; omega
        rw [hij]; exact (h1.trans h2).trans (Nat.le_succ _)
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact (hle_max I j).trans_lt hmax_lt
  refine hiter.of_eq fun I ↦ ?_
  rw [hinv I (k ^ 2) le_rfl]
  apply le_antisymm (hle_max I (k ^ 2))
  simp only [maxEntryMaxPlus_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
  have hidx : i.1 * k + j.1 < k ^ 2 := by
    have hi : i.1 + 1 ≤ k := i.2; have hj : j.1 + 1 ≤ k := j.2; nlinarith [sq k]
  have hget := getD_rowMajorList I.target i j
  change (rowMajorList I.target).getD (i.1 * k + j.1) 0 = I.target i j at hget
  rw [← hget]
  have hfold_ge : ∀ (m : ℕ) (r : ℕ), r < m →
      (rowMajorList I.target).getD r 0 ≤
        (List.range m).foldl (fun acc t ↦ max acc ((rowMajorList I.target).getD t 0)) 0 := by
    intro m r hr
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · exact (ih hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  exact hfold_ge (k ^ 2) (i.1 * k + j.1) hidx

lemma computableInPolyTime_maxEntryMaxTimes (k : ℕ) [NeZero k] :
    ComputableInPolyTime (encodeBinMaxTimesInst k) encodeBinaryNat
      (fun I : TropInst (MaxTimesMat k) ↦ maxEntryMaxTimes I.target) := by
  let enc := encodeBinMaxTimesInst k
  let encI := encodeProdList enc unaryUnit
  let encS := encodeProdList encI encodeBinaryNat
  have hlen : ComputableInPolyTime enc unaryUnit
      (fun I : TropInst (MaxTimesMat k) ↦ I.weights.length) :=
    tropInstMatCount_maxTimes k
  have hent : ComputableInPolyTime encI encodeBinaryNat
      (fun p : TropInst (MaxTimesMat k) × ℕ ↦
        ((rowMajorList p.1.target).map PNat.val).getD p.2 0) := by
    refine (((npb_pfst.prodMk (npb_pfst.comp hlen)).prodMk npb_psnd).comp
      (computableInPolyTime_matEntry_maxTimes k)).of_eq fun ⟨I, r⟩ ↦ ?_
    simp [List.getD_eq_getElem?_getD]
  have hstep : ComputableInPolyTime encS encodeBinaryNat
      (fun q : (TropInst (MaxTimesMat k) × ℕ) × ℕ ↦
        max q.2 (((rowMajorList q.1.1.target).map PNat.val).getD q.1.2 0)) :=
    npb_pbinMax npb_psnd (npb_pfst.comp hent)
  have hinv : ∀ (I : TropInst (MaxTimesMat k)) (m : ℕ), m ≤ k ^ 2 →
      iterNat (fun q : (TropInst (MaxTimesMat k) × ℕ) × ℕ ↦
          max q.2 (((rowMajorList q.1.1.target).map PNat.val).getD q.1.2 0))
        (fun _ ↦ 0) I m =
        (List.range m).foldl
          (fun acc r ↦ max acc (((rowMajorList I.target).map PNat.val).getD r 0)) 0 := by
    intro I m _
    induction m with
    | zero => simp [iterNat_zero]
    | succ m ih =>
      rw [iterNat_succ, ih (by omega), List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
  have hle_max : ∀ (I : TropInst (MaxTimesMat k)) (m : ℕ),
      (List.range m).foldl
          (fun acc r ↦ max acc (((rowMajorList I.target).map PNat.val).getD r 0)) 0 ≤
        maxEntryMaxTimes I.target := by
    intro I m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine max_le ih ?_
      by_cases hm : m < k ^ 2
      · have hkpos : 0 < k := NeZero.pos k
        have hi : m / k < k := by rw [sq] at hm; exact Nat.div_lt_of_lt_mul hm
        have hj : m % k < k := Nat.mod_lt m hkpos
        have hget := getD_rowMajorList I.target ⟨m / k, hi⟩ ⟨m % k, hj⟩
        have hget' : ((rowMajorList I.target).map PNat.val).getD m 0 =
            (I.target ⟨m / k, hi⟩ ⟨m % k, hj⟩ : ℕ) := by
          rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, length_rowMajorList]; exact hm),
            List.getElem_map]
          have hm_len : m < (rowMajorList I.target).length := by rw [length_rowMajorList]; exact hm
          have h0 : (rowMajorList I.target)[m]'hm_len = I.target ⟨m / k, hi⟩ ⟨m % k, hj⟩ := by
            rw [← List.getD_eq_getElem _ 1 hm_len]
            conv_lhs => rw [← Nat.div_add_mod' m k]
            exact hget
          rw [h0]
        rw [hget']
        exact entry_le_maxEntryMaxTimes I.target ⟨m / k, hi⟩ ⟨m % k, hj⟩
      · rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [List.length_map, length_rowMajorList]; omega),
          Option.getD_none]
        exact Nat.zero_le _
  have hiter := computableInPolyTime_iterNat (npb_pconst (k ^ 2)) (npb_pconst 0) hstep
    (Polynomial.X + Polynomial.C 1) fun I j hj ↦ by
      rw [hinv I j hj]
      have hmax_lt : maxEntryMaxTimes I.target < 2 ^ ((encodeBinMaxTimesInst k I).length + 1) := by
        have hlt := lt_two_pow_length_encodeBinaryNat (maxEntryMaxTimes I.target)
        refine hlt.trans_le (Nat.pow_le_pow_right (by decide) ?_)
        rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinMaxTimesInst]
        obtain ⟨i₀, j₀, hij⟩ :
            ∃ i₀ j₀ : Fin k, maxEntryMaxTimes I.target = (I.target i₀ j₀ : ℕ) := by
          simp only [maxEntryMaxTimes_def]
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ (I.target i j : ℕ)))
          obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun j ↦ (I.target i₀ j : ℕ))
          exact ⟨i₀, j₀, hi₀.trans hj₀⟩
        have h1 : size2Nat (I.target i₀ j₀ : ℕ) ≤ size2MatMaxTimes I.target := by
          rw [size2MatMaxTimes_def]
          have hs1 : size2Nat (I.target i₀ j₀ : ℕ) ≤
              ∑ j : Fin k, size2Nat (I.target i₀ j : ℕ) :=
            Finset.single_le_sum (f := fun j ↦ size2Nat (I.target i₀ j : ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
          have hs2 : (∑ j : Fin k, size2Nat (I.target i₀ j : ℕ)) ≤
              ∑ i : Fin k, ∑ j : Fin k, size2Nat (I.target i j : ℕ) :=
            Finset.single_le_sum (f := fun i ↦ ∑ j : Fin k, size2Nat (I.target i j : ℕ))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
          have hkpos : 0 < k := NeZero.pos k
          have hk2 : 1 ≤ k ^ 2 := by nlinarith
          omega
        have h2 : size2MatMaxTimes I.target ≤ size2InstMaxTimes I := by
          rw [size2InstMaxTimes_def]; omega
        rw [hij]; exact (h1.trans h2).trans (Nat.le_succ _)
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact (hle_max I j).trans_lt hmax_lt
  refine hiter.of_eq fun I ↦ ?_
  rw [hinv I (k ^ 2) le_rfl]
  apply le_antisymm (hle_max I (k ^ 2))
  simp only [maxEntryMaxTimes_def]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
  have hidx : i.1 * k + j.1 < k ^ 2 := by
    have hi : i.1 + 1 ≤ k := i.2; have hj : j.1 + 1 ≤ k := j.2; nlinarith [sq k]
  have hget : ((rowMajorList I.target).map PNat.val).getD (i.1 * k + j.1) 0 =
      (I.target i j : ℕ) := by
    rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, length_rowMajorList]; exact hidx),
      List.getElem_map]
    have hm_len : i.1 * k + j.1 < (rowMajorList I.target).length := by
      rw [length_rowMajorList]; exact hidx
    have h0 : (rowMajorList I.target)[i.1 * k + j.1]'hm_len = I.target i j := by
      rw [← List.getD_eq_getElem _ 1 hm_len]
      exact getD_rowMajorList I.target i j
    rw [h0]
  rw [← hget]
  have hfold_ge : ∀ (m : ℕ) (r : ℕ), r < m →
      ((rowMajorList I.target).map PNat.val).getD r 0 ≤
        (List.range m).foldl
          (fun acc t ↦ max acc (((rowMajorList I.target).map PNat.val).getD t 0)) 0 := by
    intro m r hr
    induction m with
    | zero => omega
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
      · exact (ih hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  exact hfold_ge (k ^ 2) (i.1 * k + j.1) hidx

end Papers.arxiv_2503_09983
