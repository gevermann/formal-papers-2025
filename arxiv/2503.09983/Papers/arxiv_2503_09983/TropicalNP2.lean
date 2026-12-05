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

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime
import Papers.arxiv_2503_09983.ScalarNP

/-!
# Bit-Packed Clamped Matrix Powering and Binary Entry Extraction

This module builds polynomial-time bit-packed clamped matrix powering (`powBitsMaxPlus`,
`powBitsMaxTimes`) and binary matrix entry extraction (`nthMatEntryBits`,
`computableInPolyTime_extractMatEntryBits`) supporting the $\mathrm{NP}$ verifiers in
`Papers.arxiv_2503_09983.TropicalNP3`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_09983.matBitsPack`, `Papers.arxiv_2503_09983.matBitsUnpack`,
  `Papers.arxiv_2503_09983.powBitsMaxPlus`, `Papers.arxiv_2503_09983.powBitsMaxTimes`.
- `Papers.arxiv_2503_09983.nthMatEntryBits`,
  `Papers.arxiv_2503_09983.computableInPolyTime_extractMatEntryBits`.

## Source correspondence

- Infrastructure for Section 3, Lemmas 2--5 (`\label{Lemma11}`--`\label{Lemma14}`,
  lines 362--422): polynomial-time repeated squaring and instance entry extraction.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability Turing

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul

private lemma pbinMax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ max (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMax

private lemma pbinMin {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ min (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMin

private lemma pbinLt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLt

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binEq

private lemma rowMajorList_getElem_flat {k : ℕ} {α : Type*} (A : Matrix (Fin k) (Fin k) α)
    (i j : Fin k) (h : i.1 * k + j.1 < (rowMajorList A).length) :
    (rowMajorList A)[i.1 * k + j.1]'h = A i j := by
  have hkpos : 0 < k := Nat.zero_lt_of_lt i.2
  let _ : NeZero k := ⟨hkpos.ne'⟩
  let _ : Inhabited α := ⟨A i j⟩
  rw [← List.getD_eq_getElem _ (A i j) h]
  exact getD_rowMajorList A i j

private lemma rowMajorList_injective {k : ℕ} {α : Type*} :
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

private lemma clampMaxPlus_eq_iff {k : ℕ} (B : ℕ) (A C : MaxPlusMat k)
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

private lemma clampMaxTimes_eq_iff {k : ℕ} (B : ℕ) (A C : MaxTimesMat k)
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


/-! ### Fixed-Width Bit-Matrix State and Clamped Repeated Squaring -/

/-- Reads the `idx`-th `W`-bit LSB-first natural number cell from a bit-packed list `s`. -/
def matCellRead (W : ℕ) (s : List Bool) (idx : ℕ) : ℕ :=
  decodeBits ((List.range W).map fun b ↦ s.getD (idx * W + b) false)

/-- Packs a list `L` of natural numbers into fixed `W`-bit LSB-first Boolean blocks. -/
def matBitsPack (W : ℕ) (L : List ℕ) : List Bool :=
  L.flatMap fun x ↦
    let bx := encodeBinaryNat x
    (List.range W).map fun b ↦ bx.getD b false

lemma matBitsPack_length (W : ℕ) (L : List ℕ) :
    (matBitsPack W L).length = L.length * W := by
  induction L with
  | nil => simp [matBitsPack]
  | cons x xs ih =>
    simp only [matBitsPack, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range]
    have ih' : (xs.flatMap fun x ↦ (List.range W).map fun b ↦
        (encodeBinaryNat x).getD b false).length = xs.length * W := ih
    rw [ih', List.length_cons, Nat.add_one_mul, Nat.add_comm]

lemma matCellRead_matBitsPack (W : ℕ) (L : List ℕ)
    (hW : ∀ x ∈ L, (encodeBinaryNat x).length ≤ W) {idx : ℕ} (hidx : idx < L.length) :
    matCellRead W (matBitsPack W L) idx = L[idx]'hidx := by
  have hlen_chunk : ∀ x ∈ L,
      ((List.range W).map fun b ↦ (encodeBinaryNat x).getD b false).length = W := fun _ _ ↦ by
    simp
  have hbits : ((List.range W).map fun b ↦ (matBitsPack W L).getD (idx * W + b) false) =
      (List.range W).map fun b ↦ (encodeBinaryNat (L[idx]'hidx)).getD b false := by
    apply List.ext_getElem (by simp) (fun b hb _ ↦ ?_)
    simp only [List.length_map, List.length_range] at hb
    simp only [List.getElem_map, List.getElem_range]
    rw [matBitsPack, getD_flatMap_uniform L _ W hlen_chunk idx hidx b hb false,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb,
      Option.map_some, Option.getD_some]
  rw [matCellRead, hbits]
  have hlen_x : (encodeBinaryNat (L[idx]'hidx)).length ≤ W := hW _ (List.getElem_mem hidx)
  have hchunk_eq : ((List.range W).map fun b ↦ (encodeBinaryNat (L[idx]'hidx)).getD b false) =
      encodeBinaryNat (L[idx]'hidx) ++
        List.replicate (W - (encodeBinaryNat (L[idx]'hidx)).length) false := by
    apply List.ext_getElem (by simp; omega) (fun b hb _ ↦ ?_)
    simp only [List.length_map, List.length_range] at hb
    simp only [List.getElem_map, List.getElem_range]
    by_cases hbx : b < (encodeBinaryNat (L[idx]'hidx)).length
    · rw [List.getElem_append_left hbx, List.getD_eq_getElem _ false hbx]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  rw [hchunk_eq, decodeBits_append, decodeBits_replicate_false, Nat.mul_zero, Nat.add_zero,
    decodeBits_encodeBinaryNat]

lemma computableInPolyTime_matCellRead :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit)
      encodeBinaryNat (fun q : (ℕ × List Bool) × ℕ ↦ matCellRead q.1.1 q.1.2 q.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool)) unaryUnit
  let enc2 := encodeProdList enc unaryUnit
  have hW : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) := pfst.comp pfst
  have hs : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hidx : ComputableInPolyTime enc2 unaryUnit (fun r ↦ r.1.2 * r.1.1.1 + r.2) :=
    padd (pmul (pfst.comp psnd) (pfst.comp hW)) psnd
  exact reencodeOutBin
    (((hW.build_bool_list (pgetD hs hidx)).comp computableInPolyTime_binNormalize).of_eq
      fun _ ↦ rfl)

lemma computableInPolyTime_buildMatBitsPack {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (M : ℕ) {W : α → ℕ} {g : α × ℕ → ℕ}
    (hW : ComputableInPolyTime ea unaryUnit W)
    (hg : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat g) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ matBitsPack (W x) ((List.range M).map fun i ↦ g (x, i))) := by
  let encIdx := encodeProdList ea unaryUnit
  let encIdxB := encodeProdList encIdx unaryUnit
  have hbit : ComputableInPolyTime encIdxB encodeBool
      (fun w : (α × ℕ) × ℕ ↦ (encodeBinaryNat (g w.1)).getD w.2 false) :=
    pgetD (pfst.comp (hBinRaw hg)) psnd
  have hcell : ComputableInPolyTime encIdx (id : List Bool → List Bool)
      (fun q : α × ℕ ↦ (List.range (W q.1)).map fun b ↦ (encodeBinaryNat (g q)).getD b false) :=
    (pfst.comp hW).build_bool_list hbit
  refine ((pconst M).build_flatMap_bool hcell).of_eq fun x ↦ ?_
  rw [matBitsPack, List.flatMap_map]


/-- Bit-packed clamped tropical matrix multiplication on `W`-bit cell blocks at threshold `B + 1`.
-/
def clampedMatMulBits (isPlus : Bool) (k B W : ℕ) (s₁ s₂ : List Bool) : List Bool :=
  matBitsPack W ((List.range (k ^ 2)).map fun idx ↦
    (List.range k).foldl
      (fun acc l ↦
        let x := matCellRead W s₁ ((idx / k) * k + l)
        let y := matCellRead W s₂ (l * k + idx % k)
        let val := if isPlus then x + y else x * y
        max acc (min (B + 1) val))
      0)

lemma clampedMatMulBits_length (isPlus : Bool) (k B W : ℕ) (s₁ s₂ : List Bool) :
    (clampedMatMulBits isPlus k B W s₁ s₂).length = k ^ 2 * W := by
  simp [clampedMatMulBits, matBitsPack_length]

lemma matBitsPack_clampedMatMulState {isPlus : Bool} {k B W : ℕ} (A L : List ℕ)
    (hA : ∀ x ∈ A, (encodeBinaryNat x).length ≤ W)
    (hL : ∀ x ∈ L, (encodeBinaryNat x).length ≤ W)
    (hAlen : A.length = k ^ 2) (hLlen : L.length = k ^ 2) (hkpos : 0 < k) :
    clampedMatMulBits isPlus k B W (matBitsPack W A) (matBitsPack W L) =
      matBitsPack W (clampedMatMulState isPlus k B A L) := by
  rw [clampedMatMulBits]
  congr 1
  apply List.ext_getElem (by simp [length_clampedMatMulState])
  intro idx h1 h2
  simp only [List.length_map, List.length_range] at h1
  have hi : idx / k < k := by rw [sq] at h1; exact Nat.div_lt_of_lt_mul h1
  have hj : idx % k < k := Nat.mod_lt idx hkpos
  rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
  conv_rhs => rw [(Nat.div_add_mod' idx k).symm]
  rw [clampedMatMulState_getD A L hi hj]
  have hdiv : (idx / k * k + idx % k) / k = idx / k := by
    have h := Nat.div_add_mod' idx k
    conv_lhs => rw [h]
  have hmod : (idx / k * k + idx % k) % k = idx % k := by
    have h := Nat.div_add_mod' idx k
    conv_lhs => rw [h]
  clear h2
  have hcongr : ∀ n ≤ k,
      (List.range n).foldl (fun acc l ↦ max acc (min (B + 1)
        (if isPlus then matCellRead W (matBitsPack W A) (idx / k * k + l) +
            matCellRead W (matBitsPack W L) (l * k + idx % k)
          else matCellRead W (matBitsPack W A) (idx / k * k + l) *
            matCellRead W (matBitsPack W L) (l * k + idx % k)))) 0 =
      (List.range n).foldl (fun acc l ↦ max acc (min (B + 1)
        (if isPlus then A.getD (idx / k * k + l) 0 + L.getD (l * k + idx % k) 0
          else A.getD (idx / k * k + l) 0 * L.getD (l * k + idx % k) 0))) 0 := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hnl : n < k := by omega
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hi1 : idx / k * k + n < A.length := by rw [hAlen, sq]; nlinarith
      have hi2 : n * k + idx % k < L.length := by rw [hLlen, sq]; nlinarith
      have hx := matCellRead_matBitsPack W A hA hi1
      have hy := matCellRead_matBitsPack W L hL hi2
      rw [List.getD_eq_getElem _ 0 hi1, List.getD_eq_getElem _ 0 hi2, hx, hy]
  simpa only [hdiv, hmod] using hcongr k le_rfl

lemma computableInPolyTime_clampedMatMulBits (isPlus : Bool) (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat unaryUnit)
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
      (id : List Bool → List Bool)
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) ↦
        clampedMatMulBits isPlus k q.1.1 q.1.2 q.2.1 q.2.2) := by
  let enc := encodeProdList (encodeProdList encodeBinaryNat unaryUnit)
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let encIdx := encodeProdList enc unaryUnit
  let encIdxL := encodeProdList encIdx unaryUnit
  let encStep := encodeProdList encIdxL (id : List Bool → List Bool)
  let bnd : ComputableInPolyTime enc encodeBinaryNat (fun q ↦ q.1.1) := pfst.comp pfst
  let Wf : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  let s1 : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2.1) := psnd.comp pfst
  let s2 : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2.2) := psnd.comp psnd
  let stepFn : ((((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ) × List Bool → List Bool :=
    fun w ↦
      let B := w.1.1.1.1.1
      let W := w.1.1.1.1.2
      let s₁ := w.1.1.1.2.1
      let s₂ := w.1.1.1.2.2
      let idx := w.1.1.2
      let l := w.1.2
      let acc := decodeBits w.2
      let x := matCellRead W s₁ ((idx / k) * k + l)
      let y := matCellRead W s₂ (l * k + idx % k)
      let val := if isPlus then x + y else x * y
      encodeBinaryNat (max acc (min (B + 1) val))
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) stepFn := by
    have hB_in : ComputableInPolyTime encStep encodeBinaryNat (fun w ↦ w.1.1.1.1.1) :=
      ((pfst.comp pfst).comp pfst).comp bnd
    have hB1 : ComputableInPolyTime encStep encodeBinaryNat (fun w ↦ w.1.1.1.1.1 + 1) :=
      (hB_in.prodMk (pconst 1)).comp computableInPolyTime_binAdd
    have hW_in : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.1.1.1.2) :=
      ((pfst.comp pfst).comp pfst).comp Wf
    have hacc : ComputableInPolyTime encStep encodeBinaryNat (fun w ↦ decodeBits w.2) :=
      reencodeOutBin (psnd.comp computableInPolyTime_binNormalize)
    have hidxU : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hlU : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.2) := pfst.comp psnd
    have hiU : ComputableInPolyTime encStep unaryUnit (fun w ↦ (w.1.1.2 / k) * k + w.1.2) :=
      padd (pmul (pdiv hidxU (pconst k)) (pconst k)) hlU
    have hjU : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.2 * k + w.1.1.2 % k) :=
      padd (pmul hlU (pconst k)) (pmod hidxU (pconst k))
    have hs1_in : ComputableInPolyTime encStep (id : List Bool → List Bool)
        (fun w ↦ w.1.1.1.2.1) :=
      ((pfst.comp pfst).comp pfst).comp s1
    have hs2_in : ComputableInPolyTime encStep (id : List Bool → List Bool)
        (fun w ↦ w.1.1.1.2.2) :=
      ((pfst.comp pfst).comp pfst).comp s2
    have hxB : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ matCellRead w.1.1.1.1.2 w.1.1.1.2.1 ((w.1.1.2 / k) * k + w.1.2)) :=
      ((hW_in.prodMk hs1_in).prodMk hiU).comp computableInPolyTime_matCellRead
    have hyB : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ matCellRead w.1.1.1.1.2 w.1.1.1.2.2 (w.1.2 * k + w.1.1.2 % k)) :=
      ((hW_in.prodMk hs2_in).prodMk hjU).comp computableInPolyTime_matCellRead
    have hvalB : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ if isPlus then
            matCellRead w.1.1.1.1.2 w.1.1.1.2.1 ((w.1.1.2 / k) * k + w.1.2) +
              matCellRead w.1.1.1.1.2 w.1.1.1.2.2 (w.1.2 * k + w.1.1.2 % k)
          else
            matCellRead w.1.1.1.1.2 w.1.1.1.2.1 ((w.1.1.2 / k) * k + w.1.2) *
              matCellRead w.1.1.1.1.2 w.1.1.1.2.2 (w.1.2 * k + w.1.1.2 % k)) :=
      if hp : isPlus then
        (pbinAdd hxB hyB).of_eq fun _ ↦ by simp [hp]
      else
        (pbinMul hxB hyB).of_eq fun _ ↦ by simp [hp]
    have hnext : ComputableInPolyTime encStep encodeBinaryNat
        (fun w ↦ max (decodeBits w.2) (min (w.1.1.1.1.1 + 1) _)) :=
      pbinMax hacc (pbinMin hB1 hvalB)
    exact hBinRaw hnext
  have hinv : ∀ (q : (ℕ × ℕ) × (List Bool × List Bool)) (idx m : ℕ),
      iterUnary stepFn (fun _ ↦ []) (q, idx) m =
        encodeBinaryNat ((List.range m).foldl
          (fun acc l ↦
            let x := matCellRead q.1.2 q.2.1 ((idx / k) * k + l)
            let y := matCellRead q.1.2 q.2.2 (l * k + idx % k)
            let val := if isPlus then x + y else x * y
            max acc (min (q.1.1 + 1) val))
          0) := fun q idx m ↦ by
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ih =>
      rw [iterUnary_succ, ih]
      simp only [stepFn, decodeBits_encodeBinaryNat]
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hiter := ((pconst k).iterate_unary (pconst []) hstep
    (Polynomial.X + Polynomial.C 1) fun ⟨q, idx⟩ j _ ↦ by
      rw [hinv q idx j]
      have hfold_le : ∀ n : ℕ, (List.range n).foldl
          (fun acc l ↦
            let x := matCellRead q.1.2 q.2.1 ((idx / k) * k + l)
            let y := matCellRead q.1.2 q.2.2 (l * k + idx % k)
            let val := if isPlus then x + y else x * y
            max acc (min (q.1.1 + 1) val)) 0 ≤ q.1.1 + 1 := fun n ↦ by
        clear hstep hinv
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact max_le ihn (min_le_left _ _)
      have hblen : (encodeBinaryNat ((List.range j).foldl (fun acc l ↦
          let x := matCellRead q.1.2 q.2.1 ((idx / k) * k + l)
          let y := matCellRead q.1.2 q.2.2 (l * k + idx % k)
          let val := if isPlus then x + y else x * y
          max acc (min (q.1.1 + 1) val)) 0)).length ≤
          (encodeBinaryNat (q.1.1 + 1)).length := by
        rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinaryNat_eq_size2Nat]
        exact size2Nat_mono (hfold_le j)
      have hle_b : (encodeBinaryNat q.1.1).length ≤ (enc q).length := by
        dsimp only [enc]
        rw [length_encodeProdList, length_encodeProdList]
        omega
      have hsucc : (encodeBinaryNat (q.1.1 + 1)).length ≤ (encodeBinaryNat q.1.1).length + 1 := by
        rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinaryNat_eq_size2Nat]
        by_cases hq : q.1.1 = 0
        · simp [hq]
        · rw [size2Nat_of_pos (Nat.pos_of_ne_zero hq), size2Nat_of_pos (Nat.succ_pos _)]
          have h1 : q.1.1 + 1 ≤ q.1.1 * 2 := by omega
          have hlog : Nat.log 2 (q.1.1 + 1) ≤ Nat.log 2 (q.1.1 * 2) := Nat.log_mono_right h1
          rw [Nat.log_mul_base (by decide) hq] at hlog
          change Nat.log 2 (q.1.1 + 1) + 1 ≤ Nat.log 2 q.1.1 + 1 + 1
          omega
      have hlen_enc : (enc q).length ≤ (encIdx (q, idx)).length :=
        (Nat.le_add_right (enc q).length (unaryUnit idx).length).trans_eq
          (length_encodeProdList (ea := enc) (eb := unaryUnit) (q, idx)).symm
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact hblen.trans (hsucc.trans (by omega)))
  have hentry : ComputableInPolyTime encIdx encodeBinaryNat
      (fun p : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ ↦
        (List.range k).foldl
          (fun acc l ↦
            let x := matCellRead p.1.1.2 p.1.2.1 ((p.2 / k) * k + l)
            let y := matCellRead p.1.1.2 p.1.2.2 (l * k + p.2 % k)
            let val := if isPlus then x + y else x * y
            max acc (min (p.1.1.1 + 1) val))
          0) :=
    reencodeOutBin (hiter.of_eq fun ⟨q, idx⟩ ↦ hinv q idx k)
  exact computableInPolyTime_buildMatBitsPack (k ^ 2) Wf hentry


/-! ### Clamped Binary Matrix Repeated Squaring over Fixed-Width Bit Matrices -/

/-- Bit-packed clamped tropical matrix repeated squaring on `W`-bit cell blocks. -/
def clampedPowBits (isPlus : Bool) (k B W : ℕ) (matW : List Bool) (x : ℕ) : List Bool :=
  let bits := (encodeBinaryNat x).reverse
  let init := matW
  bits.tail.foldl
    (fun acc b ↦
      let sq := clampedMatMulBits isPlus k B W acc acc
      if b then clampedMatMulBits isPlus k B W sq matW else sq)
    init

private lemma foldl_clampedPowBits_maxPlus {k : ℕ} [NeZero k] (B W : ℕ) (matW : MaxPlusMat k)
    (hB1 : (encodeBinaryNat (B + 1)).length ≤ W) :
    ∀ (bs : List Bool) (e : ℕ) (_he : 1 ≤ e),
      bs.foldl
        (fun acc b ↦
          let sq := clampedMatMulBits true k B W acc acc
          if b then clampedMatMulBits true k B W sq (rowMajorList (clampMaxPlus B matW) |>
            matBitsPack W) else sq)
        (matBitsPack W (rowMajorList (clampMaxPlus B (powMaxPlus matW e)))) =
      matBitsPack W (rowMajorList (clampMaxPlus B (powMaxPlus matW
        (bs.foldl (fun n b ↦ 2 * n + if b then 1 else 0) e)))) := by
  have hlenW : (rowMajorList (clampMaxPlus B matW)).length = k ^ 2 := length_rowMajorList _
  have hlen_le : ∀ A : MaxPlusMat k,
      ∀ x ∈ rowMajorList (clampMaxPlus B A), (encodeBinaryNat x).length ≤ W := by
    intro A x hx
    have hleB : x ≤ B + 1 := by
      have : ∀ (l : List (Fin k)),
          ∀ y ∈ l.flatMap (fun i ↦ (List.finRange k).map fun j ↦ clampMaxPlus B A i j),
            y ≤ B + 1 := by
        intro l y hy
        simp only [List.mem_flatMap, List.mem_map] at hy
        rcases hy with ⟨i, _, j, _, rfl⟩
        exact min_le_left _ _
      exact this (List.finRange k) x hx
    rw [length_encodeBinaryNat_eq_size2Nat]
    exact (size2Nat_mono hleB).trans (by rwa [← length_encodeBinaryNat_eq_size2Nat])
  have hW_mem : ∀ x ∈ rowMajorList (clampMaxPlus B matW), (encodeBinaryNat x).length ≤ W :=
    hlen_le matW
  have hkpos : 0 < k := NeZero.pos k
  intro bs
  induction bs with
  | nil => intro e _he; simp
  | cons b bs ih =>
    intro e he
    simp only [List.foldl_cons]
    have hpow_len : (rowMajorList (clampMaxPlus B (powMaxPlus matW e))).length = k ^ 2 :=
      length_rowMajorList _
    have hpow_mem : ∀ x ∈ rowMajorList (clampMaxPlus B (powMaxPlus matW e)),
        (encodeBinaryNat x).length ≤ W := hlen_le (powMaxPlus matW e)
    have hsq : clampedMatMulBits true k B W
        (matBitsPack W (rowMajorList (clampMaxPlus B (powMaxPlus matW e))))
        (matBitsPack W (rowMajorList (clampMaxPlus B (powMaxPlus matW e)))) =
        matBitsPack W (rowMajorList (clampMaxPlus B (powMaxPlus matW (2 * e)))) := by
      rw [matBitsPack_clampedMatMulState _ _ hpow_mem hpow_mem hpow_len hpow_len hkpos,
        clampedStep_mulMaxPlus, show 2 * e = e + e by omega, powMaxPlus_add matW he he]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hsq]
      exact ih (2 * e) (by omega)
    · simp only [↓reduceIte]
      have h2e_len : (rowMajorList (clampMaxPlus B (powMaxPlus matW (2 * e)))).length = k ^ 2 :=
        length_rowMajorList _
      have h2e_mem : ∀ x ∈ rowMajorList (clampMaxPlus B (powMaxPlus matW (2 * e))),
          (encodeBinaryNat x).length ≤ W := hlen_le (powMaxPlus matW (2 * e))
      rw [hsq, matBitsPack_clampedMatMulState _ _ h2e_mem hW_mem h2e_len hlenW hkpos,
        clampedStep_mulMaxPlus, ← powMaxPlus_succ matW (by omega : 1 ≤ 2 * e)]
      exact ih (2 * e + 1) (by omega)

private lemma decodeBits_reverse_foldl (bs : List Bool) (n : ℕ) :
    bs.reverse.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) n =
      decodeBits bs + 2 ^ bs.length * n := by
  induction bs generalizing n with
  | nil => simp
  | cons b bs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_cons, decodeBits_cons]
    rw [ih n]
    cases b <;> ring

private lemma encodeBinaryNat_reverse_tail_foldl {x : ℕ} (hx : 1 ≤ x) :
    (encodeBinaryNat x).reverse.tail.foldl (fun acc b ↦ 2 * acc + if b then 1 else 0) 1 = x := by
  have hx0 : x ≠ 0 := by omega
  have hbits : encodeBinaryNat x ≠ [] := by
    intro h
    have := congrArg decodeBits h
    rw [decodeBits_encodeBinaryNat, decodeBits_nil] at this
    omega
  have hrev_ne : (encodeBinaryNat x).reverse ≠ [] := by simp [hbits]
  have hlast_true : (encodeBinaryNat x).getLast hbits = true := by
    have hgetD_last : (encodeBinaryNat x).getD ((encodeBinaryNat x).length - 1) false = true := by
      have hlen_pos : 0 < (encodeBinaryNat x).length := List.length_pos_of_ne_nil hbits
      have h1 : 2 ^ ((encodeBinaryNat x).length - 1) ≤ x :=
        two_pow_pred_le_of_encodeBinaryNat hx0
      by_contra hfalse
      have hbf : (encodeBinaryNat x).getD ((encodeBinaryNat x).length - 1) false = false := by
        cases h : (encodeBinaryNat x).getD ((encodeBinaryNat x).length - 1) false <;> simp_all
      have hsum_lt : decodeBits (encodeBinaryNat x) < 2 ^ ((encodeBinaryNat x).length - 1) := by
        rw [decodeBits_eq_sum_pow,
          show (encodeBinaryNat x).length = ((encodeBinaryNat x).length - 1) + 1 by omega,
          Finset.sum_range_succ, hbf]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hbound : ∀ m, (∑ j ∈ Finset.range m,
            if (encodeBinaryNat x).getD j false then 2 ^ j else 0) < 2 ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ']; split_ifs <;> omega
        exact hbound _
      rw [decodeBits_encodeBinaryNat] at hsum_lt
      omega
    have hlen_pos : 0 < (encodeBinaryNat x).length := List.length_pos_of_ne_nil hbits
    rw [List.getLast_eq_getElem, ← List.getD_eq_getElem _ false (by omega)]
    exact hgetD_last
  have hhead : (encodeBinaryNat x).reverse = true :: (encodeBinaryNat x).reverse.tail := by
    cases hr : (encodeBinaryNat x).reverse with
    | nil => exact absurd hr hrev_ne
    | cons hd tl =>
      have hhd : hd = true := by
        have h1 : (encodeBinaryNat x).reverse.head? = some hd := by rw [hr]; rfl
        rw [List.head?_reverse, List.getLast?_eq_some_getLast hbits] at h1
        injection h1 with h2
        exact h2.symm.trans hlast_true
      rw [hhd]; rfl
  have hfold := decodeBits_reverse_foldl (encodeBinaryNat x) 0
  rw [decodeBits_encodeBinaryNat, Nat.mul_zero, Nat.add_zero] at hfold
  conv_lhs at hfold => rw [hhead, List.foldl_cons]
  simpa using hfold

lemma clampedPowBits_maxPlus_spec {k : ℕ} [NeZero k] (B W : ℕ) (Wmat : MaxPlusMat k)
    (hB1 : (encodeBinaryNat (B + 1)).length ≤ W) {x : ℕ} (hx : 1 ≤ x) :
    clampedPowBits true k B W (matBitsPack W (rowMajorList (clampMaxPlus B Wmat))) x =
      matBitsPack W (rowMajorList (clampMaxPlus B (powMaxPlus Wmat x))) := by
  have hpow := encodeBinaryNat_reverse_tail_foldl hx
  dsimp only [clampedPowBits]
  have hfold := foldl_clampedPowBits_maxPlus B W Wmat
    hB1 (encodeBinaryNat x).reverse.tail 1 le_rfl
  rw [powMaxPlus_one] at hfold
  simpa using hfold.trans (by rw [hpow])

private lemma foldl_clampedPowBits_maxTimes {k : ℕ} [NeZero k] (B W : ℕ) (matW : MaxTimesMat k)
    (hB1 : (encodeBinaryNat (B + 1)).length ≤ W) :
    ∀ (bs : List Bool) (e : ℕ) (_he : 1 ≤ e),
      bs.foldl
        (fun acc b ↦
          let sq := clampedMatMulBits false k B W acc acc
          if b then clampedMatMulBits false k B W sq
            (matBitsPack W (rowMajorList (clampMaxTimes B matW))) else sq)
        (matBitsPack W (rowMajorList (clampMaxTimes B (powMaxTimes matW e)))) =
      matBitsPack W (rowMajorList (clampMaxTimes B (powMaxTimes matW
        (bs.foldl (fun n b ↦ 2 * n + if b then 1 else 0) e)))) := by
  have hlenW : (rowMajorList (clampMaxTimes B matW)).length = k ^ 2 := length_rowMajorList _
  have hlen_le : ∀ A : MaxTimesMat k,
      ∀ x ∈ rowMajorList (clampMaxTimes B A), (encodeBinaryNat x).length ≤ W := by
    intro A x hx
    have hleB : x ≤ B + 1 := by
      have : ∀ (l : List (Fin k)),
          ∀ y ∈ l.flatMap (fun i ↦ (List.finRange k).map fun j ↦ clampMaxTimes B A i j),
            y ≤ B + 1 := by
        intro l y hy
        simp only [List.mem_flatMap, List.mem_map] at hy
        rcases hy with ⟨i, _, j, _, rfl⟩
        exact min_le_left _ _
      exact this (List.finRange k) x hx
    rw [length_encodeBinaryNat_eq_size2Nat]
    exact (size2Nat_mono hleB).trans (by rwa [← length_encodeBinaryNat_eq_size2Nat])
  have hW_mem : ∀ x ∈ rowMajorList (clampMaxTimes B matW), (encodeBinaryNat x).length ≤ W :=
    hlen_le matW
  have hkpos : 0 < k := NeZero.pos k
  intro bs
  induction bs with
  | nil => intro e _he; simp
  | cons b bs ih =>
    intro e he
    simp only [List.foldl_cons]
    have hpow_len : (rowMajorList (clampMaxTimes B (powMaxTimes matW e))).length = k ^ 2 :=
      length_rowMajorList _
    have hpow_mem : ∀ x ∈ rowMajorList (clampMaxTimes B (powMaxTimes matW e)),
        (encodeBinaryNat x).length ≤ W := hlen_le (powMaxTimes matW e)
    have hsq : clampedMatMulBits false k B W
        (matBitsPack W (rowMajorList (clampMaxTimes B (powMaxTimes matW e))))
        (matBitsPack W (rowMajorList (clampMaxTimes B (powMaxTimes matW e)))) =
        matBitsPack W (rowMajorList (clampMaxTimes B (powMaxTimes matW (2 * e)))) := by
      rw [matBitsPack_clampedMatMulState _ _ hpow_mem hpow_mem hpow_len hpow_len hkpos,
        clampedStep_maxTimes, ← clampMaxTimes_mulMaxTimes,
        show 2 * e = e + e by omega, powMaxTimes_add matW he he]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hsq]
      exact ih (2 * e) (by omega)
    · simp only [↓reduceIte]
      have h2e_len : (rowMajorList (clampMaxTimes B (powMaxTimes matW (2 * e)))).length = k ^ 2 :=
        length_rowMajorList _
      have h2e_mem : ∀ x ∈ rowMajorList (clampMaxTimes B (powMaxTimes matW (2 * e))),
          (encodeBinaryNat x).length ≤ W := hlen_le (powMaxTimes matW (2 * e))
      rw [hsq, matBitsPack_clampedMatMulState _ _ h2e_mem hW_mem h2e_len hlenW hkpos,
        clampedStep_maxTimes, ← clampMaxTimes_mulMaxTimes,
        ← powMaxTimes_succ matW (by omega : 1 ≤ 2 * e)]
      exact ih (2 * e + 1) (by omega)

lemma clampedPowBits_maxTimes_spec {k : ℕ} [NeZero k] (B W : ℕ) (Wmat : MaxTimesMat k)
    (hB1 : (encodeBinaryNat (B + 1)).length ≤ W) {x : ℕ} (hx : 1 ≤ x) :
    clampedPowBits false k B W (matBitsPack W (rowMajorList (clampMaxTimes B Wmat))) x =
      matBitsPack W (rowMajorList (clampMaxTimes B (powMaxTimes Wmat x))) := by
  have hpow := encodeBinaryNat_reverse_tail_foldl hx
  dsimp only [clampedPowBits]
  have hfold := foldl_clampedPowBits_maxTimes B W Wmat hB1 (encodeBinaryNat x).reverse.tail 1 le_rfl
  rw [powMaxTimes_one] at hfold
  simpa using hfold.trans (by rw [hpow])

lemma computableInPolyTime_clampedPowBits (isPlus : Bool) (k : ℕ) :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList encodeBinaryNat unaryUnit) (id : List Bool → List Bool))
        encodeBinaryNat)
      (id : List Bool → List Bool)
      (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦ clampedPowBits isPlus k q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList encodeBinaryNat unaryUnit) (id : List Bool → List Bool))
    encodeBinaryNat
  let hB : ComputableInPolyTime enc encodeBinaryNat (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  let hW : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  let hmatW : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  let hxRaw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat q.2) :=
    hBinRaw psnd
  let hrev : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ (encodeBinaryNat q.2).reverse) :=
    hxRaw.comp computableInPolyTime_list_reverse
  let htail : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ (encodeBinaryNat q.2).reverse.tail) :=
    hrev.comp computableInPolyTime_list_tail
  let hlenTail : ComputableInPolyTime enc unaryUnit
      (fun q ↦ (encodeBinaryNat q.2).reverse.tail.length) :=
    htail.comp (computableInPolyTime_length id)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let stepFn : ((((ℕ × ℕ) × List Bool) × ℕ) × ℕ) × List Bool → List Bool := fun w ↦
    let B := w.1.1.1.1.1
    let W := w.1.1.1.1.2
    let matW := w.1.1.1.2
    let bitsTail := (encodeBinaryNat w.1.1.2).reverse.tail
    let b := bitsTail.getD w.1.2 false
    let sq := clampedMatMulBits isPlus k B W w.2 w.2
    if b then clampedMatMulBits isPlus k B W sq matW else sq
  have hB_s : ComputableInPolyTime encStep encodeBinaryNat (fun w ↦ w.1.1.1.1.1) :=
    (pfst.comp pfst).comp hB
  have hW_s : ComputableInPolyTime encStep unaryUnit (fun w ↦ w.1.1.1.1.2) :=
    (pfst.comp pfst).comp hW
  have hmatW_s : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun w ↦ w.1.1.1.2) :=
    (pfst.comp pfst).comp hmatW
  have hb_s : ComputableInPolyTime encStep encodeBool
      (fun w ↦ (encodeBinaryNat w.1.1.2).reverse.tail.getD w.1.2 false) :=
    pgetD ((pfst.comp pfst).comp htail) (pfst.comp psnd)
  have hsq : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun w ↦ clampedMatMulBits isPlus k w.1.1.1.1.1 w.1.1.1.1.2 w.2 w.2) :=
    ((hB_s.prodMk hW_s).prodMk (psnd.prodMk psnd)).comp
      (computableInPolyTime_clampedMatMulBits isPlus k)
  have hmul : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun w ↦ clampedMatMulBits isPlus k w.1.1.1.1.1 w.1.1.1.1.2
        (clampedMatMulBits isPlus k w.1.1.1.1.1 w.1.1.1.1.2 w.2 w.2) w.1.1.1.2) :=
    ((hB_s.prodMk hW_s).prodMk (hsq.prodMk hmatW_s)).comp
      (computableInPolyTime_clampedMatMulBits isPlus k)
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) stepFn :=
    ComputableInPolyTime.ite hb_s hmul hsq
  have hinv : ∀ (q : ((ℕ × ℕ) × List Bool) × ℕ) (m : ℕ),
      m ≤ (encodeBinaryNat q.2).reverse.tail.length →
      iterUnary stepFn (fun q ↦ q.1.2) q m =
        ((encodeBinaryNat q.2).reverse.tail.take m).foldl
          (fun acc b ↦
            let sq := clampedMatMulBits isPlus k q.1.1.1 q.1.1.2 acc acc
            if b then clampedMatMulBits isPlus k q.1.1.1 q.1.1.2 sq q.1.2 else sq)
          q.1.2 := by
    intro q m hm
    induction m with
    | zero => simp [iterUnary_zero]
    | succ m ih =>
      rw [iterUnary_succ, ih (by omega), List.take_succ_eq_append_getElem (by omega),
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [stepFn]
      rw [List.getD_eq_getElem _ false (by omega)]
  have hiter := hlenTail.iterate_unary hmatW hstep
    (Polynomial.C (k ^ 2) * Polynomial.X + Polynomial.X)
    fun q j hj ↦ by
      rw [hinv q j hj]
      have hlen_fold : ∀ (bs : List Bool) (init : List Bool),
          init.length ≤ k ^ 2 * q.1.1.2 + q.1.2.length →
          (bs.foldl
            (fun acc b ↦
              let sq := clampedMatMulBits isPlus k q.1.1.1 q.1.1.2 acc acc
              if b then clampedMatMulBits isPlus k q.1.1.1 q.1.1.2 sq q.1.2 else sq)
            init).length ≤ k ^ 2 * q.1.1.2 + q.1.2.length := by
        intro bs
        induction bs with
        | nil => intro init hi; exact hi
        | cons b bs ihb =>
          intro init hi
          simp only [List.foldl_cons]
          apply ihb
          cases b <;> simp [clampedMatMulBits_length]
      have hle_W : q.1.1.2 ≤ (enc q).length := by
        dsimp only [enc]
        rw [length_encodeProdList, length_encodeProdList, length_encodeProdList, length_unaryUnit]
        omega
      have hle_matW : q.1.2.length ≤ (enc q).length := by
        dsimp only [enc]
        rw [length_encodeProdList, length_encodeProdList, id_eq]
        omega
      have h1 := hlen_fold ((encodeBinaryNat q.2).reverse.tail.take j) q.1.2 (by omega)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact h1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hle_W) hle_matW)
  refine hiter.of_eq fun q ↦ ?_
  rw [hinv q _ le_rfl, List.take_length]
  rfl


/-! ### Extracting Matrices from `encodeBinMaxPlusInst` & `encodeBinMaxTimesInst` -/

/-- Extracts the LSB-first bit list of the `r`-th row-major entry of the `m`-th matrix in a
`TropBinSym` stream. -/
def nthMatEntryBits : List TropBinSym → ℕ → ℕ → List Bool
  | [], _, _ => []
  | .matSep :: _, 0, _ => []
  | .matSep :: s, m + 1, r => nthMatEntryBits s m r
  | .entrySep :: _, 0, 0 => []
  | .entrySep :: s, 0, r + 1 => nthMatEntryBits s 0 r
  | .entrySep :: s, m + 1, r => nthMatEntryBits s (m + 1) r
  | .bit0 :: s, 0, 0 => false :: nthMatEntryBits s 0 0
  | .bit1 :: s, 0, 0 => true :: nthMatEntryBits s 0 0
  | _ :: s, m, r => nthMatEntryBits s m r

private def matIdxBin (s : List TropBinSym) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ decide (s[q]? = some .matSep)).length

private def entryIdxBin (s : List TropBinSym) (m p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦
    decide (s[q]? = some .entrySep) && decide (matIdxBin s q = m)).length

private def extractMatEntryBits (s : List TropBinSym) (m r : ℕ) : List Bool :=
  (List.range s.length).flatMap fun p ↦
    if decide (matIdxBin s p = m) && decide (entryIdxBin s m p = r) &&
        decide (s[p]? = some .bit0 ∨ s[p]? = some .bit1) then
      [decide (s[p]? = some .bit1)]
    else []

private lemma extractMatEntryBits_eq_nthMatEntryBits (s : List TropBinSym) (m r : ℕ) :
    extractMatEntryBits s m r = nthMatEntryBits s m r := by
  induction s generalizing m r with
  | nil => simp [extractMatEntryBits, nthMatEntryBits]
  | cons c s ih =>
    have hidxM : ∀ p,
        matIdxBin (c :: s) (p + 1) = (if c = .matSep then 1 else 0) + matIdxBin s p := by
      intro p; rw [matIdxBin, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      by_cases hc : c = .matSep <;> simp [hc, matIdxBin, Function.comp_def, Nat.add_comm]
    have hidxE_0 : ∀ p, c ≠ .matSep →
        entryIdxBin (c :: s) 0 (p + 1) = (if c = .entrySep then 1 else 0) + entryIdxBin s 0 p := by
      intro p hc
      rw [entryIdxBin, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have hm0 : matIdxBin (c :: s) 0 = 0 := rfl
      have hcongr : ((List.range p).filter ((fun q ↦
          decide ((c :: s)[q]? = some .entrySep) && decide (matIdxBin (c :: s) q = 0)) ∘
            Nat.succ)) =
          (List.range p).filter (fun q ↦
            decide (s[q]? = some .entrySep) && decide (matIdxBin s q = 0)) := by
        refine List.filter_congr fun q _ ↦ ?_
        simp only [Function.comp_apply, List.getElem?_cons_succ]
        rw [hidxM q, ite_eq_right hc, Nat.zero_add]
      by_cases he : c = .entrySep
      · subst he; simp [hm0, hcongr, entryIdxBin, Nat.add_comm]
      · simp [hm0, he, hcongr, entryIdxBin]
    have hidxE_succ : ∀ p m', c ≠ .matSep →
        entryIdxBin (c :: s) (m' + 1) (p + 1) = entryIdxBin s (m' + 1) p := by
      intro p m' hc
      rw [entryIdxBin, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have hm0 : matIdxBin (c :: s) 0 = 0 := rfl
      have hcongr : ((List.range p).filter ((fun q ↦
          decide ((c :: s)[q]? = some .entrySep) &&
            decide (matIdxBin (c :: s) q = m' + 1)) ∘ Nat.succ)) =
          (List.range p).filter (fun q ↦
            decide (s[q]? = some .entrySep) && decide (matIdxBin s q = m' + 1)) := by
        refine List.filter_congr fun q _ ↦ ?_
        simp only [Function.comp_apply, List.getElem?_cons_succ]
        rw [hidxM q, ite_eq_right hc, Nat.zero_add]
      simp [hm0, hcongr, entryIdxBin]
    have hidxM_mat : ∀ p, matIdxBin (.matSep :: s) (p + 1) = 1 + matIdxBin s p := by
      intro p; rw [matIdxBin, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp [matIdxBin, Function.comp_def]; omega
    have hidxE_mat : ∀ p m',
        entryIdxBin (.matSep :: s) (m' + 1) (p + 1) = entryIdxBin s m' p := by
      intro p m'
      rw [entryIdxBin, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have hm0 : matIdxBin (.matSep :: s) 0 = 0 := rfl
      have hcongr : ((List.range p).filter ((fun q ↦
          decide ((.matSep :: s)[q]? = some .entrySep) &&
            decide (matIdxBin (.matSep :: s) q = m' + 1)) ∘ Nat.succ)) =
          (List.range p).filter (fun q ↦
            decide (s[q]? = some .entrySep) && decide (matIdxBin s q = m')) := by
        refine List.filter_congr fun q _ ↦ ?_
        simp only [Function.comp_apply, List.getElem?_cons_succ]
        change (decide (s[q]? = some .entrySep) &&
          decide (matIdxBin (.matSep :: s) (q + 1) = m' + 1)) = _
        rw [hidxM_mat q]
        congr 1; simp only [decide_eq_decide]; omega
      rw [hcongr]; simp [hm0, entryIdxBin]
    rw [extractMatEntryBits, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    have h0m : matIdxBin (c :: s) 0 = 0 := rfl
    have h0e : ∀ m', entryIdxBin (c :: s) m' 0 = 0 := fun _ ↦ rfl
    cases c with
    | bit0 =>
      have hc1 : TropBinSym.bit0 ≠ .matSep := by decide
      have hc2 : TropBinSym.bit0 ≠ .entrySep := by decide
      cases m with
      | zero =>
        cases r with
        | zero =>
          simp only [h0m, h0e 0, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq,
            or_false, decide_true, Bool.and_self, ↓reduceIte, decide_false, List.singleton_append,
            nthMatEntryBits]
          congr 1; rw [← ih 0 0, extractMatEntryBits]
          exact List.flatMap_congr fun p _ ↦ by
            simp [hidxM p, hidxE_0 p hc1, hc1, hc2]
        | succ r' =>
          simp only [h0m, h0e 0, Nat.zero_ne_add_one, decide_false, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, nthMatEntryBits,
            ← ih 0 (r' + 1), extractMatEntryBits]
          exact List.flatMap_congr fun p _ ↦ by
            simp [hidxM p, hidxE_0 p hc1, hc1, hc2]
      | succ m' =>
        simp only [h0m, Nat.zero_ne_add_one, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.nil_append, nthMatEntryBits, ← ih (m' + 1) r, extractMatEntryBits]
        exact List.flatMap_congr fun p _ ↦ by
          simp [hidxM p, hidxE_succ p m' hc1, hc1]
    | bit1 =>
      have hc1 : TropBinSym.bit1 ≠ .matSep := by decide
      have hc2 : TropBinSym.bit1 ≠ .entrySep := by decide
      cases m with
      | zero =>
        cases r with
        | zero =>
          simp only [h0m, h0e 0, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq,
            false_or, decide_true, Bool.and_self, ↓reduceIte, List.singleton_append,
            nthMatEntryBits]
          congr 1; rw [← ih 0 0, extractMatEntryBits]
          exact List.flatMap_congr fun p _ ↦ by
            simp [hidxM p, hidxE_0 p hc1, hc1, hc2]
        | succ r' =>
          simp only [h0m, h0e 0, Nat.zero_ne_add_one, decide_false, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, nthMatEntryBits,
            ← ih 0 (r' + 1), extractMatEntryBits]
          exact List.flatMap_congr fun p _ ↦ by
            simp [hidxM p, hidxE_0 p hc1, hc1, hc2]
      | succ m' =>
        simp only [h0m, Nat.zero_ne_add_one, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.nil_append, nthMatEntryBits, ← ih (m' + 1) r, extractMatEntryBits]
        exact List.flatMap_congr fun p _ ↦ by
          simp [hidxM p, hidxE_succ p m' hc1, hc1]
    | entrySep =>
      have hc1 : TropBinSym.entrySep ≠ .matSep := by decide
      simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_self, decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      cases m with
      | zero =>
        cases r with
        | zero =>
          rw [nthMatEntryBits, List.flatMap_eq_nil_iff]
          intro p _
          simp [hidxM p, hidxE_0 p hc1, hc1]
        | succ r' =>
          rw [nthMatEntryBits, ← ih 0 r', extractMatEntryBits]
          refine List.flatMap_congr fun p _ ↦ ?_
          have he : decide (entryIdxBin (.entrySep :: s) 0 (p + 1) = r' + 1) =
              decide (entryIdxBin s 0 p = r') := by
            rw [hidxE_0 p hc1]; simp only [↓reduceIte, decide_eq_decide]; omega
          simp [hidxM p, hc1, he]
      | succ m' =>
        rw [nthMatEntryBits, ← ih (m' + 1) r, extractMatEntryBits]
        exact List.flatMap_congr fun p _ ↦ by
          simp [hidxM p, hidxE_succ p m' hc1, hc1]
    | matSep =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_self, decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      cases m with
      | zero =>
        rw [nthMatEntryBits, List.flatMap_eq_nil_iff]
        intro p _
        simp [hidxM p]
      | succ m' =>
        rw [nthMatEntryBits, ← ih m' r, extractMatEntryBits]
        refine List.flatMap_congr fun p _ ↦ ?_
        have hm_eq : decide (matIdxBin (.matSep :: s) (p + 1) = m' + 1) =
            decide (matIdxBin s p = m') := by
          rw [hidxM p]; simp only [↓reduceIte, decide_eq_decide]; omega
        simp [hm_eq, hidxE_mat p m']


private lemma nthMatEntryBits_encodeBinNatSym_append (a : ℕ) :
    nthMatEntryBits (encodeBinNatSym a) 0 0 = encodeBinaryNat a ∧
      (∀ r, nthMatEntryBits (encodeBinNatSym a) 0 (r + 1) = []) ∧
      (∀ m r, nthMatEntryBits (encodeBinNatSym a) (m + 1) r = []) ∧
      (∀ rest, nthMatEntryBits (encodeBinNatSym a ++ .entrySep :: rest) 0 0 =
        encodeBinaryNat a) ∧
      (∀ rest r, nthMatEntryBits (encodeBinNatSym a ++ .entrySep :: rest) 0 (r + 1) =
        nthMatEntryBits rest 0 r) ∧
      (∀ rest m r, nthMatEntryBits (encodeBinNatSym a ++ .entrySep :: rest) (m + 1) r =
        nthMatEntryBits rest (m + 1) r) ∧
      (∀ rest, nthMatEntryBits (encodeBinNatSym a ++ .matSep :: rest) 0 0 =
        encodeBinaryNat a) ∧
      (∀ rest r, nthMatEntryBits (encodeBinNatSym a ++ .matSep :: rest) 0 (r + 1) = []) ∧
      (∀ rest m r, nthMatEntryBits (encodeBinNatSym a ++ .matSep :: rest) (m + 1) r =
        nthMatEntryBits rest m r) := by
  have hdef : encodeBinNatSym a =
      (encodeBinaryNat a).map fun b ↦ if b then TropBinSym.bit1 else .bit0 := by
    rw [encodeBinNatSym_def]
  rw [hdef]
  induction encodeBinaryNat a with
  | nil => exact ⟨rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | cons b bs ih =>
    refine ⟨?_, fun r ↦ ?_, fun m r ↦ ?_, fun rest ↦ ?_, fun rest r ↦ ?_, fun rest m r ↦ ?_,
        fun rest ↦ ?_, fun rest r ↦ ?_, fun rest m r ↦ ?_⟩ <;>
      cases b <;> simp [nthMatEntryBits, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1,
        ih.2.2.2.2.2.1, ih.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.1, ih.2.2.2.2.2.2.2.2]

private lemma joinSep_singleton_eq' {α : Type*} (sep : α) (b : List α) :
    joinSep sep [b] = b := rfl

private lemma nthMatEntryBits_joinSep_entrySep (nums : List ℕ) (last r : ℕ) :
    nthMatEntryBits (joinSep .entrySep ((nums ++ [last]).map encodeBinNatSym)) 0 r =
      encodeBinaryNat ((nums ++ [last]).getD r 0) ∧
      ∀ m, nthMatEntryBits (joinSep .entrySep ((nums ++ [last]).map encodeBinNatSym)) (m + 1) r =
        [] := by
  induction nums generalizing r with
  | nil =>
    rw [List.nil_append, List.map_singleton, joinSep_singleton_eq']
    refine ⟨?_, fun m ↦ (nthMatEntryBits_encodeBinNatSym_append last).2.2.1 m r⟩
    cases r with
    | zero => simpa using (nthMatEntryBits_encodeBinNatSym_append last).1
    | succ r' => simpa using (nthMatEntryBits_encodeBinNatSym_append last).2.1 r'
  | cons a nums ih =>
    have hjoin : joinSep .entrySep (((a :: nums) ++ [last]).map encodeBinNatSym) =
        encodeBinNatSym a ++ .entrySep ::
          joinSep .entrySep ((nums ++ [last]).map encodeBinNatSym) := by
      rw [List.cons_append, List.map_cons]
      generalize hm : (nums ++ [last]).map encodeBinNatSym = ms
      cases ms with
      | nil => exfalso; have := congrArg List.length hm; simp at this
      | cons _ _ => rfl
    rw [hjoin]
    refine ⟨?_, fun m ↦ ?_⟩
    · cases r with
      | zero => simpa using (nthMatEntryBits_encodeBinNatSym_append a).2.2.2.1 _
      | succ r' =>
        rw [(nthMatEntryBits_encodeBinNatSym_append a).2.2.2.2.1, (ih r').1]
        simp
    · rw [(nthMatEntryBits_encodeBinNatSym_append a).2.2.2.2.2.1, (ih r).2 m]

private lemma nthMatEntryBits_joinSep_entrySep_append_matSep (nums : List ℕ) (last : ℕ)
    (rest : List TropBinSym) (r : ℕ) :
    nthMatEntryBits
        (joinSep .entrySep ((nums ++ [last]).map encodeBinNatSym) ++ .matSep :: rest) 0 r =
      encodeBinaryNat ((nums ++ [last]).getD r 0) ∧
      ∀ m, nthMatEntryBits
          (joinSep .entrySep ((nums ++ [last]).map encodeBinNatSym) ++ .matSep :: rest)
          (m + 1) r =
        nthMatEntryBits rest m r := by
  induction nums generalizing r with
  | nil =>
    rw [List.nil_append, List.map_singleton, joinSep_singleton_eq']
    refine ⟨?_, fun m ↦ (nthMatEntryBits_encodeBinNatSym_append last).2.2.2.2.2.2.2.2 rest m r⟩
    cases r with
    | zero => simpa using (nthMatEntryBits_encodeBinNatSym_append last).2.2.2.2.2.2.1 rest
    | succ r' => simpa using (nthMatEntryBits_encodeBinNatSym_append last).2.2.2.2.2.2.2.1 rest r'
  | cons a nums ih =>
    have hjoin : joinSep .entrySep (((a :: nums) ++ [last]).map encodeBinNatSym) =
        encodeBinNatSym a ++ .entrySep ::
          joinSep .entrySep ((nums ++ [last]).map encodeBinNatSym) := by
      rw [List.cons_append, List.map_cons]
      generalize hm : (nums ++ [last]).map encodeBinNatSym = ms
      cases ms with
      | nil => exfalso; have := congrArg List.length hm; simp at this
      | cons _ _ => rfl
    rw [hjoin, List.append_assoc, List.cons_append]
    refine ⟨?_, fun m ↦ ?_⟩
    · cases r with
      | zero => simpa using (nthMatEntryBits_encodeBinNatSym_append a).2.2.2.1 _
      | succ r' =>
        rw [(nthMatEntryBits_encodeBinNatSym_append a).2.2.2.2.1, (ih r').1]
        simp
    · rw [(nthMatEntryBits_encodeBinNatSym_append a).2.2.2.2.2.1, (ih r).2 m]

private lemma matRowMajorList_ne_nil' {k : ℕ} [NeZero k] {α : Type*}
    (A : Matrix (Fin k) (Fin k) α) : rowMajorList A ≠ [] := by
  intro h
  have hlen := length_rowMajorList A
  rw [h, List.length_nil] at hlen
  have hk : 0 < k := NeZero.pos k
  nlinarith

private lemma encodeBinMatMaxPlus_eq_joinSep {k : ℕ} (A : MaxPlusMat k) :
    encodeBinMatMaxPlus A = joinSep .entrySep ((rowMajorList A).map encodeBinNatSym) := by
  rw [encodeBinMatMaxPlus_def, rowMajorList_eq_matRowMajorList]

private lemma encodeBinMaxPlusInst_eq_joinSep (k : ℕ) (I : TropInst (MaxPlusMat k)) :
    encodeBinMaxPlusInst k I =
      joinSep .matSep ((I.weights ++ [I.target]).map (encodeBinMatMaxPlus (k := k))) :=
  encodeBinMaxPlusInst_def k I

lemma nthMatEntryBits_encodeBinMaxPlusInst {k : ℕ} [NeZero k]
    (I : TropInst (MaxPlusMat k)) (m r : ℕ) :
    nthMatEntryBits (encodeBinMaxPlusInst k I) m r =
      encodeBinaryNat (if m ≤ I.weights.length then
        (rowMajorList ((I.weights ++ [I.target]).getD m I.target)).getD r 0
      else 0) := by
  have hrow_ne : ∀ A : MaxPlusMat k, ∃ hd tl, rowMajorList A = hd :: tl := fun A ↦ by
    cases hr : rowMajorList A with
    | nil => exact absurd hr (matRowMajorList_ne_nil' A)
    | cons hd tl => exact ⟨hd, tl, rfl⟩
  have hsplit : ∀ (A : MaxPlusMat k),
      ∃ nums last, rowMajorList A = nums ++ [last] := fun A ↦ by
    have hne := matRowMajorList_ne_nil' A
    refine ⟨(rowMajorList A).dropLast, (rowMajorList A).getLast hne, ?_⟩
    exact (List.dropLast_append_getLast hne).symm
  have hgen : ∀ (ws : List (MaxPlusMat k)) (C : MaxPlusMat k) (m r : ℕ),
      nthMatEntryBits (joinSep .matSep ((ws ++ [C]).map (encodeBinMatMaxPlus (k := k)))) m r =
        encodeBinaryNat (if m ≤ ws.length then
          (rowMajorList ((ws ++ [C]).getD m C)).getD r 0
        else 0) := by
    intro ws C
    induction ws with
    | nil =>
      intro m r
      rw [List.nil_append, List.map_singleton, joinSep_singleton_eq',
        encodeBinMatMaxPlus_eq_joinSep]
      obtain ⟨nums, last, hrow⟩ := hsplit C
      rw [hrow]
      have hspec := nthMatEntryBits_joinSep_entrySep nums last r
      cases m with
      | zero =>
        simp only [Nat.zero_le, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_singleton, Option.getD_some, hrow]
        exact hspec.1
      | succ m' =>
        rw [List.length_nil, ite_eq_right (Nat.not_succ_le_zero m'), encodeBinaryNat_zero]
        exact hspec.2 m'
    | cons W ws ih =>
      intro m r
      have hjoin : joinSep .matSep (((W :: ws) ++ [C]).map (encodeBinMatMaxPlus (k := k))) =
          encodeBinMatMaxPlus W ++ .matSep ::
            joinSep .matSep ((ws ++ [C]).map (encodeBinMatMaxPlus (k := k))) := by
        rw [List.cons_append, List.map_cons]
        generalize hm : (ws ++ [C]).map (encodeBinMatMaxPlus (k := k)) = ms
        cases ms with
        | nil => exfalso; have := congrArg List.length hm; simp at this
        | cons _ _ => rfl
      rw [hjoin, encodeBinMatMaxPlus_eq_joinSep]
      obtain ⟨nums, last, hrow⟩ := hsplit W
      rw [hrow]
      have hspec := nthMatEntryBits_joinSep_entrySep_append_matSep nums last
        (joinSep .matSep ((ws ++ [C]).map (encodeBinMatMaxPlus (k := k)))) r
      cases m with
      | zero =>
        simp only [Nat.zero_le, ↓reduceIte, List.cons_append, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some, hrow]
        exact hspec.1
      | succ m' =>
        rw [hspec.2 m', ih m' r]
        simp [List.length_cons]
  rw [encodeBinMaxPlusInst_eq_joinSep]
  exact hgen I.weights I.target m r

lemma computableInPolyTime_extractMatEntryBits :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List TropBinSym → List TropBinSym) unaryUnit)
        unaryUnit)
      (id : List Bool → List Bool)
      (fun q : (List TropBinSym × ℕ) × ℕ ↦ nthMatEntryBits q.1.1 q.1.2 q.2) := by
  let idS := (id : List TropBinSym → List TropBinSym)
  let enc := encodeProdList (encodeProdList idS unaryUnit) unaryUnit
  let encP := encodeProdList enc unaryUnit
  have hs : ComputableInPolyTime enc idS (fun q ↦ q.1.1) := pfst.comp pfst
  have hm : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hr : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) := psnd
  have hisMatSep := computableInPolyTime_map fun c : TropBinSym ↦ decide (c = .matSep)
  have hisEntrySep := computableInPolyTime_map fun c : TropBinSym ↦ decide (c = .entrySep)
  have hisBit := computableInPolyTime_map fun c : TropBinSym ↦ decide (c = .bit0 ∨ c = .bit1)
  have hisOne := computableInPolyTime_map fun c : TropBinSym ↦ decide (c = .bit1)
  let encSP := encodeProdList idS unaryUnit
  have hmatCnt : ComputableInPolyTime encSP unaryUnit
      (fun p : List TropBinSym × ℕ ↦ matIdxBin p.1 p.2) := by
    refine (psnd.count_lt
      (pgetD ((pfst (ea := encSP) (eb := unaryUnit)).comp (pfst.comp hisMatSep)) psnd)).of_eq
      fun ⟨s, p⟩ ↦ ?_
    rw [matIdxBin]
    congr 1
    refine List.filter_congr fun q _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s[q]? <;> simp
  let encSMP := encodeProdList enc unaryUnit
  have hmatAt : ComputableInPolyTime encSMP unaryUnit
      (fun w : ((List TropBinSym × ℕ) × ℕ) × ℕ ↦ matIdxBin w.1.1.1 w.2) :=
    ((pfst.comp hs).prodMk psnd).comp hmatCnt
  have hmatCond : ComputableInPolyTime (encodeProdList encSMP unaryUnit) encodeBool
      (fun u : (((List TropBinSym × ℕ) × ℕ) × ℕ) × ℕ ↦
        decide (u.1.1.1.1[u.2]? = some .entrySep) &&
          decide (matIdxBin u.1.1.1.1 u.2 = u.1.1.1.2)) := by
    let encSMPQ := encodeProdList encSMP unaryUnit
    have h1 : ComputableInPolyTime encSMPQ encodeBool
        (fun u ↦ decide (u.1.1.1.1[u.2]? = some .entrySep)) := by
      refine (pgetD (pfst.comp ((pfst.comp hs).comp hisEntrySep)) psnd).of_eq fun u ↦ ?_
      dsimp only [Function.comp_apply]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases u.1.1.1.1[u.2]? <;> simp
    have h2 : ComputableInPolyTime encSMPQ encodeBool
        (fun u ↦ decide (matIdxBin u.1.1.1.1 u.2 = u.1.1.1.2)) :=
      peq (((pfst.comp (pfst.comp hs)).prodMk psnd).comp hmatCnt) (pfst.comp (pfst.comp hm))
    exact h1.and h2
  have hentryAt : ComputableInPolyTime encSMP unaryUnit
      (fun w : ((List TropBinSym × ℕ) × ℕ) × ℕ ↦ entryIdxBin w.1.1.1 w.1.1.2 w.2) :=
    (psnd.count_lt hmatCond).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  have hbitAt : ComputableInPolyTime encSMP encodeBool
      (fun w : ((List TropBinSym × ℕ) × ℕ) × ℕ ↦
        decide (w.1.1.1[w.2]? = some .bit0 ∨ w.1.1.1[w.2]? = some .bit1)) := by
    refine (pgetD ((pfst.comp hs).comp hisBit) psnd).of_eq fun w ↦ ?_
    dsimp only [Function.comp_apply]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w.1.1.1[w.2]? <;> simp
  have honeAt : ComputableInPolyTime encSMP encodeBool
      (fun w : ((List TropBinSym × ℕ) × ℕ) × ℕ ↦ decide (w.1.1.1[w.2]? = some .bit1)) := by
    refine (pgetD ((pfst.comp hs).comp hisOne) psnd).of_eq fun w ↦ ?_
    dsimp only [Function.comp_apply]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w.1.1.1[w.2]? <;> simp
  have hcond := ((peq hmatAt (pfst.comp hm)).and (peq hentryAt (pfst.comp hr))).and hbitAt
  have hbody := ComputableInPolyTime.ite hcond
    ((honeAt.prodMk (pconst [])).comp computableInPolyTime_list_cons) (pconst [])
  refine ((hs.comp (computableInPolyTime_length idS)).build_flatMap_bool hbody).of_eq
    fun ⟨⟨s, m⟩, r⟩ ↦ ?_
  rw [← extractMatEntryBits_eq_nthMatEntryBits, extractMatEntryBits]
  refine List.flatMap_congr fun p _ ↦ ?_
  rfl

end Papers.arxiv_2503_09983
