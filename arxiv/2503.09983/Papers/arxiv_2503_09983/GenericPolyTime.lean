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

public import Papers.arxiv_2503_09983.GenericMemo

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_09983.BinaryPolyTime
import Papers.arxiv_2503_09983.BinaryStream
import Papers.arxiv_2503_09983.TropicalNP2
import Papers.arxiv_2503_09983.TropicalNPBase

/-!
# Generic Polynomial-Time Decidability of Max-Times Subset Sum and Knapsack

This module proves polynomial-time computability of the truncated memoized algorithms
`genericSolveSSPMaxTimes` and `genericSolveKPMaxTimes` from
`Papers.arxiv_2503_09983.GenericMemo` and establishes generic polynomial-time decidability of
$\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ and $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$ from
Buchinskiy, Kotov, and Treier, *On tropical knapsack-type problems* (`arXiv:2503.09983`), under
standard Lean axioms.

## Main declarations

- **Polynomial-time complexity of generic solvers**:
  `computableInPolyTime_buildGenericTable`, `computableInPolyTime_evalGenericDP`,
  `computableInPolyTime_genericSolveSSPMaxTimes`, `computableInPolyTime_genericSolveKPMaxTimes`.
- **Generic set monotonicity and generic algorithm certificates**:
  `IsGenericSet.mono`, `isPolyTimeGenericAlg_genericSolveSSPMaxTimes`,
  `isPolyTimeGenericAlg_genericSolveKPMaxTimes`.
- **Headline generic polynomial-time decidability**:
  `sspMaxTimes_isDecidableGenericallyInPolyTime`, `kpMaxTimes_isDecidableGenericallyInPolyTime`.
- **Non-vacuity $2 \times 2$ non-commuting witnesses**:
  `exists_noncomm_genericSolveMaxTimes_witness`.

## Source correspondence

- Section 5, Theorem 3 (`\label{Th3}`, lines 895–919):
  `sspMaxTimes_isDecidableGenericallyInPolyTime` and
  `kpMaxTimes_isDecidableGenericallyInPolyTime`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09983

open Computability Turing

section LocalDSL

private lemma gp_pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma gp_psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma gp_pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma gp_plen {α αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {f : α → List βΓ}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ (f x).length) :=
  hf.comp (computableInPolyTime_length (id : List βΓ → List βΓ))
private lemma gp_padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma gp_psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma gp_pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma gp_pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma gp_pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma gp_ple {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma gp_plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma gp_peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma gp_pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma gp_pheadDTrue {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).headD true) :=
  ((gp_peq (gp_plen hf) (gp_pconst 0)).or (hf.comp computableInPolyTime_list_headD)).of_eq
    fun x ↦ by
      dsimp only [Function.comp_apply]; cases f x with | nil => rfl | cons b _ => cases b <;> rfl
private lemma gp_ptail {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ (f x).tail) :=
  hf.comp computableInPolyTime_list_tail
private lemma gp_pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {f : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: f x) :=
  (hb.prodMk hf).comp computableInPolyTime_list_cons
private lemma gp_pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma gp_plistEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea (id : List Bool → List Bool) g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_boolList_eq
private lemma gp_pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul
private lemma gp_pbinMax {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ max (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMax
private lemma gp_pbinEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binEq
private lemma gp_pfoldAll {α β αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (f : α → β → Bool) (xs : List β)
    (hf : ∀ b ∈ xs, ComputableInPolyTime ea encodeBool (fun x ↦ f x b)) :
    ComputableInPolyTime ea encodeBool (fun x ↦ xs.all (f x)) := by
  induction xs with
  | nil => exact gp_pconst true
  | cons b bs ih =>
    simpa only [List.all_cons] using
      (hf b List.mem_cons_self).and (ih fun c hc ↦ hf c (List.mem_cons_of_mem _ hc))
private lemma ite_decide_eq {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    (if decide P = true then a else b) = if P then a else b := by
  by_cases h : P <;> simp [h]

end LocalDSL

/-! ### Polynomial-Time Primitives for Table Construction and DP Evaluation -/

private lemma computableInPolyTime_sliceBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {buf : α → List Bool} {off len : α → ℕ}
    (hbuf : ComputableInPolyTime ea (id : List Bool → List Bool) buf)
    (hoff : ComputableInPolyTime ea unaryUnit off)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ sliceBits (buf x) (off x) (len x)) :=
  (hlen.build_bool_list
    (gp_pgetD (gp_pfst.comp hbuf) (gp_padd (gp_pfst.comp hoff) gp_psnd))).of_eq
    fun x ↦ (sliceBits_def (buf x) (off x) (len x)).symm

private lemma computableInPolyTime_dedupChunks {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {Lf : α → ℕ} {rawf : α → List Bool}
    (hL : ComputableInPolyTime ea unaryUnit Lf)
    (hraw : ComputableInPolyTime ea (id : List Bool → List Bool) rawf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ dedupChunks (Lf x) (rawf x)) := by
  let enc1 := encodeProdList ea unaryUnit
  have hcnt : ComputableInPolyTime ea unaryUnit (fun x ↦ (rawf x).length / Lf x) :=
    gp_pdiv (gp_plen hraw) hL
  have hslice_q : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ sliceBits (rawf p.1) (p.2 * Lf p.1) (Lf p.1)) :=
    computableInPolyTime_sliceBits (gp_pfst.comp hraw)
      (gp_pmul gp_psnd (gp_pfst.comp hL)) (gp_pfst.comp hL)
  have hslice_q' : ComputableInPolyTime (encodeProdList enc1 unaryUnit)
      (id : List Bool → List Bool)
      (fun w : (α × ℕ) × ℕ ↦ sliceBits (rawf w.1.1) (w.2 * Lf w.1.1) (Lf w.1.1)) :=
    computableInPolyTime_sliceBits ((gp_pfst.comp gp_pfst).comp hraw)
      (gp_pmul gp_psnd ((gp_pfst.comp gp_pfst).comp hL)) ((gp_pfst.comp gp_pfst).comp hL)
  have hany : ComputableInPolyTime enc1 encodeBool
      (fun p : α × ℕ ↦ (List.range p.2).any fun q' ↦
        decide (sliceBits (rawf p.1) (q' * Lf p.1) (Lf p.1) =
          sliceBits (rawf p.1) (p.2 * Lf p.1) (Lf p.1))) :=
    gp_psnd.exists_lt (gp_plistEq hslice_q' (gp_pfst.comp hslice_q))
  have hchunk := ComputableInPolyTime.ite hany (gp_pconst []) hslice_q
  exact (hcnt.build_flatMap_bool hchunk).of_eq fun x ↦ (dedupChunks_def (Lf x) (rawf x)).symm

private lemma computableInPolyTime_packInstMat (k : ℕ) [NeZero k] {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {If : α → TropInst (MaxTimesMat k)} {Wf idxf : α → ℕ}
    (hI : ComputableInPolyTime ea (encodeBinMaxTimesInst k) If)
    (hW : ComputableInPolyTime ea unaryUnit Wf)
    (hidx : ComputableInPolyTime ea unaryUnit idxf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ packInstMat (If x) (Wf x) (idxf x)) := by
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (If x).weights.length) :=
    hI.comp (tropInstMatCount_maxTimes k)
  have hclamp : ComputableInPolyTime ea unaryUnit
      (fun x ↦ if decide (idxf x ≤ (If x).weights.length) then idxf x else (If x).weights.length) :=
    ComputableInPolyTime.ite (gp_ple hidx hn) hidx hn
  have hentry : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat
      (fun p : α × ℕ ↦
        let mIdx := if decide (idxf p.1 ≤ (If p.1).weights.length) then idxf p.1
          else (If p.1).weights.length
        if mIdx ≤ (If p.1).weights.length then
          ((rowMajorList (((If p.1).weights ++ [(If p.1).target]).getD mIdx (If p.1).target)).map
            PNat.val).getD p.2 0
        else 0) :=
    (((gp_pfst.comp hI).prodMk (gp_pfst.comp hclamp)).prodMk gp_psnd).comp
      (computableInPolyTime_matEntry_maxTimes k)
  refine (computableInPolyTime_buildMatBitsPack (k ^ 2) hW hentry).of_eq fun x ↦ ?_
  rw [packInstMat_def, matPackMaxTimes_def]
  dsimp only
  have hle_clamp : (if decide (idxf x ≤ (If x).weights.length) then idxf x
      else (If x).weights.length) ≤ (If x).weights.length := by
    by_cases h : idxf x ≤ (If x).weights.length <;> simp [h]
  have hmat_eq : ((If x).weights ++ [(If x).target]).getD
        (if decide (idxf x ≤ (If x).weights.length) then idxf x else (If x).weights.length)
        (If x).target =
      ((If x).weights ++ [(If x).target]).getD (idxf x) (If x).target := by
    by_cases h : idxf x ≤ (If x).weights.length
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : ((If x).weights ++ [(If x).target]).getD (If x).weights.length (If x).target =
          (If x).target := by
        rw [List.getD_eq_getElem _ (If x).target (by simp), List.getElem_append_right le_rfl]
        simp
      have h2 : ((If x).weights ++ [(If x).target]).getD (idxf x) (If x).target =
          (If x).target := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
      rw [h1, h2]
  congr 1
  apply List.ext_getElem (by simp [length_rowMajorList])
  intro c hc1 hc2
  simp only [List.length_map, List.length_range] at hc1
  rw [List.getElem_map, List.getElem_range, ite_eq_left hle_clamp, hmat_eq,
    List.getD_eq_getElem _ 0 hc2]

private lemma computableInPolyTime_closureQuery (k : ℕ) [NeZero k] {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {If : α → TropInst (MaxTimesMat k)} {buff : α → List Bool} {pf : α → ℕ}
    (hI : ComputableInPolyTime ea (encodeBinMaxTimesInst k) If)
    (hbuf : ComputableInPolyTime ea (id : List Bool → List Bool) buff)
    (hp : ComputableInPolyTime ea unaryUnit pf) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ closureQuery k (If x) (buff x) (pf x)) := by
  have hm : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (encodeBinMaxTimesInst k (If x)).length) :=
    hI.comp (computableInPolyTime_length (encodeBinMaxTimesInst k))
  have hn : ComputableInPolyTime ea unaryUnit (fun x ↦ (If x).weights.length) :=
    hI.comp (tropInstMatCount_maxTimes k)
  have hL : ComputableInPolyTime ea unaryUnit
      (fun x ↦ k ^ 2 * (encodeBinMaxTimesInst k (If x)).length) :=
    gp_pmul (gp_pconst (k ^ 2)) hm
  have hcap : ComputableInPolyTime ea unaryUnit
      (fun x ↦ (encodeBinMaxTimesInst k (If x)).length ^ (k ^ 2 + 2)) :=
    (hI.comp (computableInPolyTime_evalPoly_unary (encodeBinMaxTimesInst k)
      (Polynomial.X ^ (k ^ 2 + 2)))).of_eq fun _ ↦ by simp
  have hsA := computableInPolyTime_packInstMat k hI hm (gp_pmod hp hn)
  have hsB := computableInPolyTime_sliceBits hbuf (gp_pmul (gp_pdiv hp hn) hL) hL
  exact (((hm.prodMk hcap).prodMk (hsA.prodMk hsB)).comp
    (computableInPolyTime_linSolPackBits k)).of_eq
    fun x ↦ (closureQuery_def k (If x) (buff x) (pf x)).symm

private lemma computableInPolyTime_closureStep (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBinMaxTimesInst k) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (closureStep k) := by
  let enc := encodeProdList (encodeProdList (encodeBinMaxTimesInst k) unaryUnit)
    (id : List Bool → List Bool)
  have hI : ComputableInPolyTime enc (encodeBinMaxTimesInst k) (fun q ↦ q.1.1) :=
    gp_pfst.comp gp_pfst
  have hst : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2) := gp_psnd
  have hbuf : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2.tail) :=
    gp_ptail hst
  have hm : ComputableInPolyTime enc unaryUnit
      (fun q ↦ (encodeBinMaxTimesInst k q.1.1).length) :=
    hI.comp (computableInPolyTime_length (encodeBinMaxTimesInst k))
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.weights.length) :=
    hI.comp (tropInstMatCount_maxTimes k)
  have hL : ComputableInPolyTime enc unaryUnit
      (fun q ↦ k ^ 2 * (encodeBinMaxTimesInst k q.1.1).length) :=
    gp_pmul (gp_pconst (k ^ 2)) hm
  have hD : ComputableInPolyTime enc unaryUnit
      (fun q ↦ (encodeBinMaxTimesInst k q.1.1).length ^ (k ^ 2 + 3)) :=
    (hI.comp (computableInPolyTime_evalPoly_unary (encodeBinMaxTimesInst k)
      (Polynomial.X ^ (k ^ 2 + 3)))).of_eq fun _ ↦ by simp
  have hKn : ComputableInPolyTime enc unaryUnit
      (fun q ↦ (q.2.tail.length / (k ^ 2 * (encodeBinMaxTimesInst k q.1.1).length)) *
        q.1.1.weights.length) :=
    gp_pmul (gp_pdiv (gp_plen hbuf) hL) hn
  have hquery : ComputableInPolyTime (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
      (fun w ↦ closureQuery k w.1.1.1 w.1.2.tail w.2) :=
    computableInPolyTime_closureQuery k (gp_pfst.comp hI) (gp_pfst.comp hbuf) gp_psnd
  have hany := hKn.exists_lt (gp_pheadDTrue hquery)
  have hgen := hKn.build_flatMap_bool (gp_ptail hquery)
  have hdedup := computableInPolyTime_dedupChunks hL (gp_pappend hbuf hgen)
  have hbranch3 := (ComputableInPolyTime.ite (gp_plt hD (gp_pdiv (gp_plen hdedup) hL))
    (gp_pconst [true]) (gp_pcons (gp_pconst false) hdedup)).of_eq
    fun _ ↦ ite_decide_eq _ _ _
  have hbranch2 := ComputableInPolyTime.ite hany (gp_pconst [true]) hbranch3
  exact (ComputableInPolyTime.ite (gp_pheadDTrue hst) (gp_pconst [true]) hbranch2).of_eq
    fun q ↦ (closureStep_def k q).symm

/-- For every fixed dimension `k ≥ 1`, Phase 1 (`buildGenericTable k`) is computable in polynomial
time on binary-encoded `MaxTimesMat k` instances. -/
theorem computableInPolyTime_buildGenericTable (k : ℕ) [NeZero k] :
    ComputableInPolyTime (encodeBinMaxTimesInst k) (id : List Bool → List Bool)
      (buildGenericTable k) := by
  let enc := encodeBinMaxTimesInst k
  have hI : ComputableInPolyTime enc enc id := computableInPolyTime_id enc
  have hm : ComputableInPolyTime enc unaryUnit (fun J ↦ (enc J).length) :=
    computableInPolyTime_length enc
  have hn : ComputableInPolyTime enc unaryUnit (fun J ↦ J.weights.length) :=
    tropInstMatCount_maxTimes k
  have hbound : ComputableInPolyTime enc unaryUnit
      (fun I ↦ (enc I).length ^ (k ^ 2 + 3)) :=
    (computableInPolyTime_evalPoly_unary enc (Polynomial.X ^ (k ^ 2 + 3))).of_eq fun _ ↦ by simp
  have hinit : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun J ↦ false :: packInstMat J (enc J).length J.weights.length) :=
    gp_pcons (gp_pconst false) (computableInPolyTime_packInstMat k hI hm hn)
  let S : Polynomial ℕ := Polynomial.C 1 + Polynomial.C (k ^ 2) * Polynomial.X ^ (k ^ 2 + 4)
  have hiter := hbound.iterate_unary hinit (computableInPolyTime_closureStep k) S
    fun I j _ ↦ by
      have hSeval : S.eval (enc I).length = 1 + k ^ 2 * (enc I).length ^ (k ^ 2 + 4) := by
        simp [S]
      rw [hSeval]
      cases j with
      | zero =>
        rw [iterUnary_zero, List.length_cons, packInstMat_target, matPackMaxTimes_length]
        have hm1 : 1 ≤ (enc I).length := by
          have hk2 : 1 ≤ k ^ 2 := by have hk := NeZero.pos k; nlinarith
          rw [length_encodeBinMaxTimesInst]
          have := two_mul_sq_sub_one_le_size2InstMaxTimes I; omega
        have hpow : (enc I).length ≤ (enc I).length ^ (k ^ 2 + 4) := by
          simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ k ^ 2 + 4 by omega)
        have hmul := Nat.mul_le_mul_left (k ^ 2) hpow
        omega
      | succ j' =>
        rw [iterUnary_succ]
        exact length_closureStep_le k ((I, j'), _)
  exact hiter.of_eq fun I ↦ (buildGenericTable_def k I).symm

private lemma computableInPolyTime_cellReader' (k : ℕ) (i j : Fin k) :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool)) encodeBinaryNat
      (fun q : ℕ × List Bool ↦ cellReader (k := k) q.1 q.2 i j) :=
  gp_pbinMax (gp_pconst 1)
    (((gp_pfst.prodMk gp_psnd).prodMk (gp_pconst (i.1 * k + j.1))).comp
      computableInPolyTime_matCellRead)

private lemma computableInPolyTime_mulMaxTimesBitsEq (k : ℕ) {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {Wf : α → ℕ} {sAf sBf sCf : α → List Bool}
    (hW : ComputableInPolyTime ea unaryUnit Wf)
    (hsA : ComputableInPolyTime ea (id : List Bool → List Bool) sAf)
    (hsB : ComputableInPolyTime ea (id : List Bool → List Bool) sBf)
    (hsC : ComputableInPolyTime ea (id : List Bool → List Bool) sCf) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ mulMaxTimesBitsEq k (Wf x) (sAf x) (sBf x) (sCf x)) := by
  have ha : ∀ i j : Fin k, ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ cellReader (k := k) (Wf x) (sAf x) i j) := fun i j ↦
    (hW.prodMk hsA).comp (computableInPolyTime_cellReader' k i j)
  have hb : ∀ i j : Fin k, ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ cellReader (k := k) (Wf x) (sBf x) i j) := fun i j ↦
    (hW.prodMk hsB).comp (computableInPolyTime_cellReader' k i j)
  have hc : ∀ i j : Fin k, ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ cellReader (k := k) (Wf x) (sCf x) i j) := fun i j ↦
    (hW.prodMk hsC).comp (computableInPolyTime_cellReader' k i j)
  have hfold : ∀ (i j : Fin k) (ls : List (Fin k)),
      ComputableInPolyTime ea encodeBinaryNat
        (fun x ↦ ls.foldl (fun acc l ↦ max acc
          (cellReader (k := k) (Wf x) (sAf x) i l *
            cellReader (k := k) (Wf x) (sBf x) l j)) 0) := by
    intro i j ls
    induction ls using List.reverseRecOn with
    | nil => exact gp_pconst 0
    | append_singleton ls l ih =>
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil] using
        gp_pbinMax ih (gp_pbinMul (ha i l) (hb l j))
  exact (gp_pfoldAll _ (List.finRange k) fun i _ ↦
    gp_pfoldAll _ (List.finRange k) fun j _ ↦
      gp_pbinEq (hfold i j (List.finRange k)) (hc i j)).of_eq
    fun x ↦ (mulMaxTimesBitsEq_def k (Wf x) (sAf x) (sBf x) (sCf x)).symm

private lemma length_genericSeedStep_eq (k : ℕ)
    (p : ((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) :
    (genericSeedStep k p).length =
      p.1.1.2.length / (k ^ 2 * (encodeBinMaxTimesInst k p.1.1.1).length) := by
  rw [genericSeedStep_def]; simp

private lemma length_genericRelaxStep_eq (k : ℕ)
    (q : ((((TropInst (MaxTimesMat k) × List Bool) × ℕ) × List Bool) × ℕ) × List Bool) :
    (genericRelaxStep k q).length =
      q.1.1.1.1.2.length / (k ^ 2 * (encodeBinMaxTimesInst k q.1.1.1.1.1).length) := by
  rw [genericRelaxStep_def]; simp

private lemma computableInPolyTime_genericSeedStep (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool))
          unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (genericSeedStep k) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool))
      unaryUnit)
    (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI : ComputableInPolyTime enc (encodeBinMaxTimesInst k) (fun p ↦ p.1.1.1) :=
    (gp_pfst.comp gp_pfst).comp gp_pfst
  have hbuf : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.1.2) :=
    (gp_pfst.comp gp_pfst).comp gp_psnd
  have hs : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) := gp_pfst.comp gp_psnd
  have hrow : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := gp_psnd
  have hm : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (encodeBinMaxTimesInst k p.1.1.1).length) :=
    hI.comp (computableInPolyTime_length (encodeBinMaxTimesInst k))
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1.weights.length) :=
    hI.comp (tropInstMatCount_maxTimes k)
  have hL : ComputableInPolyTime enc unaryUnit
      (fun p ↦ k ^ 2 * (encodeBinMaxTimesInst k p.1.1.1).length) :=
    gp_pmul (gp_pconst (k ^ 2)) hm
  have hK : ComputableInPolyTime enc unaryUnit
      (fun p ↦ p.1.1.2.length / (k ^ 2 * (encodeBinMaxTimesInst k p.1.1.1).length)) :=
    gp_pdiv (gp_plen hbuf) hL
  have hsW := computableInPolyTime_packInstMat k hI hm
    (gp_psub (gp_psub hn (gp_pconst 1)) hs)
  have hsY : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun u ↦ sliceBits u.1.1.1.2 (u.2 * (k ^ 2 * (encodeBinMaxTimesInst k u.1.1.1.1).length))
        (k ^ 2 * (encodeBinMaxTimesInst k u.1.1.1.1).length)) :=
    computableInPolyTime_sliceBits (gp_pfst.comp hbuf)
      (gp_pmul gp_psnd (gp_pfst.comp hL)) (gp_pfst.comp hL)
  have hsX : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun v ↦ sliceBits v.1.1.1.1.2
        (v.2 * (k ^ 2 * (encodeBinMaxTimesInst k v.1.1.1.1.1).length))
        (k ^ 2 * (encodeBinMaxTimesInst k v.1.1.1.1.1).length)) :=
    computableInPolyTime_sliceBits ((gp_pfst.comp gp_pfst).comp hbuf)
      (gp_pmul gp_psnd ((gp_pfst.comp gp_pfst).comp hL)) ((gp_pfst.comp gp_pfst).comp hL)
  have hmulEq := computableInPolyTime_mulMaxTimesBitsEq k
    ((gp_pfst.comp gp_pfst).comp hm) ((gp_pfst.comp gp_pfst).comp hsW)
    hsX (gp_pfst.comp hsY)
  have hany := (gp_pfst.comp hK).exists_lt
    (hmulEq.and (gp_pgetD ((gp_pfst.comp gp_pfst).comp hrow) gp_psnd))
  have hbit := ((gp_plistEq (gp_pfst.comp hsW) hsY).or
    (gp_pgetD (gp_pfst.comp hrow) gp_psnd)).or hany
  exact (hK.build_bool_list hbit).of_eq fun p ↦ (genericSeedStep_def k p).symm

private lemma computableInPolyTime_genericRelaxStep (k : ℕ) [NeZero k] :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList
            (encodeProdList (encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool))
              unaryUnit)
            (id : List Bool → List Bool))
          unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (genericRelaxStep k) := by
  let enc := encodeProdList
    (encodeProdList
      (encodeProdList
        (encodeProdList (encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool))
          unaryUnit)
        (id : List Bool → List Bool))
      unaryUnit)
    (id : List Bool → List Bool)
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbase : ComputableInPolyTime enc
      (encodeProdList (encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool))
        unaryUnit)
      (fun q ↦ q.1.1.1) := (gp_pfst.comp gp_pfst).comp gp_pfst
  have hI : ComputableInPolyTime enc (encodeBinMaxTimesInst k) (fun q ↦ q.1.1.1.1.1) :=
    (hbase.comp gp_pfst).comp gp_pfst
  have hbuf : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.1.1.1.1.2) :=
    (hbase.comp gp_pfst).comp gp_psnd
  have hs : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.2) := hbase.comp gp_psnd
  have hrow : ComputableInPolyTime enc (id : List Bool → List Bool) (fun q ↦ q.2) := gp_psnd
  have hm : ComputableInPolyTime enc unaryUnit
      (fun q ↦ (encodeBinMaxTimesInst k q.1.1.1.1.1).length) :=
    hI.comp (computableInPolyTime_length (encodeBinMaxTimesInst k))
  have hn : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.1.1.weights.length) :=
    hI.comp (tropInstMatCount_maxTimes k)
  have hL : ComputableInPolyTime enc unaryUnit
      (fun q ↦ k ^ 2 * (encodeBinMaxTimesInst k q.1.1.1.1.1).length) :=
    gp_pmul (gp_pconst (k ^ 2)) hm
  have hK : ComputableInPolyTime enc unaryUnit
      (fun q ↦ q.1.1.1.1.2.length / (k ^ 2 * (encodeBinMaxTimesInst k q.1.1.1.1.1).length)) :=
    gp_pdiv (gp_plen hbuf) hL
  have hsW := computableInPolyTime_packInstMat k hI hm
    (gp_psub (gp_psub hn (gp_pconst 1)) hs)
  have hsY : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun u ↦ sliceBits u.1.1.1.1.1.2
        (u.2 * (k ^ 2 * (encodeBinMaxTimesInst k u.1.1.1.1.1.1).length))
        (k ^ 2 * (encodeBinMaxTimesInst k u.1.1.1.1.1.1).length)) :=
    computableInPolyTime_sliceBits (gp_pfst.comp hbuf)
      (gp_pmul gp_psnd (gp_pfst.comp hL)) (gp_pfst.comp hL)
  have hsX : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun v ↦ sliceBits v.1.1.1.1.1.1.2
        (v.2 * (k ^ 2 * (encodeBinMaxTimesInst k v.1.1.1.1.1.1.1).length))
        (k ^ 2 * (encodeBinMaxTimesInst k v.1.1.1.1.1.1.1).length)) :=
    computableInPolyTime_sliceBits ((gp_pfst.comp gp_pfst).comp hbuf)
      (gp_pmul gp_psnd ((gp_pfst.comp gp_pfst).comp hL)) ((gp_pfst.comp gp_pfst).comp hL)
  have hmulEq := computableInPolyTime_mulMaxTimesBitsEq k
    ((gp_pfst.comp gp_pfst).comp hm) ((gp_pfst.comp gp_pfst).comp hsW)
    hsX (gp_pfst.comp hsY)
  have hneq := (gp_plistEq hsX (gp_pfst.comp hsY)).not
  have hany := (gp_pfst.comp hK).exists_lt
    ((hmulEq.and hneq).and (gp_pgetD ((gp_pfst.comp gp_pfst).comp hrow) gp_psnd))
  have hbit := (gp_pgetD (gp_pfst.comp hrow) gp_psnd).or hany
  exact (hK.build_bool_list hbit).of_eq fun q ↦ (genericRelaxStep_def k q).symm

/-- For every fixed dimension `k ≥ 1` and mode `allowRep : Bool`, Phase 2 (`evalGenericDP k
allowRep`) is computable in polynomial time. -/
theorem computableInPolyTime_evalGenericDP (k : ℕ) [NeZero k] (allowRep : Bool) :
    ComputableInPolyTime
      (encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool))
      encodeBool
      (evalGenericDP k allowRep) := by
  let encDP := encodeProdList (encodeBinMaxTimesInst k) (id : List Bool → List Bool)
  let encOuter := encodeProdList (encodeProdList encDP unaryUnit) (id : List Bool → List Bool)
  have hK_dp : ComputableInPolyTime encDP unaryUnit
      (fun y ↦ y.2.length / (k ^ 2 * (encodeBinMaxTimesInst k y.1).length)) :=
    gp_pdiv (gp_plen gp_psnd)
      (gp_pmul (gp_pconst (k ^ 2))
        (gp_pfst.comp (computableInPolyTime_length (encodeBinMaxTimesInst k))))
  have hR_outer : ComputableInPolyTime encOuter unaryUnit
      (fun p ↦ if allowRep then
          p.1.1.2.length / (k ^ 2 * (encodeBinMaxTimesInst k p.1.1.1).length)
        else 0) := by
    cases allowRep
    · exact gp_pconst 0
    · exact ((gp_pfst.comp gp_pfst).comp hK_dp).of_eq fun _ ↦ rfl
  have houterStep : ComputableInPolyTime encOuter (id : List Bool → List Bool)
      (fun p ↦
        let m := (encodeBinMaxTimesInst k p.1.1.1).length
        let K := p.1.1.2.length / (k ^ 2 * m)
        let R := if allowRep then K else 0
        iterUnary (genericRelaxStep k) (genericSeedStep k) p R) := by
    refine hR_outer.iterate_unary (computableInPolyTime_genericSeedStep k)
      (computableInPolyTime_genericRelaxStep k) Polynomial.X fun p j _ ↦ ?_
    have hdiv_le : p.1.1.2.length / (k ^ 2 * (encodeBinMaxTimesInst k p.1.1.1).length) ≤
        p.1.1.2.length := Nat.div_le_self _ _
    have hlen_in : p.1.1.2.length ≤ (encOuter p).length := by
      simp only [encOuter, encDP, length_encodeProdList, id_eq, length_unaryUnit]; omega
    cases j with
    | zero =>
      rw [iterUnary_zero, length_genericSeedStep_eq, Polynomial.eval_X]
      exact hdiv_le.trans hlen_in
    | succ j' =>
      rw [iterUnary_succ, length_genericRelaxStep_eq, Polynomial.eval_X]
      exact hdiv_le.trans hlen_in
  have hinit_dp : ComputableInPolyTime encDP (id : List Bool → List Bool)
      (fun y ↦ List.replicate
        (y.2.length / (k ^ 2 * (encodeBinMaxTimesInst k y.1).length)) false) :=
    (hK_dp.prodMk (gp_pconst false)).comp computableInPolyTime_list_replicate
  have hbound_dp : ComputableInPolyTime encDP unaryUnit (fun x ↦ x.1.weights.length) :=
    gp_pfst.comp (tropInstMatCount_maxTimes k)
  have hiter_dp := hbound_dp.iterate_unary hinit_dp houterStep Polynomial.X fun x j _ ↦ by
    have hdiv_le : x.2.length / (k ^ 2 * (encodeBinMaxTimesInst k x.1).length) ≤ x.2.length :=
      Nat.div_le_self _ _
    have hlen_in : x.2.length ≤ (encDP x).length := by
      simp only [encDP, length_encodeProdList, id_eq]; omega
    cases j with
    | zero =>
      rw [iterUnary_zero, List.length_replicate, Polynomial.eval_X]
      exact hdiv_le.trans hlen_in
    | succ j' =>
      rw [iterUnary_succ]
      dsimp only
      cases hR : (if allowRep then
          x.2.length / (k ^ 2 * (encodeBinMaxTimesInst k x.1).length) else 0) with
      | zero =>
        rw [iterUnary_zero, length_genericSeedStep_eq, Polynomial.eval_X]
        exact hdiv_le.trans hlen_in
      | succ r' =>
        rw [iterUnary_succ, length_genericRelaxStep_eq, Polynomial.eval_X]
        exact hdiv_le.trans hlen_in
  exact (gp_pgetD hiter_dp (gp_pconst 0)).of_eq fun x ↦ (evalGenericDP_def k allowRep x).symm

private lemma cond_bool_some (c b : Bool) :
    (if c = true then none else if b = true then some true else some false) =
      if c = true then none else some b := by
  cases c <;> cases b <;> rfl

/-- For every fixed dimension `k ≥ 1`, `genericSolveSSPMaxTimes k` is computable in polynomial time
with respect to `encodeBinMaxTimesInst k` and `encodeOptionBool`. -/
theorem computableInPolyTime_genericSolveSSPMaxTimes (k : ℕ) [NeZero k] :
    ComputableInPolyTime (encodeBinMaxTimesInst k) encodeOptionBool
      (genericSolveSSPMaxTimes k) := by
  have hst := computableInPolyTime_buildGenericTable k
  have hdp := ((computableInPolyTime_id (encodeBinMaxTimesInst k)).prodMk (gp_ptail hst)).comp
    (computableInPolyTime_evalGenericDP k false)
  refine (ComputableInPolyTime.ite (gp_pheadDTrue hst)
    (gp_pconst (eb := encodeOptionBool) none)
    (ComputableInPolyTime.ite hdp
      (gp_pconst (eb := encodeOptionBool) (some true))
      (gp_pconst (eb := encodeOptionBool) (some false)))).of_eq fun I ↦ ?_
  rw [genericSolveSSPMaxTimes_def]
  exact cond_bool_some _ _

/-- For every fixed dimension `k ≥ 1`, `genericSolveKPMaxTimes k` is computable in polynomial time
with respect to `encodeBinMaxTimesInst k` and `encodeOptionBool`. -/
theorem computableInPolyTime_genericSolveKPMaxTimes (k : ℕ) [NeZero k] :
    ComputableInPolyTime (encodeBinMaxTimesInst k) encodeOptionBool
      (genericSolveKPMaxTimes k) := by
  have hst := computableInPolyTime_buildGenericTable k
  have hdp := ((computableInPolyTime_id (encodeBinMaxTimesInst k)).prodMk (gp_ptail hst)).comp
    (computableInPolyTime_evalGenericDP k true)
  refine (ComputableInPolyTime.ite (gp_pheadDTrue hst)
    (gp_pconst (eb := encodeOptionBool) none)
    (ComputableInPolyTime.ite hdp
      (gp_pconst (eb := encodeOptionBool) (some true))
      (gp_pconst (eb := encodeOptionBool) (some false)))).of_eq fun I ↦ ?_
  rw [genericSolveKPMaxTimes_def]
  exact cond_bool_some _ _

/-! ### Generic Set Monotonicity and Generic Polynomial-Time Decidability -/

/-- Upward closure of generic sets: any superset `B` of a generic set `A` with respect to a
stratification `S` is also generic. -/
theorem IsGenericSet.mono {U : Type*} {S : Stratification U} {A B : Set U}
    (hA : IsGenericSet S A) (hAB : A ⊆ B) : IsGenericSet S B := by
  rw [isGenericSet_iff, hasAsymptoticDensity_iff] at hA ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA tendsto_const_nhds
    (fun m ↦ ?_) (fun m ↦ ?_)
  · have hpos : (0 : ℝ) < ((S.stratum m).ncard : ℝ) := Nat.cast_pos.mpr (S.ncard_pos m)
    have hle : (A ∩ S.stratum m).ncard ≤ (B ∩ S.stratum m).ncard :=
      Set.ncard_le_ncard (Set.inter_subset_inter_left _ hAB)
        ((S.finite m).subset Set.inter_subset_right)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hpos.le
  · have hpos : (0 : ℝ) < ((S.stratum m).ncard : ℝ) := Nat.cast_pos.mpr (S.ncard_pos m)
    have hle : (B ∩ S.stratum m).ncard ≤ (S.stratum m).ncard :=
      Set.ncard_le_ncard Set.inter_subset_right (S.finite m)
    calc (((B ∩ S.stratum m).ncard : ℝ) / ((S.stratum m).ncard : ℝ))
      _ ≤ ((S.stratum m).ncard : ℝ) / ((S.stratum m).ncard : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) hpos.le
      _ = 1 := div_self hpos.ne'

/-- `genericSolveSSPMaxTimes k` is a polynomial-time generic decision algorithm for `sspMaxTimes k`
under `encodeBinMaxTimesInst k` and `size2StratificationMaxTimes k`. -/
theorem isPolyTimeGenericAlg_genericSolveSSPMaxTimes (k : ℕ) [NeZero k] :
    IsPolyTimeGenericAlg (encodeBinMaxTimesInst k) (size2StratificationMaxTimes k)
      (sspMaxTimes k) (genericSolveSSPMaxTimes k) := by
  rw [isPolyTimeGenericAlg_iff]
  refine ⟨computableInPolyTime_genericSolveSSPMaxTimes k, genericSolveSSPMaxTimes_sound k, ?_⟩
  exact (isGenericSet_compl_badGenericSet k).mono
    fun _ hI ↦ genericSolveSSPMaxTimes_ne_none_of_notMem_badGenericSet hI

/-- `genericSolveKPMaxTimes k` is a polynomial-time generic decision algorithm for `kpMaxTimes k`
under `encodeBinMaxTimesInst k` and `size2StratificationMaxTimes k`. -/
theorem isPolyTimeGenericAlg_genericSolveKPMaxTimes (k : ℕ) [NeZero k] :
    IsPolyTimeGenericAlg (encodeBinMaxTimesInst k) (size2StratificationMaxTimes k)
      (kpMaxTimes k) (genericSolveKPMaxTimes k) := by
  rw [isPolyTimeGenericAlg_iff]
  refine ⟨computableInPolyTime_genericSolveKPMaxTimes k, genericSolveKPMaxTimes_sound k, ?_⟩
  exact (isGenericSet_compl_badGenericSet k).mono
    fun _ hI ↦ genericSolveKPMaxTimes_ne_none_of_notMem_badGenericSet hI

/-- The subset sum problem $\mathbf{SSP}(\mathcal{M}_{\max,\times}^k)$ is decidable generically in
polynomial time for every positive matrix dimension `k`. -/
theorem sspMaxTimes_isDecidableGenericallyInPolyTime (k : ℕ) [NeZero k] :
    IsDecidableGenericallyInPolyTime (encodeBinMaxTimesInst k)
      (size2StratificationMaxTimes k) (sspMaxTimes k) :=
  ⟨genericSolveSSPMaxTimes k, isPolyTimeGenericAlg_genericSolveSSPMaxTimes k⟩

/-- The knapsack problem $\mathbf{KP}(\mathcal{M}_{\max,\times}^k)$ is decidable generically in
polynomial time for every positive matrix dimension `k`. -/
theorem kpMaxTimes_isDecidableGenericallyInPolyTime (k : ℕ) [NeZero k] :
    IsDecidableGenericallyInPolyTime (encodeBinMaxTimesInst k)
      (size2StratificationMaxTimes k) (kpMaxTimes k) :=
  ⟨genericSolveKPMaxTimes k, isPolyTimeGenericAlg_genericSolveKPMaxTimes k⟩

/-! ### Non-Vacuity $2 \times 2$ Non-Commuting Witnesses -/

private def witnessW1 : MaxTimesMat 2 :=
  fun i j ↦ if i = 0 ∧ j = 1 then ⟨2, by decide⟩ else 1

private def witnessW2 : MaxTimesMat 2 :=
  fun i j ↦ if i = 1 ∧ j = 0 then ⟨2, by decide⟩ else 1

private lemma witnessW1_W2_noncomm :
    mulMaxTimes witnessW1 witnessW2 ≠ mulMaxTimes witnessW2 witnessW1 := by
  intro hEq
  have hval := congrArg PNat.val (congrFun (congrFun hEq 0) 0)
  have hge4 : 4 ≤ (mulMaxTimes witnessW1 witnessW2 0 0 : ℕ) := by
    rw [coe_mulMaxTimes_apply]
    exact le_trans (by simp [witnessW1, witnessW2])
      (Finset.le_sup' (fun l : Fin 2 ↦ (witnessW1 0 l : ℕ) * (witnessW2 l 0 : ℕ))
        (Finset.mem_univ 1))
  have hle1 : (mulMaxTimes witnessW2 witnessW1 0 0 : ℕ) ≤ 1 := by
    rw [coe_mulMaxTimes_apply]
    refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
    fin_cases l <;> simp [witnessW1, witnessW2]
  omega

private lemma powMaxTimes_entry_ge {k : ℕ} [NeZero k] (A : MaxTimesMat k) (i j : Fin k) :
    ∀ e : ℕ, 1 ≤ e → (A i j : ℕ) ≤ (powMaxTimes A e i j : ℕ) := by
  intro e he
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  induction d with
  | zero => simp [powMaxTimes_one]
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := by omega
    rw [show d + 1 + 1 = (d + 1) + 1 by omega, powMaxTimes_succ A hd1]
    have hstep : (powMaxTimes A (d + 1) i j : ℕ) ≤
        (mulMaxTimes (powMaxTimes A (d + 1)) A i j : ℕ) := by
      rw [coe_mulMaxTimes_apply]
      have h1 := Finset.le_sup'
        (fun l : Fin k ↦ (powMaxTimes A (d + 1) i l : ℕ) * (A l j : ℕ)) (Finset.mem_univ j)
      have hAj : 1 ≤ (A j j : ℕ) := (A j j).2
      nlinarith
    exact (ih hd1).trans hstep

/-- Non-vacuity witness on non-commuting $2 \times 2$ positive integer matrices: exhibits explicit
instances `I_yes` and `I_no` outside `badGenericSet 2` with non-commuting generators `W₁, W₂` on
which both `genericSolveSSPMaxTimes 2` and `genericSolveKPMaxTimes 2` return definite answers
`some true` and `some false`. -/
theorem exists_noncomm_genericSolveMaxTimes_witness :
    ∃ (W₁ W₂ : MaxTimesMat 2) (I_yes I_no : TropInst (MaxTimesMat 2)),
      mulMaxTimes W₁ W₂ ≠ mulMaxTimes W₂ W₁ ∧
      I_yes.weights = [W₁, W₂] ∧
      I_no.weights = [W₁, W₂] ∧
      I_yes ∉ badGenericSet 2 ∧
      I_no ∉ badGenericSet 2 ∧
      I_yes ∈ sspMaxTimes 2 ∧
      I_yes ∈ kpMaxTimes 2 ∧
      I_no ∉ sspMaxTimes 2 ∧
      I_no ∉ kpMaxTimes 2 ∧
      genericSolveSSPMaxTimes 2 I_yes = some true ∧
      genericSolveKPMaxTimes 2 I_yes = some true ∧
      genericSolveSSPMaxTimes 2 I_no = some false ∧
      genericSolveKPMaxTimes 2 I_no = some false := by
  let C_yes : MaxTimesMat 2 := mulMaxTimes witnessW1 witnessW2
  let C_no : MaxTimesMat 2 := fun _ _ ↦ 1
  let I_yes : TropInst (MaxTimesMat 2) := ⟨[witnessW1, witnessW2], C_yes⟩
  let I_no : TropInst (MaxTimesMat 2) := ⟨[witnessW1, witnessW2], C_no⟩
  have hyes_ssp : I_yes ∈ sspMaxTimes 2 := by
    rw [sspMaxTimes_def, mem_semigroupSSP_iff]
    refine ⟨[1, 1], rfl, fun x hx ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · simp [I_yes, C_yes, evalSubprod_cons_succ, powMaxTimes_one]
  have hyes_kp : I_yes ∈ kpMaxTimes 2 := by
    rw [kpMaxTimes_def, mem_semigroupKP_iff]
    exact ⟨[1, 1], rfl,
      by simp [I_yes, C_yes, evalSubprod_cons_succ, powMaxTimes_one]⟩
  have hno_kp : I_no ∉ kpMaxTimes 2 := by
    rw [kpMaxTimes_def, mem_semigroupKP_iff]
    rintro ⟨exps, hlen, hev⟩
    dsimp only [I_no] at hlen hev
    rcases exps with _ | ⟨e₁, _ | ⟨e₂, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · cases e₁ with
      | zero =>
        rw [evalSubprod_cons_zero] at hev
        cases e₂ with
        | zero => simp at hev
        | succ e₂' =>
          rw [evalSubprod_cons_succ, evalSubprod_nil, Option.some.injEq] at hev
          have hge := powMaxTimes_entry_ge witnessW2 1 0 (e₂' + 1) (by omega)
          have h1 : (powMaxTimes witnessW2 (e₂' + 1) 1 0 : ℕ) = 1 := by rw [hev]; rfl
          have h2 : (witnessW2 1 0 : ℕ) = 2 := by simp [witnessW2]
          omega
      | succ e₁' =>
        rw [evalSubprod_cons_succ] at hev
        have hge1 := powMaxTimes_entry_ge witnessW1 0 1 (e₁' + 1) (by omega)
        have hW1 : (witnessW1 0 1 : ℕ) = 2 := by simp [witnessW1]
        cases e₂ with
        | zero =>
          rw [evalSubprod_cons_zero, evalSubprod_nil, Option.some.injEq] at hev
          have h1 : (powMaxTimes witnessW1 (e₁' + 1) 0 1 : ℕ) = 1 := by rw [hev]; rfl
          omega
        | succ e₂' =>
          rw [evalSubprod_cons_succ, evalSubprod_nil, Option.some.injEq] at hev
          have hmul_ge : (powMaxTimes witnessW1 (e₁' + 1) 0 1 : ℕ) ≤
              (mulMaxTimes (powMaxTimes witnessW1 (e₁' + 1))
                (powMaxTimes witnessW2 (e₂' + 1)) 0 1 : ℕ) := by
            rw [coe_mulMaxTimes_apply]
            have hle := Finset.le_sup' (fun l : Fin 2 ↦
              (powMaxTimes witnessW1 (e₁' + 1) 0 l : ℕ) *
                (powMaxTimes witnessW2 (e₂' + 1) l 1 : ℕ)) (Finset.mem_univ 1)
            have hpos : 1 ≤ (powMaxTimes witnessW2 (e₂' + 1) 1 1 : ℕ) :=
              (powMaxTimes witnessW2 (e₂' + 1) 1 1).2
            nlinarith
          have h1 : (mulMaxTimes (powMaxTimes witnessW1 (e₁' + 1))
              (powMaxTimes witnessW2 (e₂' + 1)) 0 1 : ℕ) = 1 := by rw [hev]; rfl
          omega
    · simp at hlen
  have hno_ssp : I_no ∉ sspMaxTimes 2 := fun h ↦ by
    rw [sspMaxTimes_def, mem_semigroupSSP_iff] at h
    rcases h with ⟨exps, hlen, _, hev⟩
    exact hno_kp (by rw [kpMaxTimes_def, mem_semigroupKP_iff]; exact ⟨exps, hlen, hev⟩)
  have hno_good : I_no ∉ badGenericSet 2 := by
    rw [mem_badGenericSet_iff, not_lt]
    have hsub : factorPairsMaxTimes C_no ⊆ {(C_no, C_no)} := by
      rintro ⟨X, Y⟩ hXY
      rw [mem_factorPairsMaxTimes_iff] at hXY
      rw [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor <;> (ext i j; apply PNat.eq)
      · have hle : (X i j : ℕ) ≤ (mulMaxTimes X Y i j : ℕ) := by
          rw [coe_mulMaxTimes_apply]
          have h1 := Finset.le_sup' (fun l : Fin 2 ↦ (X i l : ℕ) * (Y l j : ℕ))
            (Finset.mem_univ j)
          have hYj : 1 ≤ (Y j j : ℕ) := (Y j j).2
          nlinarith
        rw [hXY] at hle
        have hge : 1 ≤ (X i j : ℕ) := (X i j).2
        change (X i j : ℕ) = 1; change (X i j : ℕ) ≤ 1 at hle; omega
      · have hle : (Y i j : ℕ) ≤ (mulMaxTimes X Y i j : ℕ) := by
          rw [coe_mulMaxTimes_apply]
          have h1 := Finset.le_sup' (fun l : Fin 2 ↦ (X i l : ℕ) * (Y l j : ℕ))
            (Finset.mem_univ i)
          have hXi : 1 ≤ (X i i : ℕ) := (X i i).2
          nlinarith
        rw [hXY] at hle
        have hge : 1 ≤ (Y i j : ℕ) := (Y i j).2
        change (Y i j : ℕ) = 1; change (Y i j : ℕ) ≤ 1 at hle; omega
    have hcard : (factorPairsMaxTimes C_no).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    have hsize : 1 ≤ size2InstMaxTimes I_no := by
      have := two_mul_sq_sub_one_le_size2InstMaxTimes I_no; omega
    exact hcard.trans (Nat.one_le_pow _ _ hsize)
  have hyes_good : I_yes ∉ badGenericSet 2 := by
    rw [mem_badGenericSet_iff, not_lt]
    have hC_le4 : ∀ i j : Fin 2, (C_yes i j : ℕ) ≤ 4 := by
      intro i j
      dsimp only [C_yes]
      rw [coe_mulMaxTimes_apply]
      refine Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [witnessW1, witnessW2]
    have hXY_le4 : ∀ p ∈ factorPairsMaxTimes C_yes,
        (∀ i j : Fin 2, (p.1 i j : ℕ) ≤ 4) ∧ (∀ i j : Fin 2, (p.2 i j : ℕ) ≤ 4) := by
      rintro ⟨X, Y⟩ hXY
      rw [mem_factorPairsMaxTimes_iff] at hXY
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · have h1 : (X i j : ℕ) ≤ (mulMaxTimes X Y i 0 : ℕ) := by
          rw [coe_mulMaxTimes_apply]
          have hs := Finset.le_sup' (fun l : Fin 2 ↦ (X i l : ℕ) * (Y l 0 : ℕ))
            (Finset.mem_univ j)
          have hY : 1 ≤ (Y j 0 : ℕ) := (Y j 0).2
          nlinarith
        rw [hXY] at h1; exact h1.trans (hC_le4 i 0)
      · have h1 : (Y i j : ℕ) ≤ (mulMaxTimes X Y 0 j : ℕ) := by
          rw [coe_mulMaxTimes_apply]
          have hs := Finset.le_sup' (fun l : Fin 2 ↦ (X 0 l : ℕ) * (Y l j : ℕ))
            (Finset.mem_univ i)
          have hX : 1 ≤ (X 0 i : ℕ) := (X 0 i).2
          nlinarith
        rw [hXY] at h1; exact h1.trans (hC_le4 0 j)
    let Box := (Fin 2 → Fin 2 → Fin 4) × (Fin 2 → Fin 2 → Fin 4)
    let toBox : MaxTimesMat 2 × MaxTimesMat 2 → Box := fun p ↦
      (fun i j ↦ ⟨min 3 ((p.1 i j : ℕ) - 1), by omega⟩,
       fun i j ↦ ⟨min 3 ((p.2 i j : ℕ) - 1), by omega⟩)
    have hinj : Set.InjOn toBox (factorPairsMaxTimes C_yes) := by
      rintro ⟨X₁, Y₁⟩ h₁ ⟨X₂, Y₂⟩ h₂ hEq
      obtain ⟨hX₁, hY₁⟩ := hXY_le4 _ h₁
      obtain ⟨hX₂, hY₂⟩ := hXY_le4 _ h₂
      dsimp only [toBox] at hEq hX₁ hY₁ hX₂ hY₂
      obtain ⟨hEq1, hEq2⟩ := Prod.mk.inj hEq
      refine Prod.ext (funext fun i ↦ funext fun j ↦ PNat.eq ?_)
        (funext fun i ↦ funext fun j ↦ PNat.eq ?_)
      · have hij : min 3 ((X₁ i j : ℕ) - 1) = min 3 ((X₂ i j : ℕ) - 1) :=
          congrArg Fin.val (congrFun (congrFun hEq1 i) j)
        have hge1 : 1 ≤ (X₁ i j : ℕ) := (X₁ i j).2
        have hge2 : 1 ≤ (X₂ i j : ℕ) := (X₂ i j).2
        have hle1 : (X₁ i j : ℕ) ≤ 4 := hX₁ i j
        have hle2 : (X₂ i j : ℕ) ≤ 4 := hX₂ i j
        change (X₁ i j : ℕ) = (X₂ i j : ℕ)
        omega
      · have hij : min 3 ((Y₁ i j : ℕ) - 1) = min 3 ((Y₂ i j : ℕ) - 1) :=
          congrArg Fin.val (congrFun (congrFun hEq2 i) j)
        have hge1 : 1 ≤ (Y₁ i j : ℕ) := (Y₁ i j).2
        have hge2 : 1 ≤ (Y₂ i j : ℕ) := (Y₂ i j).2
        have hle1 : (Y₁ i j : ℕ) ≤ 4 := hY₁ i j
        have hle2 : (Y₂ i j : ℕ) ≤ 4 := hY₂ i j
        change (Y₁ i j : ℕ) = (Y₂ i j : ℕ)
        omega
    have hcard_le : (factorPairsMaxTimes C_yes).ncard ≤ 65536 := by
      have h1 : (factorPairsMaxTimes C_yes).ncard ≤ (Set.univ : Set Box).ncard :=
        Set.ncard_le_ncard_of_injOn toBox (fun _ _ ↦ Set.mem_univ _) hinj Set.finite_univ
      have h2 : (Set.univ : Set Box).ncard = 65536 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        simp [Box]
      omega
    have hsize_ge : 23 ≤ size2InstMaxTimes I_yes := by
      dsimp only [I_yes]
      rw [size2InstMaxTimes_def]
      have h1 := two_mul_sq_sub_one_le_size2MatMaxTimes witnessW1
      have h2 := two_mul_sq_sub_one_le_size2MatMaxTimes witnessW2
      have h3 := two_mul_sq_sub_one_le_size2MatMaxTimes C_yes
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
        List.length_nil]
      omega
    calc (factorPairsMaxTimes C_yes).ncard ≤ 65536 := hcard_le
      _ ≤ 23 ^ (2 ^ 2 + 2) := by decide
      _ ≤ (size2InstMaxTimes I_yes) ^ (2 ^ 2 + 2) := Nat.pow_le_pow_left hsize_ge _
  have hssp_yes : genericSolveSSPMaxTimes 2 I_yes = some true := by
    have hne := genericSolveSSPMaxTimes_ne_none_of_notMem_badGenericSet hyes_good
    cases h : genericSolveSSPMaxTimes 2 I_yes with
    | none => exact absurd h hne
    | some b => exact congrArg some ((genericSolveSSPMaxTimes_sound 2 I_yes b h).mpr hyes_ssp)
  have hkp_yes : genericSolveKPMaxTimes 2 I_yes = some true := by
    have hne := genericSolveKPMaxTimes_ne_none_of_notMem_badGenericSet hyes_good
    cases h : genericSolveKPMaxTimes 2 I_yes with
    | none => exact absurd h hne
    | some b => exact congrArg some ((genericSolveKPMaxTimes_sound 2 I_yes b h).mpr hyes_kp)
  have hssp_no : genericSolveSSPMaxTimes 2 I_no = some false := by
    have hne := genericSolveSSPMaxTimes_ne_none_of_notMem_badGenericSet hno_good
    cases h : genericSolveSSPMaxTimes 2 I_no with
    | none => exact absurd h hne
    | some b =>
      cases b with
      | false => rfl
      | true => exact absurd ((genericSolveSSPMaxTimes_sound 2 I_no true h).mp rfl) hno_ssp
  have hkp_no : genericSolveKPMaxTimes 2 I_no = some false := by
    have hne := genericSolveKPMaxTimes_ne_none_of_notMem_badGenericSet hno_good
    cases h : genericSolveKPMaxTimes 2 I_no with
    | none => exact absurd h hne
    | some b =>
      cases b with
      | false => rfl
      | true => exact absurd ((genericSolveKPMaxTimes_sound 2 I_no true h).mp rfl) hno_kp
  exact ⟨witnessW1, witnessW2, I_yes, I_no, witnessW1_W2_noncomm, rfl, rfl,
    hyes_good, hno_good, hyes_ssp, hyes_kp, hno_ssp, hno_kp,
    hssp_yes, hkp_yes, hssp_no, hkp_no⟩

end Papers.arxiv_2503_09983
