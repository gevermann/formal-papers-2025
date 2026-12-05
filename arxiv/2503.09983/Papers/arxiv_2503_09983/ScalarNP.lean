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

public import Papers.arxiv_2503_09983.BinaryPolyTime
public import Papers.arxiv_2503_09983.Encodings

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar Subset-Sum and Knapsack $\mathrm{NP}$-Completeness and Prime-Encoding Reduction

This module establishes unconditional $\mathrm{NP}$ membership (`Computability.InNP`),
polynomial-time many-one reductions (`Computability.PolyTimeManyOneReducible`),
$\mathrm{NP}$-hardness (`Computability.IsNPHard`), and $\mathrm{NP}$-completeness
(`Computability.IsNPComplete`) for the scalar additive and multiplicative subset-sum and knapsack
reference languages used in Section 3 of Buchinskiy, Kotov, and Treier, *On tropical knapsack-type
problems* (`arXiv:2503.09983`), including the prime-encoding reduction from Exact Cover by 3-Sets
to the multiplicative knapsack problem over positive integers, under standard Lean axioms.

## Main declarations

- **`TropBinSym` and binary instance polynomial-time combinators**:
  `tropBinSymToBits`, `bitsToTropBinSym`, `decodeBinNatSym`,
  `computableInPolyTime_tropBinSym_to_bits`, `computableInPolyTime_bits_to_tropBinSym`,
  `computableInPolyTime_encodeBinaryNat_to_sym`, `computableInPolyTime_decodeBinNatSym`,
  `computableInPolyTime_weightsLength_binNatInst`, `computableInPolyTime_weightGetD_binNatInst`,
  `computableInPolyTime_target_binNatInst`, `computableInPolyTime_weightsLength_binPNatInst`,
  `computableInPolyTime_weightGetD_binPNatInst`, `computableInPolyTime_weightPNatGetD_binPNatInst`,
  `computableInPolyTime_target_binPNatInst`, `computableInPolyTime_mkBinNatInst`, and
  `computableInPolyTime_mkBinPNatInst`.
- **Bounded binary iteration and scalar $\mathrm{NP}$ memberships**:
  `iterNat`, `iterNat_le`, `computableInPolyTime_iterNat`, `evalSubprod_pnatMul_iff_prod`,
  `natAddSSP_inNP`, `natAddSemigroupSSP_inNP`, `natAddKP_inNP`, `natAddSemigroupKP_inNP`,
  `pnatMulSSP_inNP`, `pnatMulSemigroupSSP_inNP`, `pnatMulKP_inNP`, and `pnatMulSemigroupKP_inNP`.

## Source correspondence

- Section 3 (`\label{Lemma21}`–`\label{Lemma24}`, lines 425–613).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_09983

open Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pbinAdd {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd
private lemma pbinMul {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul
private lemma pbinMin {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ min (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMin
private lemma pbinLt {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLt
private lemma pbinLe {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe
private lemma pbinEq {f g : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binEq
private lemma pbinRaw :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma ofEncodeEq {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, g x = eb (f x)) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun x ↦ by simpa [heq x] using M.outputsFun x }⟩
end LocalCombinators

/-! ### Section 1: `TropBinSym`, `encodeBinNatInst`, and `encodeBinPNatInst` Combinators -/

/-- Two-bit encoding of `TropBinSym` compatible with `pairDecode`. -/
def tropBinSymToBits : TropBinSym → List Bool
  | .bit0 => [true, false] | .bit1 => [true, true]
  | .entrySep => [false, false] | .matSep => [false, true]

lemma tropBinSymToBits_def (c : TropBinSym) :
    tropBinSymToBits c = match c with
      | .bit0 => [true, false] | .bit1 => [true, true]
      | .entrySep => [false, false] | .matSep => [false, true] := by cases c <;> rfl

@[simp, grind =] lemma tropBinSymToBits_bit0 : tropBinSymToBits .bit0 = [true, false] := rfl
@[simp, grind =] lemma tropBinSymToBits_bit1 : tropBinSymToBits .bit1 = [true, true] := rfl
@[simp, grind =] lemma tropBinSymToBits_entrySep :
    tropBinSymToBits .entrySep = [false, false] := rfl
@[simp, grind =] lemma tropBinSymToBits_matSep : tropBinSymToBits .matSep = [false, true] := rfl

/-- Decodes a paired Boolean stream into `List TropBinSym` via `pairDecode`. -/
def bitsToTropBinSym (L : List Bool) : List TropBinSym :=
  (pairDecode L).map fun
    | Sum.inl false => .bit0 | Sum.inl true => .bit1
    | Sum.inr false => .entrySep | Sum.inr true => .matSep

lemma bitsToTropBinSym_def (L : List Bool) :
    bitsToTropBinSym L = (pairDecode L).map fun
      | Sum.inl false => .bit0 | Sum.inl true => .bit1
      | Sum.inr false => .entrySep | Sum.inr true => .matSep := rfl

@[simp, grind =]
theorem bitsToTropBinSym_flatMap_tropBinSymToBits (s : List TropBinSym) :
    bitsToTropBinSym (s.flatMap tropBinSymToBits) = s := by
  induction s with
  | nil => simp [bitsToTropBinSym_def]
  | cons c s ih => cases c <;> simpa [bitsToTropBinSym_def] using ih

private def symHighBit : TropBinSym → Bool | .bit0 | .bit1 => true | .entrySep | .matSep => false
private def symLowBit : TropBinSym → Bool | .bit0 | .entrySep => false | .bit1 | .matSep => true

/-- Expanding `List TropBinSym` to 2-bit pairs via `tropBinSymToBits` is computable in polynomial
time. -/
theorem computableInPolyTime_tropBinSym_to_bits :
    ComputableInPolyTime (id : List TropBinSym → List TropBinSym) (id : List Bool → List Bool)
      (fun s ↦ s.flatMap tropBinSymToBits) := by
  let idS := (id : List TropBinSym → List TropBinSym)
  have hpair : ComputableInPolyTime (encodeProdList idS unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ [(p.1.map symHighBit).getD p.2 false, (p.1.map symLowBit).getD p.2 false]) :=
    ((pgetD (pfst.comp (computableInPolyTime_map symHighBit)) psnd).prodMk
      (((pgetD (pfst.comp (computableInPolyTime_map symLowBit)) psnd).prodMk (pconst [])).comp
        computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  refine ((computableInPolyTime_length idS).build_flatMap_bool hpair).of_eq fun s ↦ ?_
  have hrange : s = (List.range s.length).map (fun i ↦ s[i]?.getD .bit0) :=
    List.ext_getElem (by simp) fun i h1 _ ↦ by simp [List.getElem?_eq_getElem h1]
  conv_rhs => rw [hrange, List.flatMap_map]
  refine List.flatMap_congr fun i hi ↦ ?_
  have his : i < s.length := List.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem his,
    Option.map_some, Option.getD_some]
  cases s[i] <;> rfl

/-- Decoding 2-bit pairs into `List TropBinSym` via `bitsToTropBinSym` is computable in polynomial
time. -/
theorem computableInPolyTime_bits_to_tropBinSym :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List TropBinSym → List TropBinSym)
      bitsToTropBinSym :=
  computableInPolyTime_pairDecode.comp (computableInPolyTime_map fun
    | Sum.inl false => TropBinSym.bit0 | Sum.inl true => .bit1
    | Sum.inr false => .entrySep | Sum.inr true => .matSep)

/-- Converting `encodeBinaryNat` to `encodeBinNatSym` is computable in polynomial time. -/
theorem computableInPolyTime_encodeBinaryNat_to_sym :
    ComputableInPolyTime encodeBinaryNat (id : List TropBinSym → List TropBinSym)
      encodeBinNatSym :=
  (computableInPolyTime_map (fun b : Bool ↦ if b then TropBinSym.bit1 else .bit0)).reencode
    fun a ↦ encodeBinNatSym_def a

/-- Decodes the binary digits of a `TropBinSym` list (ignoring delimiter symbols) via
`decodeBits`. -/
def decodeBinNatSym (s : List TropBinSym) : ℕ :=
  decodeBits (s.filterMap fun | .bit0 => some false | .bit1 => some true | _ => none)

lemma decodeBinNatSym_def (s : List TropBinSym) :
    decodeBinNatSym s =
      decodeBits (s.filterMap fun | .bit0 => some false | .bit1 => some true | _ => none) := rfl

@[simp, grind =]
theorem decodeBinNatSym_encodeBinNatSym (a : ℕ) : decodeBinNatSym (encodeBinNatSym a) = a := by
  rw [decodeBinNatSym_def, encodeBinNatSym_def]
  conv_rhs => rw [← decodeBits_encodeBinaryNat a]
  congr 1
  induction encodeBinaryNat a with
  | nil => rfl
  | cons b bs ih => cases b <;> simpa using ih

/-- Decoding `List TropBinSym` into `encodeBinaryNat` via `decodeBinNatSym` is computable in
polynomial time. -/
theorem computableInPolyTime_decodeBinNatSym :
    ComputableInPolyTime (id : List TropBinSym → List TropBinSym) encodeBinaryNat
      decodeBinNatSym :=
  ofEncodeEq ((computableInPolyTime_filterMap
    (fun | TropBinSym.bit0 => some false | .bit1 => some true | _ => none)).comp
      computableInPolyTime_binNormalize) fun _ ↦ rfl

private lemma joinSep_singleton {α : Type*} (sep : α) (b : List α) : joinSep sep [b] = b := rfl
private lemma joinSep_cons_cons {α : Type*} (sep : α) (b b' : List α) (bs : List (List α)) :
    joinSep sep (b :: b' :: bs) = b ++ sep :: joinSep sep (b' :: bs) := rfl

/-- Explicit `flatMap` formula for `joinSep` on any list ending with `last`. -/
theorem joinSep_append_singleton {α : Type*} (sep : α) (bs : List (List α)) (last : List α) :
    joinSep sep (bs ++ [last]) = (bs.flatMap fun b ↦ b ++ [sep]) ++ last := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => simp [joinSep_cons_cons, joinSep_singleton]
    | cons b' bs' =>
      rw [List.cons_append, List.cons_append, joinSep_cons_cons, ← List.cons_append, ih]
      simp [List.append_assoc]

/-- `encodeBinPNatInst` coincides with `encodeBinNatInst` on underlying `ℕ` values. -/
theorem encodeBinPNatInst_eq_encodeBinNatInst (I : TropInst ℕ+) :
    encodeBinPNatInst I = encodeBinNatInst ⟨I.weights.map PNat.val, (I.target : ℕ)⟩ := by
  simp [encodeBinPNatInst_def, encodeBinNatInst_def, List.map_append, Function.comp_def]

private lemma matSep_not_mem_encodeBinNatSym' (a : ℕ) :
    TropBinSym.matSep ∉ encodeBinNatSym a := by
  rw [encodeBinNatSym_def, List.mem_map]; rintro ⟨b, _, h⟩; cases b <;> cases h

private lemma filterMap_matSep_joinSep (bs : List (List TropBinSym)) (last : List TropBinSym)
    (hbs : ∀ b ∈ bs, TropBinSym.matSep ∉ b) (hlast : TropBinSym.matSep ∉ last) :
    (joinSep .matSep (bs ++ [last])).filterMap
        (fun c ↦ if c = .matSep then some () else none) = unaryUnit bs.length := by
  have hno : ∀ u : List TropBinSym, TropBinSym.matSep ∉ u →
      u.filterMap (fun c ↦ if c = .matSep then some () else none) = [] := by
    intro u hu; induction u with
    | nil => rfl
    | cons x xs ih =>
      simp [show x ≠ .matSep from fun h ↦ hu (h ▸ List.mem_cons_self),
        ih fun hm ↦ hu (List.mem_cons_of_mem _ hm)]
  rw [joinSep_append_singleton, List.filterMap_append, hno last hlast, List.append_nil]
  induction bs with
  | nil => simp [unaryUnit_zero]
  | cons b bs ih =>
    rw [List.flatMap_cons, List.filterMap_append, List.filterMap_append,
      hno b (hbs b List.mem_cons_self), List.nil_append]
    simpa [unaryUnit_succ] using congrArg (·.cons ())
      (ih fun u hu ↦ hbs u (List.mem_cons_of_mem _ hu))

/-- Extracting `I.weights.length` in unary from `encodeBinNatInst` is computable in polynomial
time. -/
theorem computableInPolyTime_weightsLength_binNatInst :
    ComputableInPolyTime encodeBinNatInst unaryUnit (fun I ↦ I.weights.length) := by
  refine (computableInPolyTime_filterMap
    (fun c : TropBinSym ↦ if c = .matSep then some () else none)).reencode fun I ↦ ?_
  rw [encodeBinNatInst_def, List.map_append, List.map_singleton,
    filterMap_matSep_joinSep _ _
      (fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨a, _, rfl⟩; exact matSep_not_mem_encodeBinNatSym' a)
      (matSep_not_mem_encodeBinNatSym' I.target)]
  simp

private def nthSegBits : List TropBinSym → ℕ → List Bool
  | [], _ => []
  | .matSep :: _, 0 => []
  | .matSep :: s, r + 1 => nthSegBits s r
  | .bit0 :: s, 0 => false :: nthSegBits s 0
  | .bit1 :: s, 0 => true :: nthSegBits s 0
  | _ :: s, r => nthSegBits s r

private lemma nthSegBits_encodeBinNatSym_append (a : ℕ) :
    nthSegBits (encodeBinNatSym a) 0 = encodeBinaryNat a ∧
      (∀ r, nthSegBits (encodeBinNatSym a) (r + 1) = []) ∧
      (∀ rest, nthSegBits (encodeBinNatSym a ++ .matSep :: rest) 0 = encodeBinaryNat a) ∧
      ∀ rest r, nthSegBits (encodeBinNatSym a ++ .matSep :: rest) (r + 1) = nthSegBits rest r := by
  rw [encodeBinNatSym_def]
  induction encodeBinaryNat a with
  | nil => exact ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | cons b bs ih =>
    refine ⟨?_, fun r ↦ ?_, fun rest ↦ ?_, fun rest r ↦ ?_⟩
    · cases b <;> simpa [nthSegBits] using ih.1
    · cases b <;> simpa [nthSegBits] using ih.2.1 r
    · cases b <;> simpa [nthSegBits] using ih.2.2.1 rest
    · cases b <;> simpa [nthSegBits] using ih.2.2.2 rest r

private lemma nthSegBits_joinSep_encodeBinNatSym (nums : List ℕ) (last r : ℕ) :
    nthSegBits (joinSep .matSep ((nums ++ [last]).map encodeBinNatSym)) r =
      encodeBinaryNat ((nums ++ [last]).getD r 0) := by
  induction nums generalizing r with
  | nil =>
    rw [List.nil_append, List.map_singleton, joinSep_singleton]
    cases r with
    | zero => simpa using (nthSegBits_encodeBinNatSym_append last).1
    | succ r' => simpa using (nthSegBits_encodeBinNatSym_append last).2.1 r'
  | cons a nums ih =>
    have hjoin : joinSep .matSep (((a :: nums) ++ [last]).map encodeBinNatSym) =
        encodeBinNatSym a ++ .matSep :: joinSep .matSep ((nums ++ [last]).map encodeBinNatSym) := by
      rw [List.cons_append, List.map_cons]
      generalize hm : (nums ++ [last]).map encodeBinNatSym = ms
      cases ms with
      | nil => exfalso; have := congrArg List.length hm; simp at this
      | cons _ _ => rfl
    rw [hjoin]
    cases r with
    | zero => simpa using (nthSegBits_encodeBinNatSym_append a).2.2.1 _
    | succ r' => rw [(nthSegBits_encodeBinNatSym_append a).2.2.2, ih r']; simp

private def segIdx (s : List TropBinSym) (p : ℕ) : ℕ :=
  ((List.range p).filter fun q ↦ decide (s[q]? = some .matSep)).length

private def extractSegBits (s : List TropBinSym) (r : ℕ) : List Bool :=
  (List.range s.length).flatMap fun p ↦
    if decide (segIdx s p = r) && decide (s[p]? = some .bit0 ∨ s[p]? = some .bit1) then
      [decide (s[p]? = some .bit1)]
    else []

private lemma extractSegBits_eq_nthSegBits (s : List TropBinSym) (r : ℕ) :
    extractSegBits s r = nthSegBits s r := by
  induction s generalizing r with
  | nil => simp [extractSegBits, nthSegBits]
  | cons c s ih =>
    have hidx : ∀ p, segIdx (c :: s) (p + 1) = (if c = .matSep then 1 else 0) + segIdx s p := by
      intro p; rw [segIdx, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      by_cases hc : c = .matSep <;> simp [hc, segIdx, Function.comp_def, Nat.add_comm]
    rw [extractSegBits, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    have h0 : segIdx (c :: s) 0 = 0 := rfl
    cases c with
    | bit0 =>
      cases r with
      | zero =>
        simp only [h0, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_false,
          decide_true, Bool.and_self, ↓reduceIte, decide_false, List.singleton_append, nthSegBits]
        congr 1; rw [← ih 0, extractSegBits]; exact List.flatMap_congr fun p _ ↦ by simp [hidx p]
      | succ r' =>
        simp only [h0, Nat.zero_ne_add_one, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.nil_append, nthSegBits, ← ih (r' + 1), extractSegBits]
        exact List.flatMap_congr fun p _ ↦ by simp [hidx p]
    | bit1 =>
      cases r with
      | zero =>
        simp only [h0, List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, false_or,
          decide_true, Bool.and_self, ↓reduceIte, List.singleton_append, nthSegBits]
        congr 1; rw [← ih 0, extractSegBits]; exact List.flatMap_congr fun p _ ↦ by simp [hidx p]
      | succ r' =>
        simp only [h0, Nat.zero_ne_add_one, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, List.nil_append, nthSegBits, ← ih (r' + 1), extractSegBits]
        exact List.flatMap_congr fun p _ ↦ by simp [hidx p]
    | entrySep =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_self, decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, nthSegBits, ← ih r,
        extractSegBits]
      exact List.flatMap_congr fun p _ ↦ by simp [hidx p]
    | matSep =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, reduceCtorEq, or_self, decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      cases r with
      | zero => rw [nthSegBits, List.flatMap_eq_nil_iff]; intro p _; simp [hidx p]
      | succ r' =>
        rw [nthSegBits, ← ih r', extractSegBits]
        refine List.flatMap_congr fun p _ ↦ ?_
        have heq : decide (segIdx (.matSep :: s) (p + 1) = r' + 1) = decide (segIdx s p = r') := by
          rw [hidx p]; simp only [↓reduceIte, decide_eq_decide]; omega
        simp only [heq, List.getElem?_cons_succ]

private lemma computableInPolyTime_extractSegBits_matSep :
    ComputableInPolyTime (encodeProdList (id : List TropBinSym → List TropBinSym) unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ nthSegBits p.1 p.2) := by
  let idS := (id : List TropBinSym → List TropBinSym)
  let enc1 := encodeProdList (encodeProdList idS unaryUnit) unaryUnit
  have hs1 : ComputableInPolyTime enc1 idS (fun q ↦ q.1.1) := pfst.comp pfst
  have hisSep := computableInPolyTime_map fun c : TropBinSym ↦ decide (c = .matSep)
  have hisBit := computableInPolyTime_map fun c : TropBinSym ↦ decide (c = .bit0 ∨ c = .bit1)
  have hisOne := computableInPolyTime_map fun c : TropBinSym ↦ decide (c = .bit1)
  have hsepCnt : ComputableInPolyTime enc1 unaryUnit (fun q ↦ segIdx q.1.1 q.2) := by
    refine (psnd.count_lt (pgetD ((pfst.comp hs1).comp hisSep) psnd)).of_eq fun ⟨⟨s, _⟩, p⟩ ↦ ?_
    rw [segIdx]; congr 1; refine List.filter_congr fun k _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases s[k]? <;> simp
  have hcond := (peq hsepCnt (pfst.comp psnd)).and (pgetD (hs1.comp hisBit) psnd)
  have hbody := ComputableInPolyTime.ite hcond
    (((pgetD (hs1.comp hisOne) psnd).prodMk (pconst [])).comp computableInPolyTime_list_cons)
    (pconst [])
  refine ((pfst.comp (computableInPolyTime_length idS)).build_flatMap_bool hbody).of_eq
    fun ⟨s, r⟩ ↦ ?_
  rw [← extractSegBits_eq_nthSegBits, extractSegBits]
  refine List.flatMap_congr fun p hp ↦ ?_
  have hps : p < s.length := List.mem_range.mp hp
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hps, Option.map_some, Option.getD_some, Option.some.injEq]

private lemma binNatInst_raw :
    ComputableInPolyTime encodeBinNatInst (id : List TropBinSym → List TropBinSym)
      encodeBinNatInst :=
  (computableInPolyTime_id (id : List TropBinSym → List TropBinSym)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_itemGetD_binNatInst :
    ComputableInPolyTime (encodeProdList encodeBinNatInst unaryUnit) encodeBinaryNat
      (fun p ↦ (p.1.weights ++ [p.1.target]).getD p.2 0) := by
  refine ofEncodeEq
    (((pfst.comp binNatInst_raw).prodMk psnd).comp computableInPolyTime_extractSegBits_matSep)
    fun ⟨I, r⟩ ↦ ?_
  dsimp only [Function.comp_apply]; rw [encodeBinNatInst_def, nthSegBits_joinSep_encodeBinNatSym]

/-- Extracting `I.weights.getD i 0` in `encodeBinaryNat` from `encodeBinNatInst` is computable in
polynomial time. -/
theorem computableInPolyTime_weightGetD_binNatInst :
    ComputableInPolyTime (encodeProdList encodeBinNatInst unaryUnit) encodeBinaryNat
      (fun p ↦ p.1.weights.getD p.2 0) := by
  refine (ComputableInPolyTime.ite
    (plt psnd (pfst.comp computableInPolyTime_weightsLength_binNatInst))
    computableInPolyTime_itemGetD_binNatInst (pconst 0)).of_eq fun ⟨I, i⟩ ↦ ?_
  by_cases hi : i < I.weights.length
  · simp [hi, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  · simp [hi, List.getD_eq_getElem?_getD]

/-- Extracting `I.target` in `encodeBinaryNat` from `encodeBinNatInst` is computable in polynomial
time. -/
theorem computableInPolyTime_target_binNatInst :
    ComputableInPolyTime encodeBinNatInst encodeBinaryNat (fun I ↦ I.target) := by
  refine (((computableInPolyTime_id encodeBinNatInst).prodMk
    computableInPolyTime_weightsLength_binNatInst).comp
      computableInPolyTime_itemGetD_binNatInst).of_eq fun I ↦ ?_
  simp [List.getD_eq_getElem?_getD]

private lemma binPNatToBinNat :
    ComputableInPolyTime encodeBinPNatInst encodeBinNatInst
      (fun I ↦ ⟨I.weights.map PNat.val, (I.target : ℕ)⟩) :=
  (computableInPolyTime_id (id : List TropBinSym → List TropBinSym)).reencode fun I ↦
    (encodeBinPNatInst_eq_encodeBinNatInst I).symm

/-- Extracting `I.weights.length` in unary from `encodeBinPNatInst` is computable in polynomial
time. -/
theorem computableInPolyTime_weightsLength_binPNatInst :
    ComputableInPolyTime encodeBinPNatInst unaryUnit (fun I ↦ I.weights.length) :=
  (binPNatToBinNat.comp computableInPolyTime_weightsLength_binNatInst).of_eq fun I ↦ by simp

/-- Extracting `(I.weights.map PNat.val).getD i 0` in `encodeBinaryNat` from `encodeBinPNatInst`
is computable in polynomial time. -/
theorem computableInPolyTime_weightGetD_binPNatInst :
    ComputableInPolyTime (encodeProdList encodeBinPNatInst unaryUnit) encodeBinaryNat
      (fun p ↦ (p.1.weights.map PNat.val).getD p.2 0) :=
  (((pfst.comp binPNatToBinNat).prodMk psnd).comp computableInPolyTime_weightGetD_binNatInst).of_eq
    fun ⟨_, _⟩ ↦ rfl

/-- Extracting `((I.weights.getD i 1) : ℕ)` in `encodeBinaryNat` from `encodeBinPNatInst` is
computable in polynomial time. -/
theorem computableInPolyTime_weightPNatGetD_binPNatInst :
    ComputableInPolyTime (encodeProdList encodeBinPNatInst unaryUnit) encodeBinaryNat
      (fun p ↦ ((p.1.weights.getD p.2 1 : ℕ+) : ℕ)) := by
  refine (ComputableInPolyTime.ite
    (plt psnd (pfst.comp computableInPolyTime_weightsLength_binPNatInst))
    computableInPolyTime_weightGetD_binPNatInst (pconst 1)).of_eq fun ⟨I, i⟩ ↦ ?_
  by_cases hi : i < I.weights.length <;> simp [hi, List.getD_eq_getElem?_getD]

/-- Extracting `(I.target : ℕ)` in `encodeBinaryNat` from `encodeBinPNatInst` is computable in
polynomial time. -/
theorem computableInPolyTime_target_binPNatInst :
    ComputableInPolyTime encodeBinPNatInst encodeBinaryNat (fun I ↦ (I.target : ℕ)) :=
  binPNatToBinNat.comp computableInPolyTime_target_binNatInst

private lemma computableInPolyTime_pairedBinBits {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ (encodeBinaryNat (f x)).flatMap fun b ↦ [true, b]) := by
  have hraw := hf.comp pbinRaw
  have hpair := ((pconst true).prodMk (((pgetD (pfst.comp hraw) psnd).prodMk (pconst [])).comp
    computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  refine ((hraw.comp (computableInPolyTime_length id)).build_flatMap_bool hpair).of_eq fun x ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  have hrange : encodeBinaryNat (f x) = (List.range (encodeBinaryNat (f x)).length).map
      fun i ↦ (encodeBinaryNat (f x)).getD i false :=
    List.ext_getElem (by simp) fun i h1 _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_rhs => rw [hrange, List.flatMap_map]

private lemma flatMap_tropBinSymToBits_encodeBinNatSym (a : ℕ) :
    (encodeBinNatSym a).flatMap tropBinSymToBits =
      (encodeBinaryNat a).flatMap fun b ↦ [true, b] := by
  rw [encodeBinNatSym_def, List.flatMap_map]; exact List.flatMap_congr fun b _ ↦ by cases b <;> rfl

/-- Polynomial-time constructor for `encodeBinNatInst` from a unary item count `n`, an indexed
binary weight generator `w`, and a binary target `t`. -/
theorem computableInPolyTime_mkBinNatInst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {w : α × ℕ → ℕ} {t : α → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hw : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat w)
    (ht : ComputableInPolyTime ea encodeBinaryNat t) :
    ComputableInPolyTime ea encodeBinNatInst
      (fun x ↦ ⟨(List.range (n x)).map fun i ↦ w (x, i), t x⟩) := by
  have hwBits := papp (computableInPolyTime_pairedBinBits hw) (pconst [false, true])
  have hallBits := papp (hn.build_flatMap_bool hwBits) (computableInPolyTime_pairedBinBits ht)
  refine ofEncodeEq (hallBits.comp computableInPolyTime_bits_to_tropBinSym) fun x ↦ ?_
  dsimp only [Function.comp_apply]
  have heq : (encodeBinNatInst ⟨(List.range (n x)).map fun i ↦ w (x, i), t x⟩).flatMap
      tropBinSymToBits =
      ((List.range (n x)).flatMap fun i ↦
        (encodeBinaryNat (w (x, i))).flatMap (fun b ↦ [true, b]) ++ [false, true]) ++
      (encodeBinaryNat (t x)).flatMap (fun b ↦ [true, b]) := by
    rw [encodeBinNatInst_def]; dsimp only
    rw [List.map_append, List.map_singleton, joinSep_append_singleton,
      List.flatMap_append, List.flatMap_assoc, List.flatMap_map, List.flatMap_map,
      flatMap_tropBinSymToBits_encodeBinNatSym]
    congr 1; refine List.flatMap_congr fun i _ ↦ ?_
    rw [List.flatMap_append, flatMap_tropBinSymToBits_encodeBinNatSym]; rfl
  rw [← heq, bitsToTropBinSym_flatMap_tropBinSymToBits]

/-- Polynomial-time constructor for `encodeBinPNatInst` from a unary item count `n`, an indexed
positive binary weight generator `w`, and a positive binary target `t`. -/
theorem computableInPolyTime_mkBinPNatInst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {w : α × ℕ → ℕ+} {t : α → ℕ+}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hw : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat (fun p ↦ (w p : ℕ)))
    (ht : ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (t x : ℕ))) :
    ComputableInPolyTime ea encodeBinPNatInst
      (fun x ↦ ⟨(List.range (n x)).map fun i ↦ w (x, i), t x⟩) := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_mkBinNatInst hn hw ht) with ⟨M⟩
  refine computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ ?_ }⟩
  have hout := M.outputsFun x
  have heq : encodeBinPNatInst ⟨(List.range (n x)).map fun i ↦ w (x, i), t x⟩ =
      encodeBinNatInst ⟨(List.range (n x)).map fun i ↦ (w (x, i) : ℕ), (t x : ℕ)⟩ := by
    rw [encodeBinPNatInst_eq_encodeBinNatInst, List.map_map]; rfl
  rwa [← heq] at hout

/-! ### Section 2: Bounded Binary Iteration and Scalar $\mathrm{NP}$ Memberships -/

/-- Bounded `k`-step natural-number iteration starting at `init x` with transition `step`. -/
def iterNat {α : Type} (step : (α × ℕ) × ℕ → ℕ) (init : α → ℕ) (x : α) : ℕ → ℕ
  | 0 => init x
  | k + 1 => step ((x, k), iterNat step init x k)

lemma iterNat_zero {α : Type} (step : (α × ℕ) × ℕ → ℕ) (init : α → ℕ) (x : α) :
    iterNat step init x 0 = init x := rfl

lemma iterNat_succ {α : Type} (step : (α × ℕ) × ℕ → ℕ) (init : α → ℕ) (x : α) (k : ℕ) :
    iterNat step init x (k + 1) = step ((x, k), iterNat step init x k) := rfl

lemma iterNat_le {α : Type} (step : (α × ℕ) × ℕ → ℕ) (init : α → ℕ) (x : α) (B : ℕ)
    (h0 : init x ≤ B) (hs : ∀ i acc, step ((x, i), acc) ≤ B) (k : ℕ) :
    iterNat step init x k ≤ B := by
  cases k <;> simp [iterNat, h0, hs]

/-- Bounded `k`-step iteration over `encodeBinaryNat` with polynomial-time `n`, `init`, `step`,
and bit-length bound `iterNat step init x k < 2 ^ P.eval (ea x).length` is in
`ComputableInPolyTime`. -/
theorem computableInPolyTime_iterNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {n : α → ℕ} {init : α → ℕ} {step : (α × ℕ) × ℕ → ℕ}
    (hn : ComputableInPolyTime ea unaryUnit n)
    (hinit : ComputableInPolyTime ea encodeBinaryNat init)
    (hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) encodeBinaryNat) encodeBinaryNat step)
    (P : Polynomial ℕ)
    (hbnd : ∀ x k, k ≤ n x → iterNat step init x k < 2 ^ (P.eval (ea x).length)) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ iterNat step init x (n x)) := by
  let encS := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  have hrawInit := hinit.comp pbinRaw
  have hacc : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ decodeBits q.2) :=
    ofEncodeEq (psnd.comp computableInPolyTime_binNormalize) fun _ ↦ rfl
  have hrawStep : ComputableInPolyTime encS (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNat (step (q.1, decodeBits q.2))) :=
    ((pfst.prodMk hacc).comp hstep).comp pbinRaw
  have heq_iter : ∀ x k, iterUnary (fun q ↦ encodeBinaryNat (step (q.1, decodeBits q.2)))
      (encodeBinaryNat ∘ init) x k = encodeBinaryNat (iterNat step init x k) := by
    intro x k; induction k with
    | zero => simp [iterUnary_zero, iterNat]
    | succ k ih => rw [iterUnary_succ, ih, decodeBits_encodeBinaryNat, iterNat]
  have hiter := hn.iterate_unary hrawInit hrawStep P fun x j hj ↦ by
    rw [heq_iter]; exact length_encodeBinaryNat_le_of_lt_two_pow (hbnd x j hj)
  exact ofEncodeEq (hiter.comp computableInPolyTime_binNormalize) fun x ↦ by
    dsimp only [Function.comp_apply]; rw [heq_iter, decodeBits_encodeBinaryNat]

private lemma getD_append_left' {u v : List Bool} {k : ℕ} (hk : k < u.length) :
    (u ++ v).getD k false = u.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getD_append_right' (u v : List Bool) (k : ℕ) :
    (u ++ v).getD (u.length + k) false = v.getD k false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right u.length k), Nat.add_sub_cancel_left]

private lemma evalSubprod_eq_ite_prod {M : Type*} [CommMonoid M]
    (pow : M → ℕ → M) (hpow0 : ∀ a, pow a 0 = 1) {ws : List M} {exps : List ℕ}
    (hlen : exps.length = ws.length) :
    evalSubprod (· * ·) pow ws exps =
      if exps.sum = 0 then none else some ((List.zipWith pow ws exps).prod) := by
  induction ws generalizing exps with
  | nil => cases exps <;> simp at hlen ⊢
  | cons w ws ih =>
    cases exps with
    | nil => simp at hlen
    | cons x xs =>
      have hlen' : xs.length = ws.length := by simpa using hlen
      cases x with
      | zero =>
        rw [evalSubprod_cons_zero, ih hlen', List.sum_cons, Nat.zero_add,
          List.zipWith_cons_cons, List.prod_cons, hpow0, one_mul]
      | succ y =>
        rw [evalSubprod_cons_succ, ih hlen', List.sum_cons, List.zipWith_cons_cons,
          List.prod_cons]
        have hpos : y + 1 + xs.sum ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hpos h).elim]
        by_cases hxs : xs.sum = 0
        · have hrep : xs = List.replicate ws.length 0 :=
            List.ext_getElem (by simp [hlen']) fun i h1 _ ↦ by
              simpa using List.sum_eq_zero_iff.mp hxs xs[i] (List.getElem_mem h1)
          have hprod1 : (List.zipWith pow ws (List.replicate ws.length 0)).prod = 1 := by
            clear ih hlen hlen' hxs hrep
            induction ws with
            | nil => simp
            | cons u us ihu => simp [List.replicate_succ, hpow0, ihu]
          simp [hrep, hprod1]
        · simp [hxs]

private lemma evalSubprod_commMonoid_iff {M : Type*} [CommMonoid M]
    (pow : M → ℕ → M) (hpow0 : ∀ a, pow a 0 = 1) {ws : List M} {exps : List ℕ}
    (hlen : exps.length = ws.length) {c : M} :
    evalSubprod (· * ·) pow ws exps = some c ↔
      exps.sum ≠ 0 ∧ (List.zipWith pow ws exps).prod = c := by
  rw [evalSubprod_eq_ite_prod pow hpow0 hlen]; by_cases h : exps.sum = 0 <;> simp [h]

private lemma evalSubprod_natAdd_iff_sum {ws exps : List ℕ} (hlen : exps.length = ws.length)
    {c : ℕ} :
    evalSubprod (· + ·) (fun w x ↦ x * w) ws exps = some c ↔
      exps.sum ≠ 0 ∧ (List.zipWith (fun w x ↦ x * w) ws exps).sum = c := by
  have hhom := evalSubprod_map (S := ℕ) (T := Multiplicative ℕ) (· + ·) (fun w x ↦ x * w)
    (· * ·) (fun w x ↦ w ^ x) Multiplicative.ofAdd (fun _ _ ↦ rfl)
    (fun w x _ ↦ by simp [← ofAdd_nsmul]) ws exps
  have hinj : ∀ o : Option ℕ, o = some c ↔ o.map Multiplicative.ofAdd =
      some (Multiplicative.ofAdd c) := fun o ↦ by cases o <;> simp
  have hlen_m : exps.length = (ws.map Multiplicative.ofAdd).length := by simp [hlen]
  have hprod : ∀ (us xs : List ℕ),
      (List.zipWith (fun (w : Multiplicative ℕ) x ↦ w ^ x)
        (us.map Multiplicative.ofAdd) xs).prod =
        Multiplicative.ofAdd ((List.zipWith (fun w x ↦ x * w) us xs).sum) := by
    intro us; induction us with
    | nil => simp
    | cons u us ih =>
      intro xs; cases xs with
      | nil => simp
      | cons x xs =>
        rw [List.map_cons, List.zipWith_cons_cons, List.prod_cons, ih xs,
          List.zipWith_cons_cons, List.sum_cons, ofAdd_add]
        simp [← ofAdd_nsmul]
  rw [hinj, hhom, evalSubprod_commMonoid_iff (fun w x ↦ w ^ x) (fun _ ↦ pow_zero _) hlen_m]
  exact and_congr Iff.rfl (by rw [hprod ws exps, Multiplicative.ofAdd.injective.eq_iff])

/-- Characterization of nonempty multiplicative subproduct evaluation over `ℕ+`. -/
theorem evalSubprod_pnatMul_iff_prod {ws : List ℕ+} {exps : List ℕ}
    (hlen : exps.length = ws.length) {c : ℕ+} :
    evalSubprod (· * ·) (fun w x ↦ w ^ x) ws exps = some c ↔
      exps.sum ≠ 0 ∧
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws exps).prod = (c : ℕ) := by
  rw [evalSubprod_commMonoid_iff (fun (w : ℕ+) x ↦ w ^ x) (fun _ ↦ pow_zero _) hlen]
  refine and_congr Iff.rfl ?_
  rw [← PNat.coe_inj]
  have hprod : ∀ (us : List ℕ+) (xs : List ℕ),
      (((List.zipWith (fun (w : ℕ+) x ↦ w ^ x) us xs).prod : ℕ+) : ℕ) =
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) us xs).prod := by
    intro us; induction us with
    | nil => simp
    | cons u us ih => intro xs; cases xs <;> simp [ih]
  rw [hprod]

private lemma normExps_props {α : Type*} (isUnitWt : α → Bool) (ws : List α) (xs : List ℕ)
    (hxs : xs.length = ws.length) :
    let ys := List.zipWith (fun w x ↦ if isUnitWt w then min x 1 else x) ws xs
    ys.length = ws.length ∧ (ys.sum = 0 ↔ xs.sum = 0) ∧
      ((∀ x ∈ xs, x ≤ 1) → ∀ y ∈ ys, y ≤ 1) := by
  induction ws generalizing xs with
  | nil => cases xs <;> simp at hxs ⊢
  | cons w ws ih =>
    cases xs with
    | nil => simp at hxs
    | cons x xs =>
      obtain ⟨hl, h0, h01⟩ := ih xs (by simpa using hxs)
      refine ⟨by simp [hl], ?_, ?_⟩
      · simp only [List.zipWith_cons_cons, List.sum_cons, Nat.add_eq_zero_iff]
        refine and_congr ?_ h0; by_cases h : isUnitWt w = true <;> simp [h]
      · intro hle y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · have hx1 := hle x List.mem_cons_self; by_cases h : isUnitWt w = true <;> simp [h, hx1]
        · exact h01 (fun z hz ↦ hle z (List.mem_cons_of_mem _ hz)) y hy'

private lemma map_range_all_le_one_iff (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).all fun i ↦ decide (f i ≤ 1)) = true ↔
      ∀ x ∈ (List.range n).map f, x ≤ 1 := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  refine ⟨fun h x hx ↦ ?_, fun h i hi ↦ h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)⟩
  rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩; exact h i (List.mem_range.mp hi)

private lemma map_range_any_pos_iff (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).any fun i ↦ decide (1 ≤ f i)) = true ↔
      ((List.range n).map f).sum ≠ 0 := by
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq, ne_eq, List.sum_eq_zero_iff]
  refine ⟨fun ⟨i, hi, h1⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
  · have := h0 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩); omega
  · by_contra hall; push Not at hall
    exact hne fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨i, hi, rfl⟩; have := hall i (List.mem_range.mp hi); omega

/-- Extracts the `i`-th `W`-bit LSB-first exponent block from a packed witness bit-string `w`. -/
def binWitExp (w : List Bool) (W i : ℕ) : ℕ :=
  decodeBits ((List.range W).map fun j ↦ w.getD (i * W + j) false)

lemma binWitExp_pad (exps : List ℕ) (W : ℕ)
    (hW : ∀ x ∈ exps, (encodeBinaryNat x).length ≤ W) :
    let w := exps.flatMap fun x ↦
      encodeBinaryNat x ++ List.replicate (W - (encodeBinaryNat x).length) false
    w.length = exps.length * W ∧
      ∀ (i : ℕ) (hi : i < exps.length), binWitExp w W i = exps[i]'hi := by
  induction exps with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hlen, hget⟩ := ih fun y hy ↦ hW y (List.mem_cons_of_mem _ hy)
    let chunk := encodeBinaryNat x ++ List.replicate (W - (encodeBinaryNat x).length) false
    have hclen : chunk.length = W := by have := hW x List.mem_cons_self; simp [chunk]; omega
    refine ⟨by
      rw [List.flatMap_cons, List.length_append, hclen, hlen]; simp [Nat.add_one_mul]; ring,
      fun i hi ↦ ?_⟩
    cases i with
    | zero =>
      dsimp only [binWitExp]
      have hblk : ((List.range W).map fun j ↦
          (chunk ++ xs.flatMap fun y ↦
            encodeBinaryNat y ++ List.replicate (W - (encodeBinaryNat y).length) false).getD
            (0 * W + j) false) = chunk :=
        List.ext_getElem (by simp [hclen]) fun j hj1 hj2 ↦ by
          have hjc : j < chunk.length := by simpa [hclen] using hj1
          simp only [List.getElem_map, List.getElem_range, Nat.zero_mul, Nat.zero_add]
          rw [getD_append_left' hjc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
            Option.getD_some]
      change decodeBits ((List.range W).map _) = x
      rw [List.flatMap_cons, hblk]; simp [chunk, decodeBits_append]
    | succ i' =>
      dsimp only [binWitExp]
      rw [List.flatMap_cons, List.getElem_cons_succ, ← hget i' (by simpa using hi)]
      congr 1; refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [show (i' + 1) * W + j = chunk.length + (i' * W + j) by rw [hclen]; ring,
        getD_append_right']

lemma computableInPolyTime_binWitExp_of {α : Type} {ea : α → List TropBinSym} :
    ComputableInPolyTime
      (encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit)
      encodeBinaryNat (fun q ↦ binWitExp q.1.2 (ea q.1.1).length q.2) := by
  let enc1 := encodeProdList (encodeProdList ea (id : List Bool → List Bool)) unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hW : ComputableInPolyTime enc1 unaryUnit (fun q ↦ (ea q.1.1).length) :=
    (pfst.comp pfst).comp (computableInPolyTime_length ea)
  have hw2 : ComputableInPolyTime enc2 (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  exact ofEncodeEq ((hW.build_bool_list
    (pgetD hw2 (padd (pmul (pfst.comp psnd) (pfst.comp hW)) psnd))).comp
      computableInPolyTime_binNormalize) fun _ ↦ rfl

/-! #### Additive Scalar $\mathrm{NP}$ Engine -/

private def natSumStepN (q : ((TropInst ℕ × List Bool) × ℕ) × ℕ) : ℕ :=
  let I' := q.1.1.1
  min (q.2 + min (binWitExp q.1.1.2 (encodeBinNatInst I').length q.1.2 *
    I'.weights.getD q.1.2 0) (I'.target + 1)) (I'.target + 1)

private def clampedNatSum (I : TropInst ℕ) (w : List Bool) : ℕ :=
  iterNat natSumStepN (fun _ ↦ 0) (I, w) I.weights.length

private lemma clampedNatSum_spec (I : TropInst ℕ) (w : List Bool) :
    clampedNatSum I w =
      min ((List.zipWith (fun wt x ↦ x * wt) I.weights
        ((List.range I.weights.length).map (binWitExp w (encodeBinNatInst I).length))).sum)
        (I.target + 1) := by
  let W := (encodeBinNatInst I).length
  have hinv : ∀ k ≤ I.weights.length,
      iterNat natSumStepN (fun _ ↦ 0) (I, w) k =
        min ((List.zipWith (fun wt x ↦ x * wt)
          (I.weights.take k) ((List.range k).map (binWitExp w W))).sum) (I.target + 1) := by
    intro k; induction k with
    | zero => intro _; simp [iterNat]
    | succ k ih =>
      intro hk; have hlt : k < I.weights.length := by omega
      rw [iterNat, ih (by omega)]; dsimp only [natSumStepN]
      rw [List.take_succ_eq_append_getElem hlt, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, List.zipWith_append (by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]),
        List.sum_append]
      simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
        Nat.add_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, W]
      omega
  simpa [clampedNatSum, W] using hinv I.weights.length le_rfl

private lemma computableInPolyTime_clampedNatSum :
    ComputableInPolyTime (encodeProdList encodeBinNatInst (id : List Bool → List Bool))
      encodeBinaryNat (fun p ↦ clampedNatSum p.1 p.2) := by
  let enc := encodeProdList encodeBinNatInst (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) encodeBinaryNat
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.weights.length) :=
    pfst.comp computableInPolyTime_weightsLength_binNatInst
  have hcap : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ q.1.1.1.target + 1) :=
    pbinAdd (((pfst.comp pfst).comp pfst).comp computableInPolyTime_target_binNatInst) (pconst 1)
  have hexp : ComputableInPolyTime encS encodeBinaryNat _ :=
    pfst.comp computableInPolyTime_binWitExp_of
  have hwt : ComputableInPolyTime encS encodeBinaryNat _ :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_weightGetD_binNatInst
  have hstep : ComputableInPolyTime encS encodeBinaryNat natSumStepN :=
    (pbinMin (pbinAdd psnd (pbinMin (pbinMul hexp hwt) hcap)) hcap).of_eq fun _ ↦ rfl
  refine computableInPolyTime_iterNat hn (pconst 0) hstep (Polynomial.X + Polynomial.C 1)
    fun ⟨I, w⟩ k _ ↦ (iterNat_le natSumStepN (fun _ ↦ 0) (I, w) (I.target + 1)
      (Nat.zero_le _) (fun _ _ ↦ Nat.min_le_right _ _) k).trans_lt ?_
  simp only [length_encodeProdList, id_eq, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  have ht_lt : I.target < 2 ^ (encodeBinNatInst I).length :=
    (lt_two_pow_length_encodeBinaryNat I.target).trans_le (Nat.pow_le_pow_right (by decide)
      (by
        rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinNatInst, size2InstNat_def]
        omega))
  have hpow : 2 ^ ((encodeBinNatInst I).length + 1) ≤
      2 ^ ((encodeBinNatInst I).length + w.length + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ'] at hpow; omega

private lemma exists_bounded_natAdd_witness {I : TropInst ℕ} {exps : List ℕ}
    (hlen : exps.length = I.weights.length)
    (hsum : (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target) :
    ∃ exps' : List ℕ,
      exps'.length = I.weights.length ∧ (exps'.sum = 0 ↔ exps.sum = 0) ∧
      ((∀ x ∈ exps, x ≤ 1) → ∀ y ∈ exps', y ≤ 1) ∧
      (List.zipWith (fun w x ↦ x * w) I.weights exps').sum = I.target ∧
      ∀ y ∈ exps', (encodeBinaryNat y).length ≤ (encodeBinNatInst I).length := by
  let exps' := List.zipWith (fun w x ↦ if decide (w = 0) then min x 1 else x) I.weights exps
  have hnp := normExps_props (fun w ↦ decide (w = 0)) I.weights exps hlen
  have hlen' : exps'.length = I.weights.length := hnp.1
  have hsm_gen : ∀ (ws xs : List ℕ),
      (List.zipWith (fun w x ↦ x * w) ws
        (List.zipWith (fun w x ↦ if decide (w = 0) then min x 1 else x) ws xs)).sum =
        (List.zipWith (fun w x ↦ x * w) ws xs).sum := by
    intro ws; induction ws with
    | nil => simp
    | cons w ws ih =>
      intro xs; cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.zipWith_cons_cons, List.sum_cons, ih xs]
        congr 1; by_cases hw : w = 0 <;> simp [hw]
  refine ⟨exps', hlen', hnp.2.1, hnp.2.2, (hsm_gen I.weights exps).trans hsum, fun y hy ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hiw : i < I.weights.length := hi.trans_eq hlen'
  have hix : i < exps.length := hiw.trans_eq hlen.symm
  by_cases hw0 : I.weights[i]'hiw = 0
  · have hexp_eq : exps'[i] = min (exps[i]'hix) 1 := by simp [exps', hw0]
    rw [hexp_eq, length_encodeBinaryNat_eq_size2Nat, length_encodeBinNatInst, size2InstNat_def]
    have hs : size2Nat (min (exps[i]'hix) 1) ≤ 1 := by
      have := Nat.min_le_right (exps[i]'hix) 1
      rcases (by omega : min (exps[i]'hix) 1 = 0 ∨ min (exps[i]'hix) 1 = 1) with h | h <;> simp [h]
    omega
  · have hexp_eq : exps'[i] = exps[i]'hix := by simp [exps', hw0]
    rw [hexp_eq, length_encodeBinaryNat_eq_size2Nat, length_encodeBinNatInst, size2InstNat_def]
    have hmem : (exps[i]'hix) * (I.weights[i]'hiw) ∈
        List.zipWith (fun w x ↦ x * w) I.weights exps := by
      have hiz : i < (List.zipWith (fun w x ↦ x * w) I.weights exps).length := by simp [hlen, hiw]
      exact (List.getElem_zipWith (l := I.weights) (l' := exps) (i := i) (h := hiz)) ▸
        List.getElem_mem hiz
    have hx_le : exps[i]'hix ≤ I.target :=
      (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hw0)).trans
        ((List.le_sum_of_mem hmem).trans_eq hsum)
    have hmono := size2Nat_mono hx_le; omega

private lemma natAdd_inNP_of_pred {L : Set (TropInst ℕ)} {P : List ℕ → Prop}
    {chk : TropInst ℕ × List Bool → Bool}
    (hchk : ComputableInPolyTime
      (encodeProdList encodeBinNatInst (id : List Bool → List Bool)) encodeBool chk)
    (hL : ∀ I, I ∈ L ↔ ∃ exps : List ℕ, exps.length = I.weights.length ∧ P exps ∧
      (List.zipWith (fun w x ↦ x * w) I.weights exps).sum = I.target)
    (hP_norm : ∀ {exps exps' : List ℕ},
      (exps'.sum = 0 ↔ exps.sum = 0) → ((∀ x ∈ exps, x ≤ 1) → ∀ y ∈ exps', y ≤ 1) →
        P exps → P exps')
    (hchk_iff : ∀ I w,
      chk (I, w) = true ↔
        P ((List.range I.weights.length).map (binWitExp w (encodeBinNatInst I).length))) :
    InNP encodeBinNatInst L := by
  have hV := (pbinEq computableInPolyTime_clampedNatSum
    (pfst.comp computableInPolyTime_target_binNatInst)).and hchk
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, _, hV, fun I ↦ ?_⟩
  rw [hL I]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · rintro ⟨exps, hlen, hP, hsum⟩
    obtain ⟨exps', hlen', h0, h01, hsum', hbnd⟩ := exists_bounded_natAdd_witness hlen hsum
    let W := (encodeBinNatInst I).length
    have hpad := binWitExp_pad exps' W hbnd
    let w := exps'.flatMap fun x ↦
      encodeBinaryNat x ++ List.replicate (W - (encodeBinaryNat x).length) false
    have hexps_eq : (List.range I.weights.length).map (binWitExp w W) = exps' :=
      List.ext_getElem (by simp [hlen']) fun i _ h2 ↦ by
        simp only [List.getElem_map, List.getElem_range]; exact hpad.2 i h2
    refine ⟨w, ?_, ?_, ?_⟩
    · have hnW : I.weights.length ≤ W := by
        dsimp only [W]; rw [length_encodeBinNatInst, size2InstNat_def]; omega
      rw [hpad.1, hlen', sq]; exact Nat.mul_le_mul_right W hnW
    · rw [clampedNatSum_spec, hexps_eq, hsum']; omega
    · rw [hchk_iff, hexps_eq]; exact hP_norm h0 h01 hP
  · rintro ⟨w, _, hVw, hcw⟩
    rw [clampedNatSum_spec] at hVw
    refine ⟨(List.range I.weights.length).map (binWitExp w (encodeBinNatInst I).length),
      by simp, (hchk_iff I w).mp hcw, by omega⟩

/-- `natAddKP` belongs to `InNP encodeBinNatInst`. -/
theorem natAddKP_inNP : InNP encodeBinNatInst natAddKP :=
  natAdd_inNP_of_pred (P := fun _ ↦ True) (pconst true)
    (fun I ↦ by simp [mem_natAddKP_iff]) (fun _ _ h ↦ h) (fun _ _ ↦ by simp)

/-- `natAddSemigroupKP` belongs to `InNP encodeBinNatInst`. -/
theorem natAddSemigroupKP_inNP : InNP encodeBinNatInst natAddSemigroupKP :=
  natAdd_inNP_of_pred (P := fun exps ↦ exps.sum ≠ 0)
    ((pfst.comp (ea := encodeProdList encodeBinNatInst (id : List Bool → List Bool))
      computableInPolyTime_weightsLength_binNatInst).exists_lt
      (pbinLe (pconst 1) computableInPolyTime_binWitExp_of))
    (fun I ↦ by
      rw [mem_natAddSemigroupKP_iff]
      exact exists_congr fun _ ↦ and_congr_right fun hlen ↦ evalSubprod_natAdd_iff_sum hlen)
    (fun h0 _ hne h ↦ hne (h0.mp h))
    (fun I _ ↦ map_range_any_pos_iff _ I.weights.length)

/-- `natAddSSP` belongs to `InNP encodeBinNatInst`. -/
theorem natAddSSP_inNP : InNP encodeBinNatInst natAddSSP :=
  natAdd_inNP_of_pred (P := fun exps ↦ ∀ x ∈ exps, x ≤ 1)
    ((pfst.comp (ea := encodeProdList encodeBinNatInst (id : List Bool → List Bool))
      computableInPolyTime_weightsLength_binNatInst).forall_lt
      (pbinLe computableInPolyTime_binWitExp_of (pconst 1)))
    (fun I ↦ by simp [mem_natAddSSP_iff]) (fun _ h01 h ↦ h01 h)
    (fun I _ ↦ map_range_all_le_one_iff _ I.weights.length)

/-- `natAddSemigroupSSP` belongs to `InNP encodeBinNatInst`. -/
theorem natAddSemigroupSSP_inNP : InNP encodeBinNatInst natAddSemigroupSSP := by
  let hn := pfst.comp (ea := encodeProdList encodeBinNatInst (id : List Bool → List Bool))
    computableInPolyTime_weightsLength_binNatInst
  refine natAdd_inNP_of_pred (P := fun exps ↦ (∀ x ∈ exps, x ≤ 1) ∧ exps.sum ≠ 0)
    ((hn.forall_lt (pbinLe computableInPolyTime_binWitExp_of (pconst 1))).and
      (hn.exists_lt (pbinLe (pconst 1) computableInPolyTime_binWitExp_of)))
    (fun I ↦ ?_) (fun h0 h01 ⟨h1, h2⟩ ↦ ⟨h01 h1, fun hz ↦ h2 (h0.mp hz)⟩)
    (fun _ _ ↦ by
      simp only [Bool.and_eq_true]
      exact and_congr (map_range_all_le_one_iff _ _) (map_range_any_pos_iff _ _))
  rw [mem_natAddSemigroupSSP_iff]
  exact exists_congr fun _ ↦ and_congr_right fun hlen ↦ by
    rw [evalSubprod_natAdd_iff_sum hlen, and_assoc]

/-! #### Multiplicative Scalar $\mathrm{NP}$ Engine -/

private lemma filter_range_lt_eq_min (W s : ℕ) :
    ((List.range W).filter fun k ↦ decide (k < s)).length = min s W := by
  induction W with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hsm : m < s <;> simp [hsm] <;> omega

private lemma min_mul_clamp_left (C a b : ℕ) :
    min (min a (C + 1) * b) (C + 1) = min (a * b) (C + 1) := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · by_cases ha : a ≤ C + 1
    · rw [Nat.min_eq_left ha]
    · have hb1 := Nat.pos_of_ne_zero hb0
      have h1 : C + 1 ≤ (C + 1) * b := Nat.le_mul_of_pos_right _ hb1
      have h2 : C + 1 ≤ a * b := le_trans (by omega) (Nat.le_mul_of_pos_right _ hb1)
      rw [Nat.min_eq_right (by omega : C + 1 ≤ a), Nat.min_eq_right h1, Nat.min_eq_right h2]

private lemma min_mul_clamp_both (C a b : ℕ) :
    min (min a (C + 1) * min b (C + 1)) (C + 1) = min (a * b) (C + 1) := by
  rw [min_mul_clamp_left, Nat.mul_comm a, min_mul_clamp_left, Nat.mul_comm]

private def powStepN (q : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) : ℕ :=
  min (q.2 * q.1.1.1.2) (q.1.1.1.1 + 1)

private def clampedPow (C base exp : ℕ) : ℕ :=
  iterNat powStepN (fun p ↦ min 1 (p.1.1 + 1)) ((C, base), exp) exp

private lemma clampedPow_spec (C base exp : ℕ) :
    clampedPow C base exp = min (base ^ exp) (C + 1) := by
  have hinv : ∀ k, iterNat powStepN (fun p ↦ min 1 (p.1.1 + 1)) ((C, base), exp) k =
      min (base ^ k) (C + 1) := by
    intro k; induction k with
    | zero => simp [iterNat]
    | succ k ih => rw [iterNat, ih, powStepN, min_mul_clamp_left, pow_succ]
  exact hinv exp

private def capWitExp (I : TropInst ℕ+) (w : List Bool) (i : ℕ) : ℕ :=
  min (binWitExp w (encodeBinPNatInst I).length i) (encodeBinPNatInst I).length

private def pnatProdStepN (q : ((TropInst ℕ+ × List Bool) × ℕ) × ℕ) : ℕ :=
  let I' := q.1.1.1
  let C' := (I'.target : ℕ)
  min (q.2 * clampedPow C' ((I'.weights.getD q.1.2 1 : ℕ+) : ℕ) (capWitExp I' q.1.1.2 q.1.2))
    (C' + 1)

private def clampedPNatProd (I : TropInst ℕ+) (w : List Bool) : ℕ :=
  iterNat pnatProdStepN (fun p ↦ min 1 ((p.1.target : ℕ) + 1)) (I, w) I.weights.length

private lemma clampedPNatProd_spec (I : TropInst ℕ+) (w : List Bool) :
    clampedPNatProd I w =
      min ((List.zipWith (fun (wt : ℕ+) x ↦ (wt : ℕ) ^ x) I.weights
        ((List.range I.weights.length).map (capWitExp I w))).prod) ((I.target : ℕ) + 1) := by
  have hinv : ∀ k ≤ I.weights.length,
      iterNat pnatProdStepN (fun p ↦ min 1 ((p.1.target : ℕ) + 1)) (I, w) k =
        min ((List.zipWith (fun (wt : ℕ+) x ↦ (wt : ℕ) ^ x)
          (I.weights.take k) ((List.range k).map (capWitExp I w))).prod)
          ((I.target : ℕ) + 1) := by
    intro k; induction k with
    | zero => intro _; simp [iterNat]
    | succ k ih =>
      intro hk; have hlt : k < I.weights.length := by omega
      rw [iterNat, ih (by omega), pnatProdStepN, clampedPow_spec, min_mul_clamp_both,
        List.take_succ_eq_append_getElem hlt, List.range_succ, List.map_append, List.map_cons,
        List.map_nil, List.zipWith_append (by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]),
        List.prod_append]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simpa [clampedPNatProd] using hinv I.weights.length le_rfl

private lemma computableInPolyTime_capWitExp :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinPNatInst (id : List Bool → List Bool)) unaryUnit)
      unaryUnit (fun q ↦ capWitExp q.1.1 q.1.2 q.2) := by
  let enc1 := encodeProdList (encodeProdList encodeBinPNatInst (id : List Bool → List Bool))
    unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hW : ComputableInPolyTime enc1 unaryUnit (fun q ↦ (encodeBinPNatInst q.1.1).length) :=
    (pfst.comp pfst).comp (computableInPolyTime_length encodeBinPNatInst)
  have hkBin : ComputableInPolyTime enc2 encodeBinaryNat (fun r ↦ r.2) :=
    (psnd (ea := enc1) (eb := unaryUnit)).comp computableInPolyTime_encodeBinaryNat_of_unary
  have hexpBin : ComputableInPolyTime enc2 encodeBinaryNat
      (fun r ↦ binWitExp r.1.1.2 (encodeBinPNatInst r.1.1.1).length r.1.2) :=
    (pfst (ea := enc1) (eb := unaryUnit)).comp
      (computableInPolyTime_binWitExp_of (ea := encodeBinPNatInst))
  exact (hW.count_lt (pbinLt hkBin hexpBin)).of_eq fun ⟨⟨I, w⟩, i⟩ ↦
    filter_range_lt_eq_min (encodeBinPNatInst I).length
      (binWitExp w (encodeBinPNatInst I).length i)

private lemma computableInPolyTime_clampedPow :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) unaryUnit)
      encodeBinaryNat (fun p ↦ clampedPow p.1.1 p.1.2 p.2) := by
  let encP := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc := encodeProdList encP unaryUnit
  let encS := encodeProdList (encodeProdList enc unaryUnit) encodeBinaryNat
  have hinit := pbinMin (pconst (ea := enc) 1) (pbinAdd (pfst.comp pfst) (pconst 1))
  have hC : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ q.1.1.1.1 + 1) :=
    pbinAdd (((pfst.comp pfst).comp pfst).comp pfst) (pconst 1)
  have hbase : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hstep : ComputableInPolyTime encS encodeBinaryNat powStepN :=
    (pbinMin (pbinMul psnd hbase) hC).of_eq fun _ ↦ rfl
  refine computableInPolyTime_iterNat psnd hinit hstep (Polynomial.X + Polynomial.C 1)
    fun ⟨⟨C, base⟩, e⟩ k _ ↦ (iterNat_le powStepN _ ((C, base), e) (C + 1)
      (Nat.min_le_right 1 (C + 1)) (fun _ _ ↦ Nat.min_le_right _ (C + 1)) k).trans_lt ?_
  simp only [length_encodeProdList, length_unaryUnit, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  have hC_lt := lt_two_pow_length_encodeBinaryNat C
  have hpow : 2 ^ ((encodeBinaryNat C).length + 1) ≤
      2 ^ ((encodeBinaryNat C).length + (encodeBinaryNat base).length + e + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ'] at hpow; omega

private lemma computableInPolyTime_clampedPNatProd :
    ComputableInPolyTime (encodeProdList encodeBinPNatInst (id : List Bool → List Bool))
      encodeBinaryNat (fun p ↦ clampedPNatProd p.1 p.2) := by
  let enc := encodeProdList encodeBinPNatInst (id : List Bool → List Bool)
  let encS := encodeProdList (encodeProdList enc unaryUnit) encodeBinaryNat
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.weights.length) :=
    pfst.comp computableInPolyTime_weightsLength_binPNatInst
  have hinit := pbinMin (pconst (ea := enc) 1)
    (pbinAdd (pfst.comp computableInPolyTime_target_binPNatInst) (pconst 1))
  have hC : ComputableInPolyTime encS encodeBinaryNat (fun q ↦ (q.1.1.1.target : ℕ)) :=
    ((pfst.comp pfst).comp pfst).comp computableInPolyTime_target_binPNatInst
  have hwt : ComputableInPolyTime encS encodeBinaryNat _ :=
    (((pfst.comp pfst).comp pfst).prodMk (pfst.comp psnd)).comp
      computableInPolyTime_weightPNatGetD_binPNatInst
  have hexp : ComputableInPolyTime encS unaryUnit _ := pfst.comp computableInPolyTime_capWitExp
  have hfac := ((hC.prodMk hwt).prodMk hexp).comp computableInPolyTime_clampedPow
  have hstep : ComputableInPolyTime encS encodeBinaryNat pnatProdStepN :=
    (pbinMin (pbinMul psnd hfac) (pbinAdd hC (pconst 1))).of_eq fun _ ↦ rfl
  refine computableInPolyTime_iterNat hn hinit hstep (Polynomial.X + Polynomial.C 1)
    fun ⟨I, w⟩ k _ ↦ (iterNat_le pnatProdStepN _ (I, w) ((I.target : ℕ) + 1)
      (Nat.min_le_right 1 _) (fun _ _ ↦ Nat.min_le_right _ _) k).trans_lt ?_
  simp only [length_encodeProdList, id_eq, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C]
  have ht_lt : (I.target : ℕ) < 2 ^ (encodeBinPNatInst I).length :=
    (lt_two_pow_length_encodeBinaryNat (I.target : ℕ)).trans_le (Nat.pow_le_pow_right (by decide)
      (by rw [length_encodeBinaryNat_eq_size2Nat, length_encodeBinPNatInst, size2InstPNat_def]
          omega))
  have hpow : 2 ^ ((encodeBinPNatInst I).length + 1) ≤
      2 ^ ((encodeBinPNatInst I).length + w.length + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ'] at hpow; omega

private lemma list_prod_ge_elem {l : List ℕ} (hpos : ∀ z ∈ l, 1 ≤ z) {u : ℕ} (hu : u ∈ l) :
    u ≤ l.prod := by
  induction l with
  | nil => simp at hu
  | cons a as ih =>
    have ha1 := hpos a List.mem_cons_self
    have has : 1 ≤ as.prod := List.one_le_prod_of_one_le fun z hz ↦
      hpos z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hu with rfl | hu'
    · rw [List.prod_cons]; exact Nat.le_mul_of_pos_right u has
    · rw [List.prod_cons]
      exact (ih (fun z hz ↦ hpos z (List.mem_cons_of_mem _ hz)) hu').trans
        (Nat.le_mul_of_pos_left _ ha1)

private lemma exists_bounded_pnatMul_witness {I : TropInst ℕ+} {exps : List ℕ}
    (hlen : exps.length = I.weights.length)
    (hprod : (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ)) :
    ∃ exps' : List ℕ,
      exps'.length = I.weights.length ∧ (exps'.sum = 0 ↔ exps.sum = 0) ∧
      ((∀ x ∈ exps, x ≤ 1) → ∀ y ∈ exps', y ≤ 1) ∧
      (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps').prod = (I.target : ℕ) ∧
      ∀ y ∈ exps', y ≤ (encodeBinPNatInst I).length := by
  let exps' := List.zipWith (fun (w : ℕ+) x ↦ if decide (w = 1) then min x 1 else x)
    I.weights exps
  have hnp := normExps_props (fun w : ℕ+ ↦ decide (w = 1)) I.weights exps hlen
  have hlen' : exps'.length = I.weights.length := hnp.1
  have hpr_gen : ∀ (ws : List ℕ+) (xs : List ℕ),
      (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws
        (List.zipWith (fun (w : ℕ+) x ↦ if decide (w = 1) then min x 1 else x) ws xs)).prod =
        (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) ws xs).prod := by
    intro ws; induction ws with
    | nil => simp
    | cons w ws ih =>
      intro xs; cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.zipWith_cons_cons, List.prod_cons, ih xs]
        congr 1; by_cases hw : w = 1 <;> simp [hw]
  refine ⟨exps', hlen', hnp.2.1, hnp.2.2, (hpr_gen I.weights exps).trans hprod, fun y hy ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hiw : i < I.weights.length := hi.trans_eq hlen'
  have hix : i < exps.length := hiw.trans_eq hlen.symm
  by_cases hw1 : I.weights[i]'hiw = 1
  · have hexp_eq : exps'[i] = min (exps[i]'hix) 1 := by simp [exps', hw1]
    have h1 : 1 ≤ (encodeBinPNatInst I).length := by
      rw [length_encodeBinPNatInst, size2InstPNat_def]; omega
    exact (hexp_eq ▸ Nat.min_le_right (exps[i]'hix) 1).trans h1
  · have hexp_eq : exps'[i] = exps[i]'hix := by simp [exps', hw1]
    have hw_pos : 1 ≤ (I.weights[i]'hiw : ℕ) := PNat.pos (I.weights[i]'hiw)
    have hw_ne1 : (I.weights[i]'hiw : ℕ) ≠ 1 := by simpa [PNat.coe_eq_one_iff] using hw1
    have hw2 : 2 ≤ (I.weights[i]'hiw : ℕ) := by omega
    have hpow_mem : (I.weights[i]'hiw : ℕ) ^ (exps[i]'hix) ∈
        List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps := by
      have hiz : i < (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).length := by
        simp [hlen, hiw]
      exact (List.getElem_zipWith (l := I.weights) (l' := exps) (i := i) (h := hiz)) ▸
        List.getElem_mem hiz
    have hall_pos : ∀ z ∈ List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps, 1 ≤ z := by
      intro z hz; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz; rw [List.getElem_zipWith]
      exact Nat.one_le_pow _ _ (PNat.pos _)
    have h2pow : 2 ^ (exps[i]'hix) ≤ (I.target : ℕ) :=
      (Nat.pow_le_pow_left hw2 _).trans ((list_prod_ge_elem hall_pos hpow_mem).trans_eq hprod)
    have hlog : exps[i]'hix ≤ Nat.log 2 (I.target : ℕ) := Nat.le_log_of_pow_le (by decide) h2pow
    have hst : Nat.log 2 (I.target : ℕ) ≤ (encodeBinPNatInst I).length := by
      rw [length_encodeBinPNatInst, size2InstPNat_def]
      have hpos := size2Nat_of_pos (PNat.pos I.target)
      exact le_trans (by omega) (Nat.le_add_right _ _)
    exact hexp_eq ▸ hlog.trans hst

private lemma pnatMul_inNP_of_pred {L : Set (TropInst ℕ+)} {P : List ℕ → Prop}
    {chk : TropInst ℕ+ × List Bool → Bool}
    (hchk : ComputableInPolyTime
      (encodeProdList encodeBinPNatInst (id : List Bool → List Bool)) encodeBool chk)
    (hL : ∀ I, I ∈ L ↔ ∃ exps : List ℕ, exps.length = I.weights.length ∧ P exps ∧
      (List.zipWith (fun (w : ℕ+) x ↦ (w : ℕ) ^ x) I.weights exps).prod = (I.target : ℕ))
    (hP_norm : ∀ {exps exps' : List ℕ},
      (exps'.sum = 0 ↔ exps.sum = 0) → ((∀ x ∈ exps, x ≤ 1) → ∀ y ∈ exps', y ≤ 1) →
        P exps → P exps')
    (hchk_iff : ∀ I w,
      chk (I, w) = true ↔ P ((List.range I.weights.length).map (capWitExp I w))) :
    InNP encodeBinPNatInst L := by
  have hV := (pbinEq computableInPolyTime_clampedPNatProd
    (pfst.comp computableInPolyTime_target_binPNatInst)).and hchk
  refine inNP_iff.mpr ⟨Polynomial.X ^ 2, _, hV, fun I ↦ ?_⟩
  rw [hL I]
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq,
    Function.comp_apply]
  constructor
  · rintro ⟨exps, hlen, hP, hprod⟩
    obtain ⟨exps', hlen', h0, h01, hprod', hbnd⟩ := exists_bounded_pnatMul_witness hlen hprod
    let W := (encodeBinPNatInst I).length
    have hbnd_bin : ∀ y ∈ exps', (encodeBinaryNat y).length ≤ W := fun y hy ↦ by
      rw [length_encodeBinaryNat_eq_size2Nat]; exact (size2Nat_le_self y).trans (hbnd y hy)
    have hpad := binWitExp_pad exps' W hbnd_bin
    let w := exps'.flatMap fun x ↦
      encodeBinaryNat x ++ List.replicate (W - (encodeBinaryNat x).length) false
    have hexps_eq : (List.range I.weights.length).map (capWitExp I w) = exps' :=
      List.ext_getElem (by simp [hlen']) fun i _ h2 ↦ by
        simp only [List.getElem_map, List.getElem_range, capWitExp]
        rw [hpad.2 i h2]; exact Nat.min_eq_left (hbnd _ (List.getElem_mem h2))
    refine ⟨w, ?_, ?_, ?_⟩
    · have hnW : I.weights.length ≤ W := by
        dsimp only [W]; rw [length_encodeBinPNatInst, size2InstPNat_def]; omega
      rw [hpad.1, hlen', sq]; exact Nat.mul_le_mul_right W hnW
    · rw [clampedPNatProd_spec, hexps_eq, hprod']; omega
    · rw [hchk_iff, hexps_eq]; exact hP_norm h0 h01 hP
  · rintro ⟨w, _, hVw, hcw⟩
    rw [clampedPNatProd_spec] at hVw
    exact ⟨(List.range I.weights.length).map (capWitExp I w),
      by simp, (hchk_iff I w).mp hcw, by omega⟩

/-- `pnatMulKP` belongs to `InNP encodeBinPNatInst`. -/
theorem pnatMulKP_inNP : InNP encodeBinPNatInst pnatMulKP :=
  pnatMul_inNP_of_pred (P := fun _ ↦ True) (pconst true)
    (fun I ↦ by simp [mem_pnatMulKP_iff]) (fun _ _ h ↦ h) (fun _ _ ↦ by simp)

/-- `pnatMulSemigroupKP` belongs to `InNP encodeBinPNatInst`. -/
theorem pnatMulSemigroupKP_inNP : InNP encodeBinPNatInst pnatMulSemigroupKP :=
  pnatMul_inNP_of_pred (P := fun exps ↦ exps.sum ≠ 0)
    ((pfst.comp (ea := encodeProdList encodeBinPNatInst (id : List Bool → List Bool))
      computableInPolyTime_weightsLength_binPNatInst).exists_lt
      (ple (pconst 1) computableInPolyTime_capWitExp))
    (fun I ↦ by
      rw [mem_pnatMulSemigroupKP_iff]
      exact exists_congr fun _ ↦ and_congr_right fun hlen ↦ evalSubprod_pnatMul_iff_prod hlen)
    (fun h0 _ hne h ↦ hne (h0.mp h))
    (fun I _ ↦ map_range_any_pos_iff _ I.weights.length)

/-- `pnatMulSSP` belongs to `InNP encodeBinPNatInst`. -/
theorem pnatMulSSP_inNP : InNP encodeBinPNatInst pnatMulSSP :=
  pnatMul_inNP_of_pred (P := fun exps ↦ ∀ x ∈ exps, x ≤ 1)
    ((pfst.comp (ea := encodeProdList encodeBinPNatInst (id : List Bool → List Bool))
      computableInPolyTime_weightsLength_binPNatInst).forall_lt
      (ple computableInPolyTime_capWitExp (pconst 1)))
    (fun I ↦ by simp [mem_pnatMulSSP_iff]) (fun _ h01 h ↦ h01 h)
    (fun I _ ↦ map_range_all_le_one_iff _ I.weights.length)

/-- `pnatMulSemigroupSSP` belongs to `InNP encodeBinPNatInst`. -/
theorem pnatMulSemigroupSSP_inNP : InNP encodeBinPNatInst pnatMulSemigroupSSP := by
  let hn := pfst.comp (ea := encodeProdList encodeBinPNatInst (id : List Bool → List Bool))
    computableInPolyTime_weightsLength_binPNatInst
  refine pnatMul_inNP_of_pred (P := fun exps ↦ (∀ x ∈ exps, x ≤ 1) ∧ exps.sum ≠ 0)
    ((hn.forall_lt (ple computableInPolyTime_capWitExp (pconst 1))).and
      (hn.exists_lt (ple (pconst 1) computableInPolyTime_capWitExp)))
    (fun I ↦ ?_) (fun h0 h01 ⟨h1, h2⟩ ↦ ⟨h01 h1, fun hz ↦ h2 (h0.mp hz)⟩)
    (fun _ _ ↦ by
      simp only [Bool.and_eq_true]
      exact and_congr (map_range_all_le_one_iff _ _) (map_range_any_pos_iff _ _))
  rw [mem_pnatMulSemigroupSSP_iff]
  exact exists_congr fun _ ↦ and_congr_right fun hlen ↦ by
    rw [evalSubprod_pnatMul_iff_prod hlen, and_assoc]

end Papers.arxiv_2503_09983
