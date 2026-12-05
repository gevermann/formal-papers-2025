module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.OptBytecode
public import Papers.arxiv_2502_00680.DescriptiveComplexityFPBSS
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bytecode Compiler and Correctness for Functional Fixed-Point Logic (`FFP^0`)

This module defines the static-RAM partial-real bytecode compiler `compileFFP0Term` from `FFP0Term`
to `List OptOp`, together with natural-number tuple enumeration, discrete first-order evaluation,
polynomial RAM-address bounding (`FFP0Term.ramPoly`, `ramSlots_le_ramPoly`), and full semantic and
well-formedness correctness (`compileFFP0Term_spec`).

## Main definitions

* `Papers.arxiv_2502_00680.compileFFP0Term`: compiler from `FFP0Term` to `List OptOp` bytecode
  with statically allocated RAM tables for iterative fixed points.
* `Papers.arxiv_2502_00680.FFP0Term.ramPoly`: polynomial upper bound on RAM addresses used.
* `Papers.arxiv_2502_00680.EnvMatches`: RAM-table agreement invariant for fixed-point
  environments.

## Main results

* `Papers.arxiv_2502_00680.ramSlots_le_ramPoly`: `ramSlots t n ≤ t.ramPoly.eval n`.
* `Papers.arxiv_2502_00680.compileFFP0Term_spec`: semantic evaluation, address bound, and
  well-formedness correctness of `compileFFP0Term`.
-/

public section

namespace Papers.arxiv_2502_00680

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Tuple lists, natural-number `DiscreteFO` evaluation, and `OptOp` bytecode helpers -/

private theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-- Convert a finite tuple `Fin d → Fin n` to its list of `ℕ` coordinates. -/
@[expose] def finTupleToList {d n : ℕ} (ρ : Fin d → Fin n) : List ℕ :=
  (List.finRange d).map fun i => (ρ i).val

@[simp] theorem finTupleToList_elim0 {n : ℕ} :
    finTupleToList (Fin.elim0 : Fin 0 → Fin n) = [] := rfl

@[simp] theorem finTupleToList_length {d n : ℕ} (ρ : Fin d → Fin n) :
    (finTupleToList ρ).length = d := by simp [finTupleToList]

private theorem finTupleToList_getD {d n : ℕ} (ρ : Fin d → Fin n) (i : Fin d) :
    (finTupleToList ρ).getD i.val 0 = (ρ i).val := by
  have hlt : i.val < (finTupleToList ρ).length := by simp [finTupleToList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp [finTupleToList]

private theorem finTupleToList_snoc {d n : ℕ} (ρ : Fin d → Fin n) (a : Fin n) :
    finTupleToList (Fin.snoc ρ a) = finTupleToList ρ ++ [a.val] := by
  apply List.ext_getElem (by simp [finTupleToList])
  intro i hi _
  simp only [finTupleToList, List.length_map, List.length_finRange] at hi
  simp only [finTupleToList, List.getElem_map, List.getElem_finRange]
  by_cases hlt : i < d
  · rw [List.getElem_append_left (by simp [hlt])]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hc : (⟨i, hi⟩ : Fin (d + 1)) = (⟨i, hlt⟩ : Fin d).castSucc := rfl
    rw [hc, Fin.snoc_castSucc]
  · have heq : i = d := by omega
    subst i
    rw [List.getElem_append_right (by simp)]
    simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_singleton,
      Fin.cast_mk]
    have hc : (⟨d, hi⟩ : Fin (d + 1)) = Fin.last d := rfl
    rw [hc, Fin.snoc_last]

private theorem finTupleToList_append {d k n : ℕ} (ρ : Fin d → Fin n) (s : Fin k → Fin n) :
    finTupleToList (Fin.append ρ s) = finTupleToList ρ ++ finTupleToList s := by
  apply List.ext_getElem (by simp [finTupleToList])
  intro i hi _
  simp only [finTupleToList, List.length_map, List.length_finRange] at hi
  simp only [finTupleToList, List.getElem_map, List.getElem_finRange]
  by_cases hlt : i < d
  · rw [List.getElem_append_left (by simp [hlt])]
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hc : (⟨i, hi⟩ : Fin (d + k)) = Fin.castAdd k ⟨i, hlt⟩ := rfl
    rw [hc, Fin.append_left]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
      Fin.cast_mk]
    have hc : (⟨i, hi⟩ : Fin (d + k)) = Fin.natAdd d ⟨i - d, by omega⟩ := by
      ext; simp; omega
    rw [hc, Fin.append_right]

/-- Base-`n` positional value of a list of natural-number coordinates (MSB-first). -/
@[expose] def tupleValList (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => tupleValList n rest + a * n ^ rest.length

private theorem tupleValList_finTupleToList {k n : ℕ} (u : Fin k → Fin n) :
    tupleValList n (finTupleToList u) = tupleVal u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hcons : finTupleToList u = (u 0).val :: finTupleToList (Fin.tail u) := by
      apply List.ext_getElem (by simp [finTupleToList])
      intro i hi _
      cases i with
      | zero => simp [finTupleToList]
      | succ i =>
        simp only [finTupleToList, List.getElem_map, List.getElem_finRange, List.getElem_cons_succ,
          Fin.tail]
        rfl
    rw [hcons, tupleValList, ih (Fin.tail u), tupleVal_succ]
    simp [finTupleToList]

/-- Polynomial-time computability of `tupleValList` on fixed-length prefixes. -/
theorem pt_tupleValList_fixed (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => tupleValList p.1 (p.2.take k))
      (encPair encUnary (encList encUnary)) encUnary := by
  induction k with
  | zero => exact pt_of_eq (.const 0) fun _ => by simp [tupleValList]
  | succ k ih =>
    have hstep : ComputableInPolyTime
        (fun p : ℕ × List ℕ =>
          if p.2.isEmpty then 0
          else tupleValList p.1 (p.2.tail.take k) + p.2.headD 0 * p.1 ^ (p.2.tail.take k).length)
        (encPair encUnary (encList encUnary)) encUnary := by
      have hempty : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.isEmpty)
          (encPair encUnary (encList encUnary)) encBool :=
        (listIsEmpty' encUnary).comp (snd encUnary (encList encUnary))
      have htail : ComputableInPolyTime (fun p : ℕ × List ℕ => (p.1, p.2.tail))
          (encPair encUnary (encList encUnary)) (encPair encUnary (encList encUnary)) :=
        (fst encUnary (encList encUnary)).prod
          ((listTail encUnary).comp (snd encUnary (encList encUnary)))
      have hrec : ComputableInPolyTime (fun p : ℕ × List ℕ => tupleValList p.1 (p.2.tail.take k))
          (encPair encUnary (encList encUnary)) encUnary := ih.comp htail
      have hhd : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.headD 0)
          (encPair encUnary (encList encUnary)) encUnary :=
        (headD (encA := encUnary) 0).comp (snd encUnary (encList encUnary))
      have hlen : ComputableInPolyTime (fun p : ℕ × List ℕ => (p.2.tail.take k).length)
          (encPair encUnary (encList encUnary)) encUnary :=
        (length_list encUnary).comp
          (listTakeWithInput ((listTail encUnary).comp (snd _ _)) (.const k))
      -- Bound `(p.2.tail.take k).length ≤ k` so `p.1 ^ len` is a finite case split `0 .. k`!
      have hpow : ComputableInPolyTime
          (fun p : ℕ × List ℕ => p.1 ^ (p.2.tail.take k).length)
          (encPair encUnary (encList encUnary)) encUnary := by
        have haux : ∀ m : ℕ, ComputableInPolyTime
            (fun p : ℕ × ℕ => if p.2 ≤ m then p.1 ^ p.2 else 0)
            (encPair encUnary encUnary) encUnary := by
          intro m
          induction m with
          | zero =>
            refine pt_of_eq (ComputableInPolyTime.ite'
              (unary_le' (snd encUnary encUnary) (.const 0)) (.const 1) (.const 0)) fun q => ?_
            by_cases h0 : q.2 ≤ 0
            · have : q.2 = 0 := by omega
              simp [this]
            · simp [h0]
          | succ m ihm =>
            have hite := ComputableInPolyTime.ite'
              (unary_beq (snd encUnary encUnary) (.const (m + 1)))
              ((unary_pow (m + 1)).comp (fst encUnary encUnary))
              ihm
            refine pt_of_eq hite fun q => ?_
            by_cases heq : q.2 = m + 1
            · simp [heq]
            · have hiff : (q.2 ≤ m + 1) ↔ (q.2 ≤ m) := by omega
              simp [heq, hiff]
        refine pt_of_eq ((haux k).comp ((fst encUnary (encList encUnary)).prod hlen)) fun p => ?_
        simp
      exact ComputableInPolyTime.ite' hempty (.const 0)
        (unary_add' hrec (unary_mul' hhd hpow))
    refine pt_of_eq hstep fun p => ?_
    cases hp : p.2 with
    | nil => simp [tupleValList]
    | cons a rest => simp [tupleValList]

/-- Lexicographic enumeration of all `k`-tuples over `{0, ..., n - 1}` as `List ℕ`. -/
@[expose] def enumTuplesNat (n : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range n).flatMap fun a => (enumTuplesNat n k).map fun u => a :: u

/-- `enumTuplesNat n k` enumerates `finTupleToList u` over all `u : Fin k → Fin n`. -/
theorem enumTuplesNat_eq_map (n k : ℕ) :
    enumTuplesNat n k = (enumTuples n k).map finTupleToList := by
  induction k with
  | zero => simp [enumTuplesNat, finTupleToList]
  | succ k ih =>
    simp only [enumTuplesNat, enumTuples_succ, ih, List.map_flatMap, List.map_map]
    have hfr : (List.finRange n).map Fin.val = List.range n :=
      List.ext_getElem (by simp) fun i _ _ => by simp
    rw [← hfr, List.flatMap_map]
    refine List.flatMap_congr fun a _ => ?_
    refine List.map_congr_left fun u _ => ?_
    simp only [Function.comp_def]
    apply List.ext_getElem (by simp [finTupleToList])
    intro i hi _
    cases i with
    | zero => simp [finTupleToList]
    | succ i =>
      simp only [finTupleToList, List.getElem_cons_succ, List.getElem_map, List.getElem_finRange,
        Fin.cast_mk]
      have hs : (⟨i + 1, by simp [finTupleToList] at hi; omega⟩ : Fin (k + 1)) =
          (⟨i, by simp [finTupleToList] at hi; omega⟩ : Fin k).succ := rfl
      rw [hs, Fin.cons_succ]

/-- Polynomial-time computability of `enumTuplesNat` in unary `n`. -/
theorem pt_enumTuplesNat (k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => enumTuplesNat n k) encUnary
      (encList (encList encUnary)) := by
  induction k with
  | zero => exact .const [[]]
  | succ k ih =>
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ℕ => (enumTuplesNat p.1 k).map fun u => p.2 :: u)
        (encPair encUnary encUnary) (encList (encList encUnary)) :=
      mapWith (cons encUnary) (snd encUnary encUnary) (ih.comp (fst encUnary encUnary))
    exact flatMapWithInput range hbody

/-- Natural-number list evaluator for `DiscreteFO` formulas. -/
@[expose] def discreteFOEvalNat (w : List Bool) : {d : ℕ} → DiscreteFO d → List ℕ → Bool
  | _, .bit v, ρ => w.getD (ρ.getD v.val 0) false
  | _, .lt u v, ρ => decide (ρ.getD u.val 0 < ρ.getD v.val 0)
  | _, .eq u v, ρ => decide (ρ.getD u.val 0 = ρ.getD v.val 0)
  | _, .not φ, ρ => !(discreteFOEvalNat w φ ρ)
  | _, .and φ ψ, ρ => discreteFOEvalNat w φ ρ && discreteFOEvalNat w ψ ρ
  | _, .or φ ψ, ρ => discreteFOEvalNat w φ ρ || discreteFOEvalNat w ψ ρ
  | _, .existsVar φ, ρ => (List.range w.length).any fun a => discreteFOEvalNat w φ (ρ ++ [a])
  | _, .forallVar φ, ρ => (List.range w.length).all fun a => discreteFOEvalNat w φ (ρ ++ [a])

private theorem discreteFOEvalNat_eq_eval (w : List Bool) :
    ∀ {d : ℕ} (φ : DiscreteFO d) (ρ : Fin d → Fin w.length),
      discreteFOEvalNat w φ (finTupleToList ρ) = φ.eval w ρ
  | _, .bit v, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval, finTupleToList_getD]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (ρ v).isLt, Option.getD_some]
  | _, .lt u v, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval, finTupleToList_getD]
  | _, .eq u v, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval, finTupleToList_getD]
    exact Bool.eq_iff_iff.mpr (by simp [Fin.ext_iff])
  | _, .not φ, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval, discreteFOEvalNat_eq_eval w φ ρ]
  | _, .and φ ψ, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval, discreteFOEvalNat_eq_eval w φ ρ,
      discreteFOEvalNat_eq_eval w ψ ρ]
  | _, .or φ ψ, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval, discreteFOEvalNat_eq_eval w φ ρ,
      discreteFOEvalNat_eq_eval w ψ ρ]
  | _, .existsVar φ, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, List.mem_finRange, true_and]
    constructor
    · rintro ⟨a, ha, h⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      rw [← discreteFOEvalNat_eq_eval w φ (Fin.snoc ρ ⟨a, ha⟩), finTupleToList_snoc]
      exact h
    · rintro ⟨a, h⟩
      refine ⟨a.val, a.isLt, ?_⟩
      rw [← finTupleToList_snoc, discreteFOEvalNat_eq_eval w φ (Fin.snoc ρ a)]
      exact h
  | _, .forallVar φ, ρ => by
    simp only [discreteFOEvalNat, DiscreteFO.eval]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, List.mem_finRange, true_imp_iff]
    constructor
    · intro h a
      rw [← discreteFOEvalNat_eq_eval w φ (Fin.snoc ρ a), finTupleToList_snoc]
      exact h a.val a.isLt
    · intro h a ha
      rw [← finTupleToList_snoc (a := ⟨a, ha⟩), discreteFOEvalNat_eq_eval w φ]
      exact h ⟨a, ha⟩

/-- Polynomial-time computability of `discreteFOEvalNat` for fixed `DiscreteFO` formula. -/
theorem pt_discreteFOEvalNat {d : ℕ} (φ : DiscreteFO d) :
    ComputableInPolyTime (fun p : List Bool × List ℕ => discreteFOEvalNat p.1 φ p.2)
      (encPair encBits (encList encUnary)) encBool := by
  induction φ with
  | bit v =>
    exact bitsGetDWithInput (fst encBits (encList encUnary))
      (listGetDWithInput (snd encBits (encList encUnary)) (.const v.val) 0) false
  | lt u v =>
    exact unary_lt'
      (listGetDWithInput (snd encBits (encList encUnary)) (.const u.val) 0)
      (listGetDWithInput (snd encBits (encList encUnary)) (.const v.val) 0)
  | eq u v =>
    have h := unary_beq
      (listGetDWithInput (snd encBits (encList encUnary)) (.const u.val) 0)
      (listGetDWithInput (snd encBits (encList encUnary)) (.const v.val) 0)
    exact pt_of_eq h fun p => by
      simp only [discreteFOEvalNat]
      exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])
  | not _ ih => exact bool_not.comp ih
  | and _ _ ih₁ ih₂ => exact bool_and' ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact bool_or' ih₁ ih₂
  | existsVar _ ih | forallVar _ ih =>
    have hlist : ComputableInPolyTime (fun p : List Bool × List ℕ => List.range p.1.length)
        (encPair encBits (encList encUnary)) (encList encUnary) :=
      range.comp (length_bits.comp (fst encBits (encList encUnary)))
    have harg : ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × ℕ => (q.1.1, q.1.2 ++ [q.2]))
        (encPair (encPair encBits (encList encUnary)) encUnary)
        (encPair encBits (encList encUnary)) :=
      ((fst _ _).comp (fst _ _)).prod
        ((listAppend encUnary).comp (((snd _ _).comp (fst _ _)).prod
          ((cons encUnary).comp ((snd _ _).prod (.const [])))))
    first | exact anyWithInput hlist (ih.comp harg) | exact allWith (ih.comp harg) id' hlist

/-! ### `OptOp` bytecode macros (`optPushNat`, `optPushRat`, `optSetAddr`, `optPushNone`) -/

/-- Map a bitlist to a sequence of `OptOp` instructions (`op0` for `false`, `op1` for `true`). -/
@[expose] def optEmitBits (op0 op1 : OptOp) : List Bool → List OptOp
  | [] => []
  | b :: bs => (if b then op1 else op0) :: optEmitBits op0 op1 bs

/-- Bytecode sequence pushing `some (n : ℝ)` onto the `OptOp` stack. -/
@[expose] def optPushNat (n : ℕ) : List OptOp :=
  .pushZero :: optEmitBits .dblAdd0 .dblAdd1 n.bits.reverse

/-- Bytecode sequence pushing `some (q : ℝ)` onto the `OptOp` stack. -/
@[expose] def optPushRat (q : ℚ) : List OptOp :=
  let numOps := if q.num < 0 then optPushNat q.num.natAbs ++ [.neg] else optPushNat q.num.natAbs
  numOps ++ optPushNat q.den ++ [.optDiv]

/-- Bytecode sequence setting the `OptOp` RAM address register to `a`. -/
@[expose] def optSetAddr (a : ℕ) : List OptOp :=
  .addrZero :: optEmitBits .addrDbl0 .addrDbl1 a.bits.reverse

/-- Bytecode sequence pushing `none` (`1 / 0`) onto the `OptOp` stack. -/
@[expose] def optPushNone : List OptOp :=
  [.pushZero, .pushZero, .optDiv]

private theorem foldl_bin_reverse_bits (n : ℕ) :
    n.bits.reverse.foldl (fun k b => 2 * k + if b then 1 else 0) 0 = n := by
  rw [List.foldl_reverse]
  have haux : ∀ m : ℕ, m.bits.foldr (fun b k => 2 * k + if b then 1 else 0) 0 = m := by
    intro m
    induction m using Nat.binaryRec with
    | zero => simp
    | bit b m ih =>
      by_cases hbm : b = false ∧ m = 0
      · rcases hbm with ⟨rfl, rfl⟩; simp
      · rw [Nat.bits_append_bit m b (fun hm => by
          cases b
          · exact absurd ⟨rfl, hm⟩ hbm
          · rfl)]
        simp only [List.foldr_cons, ih]
        cases b <;> simp [Nat.bit_val]
  exact haux n

private theorem le_foldl_bin (bs : List Bool) (acc : ℕ) :
    acc ≤ bs.foldl (fun k b => 2 * k + if b then 1 else 0) acc := by
  induction bs generalizing acc with
  | nil => exact le_rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    exact (show acc ≤ 2 * acc + if b then 1 else 0 by omega).trans (ih _)

private theorem evalOptOps_optEmitBits_dbl (addr : ℕ) (slots : ℕ → Option ℝ)
    (stk : List (Option ℝ)) (bs : List Bool) (acc : ℕ) (rest : List OptOp) :
    evalOptOps addr slots (some (acc : ℝ) :: stk) (optEmitBits .dblAdd0 .dblAdd1 bs ++ rest) =
      evalOptOps addr slots
        (some ((bs.foldl (fun k b => 2 * k + if b then 1 else 0) acc : ℕ) : ℝ) :: stk) rest := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [optEmitBits, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        evalOptOps_dblAdd0_cons, Option.map_some, List.foldl_cons]
      rw [show (acc : ℝ) + (acc : ℝ) = ((2 * acc + 0 : ℕ) : ℝ) by push_cast; ring]
      exact ih (2 * acc + 0)
    · simp only [optEmitBits, ↓reduceIte, List.cons_append, evalOptOps_dblAdd1_cons,
        Option.map_some, List.foldl_cons]
      rw [show (acc : ℝ) + (acc : ℝ) + 1 = ((2 * acc + 1 : ℕ) : ℝ) by push_cast; ring]
      exact ih (2 * acc + 1)

private theorem optMaxAddr_optEmitBits_dbl (cur : ℕ) (bs : List Bool) (rest : List OptOp) :
    optMaxAddr cur (optEmitBits .dblAdd0 .dblAdd1 bs ++ rest) = optMaxAddr cur rest := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [optEmitBits, ih, max_eq_right (le_optMaxAddr cur rest)]

private theorem optWellFormed_optEmitBits_dbl (dom : ℕ → Prop) (cur : ℕ) (bs : List Bool)
    (rest : List OptOp) :
    optWellFormed dom cur (optEmitBits .dblAdd0 .dblAdd1 bs ++ rest) ↔
      optWellFormed dom cur rest := by
  induction bs with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    cases b <;> simp [optEmitBits, ih]

private theorem evalOptOps_optPushNat (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (n : ℕ) (rest : List OptOp) :
    evalOptOps addr slots stk (optPushNat n ++ rest) =
      evalOptOps addr slots (some (n : ℝ) :: stk) rest := by
  unfold optPushNat
  simp only [List.cons_append, evalOptOps_pushZero]
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, evalOptOps_optEmitBits_dbl,
    foldl_bin_reverse_bits]

private theorem optMaxAddr_optPushNat (cur n : ℕ) (rest : List OptOp) :
    optMaxAddr cur (optPushNat n ++ rest) = optMaxAddr cur rest := by
  unfold optPushNat
  simp [optMaxAddr_optEmitBits_dbl, max_eq_right (le_optMaxAddr cur rest)]

private theorem optWellFormed_optPushNat (dom : ℕ → Prop) (cur n : ℕ) (rest : List OptOp) :
    optWellFormed dom cur (optPushNat n ++ rest) ↔ optWellFormed dom cur rest := by
  unfold optPushNat
  simp [optWellFormed_optEmitBits_dbl]

private theorem evalOptOps_optPushRat (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (q : ℚ) (rest : List OptOp) :
    evalOptOps addr slots stk (optPushRat q ++ rest) =
      evalOptOps addr slots (some (q : ℝ) :: stk) rest := by
  unfold optPushRat
  have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  split_ifs with hneg
  · simp only [List.append_assoc, evalOptOps_optPushNat, List.cons_append, List.nil_append,
      evalOptOps_neg_cons, evalOptOps_optDiv_cons, Option.map_some, optDiv_some_some, hden0,
      ↓reduceIte]
    have hnum : -((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
      have h1 : (q.num.natAbs : ℤ) = -q.num := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simp only [Int.cast_natCast, Int.cast_neg] at h2
      linarith
    rw [hnum, ← Rat.cast_def]
  · simp only [List.append_assoc, evalOptOps_optPushNat, List.singleton_append,
      evalOptOps_optDiv_cons, optDiv_some_some, hden0, ↓reduceIte]
    have hnum : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
      have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (not_lt.mp hneg)
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simpa using h2
    rw [hnum, ← Rat.cast_def]

private theorem optMaxAddr_optPushRat (cur : ℕ) (q : ℚ) (rest : List OptOp) :
    optMaxAddr cur (optPushRat q ++ rest) = optMaxAddr cur rest := by
  unfold optPushRat
  split_ifs <;>
    simp [List.append_assoc, optMaxAddr_optPushNat, max_eq_right (le_optMaxAddr cur rest)]

private theorem optWellFormed_optPushRat (dom : ℕ → Prop) (cur : ℕ) (q : ℚ) (rest : List OptOp) :
    optWellFormed dom cur (optPushRat q ++ rest) ↔ optWellFormed dom cur rest := by
  unfold optPushRat
  split_ifs <;> simp [List.append_assoc, optWellFormed_optPushNat]

private theorem evalOptOps_optPushNone (addr : ℕ) (slots : ℕ → Option ℝ) (stk : List (Option ℝ))
    (rest : List OptOp) :
    evalOptOps addr slots stk (optPushNone ++ rest) =
      evalOptOps addr slots (none :: stk) rest := by
  simp [optPushNone]

private theorem optMaxAddr_optPushNone (cur : ℕ) (rest : List OptOp) :
    optMaxAddr cur (optPushNone ++ rest) = optMaxAddr cur rest := by
  simp [optPushNone, max_eq_right (le_optMaxAddr cur rest)]

private theorem optWellFormed_optPushNone (dom : ℕ → Prop) (cur : ℕ) (rest : List OptOp) :
    optWellFormed dom cur (optPushNone ++ rest) ↔ optWellFormed dom cur rest := by
  simp [optPushNone]

private theorem evalOptOps_optEmitBits_addr (acc : ℕ) (slots : ℕ → Option ℝ)
    (stk : List (Option ℝ)) (bs : List Bool) (rest : List OptOp) :
    evalOptOps acc slots stk (optEmitBits .addrDbl0 .addrDbl1 bs ++ rest) =
      evalOptOps (bs.foldl (fun k b => 2 * k + if b then 1 else 0) acc) slots stk rest := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [optEmitBits, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      evalOptOps_addrDbl0, evalOptOps_addrDbl1, List.foldl_cons, Nat.add_zero] <;> exact ih _

private theorem optMaxAddr_optEmitBits_addr (acc : ℕ) (bs : List Bool) (rest : List OptOp) :
    optMaxAddr acc (optEmitBits .addrDbl0 .addrDbl1 bs ++ rest) =
      optMaxAddr (bs.foldl (fun k b => 2 * k + if b then 1 else 0) acc) rest := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    have hle1 : acc ≤ 2 * acc + if b then 1 else 0 := by omega
    have hle2 : 2 * acc + (if b then 1 else 0) ≤
        bs.foldl (fun k c => 2 * k + if c then 1 else 0) (2 * acc + if b then 1 else 0) :=
      le_foldl_bin bs _
    have hle3 : bs.foldl (fun k c => 2 * k + if c then 1 else 0) (2 * acc + if b then 1 else 0) ≤
        optMaxAddr (bs.foldl (fun k c => 2 * k + if c then 1 else 0)
          (2 * acc + if b then 1 else 0)) rest :=
      le_optMaxAddr _ _
    cases b <;> simp only [optEmitBits, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      optMaxAddr_addrDbl0, optMaxAddr_addrDbl1, List.foldl_cons, Nat.add_zero] at hle1 hle2 hle3 ⊢
    · rw [ih (2 * acc)]; exact max_eq_right (by omega)
    · rw [ih (2 * acc + 1)]; exact max_eq_right (by omega)

private theorem optWellFormed_optEmitBits_addr (dom : ℕ → Prop) (acc : ℕ) (bs : List Bool)
    (rest : List OptOp) :
    optWellFormed dom acc (optEmitBits .addrDbl0 .addrDbl1 bs ++ rest) ↔
      optWellFormed dom (bs.foldl (fun k b => 2 * k + if b then 1 else 0) acc) rest := by
  induction bs generalizing acc with
  | nil => exact Iff.rfl
  | cons b bs ih =>
    cases b <;> simp only [optEmitBits, Bool.false_eq_true, ↓reduceIte, List.cons_append,
      optWellFormed_addrDbl0, optWellFormed_addrDbl1, List.foldl_cons, Nat.add_zero] <;> exact ih _

private theorem evalOptOps_optSetAddr (cur a : ℕ) (slots : ℕ → Option ℝ)
    (stk : List (Option ℝ)) (rest : List OptOp) :
    evalOptOps cur slots stk (optSetAddr a ++ rest) = evalOptOps a slots stk rest := by
  unfold optSetAddr
  simp only [List.cons_append, evalOptOps_addrZero, evalOptOps_optEmitBits_addr,
    foldl_bin_reverse_bits]

private theorem optMaxAddr_optSetAddr (cur a : ℕ) (rest : List OptOp) :
    optMaxAddr cur (optSetAddr a ++ rest) = max cur (optMaxAddr a rest) := by
  unfold optSetAddr
  simp only [List.cons_append, optMaxAddr_addrZero, optMaxAddr_optEmitBits_addr,
    foldl_bin_reverse_bits]

private theorem optWellFormed_optSetAddr (dom : ℕ → Prop) (cur a : ℕ) (rest : List OptOp) :
    optWellFormed dom cur (optSetAddr a ++ rest) ↔ optWellFormed dom a rest := by
  unfold optSetAddr
  simp only [List.cons_append, optWellFormed_addrZero, optWellFormed_optEmitBits_addr,
    foldl_bin_reverse_bits]

/-- `encodeOptOps` distributes over `List.flatMap`. -/
theorem encodeOptOps_flatMap {α : Type*} (l : List α) (f : α → List OptOp) :
    encodeOptOps (l.flatMap f) = l.flatMap (fun x => encodeOptOps (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, encodeOptOps_append, ih]

private theorem encodeOptOps_optEmitBits (op0 op1 : OptOp) (bs : List Bool) :
    encodeOptOps (optEmitBits op0 op1 bs) =
      bs.flatMap (fun b => encodeOptOp (if b then op1 else op0)) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [optEmitBits, encodeOptOps_cons, List.flatMap_cons] at ih ⊢
    rw [ih]

private theorem pt_encode_optEmitBits (op0 op1 : OptOp) :
    ComputableInPolyTime (fun bs : List Bool => encodeOptOps (optEmitBits op0 op1 bs))
      encBits encBits := by
  have hf : ComputableInPolyTime
      (fun p : List Bool × Bool => encodeOptOp (if p.2 then op1 else op0))
      (encPair encBits encBool) encBits :=
    (ComputableInPolyTime.of_finite (fun b : Bool => encodeOptOp (if b then op1 else op0))).comp
      (snd encBits encBool)
  exact pt_of_eq (flatMapToBitsWithInput bitsToList hf) fun bs =>
    encodeOptOps_optEmitBits op0 op1 bs

/-- Polynomial-time computability of `encodeOptOps ∘ optPushNat`. -/
theorem pt_encode_optPushNat :
    ComputableInPolyTime (fun n : ℕ => encodeOptOps (optPushNat n)) encUnary encBits := by
  have hbits : ComputableInPolyTime (fun n : ℕ => n.bits.reverse) encUnary encBits :=
    bitsReverse.comp (natBits.comp unary_to_binary)
  have h := bitsAppend (.const (encodeOptOp .pushZero))
    ((pt_encode_optEmitBits .dblAdd0 .dblAdd1).comp hbits)
  exact pt_of_eq h fun n => by simp [optPushNat]

/-- Polynomial-time computability of `encodeOptOps ∘ optSetAddr`. -/
theorem pt_encode_optSetAddr :
    ComputableInPolyTime (fun a : ℕ => encodeOptOps (optSetAddr a)) encUnary encBits := by
  have hbits : ComputableInPolyTime (fun a : ℕ => a.bits.reverse) encUnary encBits :=
    bitsReverse.comp (natBits.comp unary_to_binary)
  have h := bitsAppend (.const (encodeOptOp .addrZero))
    ((pt_encode_optEmitBits .addrDbl0 .addrDbl1).comp hbits)
  exact pt_of_eq h fun a => by simp [optSetAddr]

/-! ### Compiler from `FFP0Term` to `List OptOp` bytecode -/

/-- Upper bound on the number of RAM slots used by `compileFFP0Term t` on an input of length `n`. -/
@[expose] def FFP0Term.ramSlots (n : ℕ) : {γ : List ℕ} → {d : ℕ} → FFP0Term γ d → ℕ
  | _, _, .rat _ | _, _, .rank _ | _, _, .chi _ | _, _, .fpApp _ _ => 0
  | _, _, .add a b | _, _, .sub a b | _, _, .mul a b | _, _, .div a b =>
    max (a.ramSlots n) (b.ramSlots n)
  | _, _, .sg a | _, _, .maxOver _ a => a.ramSlots n
  | _, _, .fixpoint r body _ => 2 * n ^ r + body.ramSlots n

/-- Polynomial upper bound on `FFP0Term.ramSlots n`. -/
@[expose] noncomputable def FFP0Term.ramPoly : {γ : List ℕ} → {d : ℕ} → FFP0Term γ d → Polynomial ℕ
  | _, _, .rat _ | _, _, .rank _ | _, _, .chi _ | _, _, .fpApp _ _ => 0
  | _, _, .add a b | _, _, .sub a b | _, _, .mul a b | _, _, .div a b => a.ramPoly + b.ramPoly
  | _, _, .sg a | _, _, .maxOver _ a => a.ramPoly
  | _, _, .fixpoint r body _ => Polynomial.C 2 * Polynomial.X ^ r + body.ramPoly

/-- `FFP0Term.ramSlots` is bounded by `FFP0Term.ramPoly.eval n`. -/
theorem ramSlots_le_ramPoly {γ : List ℕ} {d : ℕ} (t : FFP0Term γ d) (n : ℕ) :
    t.ramSlots n ≤ t.ramPoly.eval n := by
  induction t with
  | rat _ | rank _ | chi _ | fpApp _ _ => simp [FFP0Term.ramSlots, FFP0Term.ramPoly]
  | add _ _ ih₁ ih₂ | sub _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | div _ _ ih₁ ih₂ =>
    simp only [FFP0Term.ramSlots, FFP0Term.ramPoly, Polynomial.eval_add]
    exact max_le (ih₁.trans (Nat.le_add_right _ _)) (ih₂.trans (Nat.le_add_left _ _))
  | sg _ ih | maxOver _ _ ih => exact ih
  | fixpoint r body _ ih =>
    simp only [FFP0Term.ramSlots, FFP0Term.ramPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    omega

/-- Compile an `FFP0Term` on input `w`, bound fixed-point base addresses `fpBases`, discrete
environment `ρ`, and scratch-RAM base `freeBase` into `List OptOp` bytecode pushing the term's
`Option ℝ` value onto the evaluation stack. -/
@[expose] def compileFFP0Term {γ : List ℕ} {d : ℕ} :
    FFP0Term γ d → List Bool → List ℕ → List ℕ → ℕ → List OptOp
  | .rat q, _, _, _, _ => optPushRat q
  | .rank v, _, _, ρ, _ => optPushNat (ρ.getD v.val 0)
  | .chi φ, w, _, ρ, _ => optPushNat (if discreteFOEvalNat w φ ρ then 1 else 0)
  | .add a b, w, fpBases, ρ, freeBase =>
    compileFFP0Term a w fpBases ρ freeBase ++
    compileFFP0Term b w fpBases ρ freeBase ++ [.optAdd]
  | .sub a b, w, fpBases, ρ, freeBase =>
    compileFFP0Term a w fpBases ρ freeBase ++
    compileFFP0Term b w fpBases ρ freeBase ++ [.neg, .optAdd]
  | .mul a b, w, fpBases, ρ, freeBase =>
    compileFFP0Term a w fpBases ρ freeBase ++
    compileFFP0Term b w fpBases ρ freeBase ++ [.optMul]
  | .div a b, w, fpBases, ρ, freeBase =>
    compileFFP0Term a w fpBases ρ freeBase ++
    compileFFP0Term b w fpBases ρ freeBase ++ [.optDiv]
  | .sg a, w, fpBases, ρ, freeBase =>
    compileFFP0Term a w fpBases ρ freeBase ++ [.optSg]
  | .maxOver k body, w, fpBases, ρ, freeBase =>
    match enumTuplesNat w.length k with
    | [] => optPushNone
    | s :: ss =>
      compileFFP0Term body w fpBases (ρ ++ s) freeBase ++
      ss.flatMap fun s' => compileFFP0Term body w fpBases (ρ ++ s') freeBase ++ [.optMax]
  | .fpApp idx args, w, fpBases, ρ, _ =>
    let argVals := (List.finRange (γ[idx.val]'idx.isLt)).map fun i => ρ.getD (args i).val 0
    optSetAddr (fpBases.getD idx.val 0 + tupleValList w.length argVals) ++ [.loadSlot]
  | .fixpoint r body args, w, fpBases, ρ, freeBase =>
    let n := w.length
    let sz := n ^ r
    let curBase := freeBase
    let tmpBase := freeBase + sz
    let bodyFree := freeBase + 2 * sz
    let initOps := (List.range sz).flatMap fun j =>
      optPushNone ++ optSetAddr (curBase + j) ++ [.storeSlot]
    let pass1 := (enumTuplesNat n r).flatMap fun x =>
      compileFFP0Term body w (curBase :: fpBases) (ρ ++ x) bodyFree ++
      optSetAddr (tmpBase + tupleValList n x) ++ [.storeSlot]
    let pass2 := (List.range sz).flatMap fun j =>
      optSetAddr (curBase + j) ++ [.loadSlot] ++
      optSetAddr (tmpBase + j) ++ [.loadSlot, .optCoalesce] ++
      optSetAddr (curBase + j) ++ [.storeSlot]
    let roundOps := pass1 ++ pass2
    let iterOps := (List.range sz).flatMap fun _ => roundOps
    let argVals := (List.finRange r).map fun i => ρ.getD (args i).val 0
    initOps ++ iterOps ++ optSetAddr (curBase + tupleValList n argVals) ++ [.loadSlot]

theorem compileFFP0Term_rat {γ : List ℕ} {d : ℕ} (q : ℚ) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (γ := γ) (d := d) (.rat q) w fpBases ρ fb = optPushRat q := rfl
theorem compileFFP0Term_rank {γ : List ℕ} {d : ℕ} (v : Fin d) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (γ := γ) (.rank v) w fpBases ρ fb = optPushNat (ρ.getD v.val 0) := rfl
theorem compileFFP0Term_chi {γ : List ℕ} {d : ℕ} (φ : DiscreteFO d) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (γ := γ) (.chi φ) w fpBases ρ fb =
      optPushNat (if discreteFOEvalNat w φ ρ then 1 else 0) := rfl
theorem compileFFP0Term_add {γ : List ℕ} {d : ℕ} (a b : FFP0Term γ d) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.add a b) w fpBases ρ fb =
      compileFFP0Term a w fpBases ρ fb ++ compileFFP0Term b w fpBases ρ fb ++ [.optAdd] := rfl
theorem compileFFP0Term_sub {γ : List ℕ} {d : ℕ} (a b : FFP0Term γ d) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.sub a b) w fpBases ρ fb =
      compileFFP0Term a w fpBases ρ fb ++ compileFFP0Term b w fpBases ρ fb ++
        [.neg, .optAdd] := rfl
theorem compileFFP0Term_mul {γ : List ℕ} {d : ℕ} (a b : FFP0Term γ d) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.mul a b) w fpBases ρ fb =
      compileFFP0Term a w fpBases ρ fb ++ compileFFP0Term b w fpBases ρ fb ++ [.optMul] := rfl
theorem compileFFP0Term_div {γ : List ℕ} {d : ℕ} (a b : FFP0Term γ d) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.div a b) w fpBases ρ fb =
      compileFFP0Term a w fpBases ρ fb ++ compileFFP0Term b w fpBases ρ fb ++ [.optDiv] := rfl
theorem compileFFP0Term_sg {γ : List ℕ} {d : ℕ} (a : FFP0Term γ d) (w : List Bool)
    (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.sg a) w fpBases ρ fb = compileFFP0Term a w fpBases ρ fb ++ [.optSg] := rfl
theorem compileFFP0Term_maxOver {γ : List ℕ} {d : ℕ} (k : ℕ) (body : FFP0Term γ (d + k))
    (w : List Bool) (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.maxOver k body) w fpBases ρ fb = match enumTuplesNat w.length k with
      | [] => optPushNone
      | s :: ss => compileFFP0Term body w fpBases (ρ ++ s) fb ++
          ss.flatMap fun s' => compileFFP0Term body w fpBases (ρ ++ s') fb ++ [.optMax] := rfl
theorem compileFFP0Term_fpApp {γ : List ℕ} {d : ℕ} (idx : Fin γ.length)
    (args : Fin (γ[idx.val]'idx.isLt) → Fin d) (w : List Bool) (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.fpApp idx args) w fpBases ρ fb =
      optSetAddr (fpBases.getD idx.val 0 +
        tupleValList w.length ((List.finRange (γ[idx.val]'idx.isLt)).map
          fun i => ρ.getD (args i).val 0)) ++ [.loadSlot] := rfl
theorem compileFFP0Term_fixpoint {γ : List ℕ} {d : ℕ} (r : ℕ) (body : FFP0Term (r :: γ) (d + r))
    (args : Fin r → Fin d) (w : List Bool) (fpBases ρ : List ℕ) (fb : ℕ) :
    compileFFP0Term (.fixpoint r body args) w fpBases ρ fb =
      let n := w.length; let sz := n ^ r; let tmp := fb + sz; let bf := fb + 2 * sz
      ((List.range sz).flatMap fun j => optPushNone ++ optSetAddr (fb + j) ++ [.storeSlot]) ++
      ((List.range sz).flatMap fun _ =>
        ((enumTuplesNat n r).flatMap fun x =>
          compileFFP0Term body w (fb :: fpBases) (ρ ++ x) bf ++
          optSetAddr (tmp + tupleValList n x) ++ [.storeSlot]) ++
        ((List.range sz).flatMap fun j => optSetAddr (fb + j) ++ [.loadSlot] ++
          optSetAddr (tmp + j) ++ [.loadSlot, .optCoalesce] ++
          optSetAddr (fb + j) ++ [.storeSlot])) ++
      optSetAddr (fb + tupleValList n ((List.finRange r).map fun i => ρ.getD (args i).val 0)) ++
      [.loadSlot] := rfl

/-! ### Correctness, address bound, and slot well-formedness of `compileFFP0Term` -/

private theorem optMax_assoc (a b c : Option ℝ) :
    optMax (optMax a b) c = optMax a (optMax b c) := by
  cases a <;> cases b <;> cases c <;> simp [max_assoc]

private theorem foldl_optMax_eq_optMaxList (x : Option ℝ) (xs : List (Option ℝ)) :
    xs.foldl optMax x = optMaxList (x :: xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih (optMax x y)]
    cases ys with
    | nil => rfl
    | cons z zs => simp only [optMaxList_cons_cons, optMax_assoc]

/-- RAM-table agreement invariant matching `FFP0Env` entries with statically allocated slots. -/
@[expose] def EnvMatches (n : ℕ) {γ : List ℕ} (env : FFP0Env n γ) (fpBases : List ℕ)
    (slots : ℕ → Option ℝ) (dom : ℕ → Prop) (freeBase : ℕ) : Prop :=
  ∀ (idx : Fin γ.length),
    fpBases.getD idx.val 0 + n ^ (γ[idx.val]'idx.isLt) ≤ freeBase ∧
    ∀ u : Fin (γ[idx.val]'idx.isLt) → Fin n,
      dom (fpBases.getD idx.val 0 + tupleVal u) ∧
      slots (fpBases.getD idx.val 0 + tupleVal u) = env.get idx u

private theorem envMatches_mono {n : ℕ} {γ : List ℕ} {env : FFP0Env n γ} {fpBases : List ℕ}
    {slots slots' : ℕ → Option ℝ} {dom dom' : ℕ → Prop} {freeBase freeBase' : ℕ}
    (h : EnvMatches n env fpBases slots dom freeBase)
    (hFB : freeBase ≤ freeBase')
    (hSl : ∀ a < freeBase, slots' a = slots a)
    (hDom : ∀ a, dom a → dom' a) :
    EnvMatches n env fpBases slots' dom' freeBase' := by
  intro idx
  obtain ⟨hLe, hAt⟩ := h idx
  refine ⟨hLe.trans hFB, fun u => ?_⟩
  obtain ⟨hd, hs⟩ := hAt u
  have hlt : fpBases.getD idx.val 0 + tupleVal u < freeBase := by
    have := tupleVal_lt u; omega
  exact ⟨hDom _ hd, (hSl _ hlt).trans hs⟩

private theorem envMatches_cons {n r : ℕ} {γ : List ℕ} {Z : (Fin r → Fin n) → Option ℝ}
    {env : FFP0Env n γ} {fpBases : List ℕ} {slots : ℕ → Option ℝ} {dom : ℕ → Prop}
    {curBase bodyFree : ℕ}
    (hEnv : EnvMatches n env fpBases slots dom curBase)
    (hLe : curBase + n ^ r ≤ bodyFree)
    (hZ : ∀ u : Fin r → Fin n, dom (curBase + tupleVal u) ∧ slots (curBase + tupleVal u) = Z u) :
    EnvMatches n (.cons Z env) (curBase :: fpBases) slots dom bodyFree := by
  intro idx
  cases idx with
  | mk i hi =>
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.getElem_cons_zero, FFP0Env.get_zero]
      exact ⟨hLe, hZ⟩
    | succ i =>
      have hi' : i < γ.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨hB, hAt⟩ := hEnv ⟨i, hi'⟩
      simp only [List.getD_cons_succ, List.getElem_cons_succ, FFP0Env.get_succ]
      exact ⟨hB.trans (by omega), hAt⟩

private theorem optSub_eq_optAdd_neg (a b : Option ℝ) :
    optAdd a (b.map fun v => -v) = optSub a b := by
  cases a <;> cases b <;> simp [sub_eq_add_neg]

/-- Full semantic, RAM-address, and well-formedness specification of `compileFFP0Term`. -/
theorem compileFFP0Term_spec {γ : List ℕ} {d : ℕ} (t : FFP0Term γ d) :
    ∀ (w : List Bool) (env : FFP0Env w.length γ) (fpBases : List ℕ)
      (ρ : Fin d → Fin w.length) (freeBase addr : ℕ)
      (slots : ℕ → Option ℝ) (dom : ℕ → Prop),
      EnvMatches w.length env fpBases slots dom freeBase →
      ∃ (addr' : ℕ) (slots' : ℕ → Option ℝ) (dom' : ℕ → Prop),
        addr' ≤ max addr (freeBase + t.ramSlots w.length) ∧
        (∀ a < freeBase, slots' a = slots a) ∧
        (∀ a, dom a → dom' a) ∧
        (∀ stk rest,
          evalOptOps addr slots stk
            (compileFFP0Term t w fpBases (finTupleToList ρ) freeBase ++ rest) =
          evalOptOps addr' slots' (t.eval w env ρ :: stk) rest) ∧
        (∀ rest,
          optMaxAddr addr (compileFFP0Term t w fpBases (finTupleToList ρ) freeBase ++ rest) ≤
            max (max addr (freeBase + t.ramSlots w.length)) (optMaxAddr addr' rest)) ∧
        (∀ rest, optWellFormed dom' addr' rest →
          optWellFormed dom addr
            (compileFFP0Term t w fpBases (finTupleToList ρ) freeBase ++ rest)) := by
  induction t with
  | rat q =>
    intro w env fpBases ρ freeBase addr slots dom _
    refine ⟨addr, slots, dom, le_max_left _ _, fun _ _ => rfl, fun _ h => h,
      fun stk rest => evalOptOps_optPushRat addr slots stk q rest,
      fun rest => by rw [compileFFP0Term, optMaxAddr_optPushRat]; exact le_max_right _ _,
      fun rest hwf => by rw [compileFFP0Term, optWellFormed_optPushRat]; exact hwf⟩
  | rank v =>
    intro w env fpBases ρ freeBase addr slots dom _
    refine ⟨addr, slots, dom, le_max_left _ _, fun _ _ => rfl, fun _ h => h,
      fun stk rest => by
        simp only [compileFFP0Term, finTupleToList_getD, FFP0Term.eval_rank]
        exact evalOptOps_optPushNat addr slots stk (ρ v).val rest,
      fun rest => by rw [compileFFP0Term, optMaxAddr_optPushNat]; exact le_max_right _ _,
      fun rest hwf => by rw [compileFFP0Term, optWellFormed_optPushNat]; exact hwf⟩
  | chi φ =>
    intro w env fpBases ρ freeBase addr slots dom _
    refine ⟨addr, slots, dom, le_max_left _ _, fun _ _ => rfl, fun _ h => h,
      fun stk rest => by
        simp only [compileFFP0Term, discreteFOEvalNat_eq_eval, FFP0Term.eval_chi]
        rw [evalOptOps_optPushNat]; cases φ.eval w ρ <;> simp,
      fun rest => by rw [compileFFP0Term, optMaxAddr_optPushNat]; exact le_max_right _ _,
      fun rest hwf => by rw [compileFFP0Term, optWellFormed_optPushNat]; exact hwf⟩
  | add a b ihA ihB | mul a b ihA ihB | div a b ihA ihB =>
    intro w env fpBases ρ freeBase addr slots dom hEnv
    obtain ⟨addr1, slots1, dom1, hA1, hSl1, hDom1, hEv1, hMax1, hWF1⟩ :=
      ihA w env fpBases ρ freeBase addr slots dom hEnv
    obtain ⟨addr2, slots2, dom2, hA2, hSl2, hDom2, hEv2, hMax2, hWF2⟩ :=
      ihB w env fpBases ρ freeBase addr1 slots1 dom1 (envMatches_mono hEnv le_rfl hSl1 hDom1)
    refine ⟨addr2, slots2, dom2, by simp only [FFP0Term.ramSlots]; omega,
      fun j hj => (hSl2 j hj).trans (hSl1 j hj), fun j hj => hDom2 j (hDom1 j hj),
      fun stk rest => by
        simp only [compileFFP0Term, List.append_assoc, FFP0Term.eval_add, FFP0Term.eval_mul,
          FFP0Term.eval_div]
        rw [hEv1, hEv2, List.singleton_append]
        simp only [evalOptOps_optAdd_cons, evalOptOps_optMul_cons, evalOptOps_optDiv_cons],
      fun rest => by
        simp only [compileFFP0Term, List.append_assoc, List.singleton_append, FFP0Term.ramSlots]
        refine (hMax1 _).trans (max_le (by omega) ((hMax2 _).trans ?_))
        simp [max_eq_right (le_optMaxAddr addr2 rest)]
        omega,
      fun rest hwf => by
        simp only [compileFFP0Term, List.append_assoc, List.singleton_append]
        exact hWF1 _ (hWF2 _ (by simpa using hwf))⟩
  | sub a b ihA ihB =>
    intro w env fpBases ρ freeBase addr slots dom hEnv
    obtain ⟨addr1, slots1, dom1, hA1, hSl1, hDom1, hEv1, hMax1, hWF1⟩ :=
      ihA w env fpBases ρ freeBase addr slots dom hEnv
    obtain ⟨addr2, slots2, dom2, hA2, hSl2, hDom2, hEv2, hMax2, hWF2⟩ :=
      ihB w env fpBases ρ freeBase addr1 slots1 dom1 (envMatches_mono hEnv le_rfl hSl1 hDom1)
    refine ⟨addr2, slots2, dom2, by simp only [FFP0Term.ramSlots]; omega,
      fun j hj => (hSl2 j hj).trans (hSl1 j hj), fun j hj => hDom2 j (hDom1 j hj),
      fun stk rest => by
        simp only [compileFFP0Term, List.append_assoc, FFP0Term.eval_sub]
        rw [hEv1, hEv2, List.cons_append, List.singleton_append, evalOptOps_neg_cons,
          evalOptOps_optAdd_cons, optSub_eq_optAdd_neg],
      fun rest => by
        simp only [compileFFP0Term, List.append_assoc, List.cons_append, List.nil_append,
          FFP0Term.ramSlots]
        refine (hMax1 _).trans (max_le (by omega) ((hMax2 _).trans ?_))
        simp [max_eq_right (le_optMaxAddr addr2 rest)]
        omega,
      fun rest hwf => by
        simp only [compileFFP0Term, List.append_assoc, List.cons_append, List.nil_append]
        exact hWF1 _ (hWF2 _ (by simpa using hwf))⟩
  | sg a ihA =>
    intro w env fpBases ρ freeBase addr slots dom hEnv
    obtain ⟨addr1, slots1, dom1, hA1, hSl1, hDom1, hEv1, hMax1, hWF1⟩ :=
      ihA w env fpBases ρ freeBase addr slots dom hEnv
    refine ⟨addr1, slots1, dom1, hA1, hSl1, hDom1,
      fun stk rest => by
        simp only [compileFFP0Term, List.append_assoc, FFP0Term.eval_sg]
        rw [hEv1, List.singleton_append, evalOptOps_optSg_cons],
      fun rest => by
        simp only [compileFFP0Term, List.append_assoc, List.singleton_append, FFP0Term.ramSlots]
        refine (hMax1 _).trans ?_
        simp [max_eq_right (le_optMaxAddr addr1 rest)],
      fun rest hwf => by
        simp only [compileFFP0Term, List.append_assoc, List.singleton_append]
        exact hWF1 _ (by simpa using hwf)⟩
  | maxOver k body ihBody =>
    intro w env fpBases ρ freeBase addr slots dom hEnv
    cases he : enumTuples w.length k with
    | nil =>
      refine ⟨addr, slots, dom, le_max_left _ _, fun _ _ => rfl, fun _ h => h,
        fun stk rest => by
          simp only [compileFFP0Term, enumTuplesNat_eq_map, he, List.map_nil, FFP0Term.eval_maxOver,
            optMaxList_nil]
          exact evalOptOps_optPushNone addr slots stk rest,
        fun rest => by
          simp only [compileFFP0Term, enumTuplesNat_eq_map, he, List.map_nil,
            optMaxAddr_optPushNone]
          exact le_max_right _ _,
        fun rest hwf => by
          simp only [compileFFP0Term, enumTuplesNat_eq_map, he, List.map_nil,
            optWellFormed_optPushNone]
          exact hwf⟩
    | cons s₀ ss =>
      obtain ⟨addr0, slots0, dom0, hA0, hSl0, hDom0, hEv0, hMax0, hWF0⟩ :=
        ihBody w env fpBases (Fin.append ρ s₀) freeBase addr slots dom hEnv
      have hEnv0 := envMatches_mono hEnv le_rfl hSl0 hDom0
      have hFold : ∀ (us : List (Fin k → Fin w.length)) (curA : ℕ)
          (curSl : ℕ → Option ℝ) (curDom : ℕ → Prop),
          curA ≤ max addr (freeBase + body.ramSlots w.length) →
          EnvMatches w.length env fpBases curSl curDom freeBase →
          ∃ (addr' : ℕ) (slots' : ℕ → Option ℝ) (dom' : ℕ → Prop),
            addr' ≤ max addr (freeBase + body.ramSlots w.length) ∧
            (∀ a < freeBase, slots' a = curSl a) ∧
            (∀ a, curDom a → dom' a) ∧
            (∀ acc stk rest,
              evalOptOps curA curSl (acc :: stk)
                ((us.map finTupleToList).flatMap (fun s' =>
                  compileFFP0Term body w fpBases (finTupleToList ρ ++ s') freeBase ++ [.optMax]) ++
                  rest) =
              evalOptOps addr' slots'
                ((us.map fun u => body.eval w env (Fin.append ρ u)).foldl optMax acc :: stk)
                rest) ∧
            (∀ rest,
              optMaxAddr curA ((us.map finTupleToList).flatMap (fun s' =>
                compileFFP0Term body w fpBases (finTupleToList ρ ++ s') freeBase ++ [.optMax]) ++
                rest) ≤
                max (max addr (freeBase + body.ramSlots w.length)) (optMaxAddr addr' rest)) ∧
            (∀ rest, optWellFormed dom' addr' rest →
              optWellFormed curDom curA ((us.map finTupleToList).flatMap (fun s' =>
                compileFFP0Term body w fpBases (finTupleToList ρ ++ s') freeBase ++ [.optMax]) ++
                rest)) := by
        intro us
        induction us with
        | nil =>
          intro curA curSl curDom hCA _
          refine ⟨curA, curSl, curDom, hCA, fun _ _ => rfl, fun _ h => h,
            fun _ _ _ => rfl, fun _ => le_max_right _ _, fun _ h => h⟩
        | cons u us' ihU =>
          intro curA curSl curDom hCA hEC
          obtain ⟨a1, sl1, d1, hA1, hSl1, hD1, hEv1, hM1, hW1⟩ :=
            ihBody w env fpBases (Fin.append ρ u) freeBase curA curSl curDom hEC
          have hA1' : a1 ≤ max addr (freeBase + body.ramSlots w.length) := by omega
          have hE1 := envMatches_mono hEC le_rfl hSl1 hD1
          obtain ⟨a2, sl2, d2, hA2, hSl2, hD2, hEv2, hM2, hW2⟩ := ihU a1 sl1 d1 hA1' hE1
          refine ⟨a2, sl2, d2, hA2, fun j hj => (hSl2 j hj).trans (hSl1 j hj),
            fun j hj => hD2 j (hD1 j hj), fun acc stk rest => ?_, fun rest => ?_,
            fun rest hwf => ?_⟩
          · rw [List.map_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
              List.singleton_append, List.map_cons, List.foldl_cons, ← finTupleToList_append, hEv1,
              evalOptOps_optMax_cons]
            exact hEv2 (optMax acc (body.eval w env (Fin.append ρ u))) stk rest
          · rw [List.map_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
              List.singleton_append, ← finTupleToList_append]
            have hm1 := hM1 (.optMax :: ((us'.map finTupleToList).flatMap (fun s' =>
              compileFFP0Term body w fpBases (finTupleToList ρ ++ s') freeBase ++ [.optMax]) ++
              rest))
            simp only [optMaxAddr_other _ (op := .optMax) (by decide) (by decide) (by decide),
              max_eq_right (le_optMaxAddr a1 _)] at hm1
            have hm2 := hM2 rest
            omega
          · rw [List.map_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
              List.singleton_append, ← finTupleToList_append]
            exact hW1 _ (by simpa using hW2 _ hwf)
      obtain ⟨addr', slots', dom', hA', hSl', hDom', hEv', hMax', hWF'⟩ :=
        hFold ss addr0 slots0 dom0 hA0 hEnv0
      refine ⟨addr', slots', dom', hA', fun j hj => (hSl' j hj).trans (hSl0 j hj),
        fun j hj => hDom' j (hDom0 j hj), fun stk rest => ?_, fun rest => ?_, fun rest hwf => ?_⟩
      · simp only [compileFFP0Term, enumTuplesNat_eq_map, he, List.map_cons, List.append_assoc,
          FFP0Term.eval_maxOver]
        rw [← finTupleToList_append, hEv0, hEv', foldl_optMax_eq_optMaxList]
      · simp only [compileFFP0Term, enumTuplesNat_eq_map, he, List.map_cons, List.append_assoc,
          FFP0Term.ramSlots]
        rw [← finTupleToList_append]
        have hm0 := hMax0 ((ss.map finTupleToList).flatMap (fun s' =>
          compileFFP0Term body w fpBases (finTupleToList ρ ++ s') freeBase ++ [.optMax]) ++ rest)
        have hm1 := hMax' rest
        omega
      · simp only [compileFFP0Term, enumTuplesNat_eq_map, he, List.map_cons, List.append_assoc]
        rw [← finTupleToList_append]
        exact hWF0 _ (hWF' _ hwf)
  | @fpApp γ _ idx args =>
    intro w env fpBases ρ freeBase addr slots dom hEnv
    obtain ⟨hLe, hAt⟩ := hEnv idx
    let u : Fin (γ[idx.val]'idx.isLt) → Fin w.length := fun i => ρ (args i)
    obtain ⟨hDomU, hSlU⟩ := hAt u
    have hArgEq : ((List.finRange (γ[idx.val]'idx.isLt)).map fun i =>
        (finTupleToList ρ).getD (args i).val 0) = finTupleToList u := by
      simp only [finTupleToList]
      exact List.map_congr_left fun i _ => finTupleToList_getD ρ (args i)
    have hTV : tupleValList w.length ((List.finRange (γ[idx.val]'idx.isLt)).map fun i =>
        (finTupleToList ρ).getD (args i).val 0) = tupleVal u := by
      rw [hArgEq, tupleValList_finTupleToList]
    have hAddrLe : fpBases.getD idx.val 0 + tupleVal u ≤ freeBase := by
      have := tupleVal_lt u; omega
    refine ⟨fpBases.getD idx.val 0 + tupleVal u, slots, dom,
      by simp only [FFP0Term.ramSlots]; omega,
      fun _ _ => rfl, fun _ h => h, fun stk rest => ?_, fun rest => ?_, fun rest hwf => ?_⟩
    · simp only [compileFFP0Term, List.append_assoc, List.singleton_append, hTV,
        evalOptOps_optSetAddr, evalOptOps_loadSlot, hSlU, FFP0Term.eval_fpApp, u]
    · simp only [compileFFP0Term, List.append_assoc, List.singleton_append, hTV,
        optMaxAddr_optSetAddr,
        optMaxAddr_other _ (op := .loadSlot) (by decide) (by decide) (by decide),
        FFP0Term.ramSlots, max_eq_right (le_optMaxAddr _ rest)]
      omega
    · simp only [compileFFP0Term, List.append_assoc, List.singleton_append, hTV,
        optWellFormed_optSetAddr, optWellFormed_loadSlot]
      exact ⟨hDomU, hwf⟩
  | @fixpoint γ _ r body args ihBody =>
    intro w env fpBases ρ freeBase addr slots dom hEnv
    let n := w.length
    let sz := n ^ r
    let curBase := freeBase
    let tmpBase := freeBase + sz
    let bodyFree := freeBase + 2 * sz
    let Bmax := max addr (freeBase + (2 * sz + body.ramSlots n))
    let F : ((Fin r → Fin n) → Option ℝ) → (Fin r → Fin n) → Option ℝ :=
      fun Z u => body.eval w (.cons Z env) (Fin.append ρ u)
    -- Step A: initialize `[curBase, curBase + sz)` to `none`
    have hInit : ∀ m ≤ sz,
        ∃ (aI : ℕ) (slI : ℕ → Option ℝ) (dI : ℕ → Prop),
          aI ≤ Bmax ∧
          (∀ a < curBase, slI a = slots a) ∧
          (∀ j < m, dI (curBase + j) ∧ slI (curBase + j) = none) ∧
          (∀ a, dom a → dI a) ∧
          (∀ stk rest,
            evalOptOps addr slots stk
              (((List.range m).flatMap fun j =>
                optPushNone ++ optSetAddr (curBase + j) ++ [.storeSlot]) ++ rest) =
            evalOptOps aI slI stk rest) ∧
          (∀ rest,
            optMaxAddr addr (((List.range m).flatMap fun j =>
              optPushNone ++ optSetAddr (curBase + j) ++ [.storeSlot]) ++ rest) ≤
              max Bmax (optMaxAddr aI rest)) ∧
          (∀ rest, optWellFormed dI aI rest →
            optWellFormed dom addr (((List.range m).flatMap fun j =>
              optPushNone ++ optSetAddr (curBase + j) ++ [.storeSlot]) ++ rest)) := by
      intro m hm
      induction m with
      | zero =>
        refine ⟨addr, slots, dom, le_max_left _ _, fun _ _ => rfl, fun _ hj => by omega,
          fun _ h => h, fun _ _ => rfl, fun _ => le_max_right _ _, fun _ h => h⟩
      | succ m ihm =>
        obtain ⟨a1, sl1, d1, hA1, hSl1, hZ1, hD1, hEv1, hM1, hW1⟩ := ihm (by omega)
        let sl2 := Function.update sl1 (curBase + m) none
        let d2 : ℕ → Prop := fun a => a = curBase + m ∨ d1 a
        refine ⟨curBase + m, sl2, d2, by dsimp only [Bmax, curBase]; omega,
          fun a ha => by
            rw [show sl2 a = sl1 a from Function.update_of_ne (by omega) _ _]; exact hSl1 a ha,
          fun j hj => ?_, fun a ha => Or.inr (hD1 a ha), fun stk rest => ?_, fun rest => ?_,
          fun rest hwf => ?_⟩
        · by_cases hjm : j = m
          · subst hjm; exact ⟨Or.inl rfl, Function.update_self _ _ _⟩
          · obtain ⟨hd, hs⟩ := hZ1 j (by omega)
            exact ⟨Or.inr hd, by rw [show sl2 (curBase + j) = sl1 (curBase + j) from
              Function.update_of_ne (by omega) _ _]; exact hs⟩
        · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, hEv1]
          simp only [List.append_assoc, evalOptOps_optPushNone, evalOptOps_optSetAddr,
            List.singleton_append, evalOptOps_storeSlot_cons, sl2]
        · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          have hm1 := hM1 ((optPushNone ++ optSetAddr (curBase + m) ++ [.storeSlot]) ++ rest)
          simp only [List.append_assoc, optMaxAddr_optPushNone, optMaxAddr_optSetAddr,
            List.singleton_append,
            optMaxAddr_other _ (op := .storeSlot) (by decide) (by decide) (by decide),
            max_eq_right (le_optMaxAddr (curBase + m) rest)] at hm1 ⊢
          dsimp only [Bmax, curBase] at *
          omega
        · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
          refine hW1 _ ?_
          simp only [List.append_assoc, optWellFormed_optPushNone, optWellFormed_optSetAddr,
            List.singleton_append, optWellFormed_storeSlot]
          exact hwf
    obtain ⟨aInit, slInit, dInit, hAInit, hSlInit, hZInit, hDInit, hEvInit, hMInit, hWInit⟩ :=
      hInit sz le_rfl
    -- Step B: single round of fixed-point update (`pass1 ++ pass2`)
    let pass1 := (enumTuplesNat n r).flatMap fun x =>
      compileFFP0Term body w (curBase :: fpBases) (finTupleToList ρ ++ x) bodyFree ++
      optSetAddr (tmpBase + tupleValList n x) ++ [.storeSlot]
    let pass2 := (List.range sz).flatMap fun j =>
      optSetAddr (curBase + j) ++ [.loadSlot] ++
      optSetAddr (tmpBase + j) ++ [.loadSlot, .optCoalesce] ++
      optSetAddr (curBase + j) ++ [.storeSlot]
    have hRound : ∀ (step curA : ℕ) (curSl : ℕ → Option ℝ) (curDom : ℕ → Prop),
        curA ≤ Bmax →
        (∀ a < curBase, curSl a = slots a) →
        (∀ u : Fin r → Fin n, curDom (curBase + tupleVal u) ∧
          curSl (curBase + tupleVal u) = fpIter F step u) →
        (∀ a, dom a → curDom a) →
        ∃ (nxtA : ℕ) (nxtSl : ℕ → Option ℝ) (nxtDom : ℕ → Prop),
          nxtA ≤ Bmax ∧
          (∀ a < curBase, nxtSl a = slots a) ∧
          (∀ u : Fin r → Fin n, nxtDom (curBase + tupleVal u) ∧
            nxtSl (curBase + tupleVal u) = fpIter F (step + 1) u) ∧
          (∀ a, curDom a → nxtDom a) ∧
          (∀ stk rest,
            evalOptOps curA curSl stk ((pass1 ++ pass2) ++ rest) =
            evalOptOps nxtA nxtSl stk rest) ∧
          (∀ rest,
            optMaxAddr curA ((pass1 ++ pass2) ++ rest) ≤ max Bmax (optMaxAddr nxtA rest)) ∧
          (∀ rest, optWellFormed nxtDom nxtA rest →
            optWellFormed curDom curA ((pass1 ++ pass2) ++ rest)) := by
      intro step curA curSl curDom hCA hSlPre hCurZ hDomPre
      -- Clean generalized Pass 1 induction on `us`
      have hPass1G : ∀ (us : List (Fin r → Fin n)) (a0 : ℕ) (sl0 : ℕ → Option ℝ)
          (d0 : ℕ → Prop),
          a0 ≤ Bmax →
          (∀ a < tmpBase, sl0 a = curSl a) →
          (∀ a, curDom a → d0 a) →
          ∃ (aP1 : ℕ) (slP1 : ℕ → Option ℝ) (dP1 : ℕ → Prop),
            aP1 ≤ Bmax ∧
            (∀ a < tmpBase, slP1 a = curSl a) ∧
            (∀ u, (d0 (tmpBase + tupleVal u) ∧ sl0 (tmpBase + tupleVal u) = F (fpIter F step) u) ∨
              u ∈ us →
              dP1 (tmpBase + tupleVal u) ∧ slP1 (tmpBase + tupleVal u) = F (fpIter F step) u) ∧
            (∀ a, d0 a → dP1 a) ∧
            (∀ stk rest,
              evalOptOps a0 sl0 stk
                (((us.map finTupleToList).flatMap fun x =>
                  compileFFP0Term body w (curBase :: fpBases) (finTupleToList ρ ++ x) bodyFree ++
                  optSetAddr (tmpBase + tupleValList n x) ++ [.storeSlot]) ++ rest) =
              evalOptOps aP1 slP1 stk rest) ∧
            (∀ rest,
              optMaxAddr a0 (((us.map finTupleToList).flatMap fun x =>
                compileFFP0Term body w (curBase :: fpBases) (finTupleToList ρ ++ x) bodyFree ++
                optSetAddr (tmpBase + tupleValList n x) ++ [.storeSlot]) ++ rest) ≤
                max Bmax (optMaxAddr aP1 rest)) ∧
            (∀ rest, optWellFormed dP1 aP1 rest →
              optWellFormed d0 a0 (((us.map finTupleToList).flatMap fun x =>
                compileFFP0Term body w (curBase :: fpBases) (finTupleToList ρ ++ x) bodyFree ++
                optSetAddr (tmpBase + tupleValList n x) ++ [.storeSlot]) ++ rest)) := by
        intro us
        induction us with
        | nil =>
          intro a0 sl0 d0 hA0 hSl0 _
          refine ⟨a0, sl0, d0, hA0, hSl0, fun u hu => hu.elim id (fun h => by simp at h),
            fun _ h => h, fun _ _ => rfl, fun _ => le_max_right _ _, fun _ h => h⟩
        | cons u us' ihU =>
          intro a0 sl0 d0 hA0 hSl0 hD0
          have hEnv0 : EnvMatches n (.cons (fpIter F step) env) (curBase :: fpBases)
              sl0 d0 bodyFree :=
            envMatches_cons
              (envMatches_mono hEnv le_rfl
                (fun a ha => (hSl0 a (by dsimp only [curBase, tmpBase]; omega)).trans (hSlPre a ha))
                (fun a ha => hD0 a (hDomPre a ha)))
              (by dsimp only [curBase, bodyFree, sz]; omega)
              (fun v => ⟨hD0 _ (hCurZ v).1,
                (hSl0 _ (by have := tupleVal_lt v; dsimp only [curBase, tmpBase, sz]; omega)).trans
                  (hCurZ v).2⟩)
          obtain ⟨a1, sl1, d1, hA1, hSl1, hD1, hEv1, hM1, hW1⟩ :=
            ihBody w (.cons (fpIter F step) env) (curBase :: fpBases) (Fin.append ρ u)
              bodyFree a0 sl0 d0 hEnv0
          let a2 := tmpBase + tupleVal u
          let sl2 := Function.update sl1 a2 (F (fpIter F step) u)
          let d2 : ℕ → Prop := fun a => a = a2 ∨ d1 a
          have hA2Le : a2 ≤ Bmax := by
            have := tupleVal_lt u; dsimp only [a2, Bmax, tmpBase, sz]; omega
          have hSl2 : ∀ a < tmpBase, sl2 a = curSl a := fun a ha => by
            rw [show sl2 a = sl1 a from Function.update_of_ne (by dsimp only [a2]; omega) _ _,
              hSl1 a (by dsimp only [tmpBase, bodyFree]; omega)]
            exact hSl0 a ha
          have hD2 : ∀ a, curDom a → d2 a := fun a ha => Or.inr (hD1 a (hD0 a ha))
          obtain ⟨aP1, slP1, dP1, hAP1, hSlP1, hTmpP1, hDP1, hEvP1, hMP1, hWP1⟩ :=
            ihU a2 sl2 d2 hA2Le hSl2 hD2
          refine ⟨aP1, slP1, dP1, hAP1, hSlP1, fun v hv => ?_,
            fun a ha => hDP1 a (Or.inr (hD1 a ha)), fun stk rest => ?_, fun rest => ?_,
            fun rest hwf => ?_⟩
          · refine hTmpP1 v ?_
            rcases hv with ⟨hd0v, hsl0v⟩ | hvmem
            · left
              by_cases hvu : v = u
              · subst hvu; exact ⟨Or.inl rfl, Function.update_self _ _ _⟩
              · have hne : tmpBase + tupleVal v ≠ a2 := by
                  intro heq; exact hvu (tupleVal_injective (by dsimp only [a2] at heq; omega))
                refine ⟨Or.inr (hD1 _ hd0v), ?_⟩
                rw [show sl2 (tmpBase + tupleVal v) = sl1 (tmpBase + tupleVal v) from
                  Function.update_of_ne hne _ _,
                  hSl1 _ (by have := tupleVal_lt v; dsimp only [tmpBase, bodyFree, sz]; omega)]
                exact hsl0v
            · rcases List.mem_cons.mp hvmem with rfl | hv'
              · exact Or.inl ⟨Or.inl rfl, Function.update_self _ _ _⟩
              · exact Or.inr hv'
          · rw [List.map_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
              List.append_assoc, List.singleton_append, ← finTupleToList_append, hEv1,
              tupleValList_finTupleToList, evalOptOps_optSetAddr, evalOptOps_storeSlot_cons]
            exact hEvP1 stk rest
          · rw [List.map_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
              List.append_assoc, List.singleton_append, ← finTupleToList_append,
              tupleValList_finTupleToList]
            have hm1 := hM1 (optSetAddr a2 ++ .storeSlot :: ((us'.map finTupleToList).flatMap
              (fun x => compileFFP0Term body w (curBase :: fpBases)
                (finTupleToList ρ ++ x) bodyFree ++
                optSetAddr (tmpBase + tupleValList n x) ++ [.storeSlot]) ++ rest))
            have hm2 := hMP1 rest
            simp only [optMaxAddr_optSetAddr,
              optMaxAddr_other _ (op := .storeSlot) (by decide) (by decide) (by decide),
              max_eq_right (le_optMaxAddr a2 _)] at hm1
            dsimp only [Bmax, bodyFree, n, a2] at *
            omega
          · rw [List.map_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
              List.append_assoc, List.singleton_append, ← finTupleToList_append,
              tupleValList_finTupleToList]
            refine hW1 _ ?_
            rw [optWellFormed_optSetAddr, optWellFormed_storeSlot]
            exact hWP1 _ hwf
      obtain ⟨aP1, slP1, dP1, hAP1, hSlP1, hTmpP1, hDP1, hEvP1, hMP1, hWP1⟩ :=
        hPass1G (enumTuples n r) curA curSl curDom hCA (fun _ _ => rfl) (fun _ h => h)
      have hTmpAll : ∀ u : Fin r → Fin n,
          dP1 (tmpBase + tupleVal u) ∧ slP1 (tmpBase + tupleVal u) = F (fpIter F step) u :=
        fun u => hTmpP1 u (Or.inr (mem_enumTuples u))
      have hIdxOf : ∀ j < sz, ∃ u : Fin r → Fin n, tupleVal u = j := by
        intro j hj
        cases r with
        | zero =>
          have hj0 : j = 0 := by simp [sz] at hj; omega
          exact ⟨Fin.elim0, by rw [hj0]; rfl⟩
        | succ r' =>
          have hnPos : 0 < n := by
            by_contra h0; have : n = 0 := by omega
            simp [sz, this] at hj
          exact ⟨tupleOfVal hnPos (r' + 1) j, tupleVal_tupleOfVal hnPos (r' + 1) j hj⟩
      -- Pass 2 over `List.range m` (`m ≤ sz`)
      have hPass2 : ∀ m ≤ sz,
          ∃ (aP2 : ℕ) (slP2 : ℕ → Option ℝ) (dP2 : ℕ → Prop),
            aP2 ≤ Bmax ∧
            (∀ a < curBase, slP2 a = curSl a) ∧
            (∀ j, m ≤ j → j < sz → slP2 (curBase + j) = slP1 (curBase + j)) ∧
            (∀ j < sz, slP2 (tmpBase + j) = slP1 (tmpBase + j)) ∧
            (∀ j < m, dP2 (curBase + j) ∧
              slP2 (curBase + j) = optCoalesce (slP1 (curBase + j)) (slP1 (tmpBase + j))) ∧
            (∀ a, dP1 a → dP2 a) ∧
            (∀ stk rest,
              evalOptOps aP1 slP1 stk
                (((List.range m).flatMap fun j =>
                  optSetAddr (curBase + j) ++ [.loadSlot] ++
                  optSetAddr (tmpBase + j) ++ [.loadSlot, .optCoalesce] ++
                  optSetAddr (curBase + j) ++ [.storeSlot]) ++ rest) =
              evalOptOps aP2 slP2 stk rest) ∧
            (∀ rest,
              optMaxAddr aP1 (((List.range m).flatMap fun j =>
                optSetAddr (curBase + j) ++ [.loadSlot] ++
                optSetAddr (tmpBase + j) ++ [.loadSlot, .optCoalesce] ++
                optSetAddr (curBase + j) ++ [.storeSlot]) ++ rest) ≤
                max Bmax (optMaxAddr aP2 rest)) ∧
            (∀ rest, optWellFormed dP2 aP2 rest →
              optWellFormed dP1 aP1 (((List.range m).flatMap fun j =>
                optSetAddr (curBase + j) ++ [.loadSlot] ++
                optSetAddr (tmpBase + j) ++ [.loadSlot, .optCoalesce] ++
                optSetAddr (curBase + j) ++ [.storeSlot]) ++ rest)) := by
        intro m hm
        induction m with
        | zero =>
          refine ⟨aP1, slP1, dP1, hAP1,
            fun a ha => hSlP1 a (by dsimp only [curBase, tmpBase]; omega), fun _ _ _ => rfl,
            fun _ _ => rfl, fun _ hj => by omega, fun _ h => h, fun _ _ => rfl,
            fun _ => le_max_right _ _, fun _ h => h⟩
        | succ m ihm =>
          obtain ⟨a1, sl1, d1, hA1, hSlPre1, hCurKeep, hTmpKeep, hUpd1, hD1, hEv1, hM1, hW1⟩ :=
            ihm (by omega)
          let sl2 := Function.update sl1 (curBase + m)
            (optCoalesce (slP1 (curBase + m)) (slP1 (tmpBase + m)))
          let d2 : ℕ → Prop := fun a => a = curBase + m ∨ d1 a
          obtain ⟨u_m, hu_m⟩ := hIdxOf m (by omega)
          have hDomCurM : d1 (curBase + m) := by
            rw [← hu_m]; exact hD1 _ (hDP1 _ (hCurZ u_m).1)
          have hDomTmpM : d1 (tmpBase + m) := by
            rw [← hu_m]; exact hD1 _ (hTmpAll u_m).1
          refine ⟨curBase + m, sl2, d2, by dsimp only [Bmax, curBase]; omega,
            fun a ha => by
              rw [show sl2 a = sl1 a from Function.update_of_ne (by omega) _ _]; exact hSlPre1 a ha,
            fun j hj1 hj2 => by
              rw [show sl2 (curBase + j) = sl1 (curBase + j) from
                Function.update_of_ne (by omega) _ _]
              exact hCurKeep j (by omega) hj2,
            fun j hj => by
              rw [show sl2 (tmpBase + j) = sl1 (tmpBase + j) from
                Function.update_of_ne (by dsimp only [curBase, tmpBase]; omega) _ _]
              exact hTmpKeep j hj,
            fun j hj => ?_, fun a ha => Or.inr (hD1 a ha), fun stk rest => ?_, fun rest => ?_,
            fun rest hwf => ?_⟩
          · by_cases hjm : j = m
            · subst hjm; exact ⟨Or.inl rfl, Function.update_self _ _ _⟩
            · obtain ⟨hd, hs⟩ := hUpd1 j (by omega)
              exact ⟨Or.inr hd, by
                rw [show sl2 (curBase + j) = sl1 (curBase + j) from
                  Function.update_of_ne (by omega) _ _]
                exact hs⟩
          · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
              hEv1]
            simp only [List.append_assoc, evalOptOps_optSetAddr, List.cons_append, List.nil_append,
              evalOptOps_loadSlot, evalOptOps_optCoalesce_cons, evalOptOps_storeSlot_cons,
              hCurKeep m le_rfl (by omega), hTmpKeep m (by omega), sl2]
          · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            have hstep : optMaxAddr a1 ((optSetAddr (curBase + m) ++ [.loadSlot] ++
                optSetAddr (tmpBase + m) ++ [.loadSlot, .optCoalesce] ++
                optSetAddr (curBase + m) ++ [.storeSlot]) ++ rest) ≤
                max Bmax (optMaxAddr (curBase + m) rest) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append,
                optMaxAddr_optSetAddr,
                optMaxAddr_other _ (op := .loadSlot) (by decide) (by decide) (by decide),
                optMaxAddr_other _ (op := .optCoalesce) (by decide) (by decide) (by decide),
                optMaxAddr_other _ (op := .storeSlot) (by decide) (by decide) (by decide)]
              have hcm : curBase + m ≤ Bmax := by dsimp only [Bmax, curBase]; omega
              have htm : tmpBase + m ≤ Bmax := by dsimp only [Bmax, tmpBase]; omega
              omega
            exact (hM1 _).trans (max_le (le_max_left _ _) hstep)
          · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            refine hW1 _ ?_
            simpa [List.append_assoc, optWellFormed_optSetAddr] using
              ⟨hDomCurM, hDomTmpM, hwf⟩
      obtain ⟨aP2, slP2, dP2, hAP2, hSlP2, _, _, hUpdP2, hDP2, hEvP2, hMP2, hWP2⟩ :=
        hPass2 sz le_rfl
      refine ⟨aP2, slP2, dP2, hAP2, fun a ha => (hSlP2 a ha).trans (hSlPre a ha),
        fun u => ?_, fun a ha => hDP2 a (hDP1 a ha), fun stk rest => ?_, fun rest => ?_,
        fun rest hwf => ?_⟩
      · have hlt : tupleVal u < sz := tupleVal_lt u
        obtain ⟨hd, hs⟩ := hUpdP2 (tupleVal u) hlt
        refine ⟨hd, ?_⟩
        rw [hs, hSlP1 _ (by dsimp only [curBase, tmpBase]; omega), (hCurZ u).2, (hTmpAll u).2]
        rfl
      · rw [List.append_assoc]
        simpa only [pass1, pass2, enumTuplesNat_eq_map] using
          (hEvP1 stk (pass2 ++ rest)).trans (hEvP2 stk rest)
      · rw [List.append_assoc]
        have hm1 := hMP1 (pass2 ++ rest)
        have hm2 := hMP2 rest
        dsimp only [pass2] at hm1
        dsimp only [pass1, pass2]
        rw [enumTuplesNat_eq_map]
        exact hm1.trans (max_le (le_max_left _ _) hm2)
      · rw [List.append_assoc]
        simpa only [pass1, pass2, enumTuplesNat_eq_map] using hWP1 _ (hWP2 _ hwf)
    -- Iterate `sz` rounds
    have hIter : ∀ k : ℕ,
        ∃ (aK : ℕ) (slK : ℕ → Option ℝ) (dK : ℕ → Prop),
          aK ≤ Bmax ∧
          (∀ a < curBase, slK a = slots a) ∧
          (∀ u : Fin r → Fin n, dK (curBase + tupleVal u) ∧
            slK (curBase + tupleVal u) = fpIter F k u) ∧
          (∀ a, dom a → dK a) ∧
          (∀ stk rest,
            evalOptOps aInit slInit stk
              (((List.range k).flatMap fun _ => pass1 ++ pass2) ++ rest) =
            evalOptOps aK slK stk rest) ∧
          (∀ rest,
            optMaxAddr aInit (((List.range k).flatMap fun _ => pass1 ++ pass2) ++ rest) ≤
              max Bmax (optMaxAddr aK rest)) ∧
          (∀ rest, optWellFormed dK aK rest →
            optWellFormed dInit aInit
              (((List.range k).flatMap fun _ => pass1 ++ pass2) ++ rest)) := by
      intro k
      induction k with
      | zero =>
        refine ⟨aInit, slInit, dInit, hAInit, hSlInit,
          fun u => hZInit (tupleVal u) (tupleVal_lt u), hDInit,
          fun _ _ => rfl, fun _ => le_max_right _ _, fun _ h => h⟩
      | succ k ihk =>
        obtain ⟨a1, sl1, d1, hA1, hSl1, hZ1, hD1, hEv1, hM1, hW1⟩ := ihk
        obtain ⟨a2, sl2, d2, hA2, hSl2, hZ2, hD2, hEv2, hM2, hW2⟩ :=
          hRound k a1 sl1 d1 hA1 hSl1 hZ1 hD1
        refine ⟨a2, sl2, d2, hA2, hSl2, hZ2, fun a ha => hD2 a (hD1 a ha),
          fun stk rest => by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc,
              hEv1, hEv2],
          fun rest => by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            have hm1 := hM1 ((pass1 ++ pass2) ++ rest)
            have hm2 := hM2 rest
            omega,
          fun rest hwf => by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
            exact hW1 _ (hW2 _ hwf)⟩
    obtain ⟨aFin, slFin, dFin, hAFin, hSlFin, hZFin, hDFin, hEvFin, hMFin, hWFin⟩ := hIter sz
    -- Step C: load result at `curBase + tupleVal (fun i => ρ (args i))`
    let uArg : Fin r → Fin n := fun i => ρ (args i)
    obtain ⟨hDomArg, hSlArg⟩ := hZFin uArg
    have hArgEq : ((List.finRange r).map fun i => (finTupleToList ρ).getD (args i).val 0) =
        finTupleToList uArg := by
      simp only [finTupleToList]
      refine List.map_congr_left fun i _ => ?_
      exact finTupleToList_getD ρ (args i)
    have hTVArg : tupleValList n ((List.finRange r).map fun i =>
        (finTupleToList ρ).getD (args i).val 0) = tupleVal uArg := by
      rw [hArgEq, tupleValList_finTupleToList]
    refine ⟨curBase + tupleVal uArg, slFin, dFin,
      by simp only [FFP0Term.ramSlots]; have := tupleVal_lt uArg; dsimp only [curBase, n, sz] at *
         omega,
      hSlFin, hDFin, fun stk rest => ?_, fun rest => ?_, fun rest hwf => ?_⟩
    · unfold compileFFP0Term
      dsimp only
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append]
      change evalOptOps addr slots stk
        (((List.range sz).flatMap fun j =>
            optPushNone ++ optSetAddr (curBase + j) ++ [.storeSlot]) ++
          (((List.range sz).flatMap fun _ => pass1 ++ pass2) ++
            (optSetAddr (curBase + tupleValList n ((List.finRange r).map fun i =>
              (finTupleToList ρ).getD (args i).val 0)) ++ .loadSlot :: rest))) = _
      rw [hTVArg, hEvInit, hEvFin, evalOptOps_optSetAddr, evalOptOps_loadSlot, hSlArg]
      simp only [FFP0Term.eval_fixpoint, fpFixpoint_apply]
      rfl
    · unfold compileFFP0Term
      dsimp only
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append]
      change optMaxAddr addr
        (((List.range sz).flatMap fun j =>
            optPushNone ++ optSetAddr (curBase + j) ++ [.storeSlot]) ++
          (((List.range sz).flatMap fun _ => pass1 ++ pass2) ++
            (optSetAddr (curBase + tupleValList n ((List.finRange r).map fun i =>
              (finTupleToList ρ).getD (args i).val 0)) ++ .loadSlot :: rest))) ≤ _
      rw [hTVArg]
      have hm1 := hMInit (((List.range sz).flatMap fun _ => pass1 ++ pass2) ++
        (optSetAddr (curBase + tupleVal uArg) ++ .loadSlot :: rest))
      have hm2 := hMFin (optSetAddr (curBase + tupleVal uArg) ++ .loadSlot :: rest)
      simp only [optMaxAddr_optSetAddr,
        optMaxAddr_other _ (op := .loadSlot) (by decide) (by decide) (by decide),
        max_eq_right (le_optMaxAddr (curBase + tupleVal uArg) rest)] at hm2
      simp only [FFP0Term.ramSlots]
      have := tupleVal_lt uArg
      dsimp only [Bmax, curBase, n, sz] at *
      omega
    · unfold compileFFP0Term
      dsimp only
      rw [List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append]
      change optWellFormed dom addr
        (((List.range sz).flatMap fun j =>
            optPushNone ++ optSetAddr (curBase + j) ++ [.storeSlot]) ++
          (((List.range sz).flatMap fun _ => pass1 ++ pass2) ++
            (optSetAddr (curBase + tupleValList n ((List.finRange r).map fun i =>
              (finTupleToList ρ).getD (args i).val 0)) ++ .loadSlot :: rest)))
      rw [hTVArg]
      refine hWInit _ (hWFin _ ?_)
      rw [optWellFormed_optSetAddr, optWellFormed_loadSlot]
      exact ⟨hDomArg, hwf⟩


end Papers.arxiv_2502_00680
