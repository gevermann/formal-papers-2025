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

public import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2502_00680.Hilbert10
public import Papers.arxiv_2502_00680.PSPACEOracle
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Integer-Oracle Separations (Theorems 2(b) and 2(c))

This module completes Section 2 of Meer and Wurm (`arXiv:2502.00680`), building on
`Papers.arxiv_2502_00680.PSPACEOracle` (which establishes `PSPACEWithOracle_eq_PSPACE` and
Theorem 2(a)):

1. **Theorem 2(b)**: Relative to the integer oracle (`oracleZ := {[k] | k : ℤ}` for BSS machines
   and `oracleZ_TM := {encRat k | k : ℤ} ∈ P` for Turing machines),
   `NP = NP^ℤ ⊂ ∃ℝ^ℤ` (witnessed by `Hilbert10 ∈ ∃ℝ^ℤ` and `hilbert10_undecidable`) and
   `∃ℝ^ℤ ≠ PSPACE^ℤ`.
2. **Theorem 2(c)**: In the full real BSS model with oracle `ℤ`, `P_R^ℤ ⊂ NP_R^ℤ`, separated by
   `A_rat2pi := {[t] | t ∈ [0, 2π], ∃ k ≥ 1, ∃ m ∈ ℕ, k * t = m * 2π}` via a typical-path
   rational-function argument on shrinking open intervals `(a, b) ⊆ (0, 2π)`.

## Main definitions

* `Papers.arxiv_2502_00680.oracleZ`, `Papers.arxiv_2502_00680.oracleZ_TM`: the integer oracle
  in the real BSS and rational Turing models.
* `Papers.arxiv_2502_00680.A_rat2pi`: the rational multiples of `2π` in `[0, 2π]`.

## Main results

* `Papers.arxiv_2502_00680.Hilbert10_mem_ExistsRWithOracle_oracleZ`: `Hilbert10 ∈ ∃ℝ^ℤ`.
* `Papers.arxiv_2502_00680.theorem2b`: **Theorem 2(b)** (`NP = NP^ℤ ⊂ ∃ℝ^ℤ` and
  `∃ℝ^ℤ ≠ PSPACE^ℤ`).
* `Papers.arxiv_2502_00680.theorem2c`: **Theorem 2(c)** (`P_R^ℤ ⊂ NP_R^ℤ`).
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private theorem pt_of_eq {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encIn encOut) (h : ∀ a, g a = f a) :
    ComputableInPolyTime g encIn encOut :=
  hf.of_enc_eq fun a => congrArg encOut (h a)

/-! ### Part 3: Theorem 2(b) — Oracle `ℤ` separates `NP = NP^ℤ` and `PSPACE^ℤ` from `∃ℝ^ℤ` -/

/-- The integer oracle `ℤ ⊆ ℝ` seen as singleton real vectors `[k] ∈ ℝ^*`. -/
@[expose] def oracleZ : Set (List ℝ) :=
  {q | ∃ z : ℤ, q = [(z : ℝ)]}

/-- The integer oracle in the rational Turing-machine model: canonical `encRat` encodings of
integers (`q.den = 1`). -/
@[expose] def oracleZ_TM : Set (List Bool) :=
  {w | ∃ z : ℤ, encRat (z : ℚ) = w}

/-- `oracleZ_TM` is decidable in polynomial time. -/
theorem oracleZ_TM_mem_P : oracleZ_TM ∈ P encBits := by
  have hvalid : ComputableInPolyTime
      (fun w : List Bool => decide (encRat (ratDecoder.decode w) = w)) encBits encBool :=
    pt_of_eq (ComputableInPolyTime.beq
      ((ComputableInPolyTime.of_eq (f := fun q : ℚ => encRat q)
        (encIn := encRat) (encOut := encBits) fun _ => rfl).comp
        ratDecoder.computableInPolyTime)
      .id') fun _ => Bool.eq_iff_iff.mpr (by simp)
  have hden1 : ComputableInPolyTime (fun w : List Bool => decide ((ratDecoder.decode w).den = 1))
      encBits encBool :=
    pt_of_eq (ComputableInPolyTime.beq (rat_den.comp ratDecoder.computableInPolyTime) (.const 1))
      fun _ => Bool.eq_iff_iff.mpr (by simp)
  refine ⟨fun w =>
      decide (encRat (ratDecoder.decode w) = w) && decide ((ratDecoder.decode w).den = 1),
    ComputableInPolyTime.bool_and.comp (hvalid.prod hden1), fun w => ?_⟩
  simp only [oracleZ_TM, Set.mem_ofPred, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨z, rfl⟩
    rw [ratDecoder.decode_enc]
    exact ⟨rfl, rfl⟩
  · rintro ⟨heq, hden⟩
    refine ⟨(ratDecoder.decode w).num, ?_⟩
    have hq : ((ratDecoder.decode w).num : ℚ) = ratDecoder.decode w := by
      have := Rat.num_div_den (ratDecoder.decode w)
      rw [hden] at this
      simpa using this
    rwa [hq]

private def intTermDecoder : Decoder encIntTerm :=
  (Decoder.pair intBinDecoder (Decoder.list Decoder.unary)).map
    (fun p => ⟨p.1, p.2⟩) (fun t => (t.coeff, t.vars)) (fun _ => rfl)
    (fun p => encIntTerm_apply ⟨p.1, p.2⟩)

private def intPolyDecoder : Decoder encIntPoly :=
  (Decoder.pair Decoder.unary (Decoder.list intTermDecoder)).map
    (fun p => ⟨p.1, p.2⟩) (fun q => (q.numVars, q.terms)) (fun _ => rfl)
    (fun p => encIntPoly_apply ⟨p.1, p.2⟩)

private def isValidIntPoly (w : List Bool) : Bool :=
  decide (encIntPoly (intPolyDecoder.decode w) = w)

private def emitIntTermOps (m : ℕ) (t : IntTerm) : List BytecodeOp :=
  emitIntOps t.coeff ++
  (t.vars.flatMap fun i =>
    (if decide (i < m) then emitVarOps i else [.pushZero]) ++ [.mul])

private def compileIntPolyInst (p : IntPoly) : List BytecodeOp :=
  (.varReset :: (List.range p.numVars).flatMap fun _ => [.checkIntWit, .varInc]) ++
  [.pushZero] ++
  (p.terms.flatMap fun t => emitIntTermOps p.numVars t ++ [.add]) ++
  [.checkZero, .accept]

private def compileIntPoly (w : List Bool) : List BytecodeOp :=
  if isValidIntPoly w then compileIntPolyInst (intPolyDecoder.decode w) else [.reject]

private theorem evalBytecodeOps_checkIntLoop (wit : ℕ → ℝ) (n v0 : ℕ) (stk : List ℝ)
    (rest : List BytecodeOp) :
    evalBytecodeOps true oracleZ wit v0 stk
      (((List.range n).flatMap fun _ => [.checkIntWit, .varInc]) ++ rest) = true ↔
      (∀ i < n, [wit (v0 + i)] ∈ oracleZ) ∧
        evalBytecodeOps true oracleZ wit (v0 + n) stk rest = true := by
  induction n generalizing v0 with
  | zero => simp
  | succ n ih =>
    have hrange : (List.range (n + 1)).flatMap (fun _ => [BytecodeOp.checkIntWit, .varInc]) =
        .checkIntWit :: .varInc :: (List.range n).flatMap (fun _ => [.checkIntWit, .varInc]) := by
      have : ∀ k, (List.range k).flatMap (fun _ => [BytecodeOp.checkIntWit, .varInc]) =
          (List.replicate k [BytecodeOp.checkIntWit, .varInc]).flatten := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          rw [List.range_succ, List.flatMap_append, List.replicate_succ', List.flatten_append,
            ihk]; simp
      rw [this (n + 1), this n, List.replicate_succ, List.flatten_cons]; rfl
    rw [hrange, List.cons_append, List.cons_append]
    simp only [evalBytecodeOps_checkIntWit, evalBytecodeOps_varInc]
    by_cases h0 : [wit v0] ∈ oracleZ
    · simp only [h0, ↓reduceIte, ih (v0 + 1)]
      constructor
      · rintro ⟨hall, hrest⟩
        refine ⟨fun i hi => ?_, by rwa [show v0 + 1 + n = v0 + (n + 1) by omega] at hrest⟩
        cases i with
        | zero => simpa using h0
        | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using hall i (by omega)
      · rintro ⟨hall, hrest⟩
        refine ⟨fun i hi => ?_, by rwa [show v0 + 1 + n = v0 + (n + 1) by omega]⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hall (i + 1) (by omega)
    · simp only [h0, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
      intro hall; exact absurd (by simpa using hall 0 (Nat.zero_lt_succ n)) h0

private theorem evalBytecodeOps_intTermVars (wit : ℕ → ℝ) (m : ℕ) (vars : List ℕ)
    (vIdx : ℕ) (acc : ℝ) (stk : List ℝ) (rest : List BytecodeOp) :
    ∃ vIdx',
      evalBytecodeOps true oracleZ wit vIdx (acc :: stk)
        ((vars.flatMap fun i =>
            (if decide (i < m) then emitVarOps i else [.pushZero]) ++ [.mul]) ++ rest) =
      evalBytecodeOps true oracleZ wit vIdx'
        ((acc * (vars.map fun i => if i < m then wit i else 0).prod) :: stk) rest := by
  induction vars generalizing vIdx acc with
  | nil => exact ⟨vIdx, by simp⟩
  | cons i vs ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons, List.prod_cons]
    by_cases hlt : i < m
    · simp only [hlt, decide_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [evalBytecodeOps_emitVarOps]
      simp only [evalBytecodeOps_mul_cons]
      obtain ⟨v', hv'⟩ := ih i (acc * wit i)
      refine ⟨v', hv'.trans ?_⟩; congr 2; ring
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append, evalBytecodeOps_pushZero, evalBytecodeOps_mul_cons]
      obtain ⟨v', hv'⟩ := ih vIdx (acc * 0)
      refine ⟨v', hv'.trans ?_⟩; congr 2; ring

private theorem evalBytecodeOps_intTerms (wit : ℕ → ℝ) (m : ℕ) (terms : List IntTerm)
    (vIdx : ℕ) (acc : ℝ) (stk : List ℝ) (rest : List BytecodeOp) :
    ∃ vIdx',
      evalBytecodeOps true oracleZ wit vIdx (acc :: stk)
        ((terms.flatMap fun t => emitIntTermOps m t ++ [.add]) ++ rest) =
      evalBytecodeOps true oracleZ wit vIdx'
        ((acc + (terms.map fun t => (t.coeff : ℝ) *
          (t.vars.map fun i => if i < m then wit i else 0).prod).sum) :: stk) rest := by
  induction terms generalizing vIdx acc with
  | nil => exact ⟨vIdx, by simp⟩
  | cons t ts ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons, List.sum_cons]
    have hEmit : emitIntTermOps m t =
        emitIntOps t.coeff ++ (t.vars.flatMap fun i =>
          (if decide (i < m) then emitVarOps i else [.pushZero]) ++ [.mul]) := rfl
    rw [hEmit, List.append_assoc, evalBytecodeOps_emitIntOps]
    obtain ⟨v1, h1⟩ := evalBytecodeOps_intTermVars wit m t.vars vIdx (t.coeff : ℝ) (acc :: stk)
      (.add :: ((ts.flatMap fun u => emitIntTermOps m u ++ [.add]) ++ rest))
    obtain ⟨v2, h2⟩ := ih v1 (acc + (t.coeff : ℝ) *
      (t.vars.map fun i => if i < m then wit i else 0).prod)
    refine ⟨v2, ?_⟩
    simp only [List.singleton_append]
    rw [h1]
    simp only [evalBytecodeOps_add_cons]
    exact h2.trans (by congr 2; ring)

private theorem evalBytecodeOps_compileIntPolyInst (wit : ℕ → ℝ) (p : IntPoly) :
    evalBytecodeOps true oracleZ wit 0 [] (compileIntPolyInst p) = true ↔
      (∀ i < p.numVars, [wit i] ∈ oracleZ) ∧
        p.evalR (fun i : Fin p.numVars => wit i.val) = 0 := by
  unfold compileIntPolyInst
  simp only [List.append_assoc, List.cons_append, evalBytecodeOps_varReset]
  rw [evalBytecodeOps_checkIntLoop]
  simp only [Nat.zero_add]
  refine and_congr Iff.rfl ?_
  simp only [List.nil_append, evalBytecodeOps_pushZero]
  obtain ⟨v', hv'⟩ := evalBytecodeOps_intTerms wit p.numVars p.terms p.numVars 0 []
    [.checkZero, .accept]
  rw [hv']
  simp only [zero_add, evalBytecodeOps_checkZero_cons, evalBytecodeOps_accept]
  have heq :
      (p.terms.map fun t => (t.coeff : ℝ) *
        (t.vars.map fun i => if i < p.numVars then wit i else 0).prod).sum =
      p.evalR (fun i : Fin p.numVars => wit i.val) := rfl
  rw [heq]
  split_ifs with h0 <;> simp [h0]

private theorem encodeBytecode_flatMap {α : Type*} (l : List α) (f : α → List BytecodeOp) :
    encodeBytecode (l.flatMap f) = l.flatMap (fun a => encodeBytecode (f a)) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem pt_encode_compileIntPoly :
    ComputableInPolyTime (fun w : List Bool => encodeBytecode (compileIntPoly w))
      encBits encBits := by
  have hvalid : ComputableInPolyTime isValidIntPoly encBits encBool :=
    pt_of_eq (ComputableInPolyTime.beq
      ((ComputableInPolyTime.of_eq (f := fun p : IntPoly => encIntPoly p)
        (encIn := encIntPoly) (encOut := encBits) fun _ => rfl).comp
        intPolyDecoder.computableInPolyTime)
      .id') fun _ => Bool.eq_iff_iff.mpr (by simp [isValidIntPoly])
  have hInst : ComputableInPolyTime (fun p : IntPoly => encodeBytecode (compileIntPolyInst p))
      encIntPoly encBits := by
    have hipTup : ComputableInPolyTime (fun p : IntPoly => (p.numVars, p.terms))
        encIntPoly (encPair encUnary (encList encIntTerm)) :=
      ComputableInPolyTime.of_eq fun p => (encIntPoly_apply p).symm
    have hm : ComputableInPolyTime (fun p : IntPoly => p.numVars) encIntPoly encUnary :=
      (ComputableInPolyTime.fst encUnary (encList encIntTerm)).comp hipTup
    have hts : ComputableInPolyTime (fun p : IntPoly => p.terms)
        encIntPoly (encList encIntTerm) :=
      (ComputableInPolyTime.snd encUnary (encList encIntTerm)).comp hipTup
    have hloop : ComputableInPolyTime
        (fun p : IntPoly =>
          (List.range p.numVars).flatMap fun _ => encodeBytecode [.checkIntWit, .varInc])
        encIntPoly encBits :=
      flatMapToBitsWithInput (unary_range' hm) (.const (encodeBytecode [.checkIntWit, .varInc]))
    have hTerm : ComputableInPolyTime
        (fun q : IntPoly × IntTerm =>
          encodeBytecode (emitIntTermOps q.1.numVars q.2 ++ [.add]))
        (encPair encIntPoly encIntTerm) encBits := by
      let encPT := encPair encIntPoly encIntTerm
      have hm' : ComputableInPolyTime (fun q : IntPoly × IntTerm => q.1.numVars) encPT encUnary :=
        hm.comp (fst _ _)
      have hitTup : ComputableInPolyTime (fun t : IntTerm => (t.coeff, t.vars))
          encIntTerm (encPair encIntBin (encList encUnary)) :=
        ComputableInPolyTime.of_eq fun t => (encIntTerm_apply t).symm
      have hcoeff : ComputableInPolyTime (fun q : IntPoly × IntTerm => q.2.coeff)
          encPT encIntBin :=
        ((ComputableInPolyTime.fst encIntBin (encList encUnary)).comp hitTup).comp (snd _ _)
      have hvars : ComputableInPolyTime (fun q : IntPoly × IntTerm => q.2.vars)
          encPT (encList encUnary) :=
        ((ComputableInPolyTime.snd encIntBin (encList encUnary)).comp hitTup).comp (snd _ _)
      have hlt : ComputableInPolyTime
          (fun r : (IntPoly × IntTerm) × ℕ => decide (r.2 < r.1.1.numVars))
          (encPair encPT encUnary) encBool := by
        have h : ComputableInPolyTime
            (fun r : (IntPoly × IntTerm) × ℕ =>
              if (r.1.1.numVars - r.2 == 0) then false else true)
            (encPair encPT encUnary) encBool :=
          ComputableInPolyTime.ite'
            (unary_beq (unary_sub' (hm'.comp (fst _ _)) (snd _ _)) (.const 0))
            (.const false) (.const true)
        refine pt_of_eq h fun r => ?_
        by_cases hlt : r.2 < r.1.1.numVars
        · have hne : r.1.1.numVars - r.2 ≠ 0 := by omega
          simp [hlt, hne]
        · have h0 : r.1.1.numVars - r.2 = 0 := by omega
          simp [hlt, h0]
      have hvarOps :=
        flatMapToBitsWithInput
          (f := fun (q : IntPoly × IntTerm) (i : ℕ) =>
            (if decide (i < q.1.numVars) then encodeBytecode (emitVarOps i)
              else encodeBytecode [.pushZero]) ++ encodeBytecodeOp .mul)
          hvars
          (bitsAppend
            (ComputableInPolyTime.ite' hlt
              (computableInPolyTime_encode_emitVarOps.comp (snd _ _))
              (.const (encodeBytecode [.pushZero])))
            (.const (encodeBytecodeOp .mul)))
      refine pt_of_eq
        (bitsAppend (bitsAppend (computableInPolyTime_encode_emitIntOps.comp hcoeff) hvarOps)
          (.const (encodeBytecodeOp .add))) fun q => ?_
      simp only [emitIntTermOps, encodeBytecode_append, encodeBytecode_cons, encodeBytecode_nil,
        encodeBytecode_flatMap, List.append_nil, List.append_assoc]
      congr 1; congr 1
      refine List.flatMap_congr fun i _ => ?_
      split_ifs <;> simp
    have hTerms : ComputableInPolyTime
        (fun p : IntPoly => p.terms.flatMap fun t =>
          encodeBytecode (emitIntTermOps p.numVars t ++ [.add]))
        encIntPoly encBits :=
      flatMapToBitsWithInput hts hTerm
    have hAll := bitsAppend
      (bitsAppend
        (bitsAppend
          (bitsAppend (.const (encodeBytecodeOp .varReset)) hloop)
          (.const (encodeBytecodeOp .pushZero)))
        hTerms)
      (.const (encodeBytecode [.checkZero, .accept]))
    refine pt_of_eq hAll fun p => ?_
    simp only [compileIntPolyInst, encodeBytecode_append, encodeBytecode_cons, encodeBytecode_nil,
      encodeBytecode_flatMap, List.append_nil, List.append_assoc]
  refine pt_of_eq
    (ComputableInPolyTime.ite' hvalid (hInst.comp intPolyDecoder.computableInPolyTime)
      (.const (encodeBytecodeOp .reject))) fun w => ?_
  unfold compileIntPoly
  split_ifs <;> simp

/-- **Hilbert's Tenth Problem lies in `∃ℝ^ℤ`**: a rational BSS machine with oracle `ℤ` guesses
`n` real numbers, checks each is in `ℤ` via `oracleZ`, and evaluates the polynomial in algebraic
polynomial time. -/
theorem Hilbert10_mem_ExistsRWithOracle_oracleZ :
    Hilbert10 ∈ ExistsRWithOracle oracleZ := by
  have hmem := polyTime_bytecode_mem_ExistsRWithOracle pt_encode_compileIntPoly oracleZ
  have heq : {w : List Bool | ∃ z : List ℝ,
      evalBytecodeOps true oracleZ (fun j => z.getD j 0) 0 [] (compileIntPoly w) = true} =
      Hilbert10 := by
    ext w
    simp only [Set.mem_ofPred, mem_Hilbert10_iff]
    unfold compileIntPoly
    cases hv : isValidIntPoly w with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalBytecodeOps_reject, exists_false, false_iff]
      rintro ⟨p, rfl, _⟩
      have : isValidIntPoly (encIntPoly p) = true := by
        simp [isValidIntPoly, intPolyDecoder.decode_enc]
      rw [this] at hv; exact Bool.noConfusion hv
    | true =>
      simp only [↓reduceIte]
      have hdecEq : encIntPoly (intPolyDecoder.decode w) = w := by
        simpa [isValidIntPoly] using hv
      constructor
      · rintro ⟨z, hz⟩
        rw [evalBytecodeOps_compileIntPolyInst] at hz
        obtain ⟨hint, hev⟩ := hz
        refine ⟨intPolyDecoder.decode w, hdecEq, ?_⟩
        choose k hk using fun i : Fin (intPolyDecoder.decode w).numVars => hint i.val i.isLt
        refine ⟨k, ?_⟩
        have hfn : (fun i : Fin (intPolyDecoder.decode w).numVars => z.getD i.val 0) =
            fun i => (k i : ℝ) := by
          funext i
          have := hk i
          exact List.cons.inj this |>.1
        rw [hfn, IntPoly.evalR_intCast] at hev
        exact_mod_cast hev
      · rintro ⟨p, rfl, ⟨k, hk⟩⟩
        rw [intPolyDecoder.decode_enc]
        refine ⟨List.ofFn fun i : Fin p.numVars => (k i : ℝ), ?_⟩
        rw [evalBytecodeOps_compileIntPolyInst]
        have hget : ∀ i (hi : i < p.numVars),
            (List.ofFn fun j : Fin p.numVars => (k j : ℝ)).getD i 0 = (k ⟨i, hi⟩ : ℝ) := by
          intro i hi; simp [List.getD_eq_getElem?_getD, hi]
        refine ⟨fun i hi => ⟨k ⟨i, hi⟩, by rw [hget i hi]⟩, ?_⟩
        have hfn : (fun i : Fin p.numVars =>
            (List.ofFn fun j : Fin p.numVars => (k j : ℝ)).getD i.val 0) =
            fun i => (k i : ℝ) := funext fun i => hget i.val i.isLt
        rw [hfn, IntPoly.evalR_intCast, hk, Int.cast_zero]
  rwa [heq] at hmem

/-- **Theorem 2(b)**: Relative to the integer oracle `ℤ`, `NP = NP^ℤ ⊂ ∃ℝ^ℤ` and
`∃ℝ^ℤ ≠ PSPACE^ℤ`. -/
theorem theorem2b :
    NP encBits = NPWithOracle oracleZ_TM encBits ∧
    NPWithOracle oracleZ_TM encBits ⊂ ExistsRWithOracle oracleZ ∧
    ExistsRWithOracle oracleZ ≠ PSPACEWithOracle oracleZ_TM encBits := by
  have hNPeq : NPWithOracle oracleZ_TM encBits = NP encBits :=
    NPWithOracle_eq_NP oracleZ_TM_mem_P encBits
  have hPSeq : PSPACEWithOracle oracleZ_TM encBits = PSPACE encBits :=
    PSPACEWithOracle_eq_PSPACE encBits (P_subset_PSPACE oracleZ_TM_mem_P)
  have hSub : NP encBits ⊆ ExistsRWithOracle oracleZ := by
    intro L hL
    have hBP : L ∈ BP_NPR0 := BP_NPR0_eq_ExistsR ▸ NP_subset_ExistsR hL
    obtain ⟨M, hfree, p, hM⟩ := hBP
    refine ⟨M, p, fun w => ?_⟩
    rw [hM w]
    refine exists_congr fun z => ?_
    rw [BSSMachine.acceptsIn_iff, BSSMachine.acceptsIn_iff]
    rw [← BSSMachine.runWithSched_eq_run_of_isOracleFree (M.isOracleFree_toReal hfree) ∅ []
        (bitsToReals w) z (p.eval w.length),
      BSSMachine.runWithSched_eq_run_of_isOracleFree (M.isOracleFree_toReal hfree) oracleZ []
        (bitsToReals w) z (p.eval w.length)]
  have hH10_not_PSPACE : Hilbert10 ∉ PSPACE encBits := fun h =>
    hilbert10_undecidable (isDecidable_of_mem_EXP (PSPACE_subset_EXP h))
  have hH10_not_NP : Hilbert10 ∉ NP encBits := fun h =>
    hH10_not_PSPACE (NP_subset_PSPACE h)
  refine ⟨hNPeq.symm, ?_, ?_⟩
  · rw [hNPeq]
    exact Set.ssubset_iff_subset_ne.mpr ⟨hSub, fun heq =>
      hH10_not_NP (heq ▸ Hilbert10_mem_ExistsRWithOracle_oracleZ)⟩
  · rw [hPSeq]
    intro heq
    exact hH10_not_PSPACE (heq ▸ Hilbert10_mem_ExistsRWithOracle_oracleZ)

/-! ### Part 4: Theorem 2(c) — Full BSS separation `P_R^ℤ ⊂ NP_R^ℤ` -/

/-- The decision problem `A = {t ∈ [0, 2π] | ∃ k ≥ 1, k * t / (2π) ∈ ℕ}` encoded as 1-element
real vectors `[t] ∈ ℝ^*`. -/
@[expose] def A_rat2pi : Set (List ℝ) :=
  {y | ∃ t : ℝ, y = [t] ∧ 0 ≤ t ∧ t ≤ 2 * Real.pi ∧
    ∃ k : ℕ, 0 < k ∧ ∃ m : ℕ, (k : ℝ) * t = (m : ℝ) * (2 * Real.pi)}

/-- `A_rat2pi ∈ NP_R^ℤ` via a constant-time real BSS verifier with real constants `2π` and
`(2π)⁻¹`. -/
theorem A_rat2pi_mem_NPRWithOracle_oracleZ : A_rat2pi ∈ NPRWithOracle oracleZ := by
  let twoPi : ℝ := 2 * Real.pi
  let M : RealBSSMachine := ⟨[
    .load 0 1,                           -- 0: r0 = tape 0 = y.length
    .const 1 1 2,                        -- 1: r1 = 1
    .sub 2 0 1 3,                        -- 2: r2 = y.length - 1
    .branchGe 2 4 19,                    -- 3: y.length ≥ 1?
    .sub 2 1 0 5,                        -- 4: r2 = 1 - y.length
    .branchGe 2 6 19,                    -- 5: y.length ≤ 1?
    .loadWitness 3 7,                    -- 6: r3 = wit 0 (guessed k)
    .sub 2 3 1 8,                        -- 7: r2 = k - 1
    .branchGe 2 9 19,                    -- 8: k ≥ 1?
    .queryClear 10,                      -- 9
    .queryPush 3 11,                     -- 10: query [k]
    .queryOracle 12 19,                  -- 11: k ∈ ℤ?
    .moveRight 13,                       -- 12: head = 1
    .load 0 14,                          -- 13: r0 = tape 1 = t
    .branchGe 0 15 19,                   -- 14: t ≥ 0?
    .const 4 twoPi 16,                   -- 15: r4 = 2π
    .sub 2 4 0 17,                       -- 16: r2 = 2π - t
    .branchGe 2 20 19,                   -- 17: t ≤ 2π?
    .accept,                             -- 18: ACCEPT
    .reject,                             -- 19: REJECT
    .mul 5 3 0 21,                       -- 20: r5 = k * t
    .const 6 twoPi⁻¹ 22,                 -- 21: r6 = (2π)⁻¹
    .mul 5 5 6 23,                       -- 22: r5 = k * t * (2π)⁻¹
    .queryClear 24,                      -- 23
    .queryPush 5 25,                     -- 24: query [k * t * (2π)⁻¹]
    .queryOracle 18 19                   -- 25: ∈ ℤ?
  ]⟩
  refine ⟨M, Polynomial.C 30, fun y => ?_⟩
  have hpi : 0 < twoPi := by positivity
  -- Helper: run from PC 0 on any `(y, z)`.
  have hRun : ∀ (y z : List ℝ),
      M.AcceptsIn oracleZ y z 30 ↔
        y.length = 1 ∧
        let t := y.getD 0 0
        let k := z.getD 0 0
        1 ≤ k ∧ [k] ∈ oracleZ ∧ 0 ≤ t ∧ t ≤ twoPi ∧ [k * t * twoPi⁻¹] ∈ oracleZ := by
    intro y z
    rw [BSSMachine.acceptsIn_iff]
    set t : ℝ := y.getD 0 0
    set k : ℝ := z.getD 0 0
    have h0 : (BSSConfig.init y z).tape 0 = (y.length : ℝ) := by
      simp [BSSConfig.init_tape_apply]
    have h1 : (BSSConfig.init y z).tape 1 = t := by
      dsimp only [t]; cases y <;> simp [BSSConfig.init_tape_apply]
    have hw0 : (BSSConfig.init y z).wit 0 = k := by
      dsimp only [k]; cases z <;> simp [BSSConfig.init_wit_apply]
    have hInitH : (BSSConfig.init y z).halted = none := rfl
    have hInitHd : (BSSConfig.init y z).head = 0 := rfl
    have hInitPc : (BSSConfig.init y z).pc = 0 := rfl
    have hInitRg : (BSSConfig.init y z).regs = fun _ => 0 := rfl
    have hInitQt : (BSSConfig.init y z).qtape = fun _ => 0 := rfl
    -- Step 0..3: load y.length, const 1, sub
    have hstep1 : ∀ (a : ℕ) (c₁ c₂ : BSSConfig),
        M.run oracleZ y z a = c₁ → M.step oracleZ c₁ = c₂ → M.run oracleZ y z (a + 1) = c₂ := by
      intro a c₁ c₂ h1 h2; rw [BSSMachine.run_succ, h1, h2]
    let r1 : ℕ → ℝ := Function.update (fun _ => 0) 0 (y.length : ℝ)
    let r2 : ℕ → ℝ := Function.update r1 1 1
    let r3 : ℕ → ℝ := Function.update r2 2 ((y.length : ℝ) - 1)
    have hr3_0 : r3 0 = (y.length : ℝ) := by simp [r3, r2, r1]
    have hr3_1 : r3 1 = 1 := by simp [r3, r2]
    have hr3_2 : r3 2 = (y.length : ℝ) - 1 := by simp [r3]
    have hc3 : M.run oracleZ y z 3 = { BSSConfig.init y z with pc := 3, regs := r3 } := by
      have hc0 : M.run oracleZ y z 0 = BSSConfig.init y z := BSSMachine.run_zero _ _ _ _
      have hc1 : M.run oracleZ y z 1 = { BSSConfig.init y z with pc := 1, regs := r1 } :=
        hstep1 0 _ _ hc0 (by
          rw [BSSMachine.step_load (by exact hInitH) (by rfl)]
          simp [hInitRg, h0, r1])
      have hc2 : M.run oracleZ y z 2 = { BSSConfig.init y z with pc := 2, regs := r2 } :=
        hstep1 1 _ _ hc1 (BSSMachine.step_const (by exact hInitH) (by rfl))
      exact hstep1 2 _ _ hc2 (by
        rw [BSSMachine.step_sub (by exact hInitH) (by rfl)]; simp [r3, r2, r1])
    by_cases hlen : y.length = 1
    · have hge0 : (0 : ℝ) ≤ (y.length : ℝ) - 1 := by simp [hlen]
      have hle0 : (0 : ℝ) ≤ 1 - (y.length : ℝ) := by simp [hlen]
      let r5 : ℕ → ℝ := Function.update r3 2 (1 - (y.length : ℝ))
      let r7 : ℕ → ℝ := Function.update r5 3 k
      let r8 : ℕ → ℝ := Function.update r7 2 (k - 1)
      have hr8_2 : r8 2 = k - 1 := by simp [r8]
      have hr8_3 : r8 3 = k := by simp [r8, r7]
      have hc8 : M.run oracleZ y z 8 = { BSSConfig.init y z with pc := 8, regs := r8 } := by
        have hc4 : M.run oracleZ y z 4 = { BSSConfig.init y z with pc := 4, regs := r3 } :=
          hstep1 3 _ _ hc3 (by
            rw [BSSMachine.step_branchGe (by exact hInitH) (by rfl)]; simp [hr3_2, hge0])
        have hc5 : M.run oracleZ y z 5 = { BSSConfig.init y z with pc := 5, regs := r5 } :=
          hstep1 4 _ _ hc4 (by
            rw [BSSMachine.step_sub (by exact hInitH) (by rfl)]; simp [hr3_1, hr3_0, r5])
        have hc6 : M.run oracleZ y z 6 = { BSSConfig.init y z with pc := 6, regs := r5 } :=
          hstep1 5 _ _ hc5 (by
            rw [BSSMachine.step_branchGe (by exact hInitH) (by rfl)]; simp [r5, hle0])
        have hc7 : M.run oracleZ y z 7 = { BSSConfig.init y z with pc := 7, regs := r7 } :=
          hstep1 6 _ _ hc6 (by
            rw [BSSMachine.step_loadWitness (by exact hInitH) (by rfl)]; simp [hw0, r7])
        exact hstep1 7 _ _ hc7 (by
          rw [BSSMachine.step_sub (by exact hInitH) (by rfl)]; simp [r8, r7, r5, hr3_1])
      by_cases hk1 : 1 ≤ k
      · have hc9 : M.run oracleZ y z 9 = { BSSConfig.init y z with pc := 9, regs := r8 } :=
          hstep1 8 _ _ hc8 (by
            rw [BSSMachine.step_branchGe (by exact hInitH) (by rfl)]; simp [hr8_2, hk1])
        have hc10 : M.run oracleZ y z 10 =
            { BSSConfig.init y z with pc := 10, regs := r8, qlen := 0 } :=
          hstep1 9 _ _ hc9 (BSSMachine.step_queryClear (by exact hInitH) (by rfl))
        let qt1 : ℕ → ℝ := Function.update (fun _ => 0) 0 k
        let cfg11 : BSSConfig :=
          { BSSConfig.init y z with pc := 11, regs := r8, qlen := 1, qtape := qt1 }
        have hc11 : M.run oracleZ y z 11 = cfg11 :=
          hstep1 10 _ _ hc10 (by
            rw [BSSMachine.step_queryPush (by exact hInitH) (by rfl)]
            simp [hInitQt, hr8_3, qt1, cfg11])
        have hq1 : cfg11.currentQuery = [k] := by
          rw [BSSConfig.currentQuery_eq_ofFn]; simp [cfg11, qt1]
        have h11h : cfg11.halted = none := rfl
        have h11p : cfg11.pc = 11 := rfl
        by_cases hkZ : [k] ∈ oracleZ
        · have hc12 : M.run oracleZ y z 12 = { cfg11 with pc := 12, qlen := 0 } :=
            hstep1 11 _ _ hc11 (by
              rw [BSSMachine.step_queryOracle h11h (by rw [h11p]; rfl)]; simp [hq1, hkZ])
          have hc13 : M.run oracleZ y z 13 = { cfg11 with pc := 13, head := 1, qlen := 0 } :=
            hstep1 12 _ _ hc12 (by
              rw [BSSMachine.step_moveRight (by exact h11h) (by rfl)]; simp [cfg11])
          let r14 : ℕ → ℝ := Function.update r8 0 t
          have hr14_0 : r14 0 = t := by simp [r14]
          have hr14_3 : r14 3 = k := by simp [r14, hr8_3]
          let cfg14 : BSSConfig :=
            { cfg11 with pc := 14, head := 1, regs := r14, qlen := 0 }
          have hc14 : M.run oracleZ y z 14 = cfg14 :=
            hstep1 13 _ _ hc13 (by
              rw [BSSMachine.step_load (by exact h11h) (by rfl)]; simp [cfg11, h1, r14, cfg14])
          by_cases ht0 : 0 ≤ t
          · let cfg15 : BSSConfig := { cfg14 with pc := 15 }
            have hc15 : M.run oracleZ y z 15 = cfg15 :=
              hstep1 14 _ _ hc14 (by
                rw [BSSMachine.step_branchGe (by exact h11h) (by rfl)]
                simp [cfg14, hr14_0, ht0, cfg15])
            let r16 : ℕ → ℝ := Function.update r14 4 twoPi
            let r17 : ℕ → ℝ := Function.update r16 2 (twoPi - t)
            have hr17_0 : r17 0 = t := by simp [r17, r16, hr14_0]
            have hr17_2 : r17 2 = twoPi - t := by simp [r17]
            have hr17_3 : r17 3 = k := by simp [r17, r16, hr14_3]
            let cfg16 : BSSConfig := { cfg14 with pc := 16, regs := r16 }
            let cfg17 : BSSConfig := { cfg14 with pc := 17, regs := r17 }
            have hc16 : M.run oracleZ y z 16 = cfg16 :=
              hstep1 15 _ _ hc15 (BSSMachine.step_const (by exact h11h) (by rfl))
            have hc17 : M.run oracleZ y z 17 = cfg17 :=
              hstep1 16 _ _ hc16 (by
                rw [BSSMachine.step_sub (by exact h11h) (by rfl)]
                simp [cfg16, cfg17, r17, r16, hr14_0])
            by_cases ht2 : t ≤ twoPi
            · let cfg18 : BSSConfig := { cfg14 with pc := 20, regs := r17 }
              have hc18 : M.run oracleZ y z 18 = cfg18 :=
                hstep1 17 _ _ hc17 (by
                  rw [BSSMachine.step_branchGe (by exact h11h) (by rfl)]
                  simp [cfg17, cfg18, hr17_2, ht2])
              let r19 : ℕ → ℝ := Function.update r17 5 (k * t)
              let r20 : ℕ → ℝ := Function.update r19 6 twoPi⁻¹
              let r21 : ℕ → ℝ := Function.update r20 5 (k * t * twoPi⁻¹)
              have hr21_5 : r21 5 = k * t * twoPi⁻¹ := by simp [r21]
              let cfg19 : BSSConfig := { cfg14 with pc := 21, regs := r19 }
              let cfg20 : BSSConfig := { cfg14 with pc := 22, regs := r20 }
              let cfg21 : BSSConfig := { cfg14 with pc := 23, regs := r21 }
              let cfg22 : BSSConfig := { cfg14 with pc := 24, regs := r21 }
              let qt2 : ℕ → ℝ := Function.update qt1 0 (k * t * twoPi⁻¹)
              let cfg23 : BSSConfig := { cfg14 with pc := 25, regs := r21, qlen := 1, qtape := qt2 }
              have hc19 : M.run oracleZ y z 19 = cfg19 :=
                hstep1 18 _ _ hc18 (by
                  rw [BSSMachine.step_mul (by exact h11h) (by rfl)]
                  simp [cfg18, cfg19, hr17_3, hr17_0, r19])
              have hc20 : M.run oracleZ y z 20 = cfg20 :=
                hstep1 19 _ _ hc19 (BSSMachine.step_const (by exact h11h) (by rfl))
              have hc21 : M.run oracleZ y z 21 = cfg21 :=
                hstep1 20 _ _ hc20 (by
                  rw [BSSMachine.step_mul (by exact h11h) (by rfl)]
                  simp [cfg20, cfg21, r21, r20, r19])
              have hc22 : M.run oracleZ y z 22 = cfg22 :=
                hstep1 21 _ _ hc21 (BSSMachine.step_queryClear (by exact h11h) (by rfl))
              have hc23 : M.run oracleZ y z 23 = cfg23 :=
                hstep1 22 _ _ hc22 (by
                  rw [BSSMachine.step_queryPush (by exact h11h) (by rfl)]
                  simp [cfg22, cfg23, cfg14, cfg11, hr21_5, qt2])
              have hq2 : cfg23.currentQuery = [k * t * twoPi⁻¹] := by
                rw [BSSConfig.currentQuery_eq_ofFn]; simp [cfg23, qt2]
              have h23h : cfg23.halted = none := rfl
              have h23p : cfg23.pc = 25 := rfl
              by_cases hktZ : [k * t * twoPi⁻¹] ∈ oracleZ
              · let cfg24 : BSSConfig := { cfg23 with pc := 18, qlen := 0 }
                have hc24 : M.run oracleZ y z 24 = cfg24 :=
                  hstep1 23 _ _ hc23 (by
                    rw [BSSMachine.step_queryOracle h23h (by rw [h23p]; rfl)]
                    simp [hq2, hktZ, cfg24])
                have hacc25 : (M.run oracleZ y z 25).halted = some true := by
                  rw [BSSMachine.run_succ, hc24, BSSMachine.step_accept (by exact h23h) (by rfl)]
                rw [BSSMachine.run_eq_of_halted (by decide : 25 ≤ 30) hacc25, hacc25]
                exact iff_of_true rfl ⟨hlen, hk1, hkZ, ht0, ht2, hktZ⟩
              · let cfg24 : BSSConfig := { cfg23 with pc := 19, qlen := 0 }
                have hc24 : M.run oracleZ y z 24 = cfg24 :=
                  hstep1 23 _ _ hc23 (by
                    rw [BSSMachine.step_queryOracle h23h (by rw [h23p]; rfl)]
                    simp [hq2, hktZ, cfg24])
                have hrej25 : (M.run oracleZ y z 25).halted = some false := by
                  rw [BSSMachine.run_succ, hc24, BSSMachine.step_reject (by exact h23h) (by rfl)]
                rw [BSSMachine.run_eq_of_halted (by decide : 25 ≤ 30) hrej25, hrej25]
                exact iff_of_false (by decide) fun h => hktZ h.2.2.2.2.2
            · let cfg18 : BSSConfig := { cfg14 with pc := 19, regs := r17 }
              have hc18 : M.run oracleZ y z 18 = cfg18 :=
                hstep1 17 _ _ hc17 (by
                  rw [BSSMachine.step_branchGe (by exact h11h) (by rfl)]
                  simp [cfg17, cfg18, hr17_2, ht2])
              have hrej19 : (M.run oracleZ y z 19).halted = some false := by
                rw [BSSMachine.run_succ, hc18, BSSMachine.step_reject (by exact h11h) (by rfl)]
              rw [BSSMachine.run_eq_of_halted (by decide : 19 ≤ 30) hrej19, hrej19]
              exact iff_of_false (by decide) fun h => ht2 h.2.2.2.2.1
          · let cfg15 : BSSConfig := { cfg14 with pc := 19 }
            have hc15 : M.run oracleZ y z 15 = cfg15 :=
              hstep1 14 _ _ hc14 (by
                rw [BSSMachine.step_branchGe (by exact h11h) (by rfl)]
                simp [cfg14, hr14_0, ht0, cfg15])
            have hrej16 : (M.run oracleZ y z 16).halted = some false := by
              rw [BSSMachine.run_succ, hc15, BSSMachine.step_reject (by exact h11h) (by rfl)]
            rw [BSSMachine.run_eq_of_halted (by decide : 16 ≤ 30) hrej16, hrej16]
            exact iff_of_false (by decide) fun h => ht0 h.2.2.2.1
        · let cfg12 : BSSConfig := { cfg11 with pc := 19, qlen := 0 }
          have hc12 : M.run oracleZ y z 12 = cfg12 :=
            hstep1 11 _ _ hc11 (by
              rw [BSSMachine.step_queryOracle h11h (by rw [h11p]; rfl)]; simp [hq1, hkZ, cfg12])
          have hrej13 : (M.run oracleZ y z 13).halted = some false := by
            rw [BSSMachine.run_succ, hc12, BSSMachine.step_reject (by exact h11h) (by rfl)]
          rw [BSSMachine.run_eq_of_halted (by decide : 13 ≤ 30) hrej13, hrej13]
          exact iff_of_false (by decide) fun h => hkZ h.2.2.1
      · have hc9 : M.run oracleZ y z 9 = { BSSConfig.init y z with pc := 19, regs := r8 } :=
          hstep1 8 _ _ hc8 (by
            rw [BSSMachine.step_branchGe (by exact hInitH) (by rfl)]; simp [hr8_2, hk1])
        have hrej10 : (M.run oracleZ y z 10).halted = some false := by
          rw [BSSMachine.run_succ, hc9, BSSMachine.step_reject (by exact hInitH) (by rfl)]
        rw [BSSMachine.run_eq_of_halted (by decide : 10 ≤ 30) hrej10, hrej10]
        exact iff_of_false (by decide) fun h => hk1 h.2.1
    · by_cases h0len : y.length = 0
      · have hlt : ¬((0 : ℝ) ≤ (y.length : ℝ) - 1) := by simp [h0len]
        have hc4 : M.run oracleZ y z 4 = { BSSConfig.init y z with pc := 19, regs := r3 } :=
          hstep1 3 _ _ hc3 (by
            rw [BSSMachine.step_branchGe (by exact hInitH) (by rfl)]; simp [hr3_2, hlt])
        have hrej5 : (M.run oracleZ y z 5).halted = some false := by
          rw [BSSMachine.run_succ, hc4, BSSMachine.step_reject (by exact hInitH) (by rfl)]
        rw [BSSMachine.run_eq_of_halted (by decide : 5 ≤ 30) hrej5, hrej5]
        simp [hlen]
      · have hge2 : 2 ≤ y.length := by omega
        have hge0 : (0 : ℝ) ≤ (y.length : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (y.length : ℝ) := by exact_mod_cast hge2
          linarith
        have hlt1 : ¬((0 : ℝ) ≤ 1 - (y.length : ℝ)) := by
          have : (2 : ℝ) ≤ (y.length : ℝ) := by exact_mod_cast hge2
          linarith
        let r5 : ℕ → ℝ := Function.update r3 2 (1 - (y.length : ℝ))
        have hc4 : M.run oracleZ y z 4 = { BSSConfig.init y z with pc := 4, regs := r3 } :=
          hstep1 3 _ _ hc3 (by
            rw [BSSMachine.step_branchGe (by exact hInitH) (by rfl)]; simp [hr3_2, hge0])
        have hc5 : M.run oracleZ y z 5 = { BSSConfig.init y z with pc := 5, regs := r5 } :=
          hstep1 4 _ _ hc4 (by
            rw [BSSMachine.step_sub (by exact hInitH) (by rfl)]; simp [hr3_1, hr3_0, r5])
        have hc6 : M.run oracleZ y z 6 = { BSSConfig.init y z with pc := 19, regs := r5 } :=
          hstep1 5 _ _ hc5 (by
            rw [BSSMachine.step_branchGe (by exact hInitH) (by rfl)]; simp [r5, hlt1])
        have hrej7 : (M.run oracleZ y z 7).halted = some false := by
          rw [BSSMachine.run_succ, hc6, BSSMachine.step_reject (by exact hInitH) (by rfl)]
        rw [BSSMachine.run_eq_of_halted (by decide : 7 ≤ 30) hrej7, hrej7]
        simp [hlen]
  simp only [Polynomial.eval_C, hRun, A_rat2pi, Set.mem_ofPred]
  constructor
  · rintro ⟨t, rfl, ht0, ht2, k, hkpos, m, hkm⟩
    refine ⟨[(k : ℝ)], rfl, ?_, ⟨(k : ℤ), by simp⟩, ht0, ht2, ⟨(m : ℤ), ?_⟩⟩
    · simp only [List.getD_cons_zero]
      exact_mod_cast hkpos
    · simp only [List.getD_cons_zero, List.cons.injEq, and_true]
      rw [hkm, mul_assoc, mul_inv_cancel₀ (ne_of_gt hpi), mul_one, Int.cast_natCast]
  · rintro ⟨z, hlen, hk1, ⟨kz, hkz⟩, ht0, ht2, ⟨mz, hmz⟩⟩
    cases y with
    | nil => simp at hlen
    | cons t rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        simp only [List.getD_cons_zero] at ht0 ht2 hmz
        have hkeq : z.getD 0 0 = (kz : ℝ) := (List.cons.inj hkz).1
        have hmeq : z.getD 0 0 * t * twoPi⁻¹ = (mz : ℝ) := (List.cons.inj hmz).1
        have hkz_pos : 0 < kz := by
          have : (1 : ℝ) ≤ (kz : ℝ) := hkeq ▸ hk1
          have : (1 : ℤ) ≤ kz := by exact_mod_cast this
          omega
        have hmz_nonneg : 0 ≤ mz := by
          have hnn : 0 ≤ z.getD 0 0 * t * twoPi⁻¹ := by positivity
          rw [hmeq] at hnn
          exact_mod_cast hnn
        refine ⟨t, rfl, ht0, ht2, kz.toNat, by omega, mz.toNat, ?_⟩
        have hkz_cast : ((kz.toNat : ℕ) : ℝ) = (kz : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ kz)
        have hmz_cast : ((mz.toNat : ℕ) : ℝ) = (mz : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hmz_nonneg
        rw [hkz_cast, hmz_cast, ← hkeq, ← hmeq, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpi),
          mul_one]

/-- Shrink an open interval `(a, b)` to a nonempty open subinterval disjoint from a finite set. -/
private theorem exists_subinterval_disjoint_finset {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ t ∈ Set.Ioo a' b', t ∉ S := by
  classical
  let S' := S.filter fun x => a < x ∧ x < b
  by_cases hne : S'.Nonempty
  · let m := S'.min' hne
    have hm_mem : m ∈ S' := Finset.min'_mem S' hne
    have hm_btwn : a < m ∧ m < b := (Finset.mem_filter.mp hm_mem).2
    refine ⟨a, m, le_rfl, hm_btwn.1, le_of_lt hm_btwn.2, fun t ht htS => ?_⟩
    have htS' : t ∈ S' := Finset.mem_filter.mpr ⟨htS, ht.1, ht.2.trans hm_btwn.2⟩
    have hle : m ≤ t := Finset.min'_le S' t htS'
    linarith [ht.2]
  · refine ⟨a, b, le_rfl, hab, le_rfl, fun t ht htS => ?_⟩
    exact hne ⟨t, Finset.mem_filter.mpr ⟨htS, ht.1, ht.2⟩⟩

/-- If a rational function `P(t) / Q(t)` has `Q(t) ≠ 0` on `(a, b)`, we can shrink `(a, b)` so
that its sign (`0 ≤ P(t) / Q(t)`) is constant on the subinterval. -/
private theorem exists_subinterval_const_sign {a b : ℝ} (hab : a < b)
    (P Q : Polynomial ℝ) (hQ : ∀ t ∈ Set.Ioo a b, Q.eval t ≠ 0) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ((∀ t ∈ Set.Ioo a' b', 0 ≤ P.eval t / Q.eval t) ∨
       (∀ t ∈ Set.Ioo a' b', ¬(0 ≤ P.eval t / Q.eval t))) := by
  classical
  by_cases hP0 : P = 0
  · refine ⟨a, b, le_rfl, hab, le_rfl, Or.inl fun t _ => by simp [hP0]⟩
  · obtain ⟨a', b', ha, hab', hb, hdisj⟩ :=
      exists_subinterval_disjoint_finset hab P.roots.toFinset
    have hPne : ∀ t ∈ Set.Ioo a' b', P.eval t ≠ 0 := fun t ht h0 =>
      hdisj t ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr h0))
    have hfne : ∀ t ∈ Set.Ioo a' b', P.eval t / Q.eval t ≠ 0 := fun t ht =>
      div_ne_zero (hPne t ht) (hQ t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩)
    let mid := (a' + b') / 2
    have hmid : mid ∈ Set.Ioo a' b' :=
      ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
    have hcont : ContinuousOn (fun t => P.eval t / Q.eval t) (Set.Ioo a' b') :=
      P.continuous.continuousOn.div Q.continuous.continuousOn fun t ht =>
        hQ t ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩
    refine ⟨a', b', ha, hab', hb, ?_⟩
    by_cases hpos : 0 ≤ P.eval mid / Q.eval mid
    · left
      intro t ht
      by_contra hneg
      have h0mem : (0 : ℝ) ∈ Set.Ioo (P.eval t / Q.eval t) (P.eval mid / Q.eval mid) :=
        ⟨by linarith, lt_of_le_of_ne hpos (hfne mid hmid).symm⟩
      have h0in : (0 : ℝ) ∈ (fun s => P.eval s / Q.eval s) '' Set.Ioo a' b' := by
        rcases le_total t mid with htm | hmt
        · have hIVT := intermediate_value_Icc htm
            (hcont.mono fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hmid.2⟩)
          obtain ⟨s, hs, hse⟩ := hIVT ⟨le_of_lt h0mem.1, le_of_lt h0mem.2⟩
          exact ⟨s, ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hmid.2⟩, hse⟩
        · have hIVT := intermediate_value_Icc' hmt
            (hcont.mono fun s hs => ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
          obtain ⟨s, hs, hse⟩ := hIVT ⟨le_of_lt h0mem.1, le_of_lt h0mem.2⟩
          exact ⟨s, ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩, hse⟩
      obtain ⟨s, hs, hse⟩ := h0in
      exact hfne s hs hse
    · right
      intro t ht hge
      have h0mem : (0 : ℝ) ∈ Set.Ioo (P.eval mid / Q.eval mid) (P.eval t / Q.eval t) :=
        ⟨by linarith, lt_of_le_of_ne hge (hfne t ht).symm⟩
      have h0in : (0 : ℝ) ∈ (fun s => P.eval s / Q.eval s) '' Set.Ioo a' b' := by
        rcases le_total mid t with hmt | htm
        · have hIVT := intermediate_value_Icc hmt
            (hcont.mono fun s hs => ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
          obtain ⟨s, hs, hse⟩ := hIVT ⟨le_of_lt h0mem.1, le_of_lt h0mem.2⟩
          exact ⟨s, ⟨lt_of_lt_of_le hmid.1 hs.1, lt_of_le_of_lt hs.2 ht.2⟩, hse⟩
        · have hIVT := intermediate_value_Icc' htm
            (hcont.mono fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hmid.2⟩)
          obtain ⟨s, hs, hse⟩ := hIVT ⟨le_of_lt h0mem.1, le_of_lt h0mem.2⟩
          exact ⟨s, ⟨lt_of_lt_of_le ht.1 hs.1, lt_of_le_of_lt hs.2 hmid.2⟩, hse⟩
      obtain ⟨s, hs, hse⟩ := h0in
      exact hfne s hs hse

/-- If a rational function `P(t) / Q(t)` has `Q(t) ≠ 0` on `(a, b)`, we can shrink `(a, b)` so
that `[P(t) / Q(t)] ∈ oracleZ` is constant on the subinterval. -/
private theorem exists_subinterval_const_oracleZ {a b : ℝ} (hab : a < b)
    (P Q : Polynomial ℝ) (hQ : ∀ t ∈ Set.Ioo a b, Q.eval t ≠ 0) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
      ((∀ t ∈ Set.Ioo a' b', [P.eval t / Q.eval t] ∈ oracleZ) ∨
       (∀ t ∈ Set.Ioo a' b', [P.eval t / Q.eval t] ∉ oracleZ)) := by
  classical
  by_cases hconst : ∃ c : ℝ, P = Polynomial.C c * Q
  · obtain ⟨c, rfl⟩ := hconst
    refine ⟨a, b, le_rfl, hab, le_rfl, ?_⟩
    by_cases hc : [c] ∈ oracleZ
    · left
      intro t ht
      have hQt := hQ t ht
      simpa [Polynomial.eval_mul, Polynomial.eval_C, mul_div_cancel_right₀ c hQt] using hc
    · right
      intro t ht
      have hQt := hQ t ht
      simpa [Polynomial.eval_mul, Polynomial.eval_C, mul_div_cancel_right₀ c hQt] using hc
  · push Not at hconst
    let a₁ := (2 * a + b) / 3
    let b₁ := (a + 2 * b) / 3
    have ha1 : a < a₁ := by dsimp only [a₁]; linarith
    have hab1 : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
    have hb1 : b₁ < b := by dsimp only [b₁]; linarith
    have hcont : ContinuousOn (fun t => P.eval t / Q.eval t) (Set.Icc a₁ b₁) :=
      P.continuous.continuousOn.div Q.continuous.continuousOn fun t ht =>
        hQ t ⟨lt_of_lt_of_le ha1 ht.1, lt_of_le_of_lt ht.2 hb1⟩
    have hneIcc : (Set.Icc a₁ b₁).Nonempty := ⟨a₁, le_rfl, le_of_lt hab1⟩
    obtain ⟨tMax, _, hMax⟩ := isCompact_Icc.exists_isMaxOn hneIcc hcont.abs
    let C : ℝ := |P.eval tMax / Q.eval tMax|
    let N : ℤ := Int.ceil (max C 0)
    let bad : Finset ℝ :=
      (Finset.Icc (-N) N).biUnion fun k => (P - Polynomial.C (k : ℝ) * Q).roots.toFinset
    obtain ⟨a', b', ha', hab', hb', hdisj⟩ := exists_subinterval_disjoint_finset hab1 bad
    refine ⟨a', b', le_of_lt (lt_of_lt_of_le ha1 ha'), hab', le_of_lt (lt_of_le_of_lt hb' hb1),
      Or.inr fun t ht hmem => ?_⟩
    obtain ⟨k, hk⟩ := hmem
    have hkeq : P.eval t / Q.eval t = (k : ℝ) := (List.cons.inj hk).1
    have htIcc : t ∈ Set.Icc a₁ b₁ := ⟨le_of_lt (lt_of_le_of_lt ha' ht.1),
      le_of_lt (lt_of_lt_of_le ht.2 hb')⟩
    have hbd : |(k : ℝ)| ≤ C := by
      rw [← hkeq]
      exact hMax htIcc
    have hk_in : k ∈ Finset.Icc (-N) N := by
      rw [Finset.mem_Icc]
      have hCN : C ≤ (N : ℝ) := (le_max_left C 0).trans (Int.le_ceil _)
      have h1 : -(N : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (N : ℝ) := abs_le.mp (hbd.trans hCN)
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have hQt := hQ t ⟨lt_of_lt_of_le ha1 htIcc.1, lt_of_le_of_lt htIcc.2 hb1⟩
    have hroot : (P - Polynomial.C (k : ℝ) * Q).eval t = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      have := (div_eq_iff hQt).mp hkeq
      linarith
    have hne : P - Polynomial.C (k : ℝ) * Q ≠ 0 := sub_ne_zero.mpr (hconst (k : ℝ))
    have htbad : t ∈ bad := Finset.mem_biUnion.mpr
      ⟨k, hk_in, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot)⟩
    exact hdisj t ht htbad

/-- **Typical-path theorem**: `A_rat2pi ∉ P_R^ℤ` (Theorem 2(c)). -/
theorem A_rat2pi_notMem_PRWithOracle_oracleZ : A_rat2pi ∉ PRWithOracle oracleZ := by
  rintro ⟨M, p, hM⟩
  set T := p.eval 1
  -- Induction on step count `s`: maintain an open subinterval `(a, b) ⊆ (0, 2π)` on which the
  -- control state, head, query length, and halted status are constant and all cell values are
  -- rational functions `P(t) / Q(t)` with `Q(t) ≠ 0` on `(a, b)`.
  have hTyp : ∀ s : ℕ,
      ∃ (a b : ℝ) (pc head qlen : ℕ) (halted : Option Bool)
        (regs tape qtape : ℕ → Polynomial ℝ × Polynomial ℝ),
        0 < a ∧ a < b ∧ b < 2 * Real.pi ∧
        (∀ r, ∀ t ∈ Set.Ioo a b, (regs r).2.eval t ≠ 0) ∧
        (∀ j, ∀ t ∈ Set.Ioo a b, (tape j).2.eval t ≠ 0) ∧
        (∀ q, ∀ t ∈ Set.Ioo a b, (qtape q).2.eval t ≠ 0) ∧
        (∀ t ∈ Set.Ioo a b,
          let c := M.run oracleZ [t] [] s
          c.pc = pc ∧ c.head = head ∧ c.qlen = qlen ∧ c.halted = halted ∧
          (∀ r, c.regs r = (regs r).1.eval t / (regs r).2.eval t) ∧
          (∀ j, c.tape j = (tape j).1.eval t / (tape j).2.eval t) ∧
          (∀ q, c.qtape q = (qtape q).1.eval t / (qtape q).2.eval t)) := by
    intro s
    induction s with
    | zero =>
      refine ⟨0 + Real.pi / 4, 2 * Real.pi - Real.pi / 4, 0, 0, 0, none,
        (fun _ => (0, 1)),
        (fun j => if j = 0 then (1, 1) else if j = 1 then (Polynomial.X, 1) else (0, 1)),
        (fun _ => (0, 1)),
        by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos],
        (fun _ _ _ => by simp), (fun j _ _ => by dsimp only; split_ifs <;> simp),
        (fun _ _ _ => by simp), fun t _ => ?_⟩
      dsimp only
      simp only [BSSMachine.run_zero, BSSConfig.init_pc, BSSConfig.init_head, BSSConfig.init_qlen,
        BSSConfig.init_halted, BSSConfig.init_regs, BSSConfig.init_qtape, BSSConfig.init_tape_apply,
        List.length_singleton, Nat.cast_one]
      refine ⟨trivial, trivial, trivial, trivial, fun _ => by simp, fun j => ?_, fun _ => by simp⟩
      by_cases hj0 : j = 0
      · simp [hj0]
      · by_cases hj1 : j = 1
        · simp [hj1]
        · have hjge : ¬(j - 1 < 1) := by omega
          simp [hj0, hj1, hjge]
    | succ s ih =>
      obtain ⟨a, b, pc, head, qlen, halted, regs, tape, qtape,
        ha0, hab, hb2, hQr, hQt, hQq, hCfg⟩ := ih
      cases halted with
      | some bv =>
        refine ⟨a, b, pc, head, qlen, some bv, regs, tape, qtape,
          ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
        obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
        have hst : M.run oracleZ [t] [] (s + 1) = M.run oracleZ [t] [] s := by
          rw [BSSMachine.run_succ, BSSMachine.step_of_halted hha]
        dsimp only; rw [hst]
        exact ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩
      | none =>
        cases hcode : M.code[pc]? with
        | none =>
          refine ⟨a, b, pc, head, qlen, some false, regs, tape, qtape,
            ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
          obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
          have hst : M.run oracleZ [t] [] (s + 1) =
              { M.run oracleZ [t] [] s with halted := some false } := by
            rw [BSSMachine.run_succ, BSSMachine.step_of_none hha (by rwa [hpc])]
          dsimp only; rw [hst]
          exact ⟨hpc, hhd, hql, rfl, hrg, htp, hqt⟩
        | some inst =>
          cases inst with
          | const r c next =>
            refine ⟨a, b, next, head, qlen, none, Function.update regs r (Polynomial.C c, 1),
              tape, qtape, ha0, hab, hb2,
              (fun r' t ht => by
                by_cases hr : r' = r
                · subst hr; simp
                · simp [Function.update_of_ne hr, hQr r' t ht]),
              hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  regs := Function.update (M.run oracleZ [t] [] s).regs r c, pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_const hha (by rwa [hpc])]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
            by_cases hr : r' = r
            · subst hr; simp
            · simp [Function.update_of_ne hr, hrg r']
          | copy d src next =>
            refine ⟨a, b, next, head, qlen, none, Function.update regs d (regs src),
              tape, qtape, ha0, hab, hb2,
              (fun r' t ht => by
                by_cases hr : r' = d
                · subst hr; simpa using hQr src t ht
                · simp [Function.update_of_ne hr, hQr r' t ht]),
              hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  regs := Function.update (M.run oracleZ [t] [] s).regs d
                    ((M.run oracleZ [t] [] s).regs src),
                  pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_copy hha (by rwa [hpc])]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
            by_cases hr : r' = d
            · subst hr; simp [hrg src]
            · simp [Function.update_of_ne hr, hrg r']
          | add d r1 r2 next =>
            let P := (regs r1).1 * (regs r2).2 + (regs r2).1 * (regs r1).2
            let Q := (regs r1).2 * (regs r2).2
            refine ⟨a, b, next, head, qlen, none, Function.update regs d (P, Q),
              tape, qtape, ha0, hab, hb2,
              (fun r' t ht => by
                by_cases hr : r' = d
                · subst hr; simp [Q, hQr r1 t ht, hQr r2 t ht]
                · simp [Function.update_of_ne hr, hQr r' t ht]),
              hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  regs := Function.update (M.run oracleZ [t] [] s).regs d
                    ((M.run oracleZ [t] [] s).regs r1 + (M.run oracleZ [t] [] s).regs r2),
                  pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_add hha (by rwa [hpc])]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
            by_cases hr : r' = d
            · subst hr
              simp only [Function.update_self, P, Q, Polynomial.eval_add, Polynomial.eval_mul]
              rw [hrg r1, hrg r2, div_add_div _ _ (hQr r1 t ht) (hQr r2 t ht)]
              ring
            · simp [Function.update_of_ne hr, hrg r']
          | sub d r1 r2 next =>
            let P := (regs r1).1 * (regs r2).2 - (regs r2).1 * (regs r1).2
            let Q := (regs r1).2 * (regs r2).2
            refine ⟨a, b, next, head, qlen, none, Function.update regs d (P, Q),
              tape, qtape, ha0, hab, hb2,
              (fun r' t ht => by
                by_cases hr : r' = d
                · subst hr; simp [Q, hQr r1 t ht, hQr r2 t ht]
                · simp [Function.update_of_ne hr, hQr r' t ht]),
              hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  regs := Function.update (M.run oracleZ [t] [] s).regs d
                    ((M.run oracleZ [t] [] s).regs r1 - (M.run oracleZ [t] [] s).regs r2),
                  pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_sub hha (by rwa [hpc])]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
            by_cases hr : r' = d
            · subst hr
              simp only [Function.update_self, P, Q, Polynomial.eval_sub, Polynomial.eval_mul]
              rw [hrg r1, hrg r2, div_sub_div _ _ (hQr r1 t ht) (hQr r2 t ht)]
              ring
            · simp [Function.update_of_ne hr, hrg r']
          | mul d r1 r2 next =>
            let P := (regs r1).1 * (regs r2).1
            let Q := (regs r1).2 * (regs r2).2
            refine ⟨a, b, next, head, qlen, none, Function.update regs d (P, Q),
              tape, qtape, ha0, hab, hb2,
              (fun r' t ht => by
                by_cases hr : r' = d
                · subst hr; simp [Q, hQr r1 t ht, hQr r2 t ht]
                · simp [Function.update_of_ne hr, hQr r' t ht]),
              hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  regs := Function.update (M.run oracleZ [t] [] s).regs d
                    ((M.run oracleZ [t] [] s).regs r1 * (M.run oracleZ [t] [] s).regs r2),
                  pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_mul hha (by rwa [hpc])]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
            by_cases hr : r' = d
            · subst hr
              simp only [Function.update_self, P, Q, Polynomial.eval_mul]
              rw [hrg r1, hrg r2, div_mul_div_comm]
            · simp [Function.update_of_ne hr, hrg r']
          | div d r1 r2 next =>
            by_cases hP0 : (regs r2).1 = 0
            · refine ⟨a, b, pc, head, qlen, some false, regs, tape, qtape,
                ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
              obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
              have h0 : (M.run oracleZ [t] [] s).regs r2 = 0 := by rw [hrg r2, hP0]; simp
              have hst : M.run oracleZ [t] [] (s + 1) =
                  { M.run oracleZ [t] [] s with halted := some false } := by
                rw [BSSMachine.run_succ, BSSMachine.step_div hha (by rwa [hpc])]; simp [h0]
              dsimp only; rw [hst]
              exact ⟨hpc, hhd, hql, rfl, hrg, htp, hqt⟩
            · obtain ⟨a', b', ha', hab', hb', hdisj⟩ :=
                exists_subinterval_disjoint_finset hab (regs r2).1.roots.toFinset
              have hsub : ∀ t ∈ Set.Ioo a' b', t ∈ Set.Ioo a b := fun t ht =>
                ⟨lt_of_le_of_lt ha' ht.1, lt_of_lt_of_le ht.2 hb'⟩
              have hPne : ∀ t ∈ Set.Ioo a' b', (regs r2).1.eval t ≠ 0 := fun t ht h0 =>
                hdisj t ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr h0))
              let P := (regs r1).1 * (regs r2).2
              let Q := (regs r1).2 * (regs r2).1
              refine ⟨a', b', next, head, qlen, none, Function.update regs d (P, Q),
                tape, qtape, lt_of_lt_of_le ha0 ha', hab', lt_of_le_of_lt hb' hb2,
                (fun r' t ht => by
                  by_cases hr : r' = d
                  · subst hr; simp [Q, hQr r1 t (hsub t ht), hPne t ht]
                  · simp [Function.update_of_ne hr, hQr r' t (hsub t ht)]),
                (fun j t ht => hQt j t (hsub t ht)),
                (fun q t ht => hQq q t (hsub t ht)), fun t ht => ?_⟩
              obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t (hsub t ht)
              have hne : (M.run oracleZ [t] [] s).regs r2 ≠ 0 := by
                rw [hrg r2]; exact div_ne_zero (hPne t ht) (hQr r2 t (hsub t ht))
              have hst : M.run oracleZ [t] [] (s + 1) =
                  { M.run oracleZ [t] [] s with
                    regs := Function.update (M.run oracleZ [t] [] s).regs d
                      ((M.run oracleZ [t] [] s).regs r1 / (M.run oracleZ [t] [] s).regs r2),
                    pc := next } := by
                rw [BSSMachine.run_succ, BSSMachine.step_div hha (by rwa [hpc])]; simp [hne]
              dsimp only; rw [hst]
              refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
              by_cases hr : r' = d
              · subst hr
                simp only [Function.update_self, P, Q, Polynomial.eval_mul]
                rw [hrg r1, hrg r2, div_div_div_eq]
              · simp [Function.update_of_ne hr, hrg r']
          | load r next =>
            refine ⟨a, b, next, head, qlen, none, Function.update regs r (tape head),
              tape, qtape, ha0, hab, hb2,
              (fun r' t ht => by
                by_cases hr : r' = r
                · subst hr; simpa using hQt head t ht
                · simp [Function.update_of_ne hr, hQr r' t ht]),
              hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  regs := Function.update (M.run oracleZ [t] [] s).regs r
                    ((M.run oracleZ [t] [] s).tape head),
                  pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_load hha (by rwa [hpc])]
              simp [hhd]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
            by_cases hr : r' = r
            · subst hr; simp [htp head]
            · simp [Function.update_of_ne hr, hrg r']
          | loadWitness r next =>
            have hw : ∀ t : ℝ, (M.run oracleZ [t] [] s).wit head = 0 := fun t => by
              have hwit := BSSMachine.run_wit M oracleZ [t] [] s
              rw [hwit]; simp [BSSConfig.init_wit_apply]
            refine ⟨a, b, next, head, qlen, none, Function.update regs r (0, 1),
              tape, qtape, ha0, hab, hb2,
              (fun r' t ht => by
                by_cases hr : r' = r
                · subst hr; simp
                · simp [Function.update_of_ne hr, hQr r' t ht]),
              hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  regs := Function.update (M.run oracleZ [t] [] s).regs r 0,
                  pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_loadWitness hha (by rwa [hpc])]
              simp [hhd, hw t]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, fun r' => ?_, htp, hqt⟩
            by_cases hr : r' = r
            · subst hr; simp
            · simp [Function.update_of_ne hr, hrg r']
          | store r next =>
            refine ⟨a, b, next, head, qlen, none, regs, Function.update tape head (regs r),
              qtape, ha0, hab, hb2, hQr,
              (fun j t ht => by
                by_cases hj : j = head
                · subst hj; simpa using hQr r t ht
                · simp [Function.update_of_ne hj, hQt j t ht]),
              hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  tape := Function.update (M.run oracleZ [t] [] s).tape head
                    ((M.run oracleZ [t] [] s).regs r),
                  pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_store hha (by rwa [hpc])]
              simp [hhd]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, hql, hha, hrg, fun j => ?_, hqt⟩
            by_cases hj : j = head
            · subst hj; simp [hrg r]
            · simp [Function.update_of_ne hj, htp j]
          | moveLeft next =>
            refine ⟨a, b, next, head - 1, qlen, none, regs, tape, qtape,
              ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with head := head - 1, pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_moveLeft hha (by rwa [hpc]), hhd]
            dsimp only; rw [hst]
            exact ⟨rfl, rfl, hql, hha, hrg, htp, hqt⟩
          | moveRight next =>
            refine ⟨a, b, next, head + 1, qlen, none, regs, tape, qtape,
              ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with head := head + 1, pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_moveRight hha (by rwa [hpc]), hhd]
            dsimp only; rw [hst]
            exact ⟨rfl, rfl, hql, hha, hrg, htp, hqt⟩
          | branchGe r nextGe nextLt =>
            obtain ⟨a', b', ha', hab', hb', hsign⟩ :=
              exists_subinterval_const_sign hab (regs r).1 (regs r).2 (hQr r)
            have hsub : ∀ t ∈ Set.Ioo a' b', t ∈ Set.Ioo a b := fun t ht =>
              ⟨lt_of_le_of_lt ha' ht.1, lt_of_lt_of_le ht.2 hb'⟩
            rcases hsign with hge | hlt
            · refine ⟨a', b', nextGe, head, qlen, none, regs, tape, qtape,
                lt_of_lt_of_le ha0 ha', hab', lt_of_le_of_lt hb' hb2,
                (fun r' t ht => hQr r' t (hsub t ht)),
                (fun j t ht => hQt j t (hsub t ht)),
                (fun q t ht => hQq q t (hsub t ht)), fun t ht => ?_⟩
              obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t (hsub t ht)
              have hrge : 0 ≤ (M.run oracleZ [t] [] s).regs r := by rw [hrg r]; exact hge t ht
              have hst : M.run oracleZ [t] [] (s + 1) =
                  { M.run oracleZ [t] [] s with pc := nextGe } := by
                rw [BSSMachine.run_succ, BSSMachine.step_branchGe hha (by rwa [hpc])]
                simp [hrge]
              dsimp only; rw [hst]
              exact ⟨rfl, hhd, hql, hha, hrg, htp, hqt⟩
            · refine ⟨a', b', nextLt, head, qlen, none, regs, tape, qtape,
                lt_of_lt_of_le ha0 ha', hab', lt_of_le_of_lt hb' hb2,
                (fun r' t ht => hQr r' t (hsub t ht)),
                (fun j t ht => hQt j t (hsub t ht)),
                (fun q t ht => hQq q t (hsub t ht)), fun t ht => ?_⟩
              obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t (hsub t ht)
              have hrlt : ¬(0 ≤ (M.run oracleZ [t] [] s).regs r) := by rw [hrg r]; exact hlt t ht
              have hst : M.run oracleZ [t] [] (s + 1) =
                  { M.run oracleZ [t] [] s with pc := nextLt } := by
                rw [BSSMachine.run_succ, BSSMachine.step_branchGe hha (by rwa [hpc])]
                simp [hrlt]
              dsimp only; rw [hst]
              exact ⟨rfl, hhd, hql, hha, hrg, htp, hqt⟩
          | queryClear next =>
            refine ⟨a, b, next, head, 0, none, regs, tape, qtape,
              ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with qlen := 0, pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_queryClear hha (by rwa [hpc])]
            dsimp only; rw [hst]
            exact ⟨rfl, hhd, rfl, hha, hrg, htp, hqt⟩
          | queryPush r next =>
            refine ⟨a, b, next, head, qlen + 1, none, regs, tape,
              Function.update qtape qlen (regs r), ha0, hab, hb2, hQr, hQt,
              (fun q t ht => by
                by_cases hq : q = qlen
                · subst hq; simpa using hQr r t ht
                · simp [Function.update_of_ne hq, hQq q t ht]), fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with
                  qtape := Function.update (M.run oracleZ [t] [] s).qtape qlen
                    ((M.run oracleZ [t] [] s).regs r),
                  qlen := qlen + 1, pc := next } := by
              rw [BSSMachine.run_succ, BSSMachine.step_queryPush hha (by rwa [hpc]), hql]
            dsimp only; rw [hst]
            refine ⟨rfl, hhd, rfl, hha, hrg, htp, fun q => ?_⟩
            by_cases hq : q = qlen
            · subst hq; simp [hrg r]
            · simp [Function.update_of_ne hq, hqt q]
          | queryOracle nextYes nextNo =>
            by_cases hq1 : qlen = 1
            · obtain ⟨a', b', ha', hab', hb', hora⟩ :=
                exists_subinterval_const_oracleZ hab (qtape 0).1 (qtape 0).2 (hQq 0)
              have hsub : ∀ t ∈ Set.Ioo a' b', t ∈ Set.Ioo a b := fun t ht =>
                ⟨lt_of_le_of_lt ha' ht.1, lt_of_lt_of_le ht.2 hb'⟩
              rcases hora with hyes | hno
              · refine ⟨a', b', nextYes, head, 0, none, regs, tape, qtape,
                  lt_of_lt_of_le ha0 ha', hab', lt_of_le_of_lt hb' hb2,
                  (fun r' t ht => hQr r' t (hsub t ht)),
                  (fun j t ht => hQt j t (hsub t ht)),
                  (fun q t ht => hQq q t (hsub t ht)), fun t ht => ?_⟩
                obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t (hsub t ht)
                have hcq : (M.run oracleZ [t] [] s).currentQuery =
                    [(qtape 0).1.eval t / (qtape 0).2.eval t] := by
                  rw [BSSConfig.currentQuery_eq_ofFn, hql, hq1]; simp [hqt 0]
                have hmem : (M.run oracleZ [t] [] s).currentQuery ∈ oracleZ :=
                  hcq ▸ hyes t ht
                have hst : M.run oracleZ [t] [] (s + 1) =
                    { M.run oracleZ [t] [] s with qlen := 0, pc := nextYes } := by
                  rw [BSSMachine.run_succ, BSSMachine.step_queryOracle hha (by rwa [hpc])]
                  simp [hmem]
                dsimp only; rw [hst]
                exact ⟨rfl, hhd, rfl, hha, hrg, htp, hqt⟩
              · refine ⟨a', b', nextNo, head, 0, none, regs, tape, qtape,
                  lt_of_lt_of_le ha0 ha', hab', lt_of_le_of_lt hb' hb2,
                  (fun r' t ht => hQr r' t (hsub t ht)),
                  (fun j t ht => hQt j t (hsub t ht)),
                  (fun q t ht => hQq q t (hsub t ht)), fun t ht => ?_⟩
                obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t (hsub t ht)
                have hcq : (M.run oracleZ [t] [] s).currentQuery =
                    [(qtape 0).1.eval t / (qtape 0).2.eval t] := by
                  rw [BSSConfig.currentQuery_eq_ofFn, hql, hq1]; simp [hqt 0]
                have hnm : (M.run oracleZ [t] [] s).currentQuery ∉ oracleZ :=
                  hcq ▸ hno t ht
                have hst : M.run oracleZ [t] [] (s + 1) =
                    { M.run oracleZ [t] [] s with qlen := 0, pc := nextNo } := by
                  rw [BSSMachine.run_succ, BSSMachine.step_queryOracle hha (by rwa [hpc])]
                  simp [hnm]
                dsimp only; rw [hst]
                exact ⟨rfl, hhd, rfl, hha, hrg, htp, hqt⟩
            · refine ⟨a, b, nextNo, head, 0, none, regs, tape, qtape,
                ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
              obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
              have hnm : (M.run oracleZ [t] [] s).currentQuery ∉ oracleZ := by
                rintro ⟨z, hz⟩
                have hlen := congrArg List.length hz
                simp only [BSSConfig.currentQuery_length, hql, List.length_singleton] at hlen
                exact hq1 hlen
              have hst : M.run oracleZ [t] [] (s + 1) =
                  { M.run oracleZ [t] [] s with qlen := 0, pc := nextNo } := by
                rw [BSSMachine.run_succ, BSSMachine.step_queryOracle hha (by rwa [hpc])]
                simp [hnm]
              dsimp only; rw [hst]
              exact ⟨rfl, hhd, rfl, hha, hrg, htp, hqt⟩
          | accept =>
            refine ⟨a, b, pc, head, qlen, some true, regs, tape, qtape,
              ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with halted := some true } := by
              rw [BSSMachine.run_succ, BSSMachine.step_accept hha (by rwa [hpc])]
            dsimp only; rw [hst]
            exact ⟨hpc, hhd, hql, rfl, hrg, htp, hqt⟩
          | reject =>
            refine ⟨a, b, pc, head, qlen, some false, regs, tape, qtape,
              ha0, hab, hb2, hQr, hQt, hQq, fun t ht => ?_⟩
            obtain ⟨hpc, hhd, hql, hha, hrg, htp, hqt⟩ := hCfg t ht
            have hst : M.run oracleZ [t] [] (s + 1) =
                { M.run oracleZ [t] [] s with halted := some false } := by
              rw [BSSMachine.run_succ, BSSMachine.step_reject hha (by rwa [hpc])]
            dsimp only; rw [hst]
            exact ⟨hpc, hhd, hql, rfl, hrg, htp, hqt⟩
  -- Apply `hTyp` at step `T = p.eval 1`: `halted` is constant on `(a, b) ⊆ (0, 2π)`.
  obtain ⟨a, b, _, _, _, halted, _, _, _, ha0, hab, hb2, _, _, _, hCfgT⟩ := hTyp T
  have hpi : 0 < 2 * Real.pi := by positivity
  -- Pick a rational multiple of `2π` in `(a, b)`.
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn (div_lt_div_of_pos_right hab hpi)
  have hq_pos : 0 < (q : ℝ) := lt_trans (div_pos ha0 hpi) hqa
  let t₁ : ℝ := (q : ℝ) * (2 * Real.pi)
  have ht₁_mem : t₁ ∈ Set.Ioo a b :=
    ⟨(div_lt_iff₀ hpi).mp hqa, (lt_div_iff₀ hpi).mp hqb⟩
  have ht₁_A : [t₁] ∈ A_rat2pi := by
    refine ⟨t₁, rfl, by linarith [ht₁_mem.1], by linarith [ht₁_mem.2],
      q.den, q.pos, q.num.toNat, ?_⟩
    have hqn : 0 ≤ q.num := by
      have : (0 : ℚ) < q := by exact_mod_cast hq_pos
      exact le_of_lt (Rat.num_pos.mpr this)
    have hqcast : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hqn
    rw [hqcast]
    have hqdef : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    dsimp only [t₁]
    rw [hqdef]
    field_simp [Nat.cast_ne_zero.mpr q.den_nz]
  -- Pick an irrational multiple of `2π` in `(a, b)` via `q' + √2`.
  obtain ⟨q', hq'a, hq'b⟩ := exists_rat_btwn
    (show a / (2 * Real.pi) - Real.sqrt 2 < b / (2 * Real.pi) - Real.sqrt 2 by
      linarith [div_lt_div_of_pos_right hab hpi])
  let t₂ : ℝ := ((q' : ℝ) + Real.sqrt 2) * (2 * Real.pi)
  have ht₂_mem : t₂ ∈ Set.Ioo a b :=
    ⟨(div_lt_iff₀ hpi).mp (by linarith), (lt_div_iff₀ hpi).mp (by linarith)⟩
  have ht₂_notA : [t₂] ∉ A_rat2pi := by
    rintro ⟨t, heq, _, _, k, hkpos, m, hkm⟩
    have ht : t = t₂ := (List.cons.inj heq).1.symm
    subst ht
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkpos)
    have hmul : (k : ℝ) * ((q' : ℝ) + Real.sqrt 2) = (m : ℝ) := by
      have h1 :
          (k : ℝ) * (((q' : ℝ) + Real.sqrt 2) * (2 * Real.pi)) = (m : ℝ) * (2 * Real.pi) := hkm
      exact mul_right_cancel₀ (ne_of_gt hpi) (by linarith)
    have hsqrt : Real.sqrt 2 = (((m : ℚ) / (k : ℚ) - q' : ℚ) : ℝ) := by
      push_cast
      have h1 : (q' : ℝ) + Real.sqrt 2 = (m : ℝ) / (k : ℝ) :=
        (eq_div_iff hk_ne).mpr (by linarith)
      linarith
    exact irrational_sqrt_two ⟨(m : ℚ) / (k : ℚ) - q', hsqrt.symm⟩
  -- Both `t₁` and `t₂` yield the same `halted` value `halted`, contradiction!
  have h1 : halted = some true := by
    have hacc := (hM [t₁]).1 ht₁_A
    have hcfg := (hCfgT t₁ ht₁_mem).2.2.2.1
    exact hcfg.symm.trans hacc
  have h2 : halted = some false := by
    have hrej := (hM [t₂]).2 ht₂_notA
    have hcfg := (hCfgT t₂ ht₂_mem).2.2.2.1
    exact hcfg.symm.trans hrej
  rw [h1] at h2
  simp at h2

/-- **Theorem 2(c)**: In the full real BSS model with oracle `ℤ`, `P_R^ℤ ⊂ NP_R^ℤ`. -/
theorem theorem2c : PRWithOracle oracleZ ⊂ NPRWithOracle oracleZ :=
  Set.ssubset_iff_subset_ne.mpr
    ⟨PRWithOracle_subset_NPRWithOracle oracleZ, fun heq =>
      A_rat2pi_notMem_PRWithOracle_oracleZ (heq ▸ A_rat2pi_mem_NPRWithOracle_oracleZ)⟩

end Papers.arxiv_2502_00680
