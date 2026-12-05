module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19470.Defs

import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.ClassicalPathMachine
import Papers.arxiv_2504_19470.OraclePathSum

/-!
# Polynomial-Space Simulation of `polyQCPH` with Classical Oracles (Lemma 3.2 Upper Bound)

This module proves `PromisePolyQCPHWithOracle (classicalPhaseOracle O) ⊆ PromisePSPACEWithOracle O`
by combining an iterative alternating DFS over `n^i` proof blocks with the incremental Feynman
path-sum evaluator from `Papers.arxiv_2504_19470.ClassicalPathMachine`.

## Main results

* `Papers.arxiv_2504_19470.PromisePolyQCPHWithOracle_classical_subset_PromisePSPACEWithOracle`
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset

/-! ### Lemma 3.2 (Upper Bound): `polyQCPH^O ⊆ PSPACE^O` -/

/-- State of the alternating-quantifier DFS machine calling `pathEvalStep` at leaves:
either descending/returning with a reversed stack of binary block counters `stack : List ℕ`
(mode `0 = down`, `1 = ret false`, `2 = ret true`) or evaluating a leaf `(stack, pathState)`. -/
private abbrev AltDFSState := (List ℕ) × (Option Bool ⊕ PathEvalState)

private abbrev encAltDFSState : AltDFSState ↪ List Bool :=
  encPair (encList encNat) (encSum (encOption encBool) encPathEvalState)

private def decAltDFSState : Decoder encAltDFSState :=
  Decoder.pair (Decoder.list Decoder.nat)
    (Decoder.sum (Decoder.option Decoder.bool) decPathEvalState)

/-- Recover a natural number `< 2 ^ k` from a `k`-bit function. -/
private def bitsToNat {k : ℕ} (f : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if f i then 2 ^ i.1 else 0

private theorem bitsToNat_lt {k : ℕ} (f : Fin k → Bool) : bitsToNat f < 2 ^ k := by
  induction k with
  | zero => simp [bitsToNat]
  | succ k ih =>
    have hsplit : bitsToNat f =
        bitsToNat (fun i : Fin k => f i.castSucc) +
          if f (Fin.last k) then 2 ^ k else 0 := by
      simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i : Fin k => f i.castSucc)
    rw [hsplit, pow_succ]
    split_ifs <;> omega

private theorem testBit_bitsToNat {k : ℕ} (f : Fin k → Bool) (i : Fin k) :
    (bitsToNat f).testBit i.1 = f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hsplit : bitsToNat f =
        bitsToNat (fun j : Fin k => f j.castSucc) +
          if f (Fin.last k) then 2 ^ k else 0 := by
      simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt := bitsToNat_lt (fun j : Fin k => f j.castSucc)
    rw [hsplit]
    by_cases hi : i.1 < k
    · have hih := ih (fun j : Fin k => f j.castSucc) ⟨i.1, hi⟩
      cases f (Fin.last k)
      · simpa using hih
      · simp only [Nat.testBit_eq_decide_div_mod_eq, ↓reduceIte] at hih ⊢
        have hpow : 2 ^ k = 2 ^ i.1 * 2 ^ (k - i.1) := by
          rw [← pow_add, Nat.add_sub_cancel' hi.le]
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
        have heven : 2 ^ (k - i.1) % 2 = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k - i.1 by omega)
          rw [hd, pow_succ]; omega
        rw [Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
        exact hih
    · have hik : i.1 = k := by omega
      have hilast : i = Fin.last k := Fin.ext hik
      rw [hilast]; simp only [Fin.val_last]
      cases hf : f (Fin.last k)
      · simpa using Nat.testBit_lt_two_pow hlt
      · simp only [Nat.testBit_eq_decide_div_mod_eq, ↓reduceIte]
        rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt]
        rfl

private theorem bitsOfNat_bitsToNat {k : ℕ} (f : Fin k → Bool) :
    bitsOfNat k (bitsToNat f) = List.ofFn f := by
  apply List.ext_getElem (by simp [bitsOfNat_eq_map])
  intro j h1 _
  have hj : j < k := by simpa [bitsOfNat_eq_map] using h1
  simpa [bitsOfNat_eq_map] using testBit_bitsToNat f ⟨j, hj⟩

private def depthStepsFn (L leafSteps : ℕ) : ℕ → ℕ
  | 0 => leafSteps
  | d + 1 => 2 ^ L * (depthStepsFn L leafSteps d + 2) + 1

/-- Convert a reversed stack of `k` binary block counters of width `L` into a witness bitstring. -/
private def witnessOfStack (L : ℕ) (stack : List ℕ) : List Bool :=
  stack.reverse.flatMap (bitsOfNat L)

private theorem length_witnessOfStack (L : ℕ) (stack : List ℕ) :
    (witnessOfStack L stack).length = stack.length * L := by
  induction stack with
  | nil => simp [witnessOfStack]
  | cons c cs ih =>
    simp only [witnessOfStack, List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      List.length_append, length_bitsOfNat, List.length_cons] at ih ⊢
    rw [ih]; ring

private theorem computableInPolyTime_witnessOfStack :
    ComputableInPolyTime (fun p : ℕ × List ℕ => witnessOfStack p.1 p.2)
      (encPair encUnary (encList encNat)) encBits := by
  have h1 := ComputableInPolyTime.fst encUnary (encList encNat)
  have h2 := ComputableInPolyTime.snd encUnary (encList encNat)
  have hrev : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.reverse)
      (encPair encUnary (encList encNat)) (encList encNat) := by fun_prop
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List ℕ => p.2.reverse.map fun c => bitsOfNat p.1 c)
      (encPair encUnary (encList encNat)) (encList encBits) :=
    ComputableInPolyTime.mapWith computableInPolyTime_bitsOfNat h1 hrev
  have hjoin : ComputableInPolyTime (fun l : List (List Bool) => l.flatten)
      (encList encBits) encBits := by
    have ha := (bits_encList_polyTime encBool).1
    have hb := ComputableInPolyTime.map ha
    have hc := ComputableInPolyTime.flatten encBool
    have hd := (bits_encList_polyTime encBool).2
    exact (hd.comp (hc.comp hb)).of_enc_eq fun _ => by simp
  exact (hjoin.comp hmap).of_enc_eq fun p => by simp [witnessOfStack, List.flatMap_def]

/-- **Lemma 3.2 (`polyQCPH^O ⊆ PSPACE^O`)**: Every promise problem in `polyQCPH^O` (for classical
oracle `O`) is decided by a classical polynomial-space oracle machine. -/
theorem PromisePolyQCPHWithOracle_classical_subset_PromisePSPACEWithOracle (O : ClassicalOracle) :
    PromisePolyQCPHWithOracle (classicalPhaseOracle O) ⊆ PromisePSPACEWithOracle O := by
  intro L hL
  rw [mem_PromisePolyQCPHWithOracle_iff] at hL
  obtain ⟨i, p, V, hwLen, hyes, hno⟩ := hL
  let kfn (n : ℕ) : ℕ := n ^ i
  let Lfn (n : ℕ) : ℕ := p.eval n
  let rgs (n : ℕ) : List RealOracleGateCode := realifyOracleCodes (V.width n) (V.gates n)
  let h (n : ℕ) : ℕ := realOracleHadamardCount (rgs n)
  let maxPosBits (n : ℕ) : ℕ := 2 * h n + 2
  let space (n : ℕ) : ℕ :=
    8 * (kfn n * (Lfn n + 3) +
      pathEvalSpaceBound (V.width n + 1) (rgs n).length (h n) (maxPosBits n) +
      V.width n + (rgs n).length + 16)
  have hk_pt : ComputableInPolyTime kfn encUnary encUnary :=
    (ComputableInPolyTime.unary_eval (Polynomial.X ^ i)).of_enc_eq fun n => by simp [kfn]
  have hL_pt : ComputableInPolyTime Lfn encUnary encUnary :=
    ComputableInPolyTime.unary_eval p
  have hrgs_pt : ComputableInPolyTime rgs encUnary (encList RealOracleGateCode.enc) :=
    computableInPolyTime_realifyOracleCodes
      V.computableInPolyTime_width V.computableInPolyTime_gates
  have hh_pt : ComputableInPolyTime h encUnary encUnary :=
    computableInPolyTime_realOracleHadamardCount hrgs_pt
  have hlen_rgs_pt : ComputableInPolyTime (fun n => (rgs n).length) encUnary encUnary := by
    fun_prop
  have hspace_pt : ComputableInPolyTime space encUnary encUnary := by
    have hw := V.computableInPolyTime_width
    have hadd {f g : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary) :
        ComputableInPolyTime (fun n => f n + g n) encUnary encUnary :=
      ComputableInPolyTime.unary_add.comp (hf.prod hg)
    have hmul {f g : ℕ → ℕ} (hf : ComputableInPolyTime f encUnary encUnary)
        (hg : ComputableInPolyTime g encUnary encUnary) :
        ComputableInPolyTime (fun n => f n * g n) encUnary encUnary :=
      ComputableInPolyTime.unary_mul.comp (hf.prod hg)
    have hc (k : ℕ) : ComputableInPolyTime (fun _ : ℕ => k) encUnary encUnary :=
      ComputableInPolyTime.const k
    have hmp := hadd (hmul (hc 2) hh_pt) (hc 2)
    have hpe : ComputableInPolyTime
        (fun n => pathEvalSpaceBound (V.width n + 1) (rgs n).length (h n) (maxPosBits n))
        encUnary encUnary := by
      simp only [pathEvalSpaceBound_eq]
      exact hmul (hc 64) (hadd (hadd (hadd (hadd (hadd hw (hc 1)) hlen_rgs_pt) hh_pt)
        hmp) (hc 8)) |>.of_enc_eq fun _ => by simp [maxPosBits, add_assoc]
    have hkl := hmul hk_pt (hadd hL_pt (hc 3))
    exact hmul (hc 8) (hadd (hadd (hadd (hadd hkl hpe) hw) hlen_rgs_pt) (hc 16))
  have hpolySpace : ∃ P : Polynomial ℕ, ∀ n, space n ≤ P.eval n := by
    obtain ⟨c, d, hcd⟩ := hspace_pt.polyBounded_length.exists_le
    obtain ⟨P, hP⟩ := poly_bound_of_c_d c d
    refine ⟨P, fun n => ?_⟩
    have h1 := hcd n
    simp only [encUnary_apply, List.length_replicate] at h1
    exact h1.trans (hP n)
  let initRegOf (x : List Bool) (stack : List ℕ) : List Bool :=
    List.ofFn (inputState (V.width x.length + 1) (x ++ witnessOfStack (Lfn x.length) stack))
  let initSt (_ : List Bool) : AltDFSState := ([], Sum.inl none)
  have hinit_pt : ComputableInPolyTime initSt encBits encAltDFSState :=
    ComputableInPolyTime.const _
  have hinit_len : ∀ x, (encAltDFSState (initSt x)).length ≤ space x.length := fun x => by
    simp only [encAltDFSState, initSt, length_encPair, encList_nil, encSum_inl, encOption_none,
      List.length_nil, List.length_cons]
    dsimp only [space]; omega
  let rawStep (q : List Bool × AltDFSState) : StructuredAction AltDFSState :=
    let x := q.1
    let n := x.length
    let stack := q.2.1
    match q.2.2 with
    | Sum.inl none =>
      if stack.length < kfn n then
        .next (0 :: stack, Sum.inl none)
      else
        .next (stack, Sum.inr (initPathEvalState (initRegOf x stack) (h n) 0 0))
    | Sum.inl (some res) =>
      match stack with
      | [] => .halt res
      | cur :: rest =>
        let isEx := decide (rest.length % 2 = 0)
        if isEx == res then
          .next (rest, Sum.inl (some res))
        else if cur + 1 < 2 ^ Lfn n then
          .next ((cur + 1) :: rest, Sum.inl none)
        else
          .next (rest, Sum.inl (some (!isEx)))
    | Sum.inr pst =>
      match pathEvalStep (rgs n) (initRegOf x stack) (h n) pst with
      | .cont pst' => .next (stack, Sum.inr pst')
      | .query qbits s0 s1 => .query qbits (stack, Sum.inr s0) (stack, Sum.inr s1)
      | .done pos neg =>
        .next (stack, Sum.inl (some (decide (2 ^ h n + 2 * neg < 2 * pos))))
  have hstep_pt : ComputableInPolyTime (fun q => (rawStep q).toRaw encAltDFSState)
      (encPair encBits encAltDFSState) encOracleSpaceAction := by
    let InTy := List Bool × AltDFSState
    let encIn := encPair encBits encAltDFSState
    have hx := ComputableInPolyTime.fst encBits encAltDFSState
    have hst := ComputableInPolyTime.snd encBits encAltDFSState
    have hstack := hst.fst'
    have hlen_x : ComputableInPolyTime (fun q : InTy => q.1.length) encIn encUnary :=
      ComputableInPolyTime.length_bits.comp hx
    have hconv_s : ComputableInPolyTime (fun s : AltDFSState => encAltDFSState s)
        encAltDFSState encBits := ComputableInPolyTime.of_eq fun _ => rfl
    have hinitReg_fn : ComputableInPolyTime
        (fun p : List Bool × List ℕ => initRegOf p.1 p.2)
        (encPair encBits (encList encNat)) encBits := by
      have hp1 := ComputableInPolyTime.fst encBits (encList encNat)
      have hp2 := ComputableInPolyTime.snd encBits (encList encNat)
      have hlen1 := ComputableInPolyTime.length_bits.comp hp1
      have hw : ComputableInPolyTime (fun p : List Bool × List ℕ =>
          p.1 ++ witnessOfStack (Lfn p.1.length) p.2)
          (encPair encBits (encList encNat)) encBits :=
        ComputableInPolyTime.bitsAppend hp1
          (computableInPolyTime_witnessOfStack.comp ((hL_pt.comp hlen1).prod hp2))
      exact computableInPolyTime_inputBits
        (ComputableInPolyTime.unary_add.comp
          ((V.computableInPolyTime_width.comp hlen1).prod (ComputableInPolyTime.const 1)))
        hw
    -- Left branch (`Sum.inl opt`): `none` vs `some res`
    have hleft : ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × Option Bool =>
          (match q.2 with
          | none =>
            if q.1.2.length < kfn q.1.1.length then
              StructuredAction.next (0 :: q.1.2, Sum.inl none)
            else
              StructuredAction.next (q.1.2,
                Sum.inr (initPathEvalState (initRegOf q.1.1 q.1.2) (h q.1.1.length) 0 0))
          | some res =>
            match q.1.2 with
            | [] => StructuredAction.halt res
            | cur :: rest =>
              let isEx := decide (rest.length % 2 = 0)
              if isEx == res then
                StructuredAction.next (rest, Sum.inl (some res))
              else if cur + 1 < 2 ^ Lfn q.1.1.length then
                StructuredAction.next ((cur + 1) :: rest, Sum.inl none)
              else
                StructuredAction.next (rest, Sum.inl (some (!isEx)))).toRaw encAltDFSState)
        (encPair (encPair encBits (encList encNat)) (encOption encBool)) encOracleSpaceAction := by
      let encP := encPair encBits (encList encNat)
      have hp := ComputableInPolyTime.fst encP (encOption encBool)
      have hopt := ComputableInPolyTime.snd encP (encOption encBool)
      have hnone : ComputableInPolyTime
          (fun q : (List Bool × List ℕ) × Option Bool =>
            if q.1.2.length < kfn q.1.1.length then
              OracleSpaceAction.next (encAltDFSState (0 :: q.1.2, Sum.inl none))
            else
              OracleSpaceAction.next (encAltDFSState (q.1.2,
                Sum.inr (initPathEvalState (initRegOf q.1.1 q.1.2) (h q.1.1.length) 0 0))))
          (encPair encP (encOption encBool)) encOracleSpaceAction := by
        have hlen1 := ComputableInPolyTime.length_bits.comp hp.fst'
        have hstk_len : ComputableInPolyTime
            (fun q : (List Bool × List ℕ) × Option Bool => q.1.2.length)
            (encPair encP (encOption encBool)) encUnary := by fun_prop
        have hcond : ComputableInPolyTime
            (fun q : (List Bool × List ℕ) × Option Bool =>
              decide (q.1.2.length < kfn q.1.1.length))
            (encPair encP (encOption encBool)) encBool :=
          ComputableInPolyTime.unary_lt.comp (hstk_len.prod (hk_pt.comp hlen1))
        have hpush : ComputableInPolyTime
            (fun q : (List Bool × List ℕ) × Option Bool =>
              ((0 :: q.1.2, Sum.inl none) : AltDFSState))
            (encPair encP (encOption encBool)) encAltDFSState :=
          ((ComputableInPolyTime.cons encNat).comp
            ((ComputableInPolyTime.const 0).prod hp.snd')).prod (ComputableInPolyTime.const _)
        have hbits0 := computableInPolyTime_bitsOfNat.comp
          ((hh_pt.comp hlen1).prod (ComputableInPolyTime.const 0))
        have hleaf : ComputableInPolyTime
            (fun q : (List Bool × List ℕ) × Option Bool =>
              ((q.1.2, Sum.inr (initPathEvalState (initRegOf q.1.1 q.1.2)
                (h q.1.1.length) 0 0)) : AltDFSState))
            (encPair encP (encOption encBool)) encAltDFSState :=
          hp.snd'.prod
            ((ComputableInPolyTime.sumInr (encOption encBool) encPathEvalState).comp
              ((ComputableInPolyTime.const (0, 0)).prod
                ((ComputableInPolyTime.const (false, 0)).prod
                  (((hinitReg_fn.comp hp).prod
                      (hbits0.prod (ComputableInPolyTime.const false))).prod
                    ((ComputableInPolyTime.const ([], false)).prod
                      (ComputableInPolyTime.const (0, 0)))))))
        exact (hcond.ite'
          (computableInPolyTime_oracleSpaceAction_next (hconv_s.comp hpush))
          (computableInPolyTime_oracleSpaceAction_next (hconv_s.comp hleaf))).of_enc_eq fun _ => by
            simp
      have hsome : ComputableInPolyTime
          (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
            match q.1.1.2 with
            | [] => OracleSpaceAction.halt q.2
            | cur :: rest =>
              let isEx := decide (rest.length % 2 = 0)
              if isEx == q.2 then
                OracleSpaceAction.next (encAltDFSState (rest, Sum.inl (some q.2)))
              else if cur + 1 < 2 ^ Lfn q.1.1.1.length then
                OracleSpaceAction.next (encAltDFSState ((cur + 1) :: rest, Sum.inl none))
              else
                OracleSpaceAction.next (encAltDFSState (rest, Sum.inl (some (!isEx)))))
          (encPair (encPair encP (encOption encBool)) encBool) encOracleSpaceAction := by
        let encQ := encPair (encPair encP (encOption encBool)) encBool
        have hq1 := ComputableInPolyTime.fst (encPair encP (encOption encBool)) encBool
        have hres := ComputableInPolyTime.snd (encPair encP (encOption encBool)) encBool
        have hstk := hq1.fst'.snd'
        have hempty : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool => q.1.1.2.isEmpty)
            encQ encBool := (ComputableInPolyTime.listIsEmpty' encNat).comp hstk
        have hcur : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool => q.1.1.2.headD 0)
            encQ encNat :=
          (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hstk
        have hrest : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool => q.1.1.2.tail)
            encQ (encList encNat) := (ComputableInPolyTime.listTail encNat).comp hstk
        have hrestLen : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool => q.1.1.2.tail.length)
            encQ encUnary := by fun_prop
        -- `n % 2 = 0` is `!(to_binary n).testBit 0`!
        have hisEx : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
              decide (q.1.1.2.tail.length % 2 = 0)) encQ encBool := by
          have hbit0 : ComputableInPolyTime
              (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
                !q.1.1.2.tail.length.testBit 0) encQ encBool :=
            ComputableInPolyTime.bool_not.comp
              (ComputableInPolyTime.binary_testBit
                (ComputableInPolyTime.unary_to_binary.comp hrestLen)
                (ComputableInPolyTime.const 0))
          exact hbit0.of_enc_eq fun q => by
            rw [Nat.testBit_zero]; cases hmod : q.1.1.2.tail.length % 2 with
            | zero => simp
            | succ r =>
              have : r = 0 := by omega
              subst this; simp
        have hsc : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
              decide (q.1.1.2.tail.length % 2 = 0) == q.2) encQ encBool := by fun_prop
        have hcurp := ComputableInPolyTime.binary_add' hcur (ComputableInPolyTime.const 1)
        have hpowL := ComputableInPolyTime.binary_two_pow.comp
          (hL_pt.comp (ComputableInPolyTime.length_bits.comp hq1.fst'.fst'))
        have hltL := ComputableInPolyTime.binary_lt' hcurp hpowL
        have hsomeRes : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool => some q.2)
            encQ (encOption encBool) := by fun_prop
        have hst_sc : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
              ((q.1.1.2.tail, Sum.inl (some q.2)) : AltDFSState)) encQ encAltDFSState :=
          hrest.prod ((ComputableInPolyTime.sumInl (encOption encBool) encPathEvalState).comp
            hsomeRes)
        have hst_nxt : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
              (((q.1.1.2.headD 0 + 1) :: q.1.1.2.tail, Sum.inl none) : AltDFSState))
            encQ encAltDFSState :=
          ((ComputableInPolyTime.cons encNat).comp (hcurp.prod hrest)).prod
            (ComputableInPolyTime.const _)
        have hsomeExh : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
              some (!decide (q.1.1.2.tail.length % 2 = 0))) encQ (encOption encBool) := by fun_prop
        have hst_exh : ComputableInPolyTime
            (fun q : ((List Bool × List ℕ) × Option Bool) × Bool =>
              ((q.1.1.2.tail, Sum.inl (some (!decide (q.1.1.2.tail.length % 2 = 0)))) :
                AltDFSState)) encQ encAltDFSState :=
          hrest.prod ((ComputableInPolyTime.sumInl (encOption encBool) encPathEvalState).comp
            hsomeExh)
        have hnonempty := hsc.ite'
          (computableInPolyTime_oracleSpaceAction_next (hconv_s.comp hst_sc))
          (hltL.ite' (computableInPolyTime_oracleSpaceAction_next (hconv_s.comp hst_nxt))
            (computableInPolyTime_oracleSpaceAction_next (hconv_s.comp hst_exh)))
        exact (hempty.ite' (computableInPolyTime_oracleSpaceAction_halt hres) hnonempty).of_enc_eq
          fun q => by
            rcases q with ⟨⟨⟨x, _ | ⟨cur, rest⟩⟩, o⟩, res⟩
            · simp only [List.isEmpty_nil, ↓reduceIte]
            · dsimp only [Function.comp_def]
              simp only [List.isEmpty_cons, List.headD_cons, List.tail_cons,
                Bool.false_eq_true, ↓reduceIte]
              congr 1
              by_cases hpar : rest.length % 2 = 0 <;> cases res <;>
                by_cases hlt : cur + 1 < 2 ^ Lfn x.length <;> simp [hpar, hlt]
      have helim := ComputableInPolyTime.optionElimWithInput
        (body := fun (p : (List Bool × List ℕ) × Option Bool) (res : Bool) =>
          match p.1.2 with
          | [] => OracleSpaceAction.halt res
          | cur :: rest =>
            let isEx := decide (rest.length % 2 = 0)
            if isEx == res then
              OracleSpaceAction.next (encAltDFSState (rest, Sum.inl (some res)))
            else if cur + 1 < 2 ^ Lfn p.1.1.length then
              OracleSpaceAction.next (encAltDFSState ((cur + 1) :: rest, Sum.inl none))
            else
              OracleSpaceAction.next (encAltDFSState (rest, Sum.inl (some (!isEx)))))
        hopt hnone hsome
      exact helim.of_enc_eq fun q => by
        cases q.2 with
        | none =>
          dsimp only [Option.elim_none]
          split_ifs <;> rfl
        | some res =>
          dsimp only [Option.elim_some]
          cases q.1.2 with
          | nil => rfl
          | cons cur rest =>
            dsimp only
            split_ifs <;> rfl
    -- Right branch (`Sum.inr pst`)
    have hright : ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × PathEvalState =>
          (match pathEvalStep (rgs q.1.1.length) (initRegOf q.1.1 q.1.2) (h q.1.1.length) q.2 with
          | .cont pst' => StructuredAction.next (q.1.2, Sum.inr pst')
          | .query qbits s0 s1 =>
            StructuredAction.query qbits (q.1.2, Sum.inr s0) (q.1.2, Sum.inr s1)
          | .done pos neg =>
            StructuredAction.next (q.1.2,
              Sum.inl (some (decide (2 ^ h q.1.1.length + 2 * neg < 2 * pos))))).toRaw
            encAltDFSState)
        (encPair (encPair encBits (encList encNat)) encPathEvalState) encOracleSpaceAction := by
      let encP := encPair encBits (encList encNat)
      let encR := encPair encP encPathEvalState
      have hp := ComputableInPolyTime.fst encP encPathEvalState
      have hpst := ComputableInPolyTime.snd encP encPathEvalState
      have hlen1 := ComputableInPolyTime.length_bits.comp hp.fst'
      have hres := computableInPolyTime_pathEvalStep.comp
        ((((hrgs_pt.comp hlen1).prod (hinitReg_fn.comp hp)).prod (hh_pt.comp hlen1)).prod hpst)
      have hcont := computableInPolyTime_oracleSpaceAction_next
        (hconv_s.comp (((ComputableInPolyTime.fst encR encPathEvalState).fst'.snd').prod
          ((ComputableInPolyTime.sumInr (encOption encBool) encPathEvalState).comp
            (ComputableInPolyTime.snd encR encPathEvalState))))
      let encQ := encPair encBits (encPair encPathEvalState encPathEvalState)
      have hqry := computableInPolyTime_oracleSpaceAction_query
        (ComputableInPolyTime.snd encR encQ).fst'
        (hconv_s.comp (((ComputableInPolyTime.fst encR encQ).fst'.snd').prod
          ((ComputableInPolyTime.sumInr (encOption encBool) encPathEvalState).comp
            (ComputableInPolyTime.snd encR encQ).snd'.fst')))
        (hconv_s.comp (((ComputableInPolyTime.fst encR encQ).fst'.snd').prod
          ((ComputableInPolyTime.sumInr (encOption encBool) encPathEvalState).comp
            (ComputableInPolyTime.snd encR encQ).snd'.snd')))
      have hdone : ComputableInPolyTime
          (fun q : ((List Bool × List ℕ) × PathEvalState) × (ℕ × ℕ) =>
            OracleSpaceAction.next (encAltDFSState (q.1.1.2,
              Sum.inl (some (decide (2 ^ h q.1.1.1.length + 2 * q.2.2 < 2 * q.2.1))))))
          (encPair encR (encPair encNat encNat)) encOracleSpaceAction := by
        have ha := ComputableInPolyTime.fst encR (encPair encNat encNat)
        have hb := ComputableInPolyTime.snd encR (encPair encNat encNat)
        have hpow := ComputableInPolyTime.binary_two_pow.comp (hh_pt.comp (hlen1.comp ha))
        have h2n := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb.snd'
        have h2p := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb.fst'
        have hdec := ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.binary_add' hpow h2n) h2p
        have hsomeDec : ComputableInPolyTime
            (fun p : ((List Bool × List ℕ) × PathEvalState) × (ℕ × ℕ) =>
              some (decide (2 ^ h p.1.1.1.length + 2 * p.2.2 < 2 * p.2.1)))
            (encPair encR (encPair encNat encNat)) (encOption encBool) :=
          (by fun_prop : ComputableInPolyTime Option.some encBool (encOption encBool)).comp hdec
        exact computableInPolyTime_oracleSpaceAction_next
          (hconv_s.comp (ha.fst'.snd'.prod
            ((ComputableInPolyTime.sumInl (encOption encBool) encPathEvalState).comp hsomeDec)))
      have hsub := ComputableInPolyTime.sumElimSnd (ea := encQ) (eb := encPair encNat encNat)
        (eg := encR) (ed := encOracleSpaceAction)
        (left := fun p q => OracleSpaceAction.query q.1
          (encAltDFSState (p.1.2, Sum.inr q.2.1)) (encAltDFSState (p.1.2, Sum.inr q.2.2)))
        (right := fun p pn => OracleSpaceAction.next (encAltDFSState (p.1.2,
          Sum.inl (some (decide (2 ^ h p.1.1.length + 2 * pn.2 < 2 * pn.1))))))
        hqry hdone
      have hall := ComputableInPolyTime.sumElimSnd (ea := encPathEvalState)
        (eb := encSum encQ (encPair encNat encNat)) (eg := encR) (ed := encOracleSpaceAction)
        (left := fun p pst' => OracleSpaceAction.next (encAltDFSState (p.1.2, Sum.inr pst')))
        (right := fun p s => s.elim
          (fun q => OracleSpaceAction.query q.1
            (encAltDFSState (p.1.2, Sum.inr q.2.1)) (encAltDFSState (p.1.2, Sum.inr q.2.2)))
          (fun pn => OracleSpaceAction.next (encAltDFSState (p.1.2,
            Sum.inl (some (decide (2 ^ h p.1.1.length + 2 * pn.2 < 2 * pn.1)))))))
        hcont hsub
      have hpair_in : ComputableInPolyTime
          (fun q : (List Bool × List ℕ) × PathEvalState =>
            (q, match pathEvalStep (rgs q.1.1.length) (initRegOf q.1.1 q.1.2)
                (h q.1.1.length) q.2 with
              | .cont pst' => Sum.inl pst'
              | .query qbits s0 s1 => Sum.inr (Sum.inl (qbits, s0, s1))
              | .done pos neg => Sum.inr (Sum.inr (pos, neg))))
          encR (encPair encR (encSum encPathEvalState (encSum encQ (encPair encNat encNat)))) :=
        (ComputableInPolyTime.id' (encIn := encR)).prod
          (hres.of_enc_eq fun q => by
            dsimp only [Function.comp_def]
            cases pathEvalStep (rgs q.1.1.length) (initRegOf q.1.1 q.1.2)
              (h q.1.1.length) q.2 <;> simp [
                encOfEquiv_apply, encQ])
      refine (hall.comp hpair_in).of_enc_eq fun q => ?_
      dsimp only [Function.comp_def]
      cases pathEvalStep (rgs q.1.1.length) (initRegOf q.1.1 q.1.2)
        (h q.1.1.length) q.2 <;> rfl
    have hsum := ComputableInPolyTime.sumElimSnd (ea := encOption encBool) (eb := encPathEvalState)
      (eg := encPair encBits (encList encNat)) (ed := encOracleSpaceAction)
      (left := fun p opt => (match opt with
        | none =>
          if p.2.length < kfn p.1.length then StructuredAction.next (0 :: p.2, Sum.inl none)
          else StructuredAction.next (p.2,
            Sum.inr (initPathEvalState (initRegOf p.1 p.2) (h p.1.length) 0 0))
        | some res =>
          match p.2 with
          | [] => StructuredAction.halt res
          | cur :: rest =>
            let isEx := decide (rest.length % 2 = 0)
            if isEx == res then StructuredAction.next (rest, Sum.inl (some res))
            else if cur + 1 < 2 ^ Lfn p.1.length then
              StructuredAction.next ((cur + 1) :: rest, Sum.inl none)
            else StructuredAction.next (rest, Sum.inl (some (!isEx)))).toRaw encAltDFSState)
      (right := fun p pst =>
        (match pathEvalStep (rgs p.1.length) (initRegOf p.1 p.2) (h p.1.length) pst with
        | .cont pst' => StructuredAction.next (p.2, Sum.inr pst')
        | .query qbits s0 s1 =>
          StructuredAction.query qbits (p.2, Sum.inr s0) (p.2, Sum.inr s1)
        | .done pos neg =>
          StructuredAction.next (p.2,
            Sum.inl (some (decide (2 ^ h p.1.length + 2 * neg < 2 * pos))))).toRaw encAltDFSState)
      hleft hright
    have hreassoc : ComputableInPolyTime
        (fun q : InTy => ((q.1, q.2.1), q.2.2)) encIn
        (encPair (encPair encBits (encList encNat))
          (encSum (encOption encBool) encPathEvalState)) :=
      (hx.prod hstack).prod hst.snd'
    refine (hsum.comp hreassoc).of_enc_eq fun q => ?_
    dsimp only [Function.comp_def, rawStep]
    rcases q.2.2 with (_ | _) | _ <;> rfl
  let M := mkStructuredOracleSpaceMachine encAltDFSState decAltDFSState space hspace_pt hpolySpace
    initSt hinit_pt hinit_len rawStep hstep_pt
  -- Correctness of `M` on any input `x`: `M.run O x = some b` where `b` evaluates the alternating
  -- quantifier formula with leaf predicate `1/2 < classicalAcceptProb`.
  have hM_spec : ∀ x : List Bool, ∃ b : Bool,
      M.run O x = some b ∧
      (b = true ↔ Alternation true (List.replicate (kfn x.length) (Lfn x.length))
        (fun w => (1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x w)) := by
    intro x
    let n := x.length
    have hq_b : ∀ g ∈ rgs n, match g with
        | .oracle _ targets => targets.length ≤ V.width n
        | _ => True := realifyOracleCodes_query_le (V.wellFormed n)
    have hstack_len_bound {stack : List ℕ} (hlen : stack.length ≤ kfn n)
        (hmem : ∀ c ∈ stack, c < 2 ^ Lfn n) :
        (encList encNat stack).length ≤ kfn n * (2 * Lfn n + 1) := by
      have h1 := length_encList_le encNat stack fun c hc =>
        length_encNat_le_of_lt_two_pow (hmem c hc)
      exact h1.trans (Nat.mul_le_mul_right _ hlen)
    have hstack_mul : kfn n * (2 * Lfn n + 1) ≤ 2 * (kfn n * (Lfn n + 3)) := by
      calc kfn n * (2 * Lfn n + 1)
          ≤ kfn n * (2 * (Lfn n + 3)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (kfn n * (Lfn n + 3)) := by ring
    let leafSteps := 2 ^ (2 * h n) * (2 * (rgs n).length + 2) + 2
    -- Leaf evaluation: from `(stack, Sum.inl none)` with `stack.length = kfn n`, reaches
    -- `(stack, Sum.inl (some b))` in `leafSteps` steps, with `b = true ↔ 1/2 < acceptProb`.
    have hleaf_eval (stack : List ℕ) (hlen : stack.length = kfn n)
        (hmem : ∀ c ∈ stack, c < 2 ^ Lfn n) :
        let w := witnessOfStack (Lfn n) stack
        let b := decide ((1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x w)
        ∀ (k : ℕ) (ans : Bool),
          M.runSteps O x k (encAltDFSState (stack, Sum.inl (some b))) = some ans →
          M.runSteps O x (leafSteps + k) (encAltDFSState (stack, Sum.inl none)) = some ans := by
      intro w b k ans hcont
      obtain ⟨posF, negF, hexec, hdiff, hcard⟩ :=
        execPathEval_full_spec O (rgs n) (initRegOf x stack) (h n) rfl 0 0
      have hsb := hstack_len_bound hlen.le hmem
      have hrl : (initRegOf x stack).length = V.width n + 1 := by simp [initRegOf, n]
      have hstart_bound : (encAltDFSState (stack,
          Sum.inr (initPathEvalState (initRegOf x stack) (h n) 0 0))).length ≤ space n := by
        have hle := length_encPathEvalState_le
          (st := initPathEvalState (initRegOf x stack) (h n) 0 0)
          (regLen := V.width n + 1) (gsLen := (rgs n).length)
          (h := h n) (maxPosBits := maxPosBits n)
          (by positivity) (by positivity) (Nat.zero_le _) (by simp [initPathEvalState_eq, hrl])
          (by simp [initPathEvalState_eq, length_bitsOfNat]) (by simp [initPathEvalState_eq])
          (length_encNat_le_of_lt_two_pow (by positivity))
          (length_encNat_le_of_lt_two_pow (by positivity))
        rw [show encAltDFSState (stack, Sum.inr (initPathEvalState (initRegOf x stack) (h n) 0 0)) =
            encPair (encList encNat) (encSum (encOption encBool) encPathEvalState)
              (stack, Sum.inr (initPathEvalState (initRegOf x stack) (h n) 0 0)) from rfl,
          length_encPair, encSum_inr, List.length_cons]
        dsimp only [space]; nlinarith
      have hM0 := mkStructured_step_eq encAltDFSState decAltDFSState space hspace_pt hpolySpace
        initSt hinit_pt hinit_len rawStep hstep_pt x (stack, Sum.inl none) (by
          dsimp only [rawStep]
          have hnotlt : ¬(stack.length < kfn x.length) := by simp [n, hlen]
          simp only [hnotlt, ↓reduceIte, StructuredAction.toRaw_next]
          exact hstart_bound)
      have hb_eq : decide (2 ^ h n + 2 * negF < 2 * posF) = b := by
        have hlen_xw : (x ++ w).length ≤ V.width n := by
          rw [List.length_append, length_witnessOfStack, hlen, ← hwLen n]
          exact V.add_witnessLength_le n
        have hprob := oracleAcceptProb_eq_realOracleAcceptGap (V.width_pos n) O (V.wellFormed n)
          hlen_xw
        have hacc : V.classicalAcceptProb (classicalPhaseOracle O) x w =
            ((posF : ℝ) - (negF : ℝ)) / (2 ^ h n : ℝ) := by
          rw [UniformUnitaryOracleVerifierFamily.classicalAcceptProb_eq, hprob]
          have hdiff' : (realOracleAcceptGap O (rgs n) (initRegOf x stack) : ℝ) =
              (posF : ℝ) - (negF : ℝ) := by
            have : (realOracleAcceptGap O (rgs n) (initRegOf x stack) : ℤ) =
                (posF : ℤ) - (negF : ℤ) := by linarith
            exact_mod_cast this
          simpa [rgs, h, initRegOf, n, w] using
            congrArg (fun z : ℝ => z / (2 ^ h n : ℝ)) hdiff'
        dsimp only [b]; rw [hacc]
        have hpos2 : (0 : ℝ) < (2 ^ h n : ℝ) := by positivity
        congr 1; apply propext; constructor
        · intro hlt
          have hR : (2 ^ h n : ℝ) + 2 * (negF : ℝ) < 2 * (posF : ℝ) := by exact_mod_cast hlt
          rw [div_lt_div_iff₀ two_pos hpos2]; linarith
        · intro hlt
          rw [div_lt_div_iff₀ two_pos hpos2] at hlt
          have hR : (2 ^ h n : ℝ) + 2 * (negF : ℝ) < 2 * (posF : ℝ) := by linarith
          exact_mod_cast hR
      -- Step through `execPathEval` inside `Sum.inr`
      have hmono_leaf : ∀ (t' : ℕ) (st' : PathEvalState),
          execPathEval O (rgs n) (initRegOf x stack) (h n) t' st' = Sum.inr (posF, negF) →
          st'.2.2.2.2.1 ≤ posF ∧ st'.2.2.2.2.2 ≤ negF := by
        intro t'
        induction t' with
        | zero => intro _ hc; simp [execPathEval_zero] at hc
        | succ t' ih =>
          intro st' hrun
          simp only [execPathEval_succ] at hrun
          by_cases hlt : st'.2.1.2 < (rgs n).length
          · simp only [pathEvalStep_eq, hlt, ↓reduceIte] at hrun
            cases hget : (rgs n).getD st'.2.1.2 (.gate (false, 0, [])) with
            | gate gc =>
              rw [hget] at hrun; dsimp only at hrun
              have h' := ih _ hrun; exact h'
            | oracle ctrl targets =>
              rw [hget] at hrun; dsimp only at hrun
              by_cases hact : (ctrl.elim true fun c => st'.2.2.1.1.getD c false) = true
              · rw [ite_eq_left hact] at hrun
                dsimp only at hrun
                split_ifs at hrun <;> (have h' := ih _ hrun; exact h')
              · rw [ite_eq_right hact] at hrun
                dsimp only at hrun
                have h' := ih _ hrun; exact h'
          · simp only [pathEvalStep_eq, hlt, ↓reduceIte] at hrun
            by_cases hph : (!st'.2.1.1) = true
            · rw [ite_eq_left hph] at hrun
              dsimp only at hrun
              have h' := ih _ hrun; exact h'
            · rw [ite_eq_right hph] at hrun
              by_cases h2 : st'.1.2 + 1 < 2 ^ h n
              · rw [ite_eq_left h2] at hrun
                dsimp only at hrun
                have := ih _ hrun; dsimp only at this; split_ifs at this <;> omega
              · rw [ite_eq_right h2] at hrun
                by_cases h1 : st'.1.1 + 1 < 2 ^ h n
                · rw [ite_eq_left h1] at hrun
                  dsimp only at hrun
                  have := ih _ hrun; dsimp only at this; split_ifs at this <;> omega
                · rw [ite_eq_right h1] at hrun
                  dsimp only at hrun
                  obtain ⟨rfl, rfl⟩ := Sum.inr.inj hrun; split_ifs <;> omega
      have hrun_leaf : ∀ (t : ℕ) (st : PathEvalState),
          PathEvalInv (rgs n) (initRegOf x stack).length (h n) (maxPosBits n) (V.width n) st →
          execPathEval O (rgs n) (initRegOf x stack) (h n) t st = Sum.inr (posF, negF) →
          M.runSteps O x (t + 1 + k) (encAltDFSState (stack, Sum.inr st)) = some ans := by
        intro t
        induction t with
        | zero => intro _ _ hc; simp [execPathEval_zero] at hc
        | succ t ih =>
          intro st hinv hrun
          have hcur := hmono_leaf (t + 1) st hrun
          have hp_lt : posF + 1 < 2 ^ maxPosBits n := by
            dsimp only [maxPosBits]; rw [pow_add]
            have : 1 ≤ 2 ^ (2 * h n) := Nat.one_le_two_pow
            nlinarith
          have hn_lt : negF + 1 < 2 ^ maxPosBits n := by
            dsimp only [maxPosBits]; rw [pow_add]
            have : 1 ≤ 2 ^ (2 * h n) := Nat.one_le_two_pow
            nlinarith
          have hpres := pathEvalStep_preserves_inv hq_b hinv (by omega) (by omega)
          have hbound : match (rawStep (x, (stack, Sum.inr st))).toRaw encAltDFSState with
              | .next m => m.length ≤ space n
              | .query q m0 m1 =>
                q.length ≤ space n ∧ m0.length ≤ space n ∧ m1.length ≤ space n
              | .halt _ => True := by
            dsimp only [rawStep]
            cases hstep : pathEvalStep (rgs n) (initRegOf x stack) (h n) st with
            | cont st' =>
              rw [hstep] at hpres
              rcases hpres.1 with ⟨c1, c2, pc, rl, pi, sr, pl, nl⟩
              have hle := length_encPathEvalState_le c1 c2 pc (rl.trans hrl).le pi
                (sr.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                  (fun hsr => (hsr.trans hrl).le))
                pl nl
              have hmul : kfn n * (2 * Lfn n + 1) ≤ 2 * (kfn n * (Lfn n + 3)) := by
                have : 2 * Lfn n + 1 ≤ 2 * (Lfn n + 3) := by omega
                calc kfn n * (2 * Lfn n + 1) ≤ kfn n * (2 * (Lfn n + 3)) :=
                      Nat.mul_le_mul_left _ this
                  _ = 2 * (kfn n * (Lfn n + 3)) := by ring
              simp only [StructuredAction.toRaw_next]
              rw [show encAltDFSState (stack, Sum.inr st') =
                  encPair (encList encNat) (encSum (encOption encBool) encPathEvalState)
                    (stack, Sum.inr st') from rfl,
                length_encPair, encSum_inr, List.length_cons]
              dsimp only [space]; omega
            | query q s0 s1 =>
              rw [hstep] at hpres
              rcases hpres with ⟨hq, h0', h1', _⟩
              rcases h0' with ⟨c10, c20, pc0, rl0, pi0, sr0, pl0, nl0⟩
              rcases h1' with ⟨c11, c21, pc1, rl1, pi1, sr1, pl1, nl1⟩
              have hle0 := length_encPathEvalState_le c10 c20 pc0 (rl0.trans hrl).le pi0
                (sr0.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                  (fun hsr => (hsr.trans hrl).le))
                pl0 nl0
              have hle1 := length_encPathEvalState_le c11 c21 pc1 (rl1.trans hrl).le pi1
                (sr1.elim (fun hsr => by rw [hsr]; exact Nat.zero_le _)
                  (fun hsr => (hsr.trans hrl).le))
                pl1 nl1
              have hmul : kfn n * (2 * Lfn n + 1) ≤ 2 * (kfn n * (Lfn n + 3)) := by
                have : 2 * Lfn n + 1 ≤ 2 * (Lfn n + 3) := by omega
                calc kfn n * (2 * Lfn n + 1) ≤ kfn n * (2 * (Lfn n + 3)) :=
                      Nat.mul_le_mul_left _ this
                  _ = 2 * (kfn n * (Lfn n + 3)) := by ring
              refine ⟨by dsimp only [space]; omega, ?_, ?_⟩
              · rw [show encAltDFSState (stack, Sum.inr s0) =
                    encPair (encList encNat) (encSum (encOption encBool) encPathEvalState)
                      (stack, Sum.inr s0) from rfl,
                  length_encPair, encSum_inr, List.length_cons]
                dsimp only [space]; omega
              · rw [show encAltDFSState (stack, Sum.inr s1) =
                    encPair (encList encNat) (encSum (encOption encBool) encPathEvalState)
                      (stack, Sum.inr s1) from rfl,
                  length_encPair, encSum_inr, List.length_cons]
                dsimp only [space]; omega
            | done _ _ =>
              have hmul : kfn n * (2 * Lfn n + 1) ≤ 2 * (kfn n * (Lfn n + 3)) := by
                have : 2 * Lfn n + 1 ≤ 2 * (Lfn n + 3) := by omega
                calc kfn n * (2 * Lfn n + 1) ≤ kfn n * (2 * (Lfn n + 3)) :=
                      Nat.mul_le_mul_left _ this
                  _ = 2 * (kfn n * (Lfn n + 3)) := by ring
              simp only [StructuredAction.toRaw_next]
              rw [show encAltDFSState (stack, Sum.inl (some _)) =
                  encPair (encList encNat) (encSum (encOption encBool) encPathEvalState)
                    (stack, Sum.inl (some _)) from rfl,
                length_encPair, encSum_inl, encOption_some, List.length_cons, List.length_cons]
              have hb1 : ∀ r : Bool, (encBool r).length = 1 := fun r => by cases r <;> rfl
              rw [hb1]; dsimp only [space]; omega
          have hMstep := mkStructured_step_eq encAltDFSState decAltDFSState space hspace_pt
            hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt x (stack, Sum.inr st) hbound
          rw [show t + 1 + 1 + k = (t + 1 + k) + 1 by omega]
          simp only [OracleSpaceMachine.runSteps_succ]
          rw [show M.step (x, encAltDFSState (stack, Sum.inr st)) =
              (rawStep (x, (stack, Sum.inr st))).toRaw encAltDFSState from hMstep]
          simp only [execPathEval_succ] at hrun
          dsimp only [rawStep]
          cases hstep : pathEvalStep (rgs n) (initRegOf x stack) (h n) st with
          | done p' n' =>
            rw [hstep] at hrun
            obtain ⟨rfl, rfl⟩ := Sum.inr.inj hrun
            simp only [StructuredAction.toRaw_next]
            rw [hb_eq]
            exact M.runSteps_mono O x (by omega : k ≤ t + 1 + k) hcont
          | cont st' =>
            rw [hstep] at hrun hpres
            simp only [StructuredAction.toRaw_next]
            dsimp only at hrun
            exact ih st' hpres.1 hrun
          | query q s0 s1 =>
            rw [hstep] at hrun hpres
            simp only [StructuredAction.toRaw_query]
            dsimp only at hrun
            cases hO : O q
            · rw [hO] at hrun
              simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
              exact ih s0 hpres.2.1 hrun
            · rw [hO] at hrun
              simp only [↓reduceIte] at hrun ⊢
              exact ih s1 hpres.2.2.1 hrun
      have hinit_inv : PathEvalInv (rgs n) (initRegOf x stack).length (h n) (maxPosBits n)
          (V.width n) (initPathEvalState (initRegOf x stack) (h n) 0 0) :=
        ⟨by positivity, by positivity, Nat.zero_le _, rfl,
          by simp [initPathEvalState_eq, length_bitsOfNat], Or.inl rfl,
          length_encNat_le_of_lt_two_pow (by positivity),
          length_encNat_le_of_lt_two_pow (by positivity)⟩
      rw [show leafSteps + k = (2 ^ (2 * h n) * (2 * (rgs n).length + 2) + 1 + k) + 1 by
        dsimp only [leafSteps]; omega]
      simp only [OracleSpaceMachine.runSteps_succ]
      rw [show M.step (x, encAltDFSState (stack, Sum.inl none)) =
          (rawStep (x, (stack, Sum.inl none))).toRaw encAltDFSState from hM0]
      dsimp only [rawStep]
      have hnotlt : ¬(stack.length < kfn x.length) := by simp [n, hlen]
      simp only [hnotlt, ↓reduceIte, StructuredAction.toRaw_next]
      exact hrun_leaf _ _ hinit_inv hexec
    -- Recursive DFS correctness by induction on remaining depth `d = kfn n - stack.length`.
    let depthSteps : ℕ → ℕ := depthStepsFn (Lfn n) leafSteps
    have hdfs : ∀ (d : ℕ) (stack : List ℕ), stack.length + d = kfn n →
        (∀ c ∈ stack, c < 2 ^ Lfn n) →
        ∃ b : Bool,
          (b = true ↔ Alternation (decide (stack.length % 2 = 0)) (List.replicate d (Lfn n))
            (fun suffix => (1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x
              (witnessOfStack (Lfn n) stack ++ suffix))) ∧
          ∀ (k : ℕ) (ans : Bool),
            M.runSteps O x k (encAltDFSState (stack, Sum.inl (some b))) = some ans →
            M.runSteps O x (depthSteps d + k)
              (encAltDFSState (stack, Sum.inl none)) = some ans := by
      intro d
      induction d with
      | zero =>
        intro stack hlen hmem
        have hlen' : stack.length = kfn n := by omega
        refine ⟨decide ((1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x
            (witnessOfStack (Lfn n) stack)), ?_, hleaf_eval stack hlen' hmem⟩
        simp
      | succ d ih =>
        intro stack hlen hmem
        have hlt_k : stack.length < kfn n := by omega
        let isEx := decide (stack.length % 2 = 0)
        -- Helper: loop over `cur = c₀, …, 2^(Lfn n) - 1` at depth `stack.length`.
        have hloop : ∀ (rem cur : ℕ), cur + rem = 2 ^ Lfn n → 0 < rem →
            ∃ b : Bool,
              (b = true ↔
                if isEx then
                  ∃ c, cur ≤ c ∧ c < 2 ^ Lfn n ∧
                    Alternation (!isEx) (List.replicate d (Lfn n))
                      (fun suffix => (1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x
                        (witnessOfStack (Lfn n) (c :: stack) ++ suffix))
                else
                  ∀ c, cur ≤ c → c < 2 ^ Lfn n →
                    Alternation (!isEx) (List.replicate d (Lfn n))
                      (fun suffix => (1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x
                        (witnessOfStack (Lfn n) (c :: stack) ++ suffix))) ∧
              ∀ (k : ℕ) (ans : Bool),
                M.runSteps O x k (encAltDFSState (stack, Sum.inl (some b))) = some ans →
                M.runSteps O x (rem * (depthSteps d + 2) + k)
                  (encAltDFSState (cur :: stack, Sum.inl none)) = some ans := by
          intro rem
          induction rem with
          | zero => intro _ _ h0; omega
          | succ rem ih_rem =>
            intro cur hsum _
            have hcur_lt : cur < 2 ^ Lfn n := by omega
            have hmem' : ∀ c ∈ cur :: stack, c < 2 ^ Lfn n := by
              intro c hc; rcases List.mem_cons.mp hc with rfl | hc
              · exact hcur_lt
              · exact hmem c hc
            obtain ⟨b_cur, hb_cur, hrun_cur⟩ := ih (cur :: stack) (by simp; omega) hmem'
            have hpar : decide ((cur :: stack).length % 2 = 0) = !isEx := by
              simp only [isEx, List.length_cons]
              cases hmod : stack.length % 2 with
              | zero => simp [Nat.add_mod, hmod]
              | succ r =>
                have : r = 0 := by omega
                subst this; simp [Nat.add_mod, hmod]
            rw [hpar] at hb_cur
            have hsb_rest := hstack_len_bound (by omega : stack.length ≤ kfn n) hmem
            have hret_bound : ∀ r : Bool,
                (encAltDFSState (stack, Sum.inl (some r))).length ≤ space n := fun r => by
              simp only [encAltDFSState, length_encPair, encSum_inl, encOption_some,
                List.length_cons]
              have hb1 : (encBool r).length = 1 := by cases r <;> rfl
              rw [hb1]; dsimp only [space]; omega
            by_cases hsc : isEx = b_cur
            · -- Short-circuit!
              refine ⟨b_cur, ?_, fun k ans hcont => ?_⟩
              · cases his : isEx <;> rw [his] at hsc hb_cur <;> subst hsc
                · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
                  exact ⟨cur, le_rfl, hcur_lt, mt hb_cur.mpr (by simp)⟩
                · simp only [↓reduceIte, true_iff]
                  exact ⟨cur, le_rfl, hcur_lt, hb_cur.mp rfl⟩
              · have hMstep := mkStructured_step_eq encAltDFSState decAltDFSState space hspace_pt
                  hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt x
                  (cur :: stack, Sum.inl (some b_cur)) (by
                    simp only [rawStep, isEx, hsc, beq_self_eq_true, ↓reduceIte,
                      StructuredAction.toRaw_next]
                    exact hret_bound b_cur)
                have h1 : M.runSteps O x (1 + k)
                    (encAltDFSState (cur :: stack, Sum.inl (some b_cur))) = some ans := by
                  rw [Nat.add_comm]
                  simp only [OracleSpaceMachine.runSteps_succ]
                  rw [show M.step (x, encAltDFSState (cur :: stack, Sum.inl (some b_cur))) =
                      (rawStep (x, (cur :: stack, Sum.inl (some b_cur)))).toRaw encAltDFSState from
                    hMstep]
                  simp only [rawStep, isEx, hsc, beq_self_eq_true, ↓reduceIte,
                    StructuredAction.toRaw_next]
                  exact hcont
                have h2 := hrun_cur (1 + k) ans h1
                refine M.runSteps_mono O x ?_ h2
                have : 1 * (depthSteps d + 2) ≤ (rem + 1) * (depthSteps d + 2) :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
            · -- Did not short-circuit (`b_cur = !isEx`).
              cases rem with
              | zero =>
                have hlast : ¬(cur + 1 < 2 ^ Lfn n) := by omega
                refine ⟨!isEx, ?_, fun k ans hcont => ?_⟩
                · cases his : isEx <;> rw [his] at hb_cur
                  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, true_iff]
                    intro c hc1 hc2
                    have heq : c = cur := by omega
                    subst heq
                    have hb_true : b_cur = true := by
                      cases b_cur <;> [exact absurd his hsc; rfl]
                    exact hb_cur.mp hb_true
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, false_iff, not_exists,
                      not_and]
                    intro c hc1 hc2
                    have heq : c = cur := by omega
                    subst heq
                    have hb_false : b_cur = false := by
                      cases b_cur <;> [rfl; exact absurd his hsc]
                    exact mt hb_cur.mpr (by simp [hb_false])
                · have hbeq : (isEx == b_cur) = false := beq_false_of_ne hsc
                  have hMstep := mkStructured_step_eq encAltDFSState decAltDFSState space hspace_pt
                    hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt x
                    (cur :: stack, Sum.inl (some b_cur)) (by
                      simp only [rawStep, n, isEx, hbeq, Bool.false_eq_true, ↓reduceIte, hlast,
                        StructuredAction.toRaw_next]
                      exact hret_bound (!isEx))
                  have h1 : M.runSteps O x (1 + k)
                      (encAltDFSState (cur :: stack, Sum.inl (some b_cur))) = some ans := by
                    rw [Nat.add_comm]
                    simp only [OracleSpaceMachine.runSteps_succ]
                    rw [show M.step (x, encAltDFSState (cur :: stack, Sum.inl (some b_cur))) =
                        (rawStep (x, (cur :: stack, Sum.inl (some b_cur)))).toRaw encAltDFSState
                      from hMstep]
                    simp only [rawStep, n, isEx, hbeq, Bool.false_eq_true, ↓reduceIte, hlast,
                      StructuredAction.toRaw_next]
                    exact hcont
                  exact M.runSteps_mono O x (by omega) (hrun_cur (1 + k) ans h1)
              | succ rem' =>
                have hnext_lt : cur + 1 < 2 ^ Lfn n := by omega
                obtain ⟨b_rest, hb_rest, hrun_rest⟩ := ih_rem (cur + 1) (by omega) (Nat.succ_pos _)
                refine ⟨b_rest, ?_, fun k ans hcont => ?_⟩
                · rw [hb_rest]
                  cases his : isEx <;> rw [his] at hb_cur
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have hb_true : b_cur = true := by
                      cases b_cur <;> [exact absurd his hsc; rfl]
                    have hcur_ok := hb_cur.mp hb_true
                    constructor
                    · intro hall c hc1 hc2
                      rcases eq_or_lt_of_le hc1 with rfl | hgt
                      · exact hcur_ok
                      · exact hall c (by omega) hc2
                    · intro hall c hc1 hc2; exact hall c (by omega) hc2
                  · simp only [↓reduceIte]
                    have hb_false : b_cur = false := by
                      cases b_cur <;> [rfl; exact absurd his hsc]
                    have hcur_no := mt hb_cur.mpr (by simp [hb_false])
                    constructor
                    · rintro ⟨c, hc1, hc2, hP⟩; exact ⟨c, by omega, hc2, hP⟩
                    · rintro ⟨c, hc1, hc2, hP⟩
                      rcases eq_or_lt_of_le hc1 with rfl | hgt
                      · exact absurd hP hcur_no
                      · exact ⟨c, by omega, hc2, hP⟩
                · have hbeq : (isEx == b_cur) = false := beq_false_of_ne hsc
                  have hnext_bound :
                      (encAltDFSState ((cur + 1) :: stack, Sum.inl none)).length ≤ space n := by
                    have hsb' := hstack_len_bound (stack := (cur + 1) :: stack) (by simp; omega)
                      fun c hc => by
                        rcases List.mem_cons.mp hc with rfl | hc
                        · exact hnext_lt
                        · exact hmem c hc
                    simp only [encAltDFSState, length_encPair, encSum_inl, encOption_none,
                      List.length_cons, List.length_nil]
                    dsimp only [space]; omega
                  have hMstep := mkStructured_step_eq encAltDFSState decAltDFSState space hspace_pt
                    hpolySpace initSt hinit_pt hinit_len rawStep hstep_pt x
                    (cur :: stack, Sum.inl (some b_cur)) (by
                      simp only [rawStep, n, isEx, hbeq, Bool.false_eq_true, ↓reduceIte, hnext_lt,
                        StructuredAction.toRaw_next]
                      exact hnext_bound)
                  have hstep_to_next : M.runSteps O x ((rem' + 1) * (depthSteps d + 2) + k + 1)
                      (encAltDFSState (cur :: stack, Sum.inl (some b_cur))) = some ans := by
                    simp only [OracleSpaceMachine.runSteps_succ]
                    rw [show M.step (x, encAltDFSState (cur :: stack, Sum.inl (some b_cur))) =
                        (rawStep (x, (cur :: stack, Sum.inl (some b_cur)))).toRaw encAltDFSState
                      from hMstep]
                    simp only [rawStep, n, isEx, hbeq, Bool.false_eq_true, ↓reduceIte, hnext_lt,
                      StructuredAction.toRaw_next]
                    exact hrun_rest k ans hcont
                  have htot := hrun_cur ((rem' + 1) * (depthSteps d + 2) + k + 1) ans hstep_to_next
                  refine M.runSteps_mono O x ?_ htot
                  have : (rem' + 1 + 1) * (depthSteps d + 2) + k =
                      depthSteps d + ((rem' + 1) * (depthSteps d + 2) + k + 2) := by ring
                  omega
        obtain ⟨b, hb, hloop_run⟩ := hloop (2 ^ Lfn n) 0 (Nat.zero_add _) (Nat.two_pow_pos _)
        have hpush_bound : (encAltDFSState (0 :: stack, Sum.inl none)).length ≤ space n := by
          have hsb' := hstack_len_bound (stack := 0 :: stack) (by simp; omega)
            fun c hc => by
              rcases List.mem_cons.mp hc with rfl | hc
              · exact Nat.two_pow_pos _
              · exact hmem c hc
          simp only [encAltDFSState, length_encPair, encSum_inl, encOption_none,
            List.length_cons, List.length_nil]
          dsimp only [space]; omega
        have hMpush := mkStructured_step_eq encAltDFSState decAltDFSState space hspace_pt hpolySpace
          initSt hinit_pt hinit_len rawStep hstep_pt x (stack, Sum.inl none) (by
            simp only [rawStep, n, hlt_k, ↓reduceIte, StructuredAction.toRaw_next]
            exact hpush_bound)
        refine ⟨b, ?_, fun k ans hcont => ?_⟩
        · rw [hb, List.replicate_succ]
          have hcat (c : ℕ) (suffix : List Bool) :
              witnessOfStack (Lfn n) (c :: stack) ++ suffix =
                witnessOfStack (Lfn n) stack ++ (bitsOfNat (Lfn n) c ++ suffix) := by
            simp [witnessOfStack, List.append_assoc]
          change _ ↔ Alternation isEx _ _
          cases his : isEx
          · simp only [Bool.false_eq_true, ↓reduceIte, Alternation, Bool.not_false]
            constructor
            · intro hall w hw
              let f : Fin (Lfn n) → Bool := fun j => w[j.1]'(by omega)
              have hw_eq : w = bitsOfNat (Lfn n) (bitsToNat f) := by
                rw [bitsOfNat_bitsToNat]
                apply List.ext_getElem (by simp [hw])
                intro j h1 _; simp [f]
              rw [hw_eq]
              simpa only [hcat] using hall (bitsToNat f) (Nat.zero_le _) (bitsToNat_lt f)
            · intro hall c _ hc
              simpa only [hcat] using hall (bitsOfNat (Lfn n) c) (length_bitsOfNat _ _)
          · simp only [↓reduceIte, Alternation, Bool.not_true]
            constructor
            · rintro ⟨c, _, hc, hP⟩
              exact ⟨bitsOfNat (Lfn n) c, length_bitsOfNat _ _, by simpa only [hcat] using hP⟩
            · rintro ⟨w, hw, hP⟩
              let f : Fin (Lfn n) → Bool := fun j => w[j.1]'(by omega)
              have hw_eq : w = bitsOfNat (Lfn n) (bitsToNat f) := by
                rw [bitsOfNat_bitsToNat]
                apply List.ext_getElem (by simp [hw])
                intro j h1 _; simp [f]
              rw [hw_eq] at hP
              exact ⟨bitsToNat f, Nat.zero_le _, bitsToNat_lt f, by simpa only [hcat] using hP⟩
        · dsimp only [depthSteps, depthStepsFn]
          rw [show 2 ^ Lfn n * (depthStepsFn (Lfn n) leafSteps d + 2) + 1 + k =
              (2 ^ Lfn n * (depthStepsFn (Lfn n) leafSteps d + 2) + k) + 1 by omega]
          simp only [OracleSpaceMachine.runSteps_succ]
          rw [show M.step (x, encAltDFSState (stack, Sum.inl none)) =
              (rawStep (x, (stack, Sum.inl none))).toRaw encAltDFSState from hMpush]
          simp only [rawStep, n, hlt_k, ↓reduceIte, StructuredAction.toRaw_next]
          exact hloop_run k ans hcont
    obtain ⟨b, hb, hrun_dfs⟩ := hdfs (kfn n) [] (by simp) (by simp)
    have hMhalt := mkStructured_step_eq encAltDFSState decAltDFSState space hspace_pt hpolySpace
      initSt hinit_pt hinit_len rawStep hstep_pt x ([], Sum.inl (some b)) (by
        simp [rawStep,
          StructuredAction.toRaw_halt])
    have hhalt1 : M.runSteps O x 1 (encAltDFSState ([], Sum.inl (some b))) = some b := by
      simp only [OracleSpaceMachine.runSteps_zero, OracleSpaceMachine.runSteps_succ]
      rw [show M.step (x, encAltDFSState ([], Sum.inl (some b))) =
          (rawStep (x, ([], Sum.inl (some b)))).toRaw encAltDFSState from hMhalt]
      rfl
    have hrun_b := hrun_dfs 1 b hhalt1
    -- Bound `depthSteps (kfn n) + 1 ≤ 2 ^ (space n + 1)`.
    have hsteps_bound : depthSteps (kfn n) + 1 ≤ M.maxSteps n := by
      have hleaf_le : leafSteps + 2 ≤ 2 ^ (2 * h n + (rgs n).length + 4) := by
        have hlin (k : ℕ) : 2 * k + 6 ≤ 2 ^ (k + 4) := by
          induction k with
          | zero => norm_num
          | succ k ih => rw [pow_succ]; omega
        dsimp only [leafSteps]
        calc 2 ^ (2 * h n) * (2 * (rgs n).length + 2) + 2 + 2
            ≤ 2 ^ (2 * h n) * (2 * (rgs n).length + 6) := by
              have : 1 ≤ 2 ^ (2 * h n) := Nat.one_le_two_pow
              nlinarith
          _ ≤ 2 ^ (2 * h n) * 2 ^ ((rgs n).length + 4) := Nat.mul_le_mul_left _ (hlin _)
          _ = 2 ^ (2 * h n + (rgs n).length + 4) := by rw [← pow_add]; ring_nf
      have hrec : ∀ d, depthSteps d + 2 ≤ 2 ^ (d * (Lfn n + 1) + 2 * h n + (rgs n).length + 4) := by
        intro d
        induction d with
        | zero => simpa [depthSteps, depthStepsFn] using hleaf_le
        | succ d ih =>
          dsimp only [depthSteps, depthStepsFn] at ih ⊢
          have h1 : 2 ^ Lfn n * (depthStepsFn (Lfn n) leafSteps d + 2) + 1 + 2 ≤
              2 ^ (Lfn n + 1) * (depthStepsFn (Lfn n) leafSteps d + 2) := by
            rw [pow_succ]
            have : 1 ≤ 2 ^ Lfn n := Nat.one_le_two_pow
            have : 3 ≤ depthStepsFn (Lfn n) leafSteps d + 2 := by
              cases d <;> dsimp only [depthStepsFn, leafSteps] <;> omega
            nlinarith
          calc 2 ^ Lfn n * (depthStepsFn (Lfn n) leafSteps d + 2) + 1 + 2
              ≤ 2 ^ (Lfn n + 1) * (depthStepsFn (Lfn n) leafSteps d + 2) := h1
            _ ≤ 2 ^ (Lfn n + 1) * 2 ^ (d * (Lfn n + 1) + 2 * h n + (rgs n).length + 4) :=
                Nat.mul_le_mul_left _ ih
            _ = 2 ^ ((d + 1) * (Lfn n + 1) + 2 * h n + (rgs n).length + 4) := by
                rw [← pow_add]; congr 1; ring
      have htot := hrec (kfn n)
      calc depthSteps (kfn n) + 1 ≤ depthSteps (kfn n) + 2 := by omega
        _ ≤ 2 ^ (kfn n * (Lfn n + 1) + 2 * h n + (rgs n).length + 4) := htot
        _ ≤ 2 ^ (space n + 1) := Nat.pow_le_pow_right (by omega) (by
            simp only [space, pathEvalSpaceBound_eq, maxPosBits]
            nlinarith)
    refine ⟨b, ?_, by simpa [witnessOfStack] using hb⟩
    rw [OracleSpaceMachine.run_eq]
    exact M.runSteps_mono O x hsteps_bound hrun_b
  -- Monotonicity of `Alternation` in the leaf predicate.
  have halt_mono : ∀ (q : Bool) (ns : List ℕ) {P Q : List Bool → Prop},
      (∀ w, P w → Q w) → Alternation q ns P → Alternation q ns Q := by
    intro q ns
    induction ns generalizing q with
    | nil => intro P Q hPQ hP; exact hPQ [] hP
    | cons m ms ih =>
      intro P Q hPQ hP
      cases q
      · intro w hw; exact ih true (fun v hv => hPQ (w ++ v) hv) (hP w hw)
      · rcases hP with ⟨w, hw, hP⟩
        exact ⟨w, hw, ih false (fun v hv => hPQ (w ++ v) hv) hP⟩
  have halt_disj : ∀ (q : Bool) (ns : List ℕ) {P Q : List Bool → Prop},
      (∀ w, ¬(P w ∧ Q w)) → Alternation q ns P → ¬Alternation (!q) ns Q := by
    intro q ns
    induction ns generalizing q with
    | nil => intro P Q hdisj hP hQ; exact hdisj [] ⟨hP, hQ⟩
    | cons m ms ih =>
      intro P Q hdisj hP hQ
      cases q
      · rcases hQ with ⟨w, hw, hQ⟩
        exact ih true (fun v hv => hdisj (w ++ v) hv) (hP w hw) hQ
      · rcases hP with ⟨w, hw, hP⟩
        exact ih false (fun v hv => hdisj (w ++ v) hv) hP (hQ w hw)
  refine ⟨M, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨b, hrun, hb⟩ := hM_spec x
    have hy : Alternation true (List.replicate (kfn x.length) (Lfn x.length))
        (fun w => (1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x w) :=
      halt_mono true _ (fun _ h => by linarith) (hyes x hx)
    have hbt : b = true := hb.mpr hy
    rw [hrun, hbt]
  · obtain ⟨b, hrun, hb⟩ := hM_spec x
    have hnot : ¬Alternation true (List.replicate (kfn x.length) (Lfn x.length))
        (fun w => (1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x w) := by
      have hdis := halt_disj false (List.replicate (kfn x.length) (Lfn x.length))
        (Q := fun w => (1 : ℝ) / 2 < V.classicalAcceptProb (classicalPhaseOracle O) x w)
        (fun w ⟨h1, h2⟩ => by linarith) (hno x hx)
      simpa using hdis
    have hbf : b = false := by
      cases hb' : b
      · rfl
      · exact absurd (hb.mp hb') hnot
    rw [hrun, hbf]

end Papers.arxiv_2504_19470
