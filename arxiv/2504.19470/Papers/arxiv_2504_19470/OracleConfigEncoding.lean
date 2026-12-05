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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Fixed-Width Configuration Encoding for `OracleSpaceMachine`

This helper module defines a fixed-width `(S + 3)`-bit encoding of running and halted configurations
of an `OracleSpaceMachine`, together with its polynomial-time transition-edge verifier
`edgeTestMachine` used in the uniform relativized Cook–Levin / Savitch reduction for **Lemma 3.1**
of Agarwal and Kundu (`arXiv:2504.19470`).

## Main definitions

* `Papers.arxiv_2504_19470.cfgOfMem`: encodes a running memory of length `≤ S` in `S + 3` bits.
* `Papers.arxiv_2504_19470.haltCfg`: encodes a halted state with answer `b` in `S + 3` bits.
* `Papers.arxiv_2504_19470.stepEdgeOfMachine`: single-step transition edge predicate.
* `Papers.arxiv_2504_19470.edgeTestMachine`: oracle-independent polynomial-time edge tester.

## Main results

* `Papers.arxiv_2504_19470.cfgOfMem_decodeRunningMem`: round-trip for running config codes.
* `Papers.arxiv_2504_19470.computableInPolyTime_edgeTestMachine`: poly-time `edgeTestMachine`.
-/

public section

namespace Papers.arxiv_2504_19470

open Turing Turing.MultiTapeTM

/-- Fixed-width (`S + 3` bits) encoding of a running memory string `mem` (`mem.length ≤ S`). -/
@[expose] def cfgOfMem (S : ℕ) (mem : List Bool) : List Bool :=
  [false, false] ++ List.replicate (S - mem.length) false ++ [true] ++ mem

theorem cfgOfMem_eq (S : ℕ) (mem : List Bool) :
    cfgOfMem S mem = [false, false] ++ List.replicate (S - mem.length) false ++ [true] ++ mem := rfl

/-- Fixed-width (`S + 3` bits) encoding of a halted configuration with output bit `b`. -/
@[expose] def haltCfg (S : ℕ) (b : Bool) : List Bool :=
  [true, b] ++ List.replicate (S + 1) false

theorem haltCfg_eq (S : ℕ) (b : Bool) :
    haltCfg S b = [true, b] ++ List.replicate (S + 1) false := rfl

theorem length_cfgOfMem {S : ℕ} {mem : List Bool} (hm : mem.length ≤ S) :
    (cfgOfMem S mem).length = S + 3 := by
  simp [cfgOfMem]; omega

theorem length_haltCfg (S : ℕ) (b : Bool) : (haltCfg S b).length = S + 3 := by
  simp [haltCfg]

/-- Predicate testing whether `u` is a valid fixed-width running configuration of width `S + 3`. -/
@[expose] def isRunningCfg (S : ℕ) (u : List Bool) : Bool :=
  decide (u.length = S + 3) && !u.getD 0 false && !u.getD 1 false &&
    decide ((u.drop 2).idxOf true < S + 1)

theorem isRunningCfg_eq (S : ℕ) (u : List Bool) :
    isRunningCfg S u =
      (decide (u.length = S + 3) && !u.getD 0 false && !u.getD 1 false &&
        decide ((u.drop 2).idxOf true < S + 1)) := rfl

/-- Recover the variable-length memory string from a running configuration `u`. -/
@[expose] def decodeRunningMem (u : List Bool) : List Bool :=
  let rest := u.drop 2
  rest.drop (rest.idxOf true + 1)

theorem decodeRunningMem_eq (u : List Bool) :
    decodeRunningMem u = (u.drop 2).drop ((u.drop 2).idxOf true + 1) := rfl

theorem idxOf_replicate_false_cons_true (k : ℕ) (mem : List Bool) :
    (List.replicate k false ++ true :: mem).idxOf true = k := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.idxOf_cons_ne, ih]

theorem isRunningCfg_cfgOfMem {S : ℕ} {mem : List Bool} (hm : mem.length ≤ S) :
    isRunningCfg S (cfgOfMem S mem) = true := by
  have hdrop : (cfgOfMem S mem).drop 2 = List.replicate (S - mem.length) false ++ true :: mem := by
    simp [cfgOfMem]
  rw [isRunningCfg, length_cfgOfMem hm, hdrop, idxOf_replicate_false_cons_true]
  simp only [cfgOfMem, List.cons_append, List.getD_cons_zero, List.getD_cons_succ, Bool.not_false,
    Bool.and_true, decide_true]
  exact decide_eq_true (by omega)

theorem decodeRunningMem_cfgOfMem {S : ℕ} {mem : List Bool} (_hm : mem.length ≤ S) :
    decodeRunningMem (cfgOfMem S mem) = mem := by
  have hdrop : (cfgOfMem S mem).drop 2 = List.replicate (S - mem.length) false ++ true :: mem := by
    simp [cfgOfMem]
  simp only [decodeRunningMem, hdrop, idxOf_replicate_false_cons_true]
  rw [show S - mem.length + 1 = (List.replicate (S - mem.length) false ++ [true]).length by simp,
    show List.replicate (S - mem.length) false ++ true :: mem =
      (List.replicate (S - mem.length) false ++ [true]) ++ mem by simp,
    List.drop_left]

theorem idxOf_le_of_getElem {α : Type*} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length), l[i] = a → l.idxOf a ≤ i
  | [], _, hi, _ => by simp at hi
  | x :: xs, 0, _, h => by simp [List.idxOf_cons, show (x == a) = true from beq_iff_eq.mpr h]
  | x :: xs, i + 1, hi, h => by
    simp only [List.idxOf_cons]
    split_ifs
    · omega
    · exact Nat.succ_le_succ (idxOf_le_of_getElem a xs i (Nat.lt_of_succ_lt_succ hi) h)

theorem cfgOfMem_decodeRunningMem {S : ℕ} {u : List Bool}
    (hu : isRunningCfg S u = true) :
    (decodeRunningMem u).length ≤ S ∧ cfgOfMem S (decodeRunningMem u) = u := by
  simp only [isRunningCfg, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hu
  obtain ⟨⟨⟨hlen, h0⟩, h1⟩, hidx⟩ := hu
  set rest := u.drop 2
  have hrest_len : rest.length = S + 1 := by simp [rest, hlen]
  set k := rest.idxOf true
  have hk_lt : k < rest.length := by omega
  have hrest_eq : rest = List.replicate k false ++ true :: rest.drop (k + 1) := by
    have htake : rest.take k = List.replicate k false := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      have hj_lt : j < rest.length := by simp at hj1; omega
      simp only [List.getElem_take, List.getElem_replicate]
      cases hval : rest[j]
      · rfl
      · have hle : rest.idxOf true ≤ j := idxOf_le_of_getElem true rest j hj_lt hval
        simp at hj1; omega
    have hgetk : rest[k] = true := List.getElem_idxOf hk_lt
    have hdropk : rest.drop k = rest[k] :: rest.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
    calc rest = rest.take k ++ rest.drop k := (List.take_append_drop k rest).symm
      _ = List.replicate k false ++ true :: rest.drop (k + 1) := by rw [htake, hdropk, hgetk]
  have hmem_len : (rest.drop (k + 1)).length = S - k := by simp [hrest_len]
  have hdm : decodeRunningMem u = rest.drop (k + 1) := rfl
  refine ⟨by rw [hdm, hmem_len]; omega, ?_⟩
  have hu_split : u = [u.getD 0 false, u.getD 1 false] ++ rest := by
    rcases u with _ | ⟨b0, _ | ⟨b1, r⟩⟩ <;> simp at hlen ⊢
    rfl
  rw [hdm, cfgOfMem, hmem_len, show S - (S - k) = k by omega]
  conv_rhs => rw [hu_split, h0, h1, hrest_eq]
  simp [List.append_assoc]

theorem computableInPolyTime_cfgOfMem {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → ℕ} {mem : γ → List Bool}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hmem : ComputableInPolyTime mem encIn encBits) :
    ComputableInPolyTime (fun x => cfgOfMem (s x) (mem x)) encIn encBits := by
  have hsub : ComputableInPolyTime (fun x => s x - (mem x).length) encIn encUnary := by
    have hml : ComputableInPolyTime (fun x => (mem x).length) encIn encUnary :=
      ComputableInPolyTime.length_bits.comp hmem
    fun_prop
  have hrep : ComputableInPolyTime (fun x => List.replicate (s x - (mem x).length) false)
      encIn encBits := by fun_prop
  have h1 := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [false, false]) hrep
  have h2 := ComputableInPolyTime.bitsAppend h1 (ComputableInPolyTime.const [true])
  exact (ComputableInPolyTime.bitsAppend h2 hmem).of_enc_eq fun _ => rfl

theorem isRunningCfg_haltCfg (S : ℕ) (b : Bool) : isRunningCfg S (haltCfg S b) = false := by
  simp [isRunningCfg, haltCfg]

/-- Single-step configuration transition predicate of `M` on input `x` with classical oracle `O`. -/
@[expose] def stepEdgeOfMachine (M : OracleSpaceMachine) (S : ℕ → ℕ) (O : ClassicalOracle)
    (x u v : List Bool) : Bool :=
  let s := S x.length
  if isRunningCfg s u then
    let mem := decodeRunningMem u
    match M.step (x, mem) with
    | .halt a => decide (v = haltCfg s a)
    | .next mem' => decide (mem'.length ≤ s ∧ v = cfgOfMem s mem')
    | .query q₀ m0 m1 =>
      decide (q₀.length ≤ s ∧ m0.length ≤ s ∧ m1.length ≤ s ∧
        v = cfgOfMem s (if O q₀ then m1 else m0))
  else false

/-- Polynomial-time oracle-free edge checker verifying a single configuration transition of `M`
given packed `(u, v, b, q, ulen)` witness bits. -/
@[expose] def edgeTestMachine (M : OracleSpaceMachine) (c d : ℕ)
    (p : List Bool × List Bool) : Bool :=
  let x := p.1
  let z := p.2
  let s := c * (x.length + 1) ^ d
  let w := s + 3
  let u := z.take w
  let v := (z.drop w).take w
  let b := z.getD (2 * w) false
  let q := (z.drop (2 * w + 1)).take s
  let ulen := (z.drop (2 * w + 1 + s)).take (s + 1)
  let zeroQ := !b && q.all (!·) && ulen.all (!·)
  if u == v then zeroQ
  else if isRunningCfg s u then
    let mem := decodeRunningMem u
    match M.step (x, mem) with
    | .halt a => decide (v = haltCfg s a) && zeroQ
    | .next mem' => decide (mem'.length ≤ s) && decide (v = cfgOfMem s mem') && zeroQ
    | .query q₀ m0 m1 =>
      decide (q₀.length ≤ s) && decide (m0.length ≤ s) && decide (m1.length ≤ s) &&
        decide (q = q₀ ++ List.replicate (s - q₀.length) false) &&
        decide (ulen = (List.range (s + 1)).map fun k => decide (k = q₀.length)) &&
        decide (v = cfgOfMem s (if b then m1 else m0))
  else false

theorem stepEdgeOfMachine_eq (M : OracleSpaceMachine) (S : ℕ → ℕ) (O : ClassicalOracle)
    (x u v : List Bool) :
    stepEdgeOfMachine M S O x u v =
      (let s := S x.length
      if isRunningCfg s u then
        let mem := decodeRunningMem u
        match M.step (x, mem) with
        | .halt a => decide (v = haltCfg s a)
        | .next mem' => decide (mem'.length ≤ s ∧ v = cfgOfMem s mem')
        | .query q₀ m0 m1 =>
          decide (q₀.length ≤ s ∧ m0.length ≤ s ∧ m1.length ≤ s ∧
            v = cfgOfMem s (if O q₀ then m1 else m0))
      else false) := rfl

theorem edgeTestMachine_eq (M : OracleSpaceMachine) (c d : ℕ) (p : List Bool × List Bool) :
    edgeTestMachine M c d p =
      (let x := p.1
      let z := p.2
      let s := c * (x.length + 1) ^ d
      let w := s + 3
      let u := z.take w
      let v := (z.drop w).take w
      let b := z.getD (2 * w) false
      let q := (z.drop (2 * w + 1)).take s
      let ulen := (z.drop (2 * w + 1 + s)).take (s + 1)
      let zeroQ := !b && q.all (!·) && ulen.all (!·)
      if u == v then zeroQ
      else if isRunningCfg s u then
        let mem := decodeRunningMem u
        match M.step (x, mem) with
        | .halt a => decide (v = haltCfg s a) && zeroQ
        | .next mem' => decide (mem'.length ≤ s) && decide (v = cfgOfMem s mem') && zeroQ
        | .query q₀ m0 m1 =>
          decide (q₀.length ≤ s) && decide (m0.length ≤ s) && decide (m1.length ≤ s) &&
            decide (q = q₀ ++ List.replicate (s - q₀.length) false) &&
            decide (ulen = (List.range (s + 1)).map fun k => decide (k = q₀.length)) &&
            decide (v = cfgOfMem s (if b then m1 else m0))
      else false) := rfl

theorem computableInPolyTime_edgeTestMachine (M : OracleSpaceMachine) (c d : ℕ) :
    ComputableInPolyTime (edgeTestMachine M c d) (encPair encBits encBits) encBool := by
  let encIn := encPair encBits encBits
  have hx := ComputableInPolyTime.fst encBits encBits
  have hz := ComputableInPolyTime.snd encBits encBits
  have hs : ComputableInPolyTime (fun p : List Bool × List Bool => c * (p.1.length + 1) ^ d)
      encIn encUnary := by fun_prop
  have hw : ComputableInPolyTime (fun p : List Bool × List Bool => c * (p.1.length + 1) ^ d + 3)
      encIn encUnary := by fun_prop
  have hu : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.take (c * (p.1.length + 1) ^ d + 3))
      encIn encBits := by fun_prop
  have hv : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (p.2.drop (c * (p.1.length + 1) ^ d + 3)).take (c * (p.1.length + 1) ^ d + 3))
      encIn encBits := by fun_prop
  have hb : ComputableInPolyTime
      (fun p : List Bool × List Bool => p.2.getD (2 * (c * (p.1.length + 1) ^ d + 3)) false)
      encIn encBool := by fun_prop
  have hq : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1)).take (c * (p.1.length + 1) ^ d))
      encIn encBits := by fun_prop
  have hulen : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1 + c * (p.1.length + 1) ^ d)).take
          (c * (p.1.length + 1) ^ d + 1))
      encIn encBits := by fun_prop
  have hall_not (f : List Bool × List Bool → List Bool)
      (hf : ComputableInPolyTime f encIn encBits) :
      ComputableInPolyTime (fun p => (f p).all (!·)) encIn encBool := by
    have h1 : ComputableInPolyTime (fun p => decide (f p = List.replicate (f p).length false))
        encIn encBool := by fun_prop
    refine h1.of_enc_eq fun p => ?_
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.all_eq_true]
    constructor
    · intro hall
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      have := hall ((f p)[j]) (List.getElem_mem hj)
      simp at this; simpa using this
    · intro heq x hx; rw [heq] at hx; simp [List.mem_replicate.mp hx]
  have hzeroQ : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        !(p.2.getD (2 * (c * (p.1.length + 1) ^ d + 3)) false) &&
        ((p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1)).take
          (c * (p.1.length + 1) ^ d)).all (!·) &&
        ((p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1 + c * (p.1.length + 1) ^ d)).take
          (c * (p.1.length + 1) ^ d + 1)).all (!·)) encIn encBool := by
    have hq0 := hall_not _ hq; have hu0 := hall_not _ hulen; fun_prop
  have hisRun : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        isRunningCfg (c * (p.1.length + 1) ^ d) (p.2.take (c * (p.1.length + 1) ^ d + 3)))
      encIn encBool := by
    unfold isRunningCfg
    have hdrop : ComputableInPolyTime
        (fun p : List Bool × List Bool => (p.2.take (c * (p.1.length + 1) ^ d + 3)).drop 2)
        encIn encBits := by fun_prop
    have hidx : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          ((p.2.take (c * (p.1.length + 1) ^ d + 3)).drop 2).idxOf true)
        encIn encUnary := by
      have hconv := (Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop
      have hix := ComputableInPolyTime.idxOfWithInput hconv (ComputableInPolyTime.const true)
      exact hix
    fun_prop
  have hdecMem : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        decodeRunningMem (p.2.take (c * (p.1.length + 1) ^ d + 3)))
      encIn encBits := by
    unfold decodeRunningMem
    have hdrop : ComputableInPolyTime
        (fun p : List Bool × List Bool => (p.2.take (c * (p.1.length + 1) ^ d + 3)).drop 2)
        encIn encBits := by fun_prop
    have hidx : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          ((p.2.take (c * (p.1.length + 1) ^ d + 3)).drop 2).idxOf true)
        encIn encUnary :=
      ComputableInPolyTime.idxOfWithInput
        ((Turing.MultiTapeTM.bits_encList_polyTime encBool).1.comp hdrop)
        (ComputableInPolyTime.const true)
    fun_prop
  have hact : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        M.step (p.1, decodeRunningMem (p.2.take (c * (p.1.length + 1) ^ d + 3))))
      encIn encOracleSpaceAction :=
    M.computableInPolyTime_step.comp (hx.prod hdecMem)
  -- Eliminate `encOracleSpaceAction` (= `encSum encBits (encSum encQ encBool)`).
  let encQ := encPair encBits (encPair encBits encBits)
  let encRest := encSum encQ encBool
  have hact_sum : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        match M.step (p.1, decodeRunningMem (p.2.take (c * (p.1.length + 1) ^ d + 3))) with
        | .next m => Sum.inl m
        | .query q0 m0 m1 => Sum.inr (Sum.inl (q0, m0, m1))
        | .halt a => Sum.inr (Sum.inr a))
      encIn (encSum encBits encRest) :=
    hact.of_enc_eq fun p => by
      cases M.step (p.1, decodeRunningMem (p.2.take (c * (p.1.length + 1) ^ d + 3))) <;> rfl
  have hnext_branch : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × List Bool =>
        decide (q.2.length ≤ c * (q.1.1.length + 1) ^ d) &&
        decide ((q.1.2.drop (c * (q.1.1.length + 1) ^ d + 3)).take
          (c * (q.1.1.length + 1) ^ d + 3) = cfgOfMem (c * (q.1.1.length + 1) ^ d) q.2) &&
        (!(q.1.2.getD (2 * (c * (q.1.1.length + 1) ^ d + 3)) false) &&
          ((q.1.2.drop (2 * (c * (q.1.1.length + 1) ^ d + 3) + 1)).take
            (c * (q.1.1.length + 1) ^ d)).all (!·) &&
          ((q.1.2.drop (2 * (c * (q.1.1.length + 1) ^ d + 3) + 1 +
            c * (q.1.1.length + 1) ^ d)).take (c * (q.1.1.length + 1) ^ d + 1)).all (!·)))
      (encPair encIn encBits) encBool := by
    have h1 := ComputableInPolyTime.fst encIn encBits
    have h2 := ComputableInPolyTime.snd encIn encBits
    have hs1 := hs.comp h1
    have hcfg : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          cfgOfMem (c * (q.1.1.length + 1) ^ d) q.2) (encPair encIn encBits) encBits :=
      computableInPolyTime_cfgOfMem hs1 h2
    have hz1 := hzeroQ.comp h1
    have hv1 := hv.comp h1
    have hc1 : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          decide (q.2.length ≤ c * (q.1.1.length + 1) ^ d)) (encPair encIn encBits) encBool := by
      have h2l : ComputableInPolyTime (fun q : (List Bool × List Bool) × List Bool => q.2.length)
          (encPair encIn encBits) encUnary := ComputableInPolyTime.length_bits.comp h2
      fun_prop
    have hc2 : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool =>
          decide ((q.1.2.drop (c * (q.1.1.length + 1) ^ d + 3)).take
            (c * (q.1.1.length + 1) ^ d + 3) = cfgOfMem (c * (q.1.1.length + 1) ^ d) q.2))
        (encPair encIn encBits) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hz1)
  have hquery_branch : ComputableInPolyTime
      (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
        let s := c * (r.1.1.length + 1) ^ d
        let w := s + 3
        let v := (r.1.2.drop w).take w
        let b := r.1.2.getD (2 * w) false
        let q := (r.1.2.drop (2 * w + 1)).take s
        let ulen := (r.1.2.drop (2 * w + 1 + s)).take (s + 1)
        decide (r.2.1.length ≤ s) && decide (r.2.2.1.length ≤ s) && decide (r.2.2.2.length ≤ s) &&
          decide (q = r.2.1 ++ List.replicate (s - r.2.1.length) false) &&
          decide (ulen = (List.range (s + 1)).map fun k => decide (k = r.2.1.length)) &&
          decide (v = cfgOfMem s (if b then r.2.2.2 else r.2.2.1)))
      (encPair encIn encQ) encBool := by
    let encR := encPair encIn encQ
    have hr1 := ComputableInPolyTime.fst encIn encQ
    have hr2 := ComputableInPolyTime.snd encIn encQ
    have hq0 := (ComputableInPolyTime.fst encBits (encPair encBits encBits)).comp hr2
    have hm0 := (ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hr2)
    have hm1 := (ComputableInPolyTime.snd encBits encBits).comp
      ((ComputableInPolyTime.snd encBits (encPair encBits encBits)).comp hr2)
    have hs1 := hs.comp hr1
    have hv1 := hv.comp hr1
    have hb1 := hb.comp hr1
    have hq1 := hq.comp hr1
    have hu1 := hulen.comp hr1
    have hulen_exp : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          (List.range (c * (r.1.1.length + 1) ^ d + 1)).map fun k => decide (k = r.2.1.length))
        encR encBits := by
      have hm := ComputableInPolyTime.mapWith
        (by fun_prop : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = p.1))
          (encPair encUnary encUnary) encBool)
        (ComputableInPolyTime.length_bits.comp hq0)
        (by fun_prop : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            List.range (c * (r.1.1.length + 1) ^ d + 1)) encR (encList encUnary))
      exact (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp hm
    have hsel : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          if r.1.2.getD (2 * (c * (r.1.1.length + 1) ^ d + 3)) false then r.2.2.2 else r.2.2.1)
        encR encBits := hb1.ite' hm1 hm0
    have hcfg : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          cfgOfMem (c * (r.1.1.length + 1) ^ d)
            (if r.1.2.getD (2 * (c * (r.1.1.length + 1) ^ d + 3)) false then r.2.2.2 else r.2.2.1))
        encR encBits :=
      computableInPolyTime_cfgOfMem hs1 hsel
    have hqpad : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          r.2.1 ++ List.replicate (c * (r.1.1.length + 1) ^ d - r.2.1.length) false)
        encR encBits := by
      have hql : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) => r.2.1.length)
          encR encUnary := ComputableInPolyTime.length_bits.comp hq0
      have hrep : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
            List.replicate (c * (r.1.1.length + 1) ^ d - r.2.1.length) false)
          encR encBits := by fun_prop
      exact ComputableInPolyTime.bitsAppend hq0 hrep
    have hc1 : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          decide (r.2.1.length ≤ c * (r.1.1.length + 1) ^ d)) encR encBool := by
      have := ComputableInPolyTime.length_bits.comp hq0; fun_prop
    have hc2 : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          decide (r.2.2.1.length ≤ c * (r.1.1.length + 1) ^ d)) encR encBool := by
      have := ComputableInPolyTime.length_bits.comp hm0; fun_prop
    have hc3 : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          decide (r.2.2.2.length ≤ c * (r.1.1.length + 1) ^ d)) encR encBool := by
      have := ComputableInPolyTime.length_bits.comp hm1; fun_prop
    have hc4 : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          decide ((r.1.2.drop (2 * (c * (r.1.1.length + 1) ^ d + 3) + 1)).take
            (c * (r.1.1.length + 1) ^ d) =
            r.2.1 ++ List.replicate (c * (r.1.1.length + 1) ^ d - r.2.1.length) false))
        encR encBool := by fun_prop
    have hc5 : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          decide ((r.1.2.drop (2 * (c * (r.1.1.length + 1) ^ d + 3) + 1 +
            c * (r.1.1.length + 1) ^ d)).take (c * (r.1.1.length + 1) ^ d + 1) =
            (List.range (c * (r.1.1.length + 1) ^ d + 1)).map fun k => decide (k = r.2.1.length)))
        encR encBool := by fun_prop
    have hc6 : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × (List Bool × List Bool × List Bool) =>
          decide ((r.1.2.drop (c * (r.1.1.length + 1) ^ d + 3)).take
            (c * (r.1.1.length + 1) ^ d + 3) =
            cfgOfMem (c * (r.1.1.length + 1) ^ d)
              (if r.1.2.getD (2 * (c * (r.1.1.length + 1) ^ d + 3)) false
               then r.2.2.2 else r.2.2.1)))
        encR encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)).prod hc4)).prod
          hc5)).prod hc6)
  have hhalt_branch : ComputableInPolyTime
      (fun r : (List Bool × List Bool) × Bool =>
        decide ((r.1.2.drop (c * (r.1.1.length + 1) ^ d + 3)).take
          (c * (r.1.1.length + 1) ^ d + 3) = haltCfg (c * (r.1.1.length + 1) ^ d) r.2) &&
        (!(r.1.2.getD (2 * (c * (r.1.1.length + 1) ^ d + 3)) false) &&
          ((r.1.2.drop (2 * (c * (r.1.1.length + 1) ^ d + 3) + 1)).take
            (c * (r.1.1.length + 1) ^ d)).all (!·) &&
          ((r.1.2.drop (2 * (c * (r.1.1.length + 1) ^ d + 3) + 1 +
            c * (r.1.1.length + 1) ^ d)).take (c * (r.1.1.length + 1) ^ d + 1)).all (!·)))
      (encPair encIn encBool) encBool := by
    have h1 := ComputableInPolyTime.fst encIn encBool
    have h2 := ComputableInPolyTime.snd encIn encBool
    have hhc : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × Bool => haltCfg (c * (r.1.1.length + 1) ^ d) r.2)
        (encPair encIn encBool) encBits := by
      unfold haltCfg
      have hrep : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × Bool =>
            List.replicate (c * (r.1.1.length + 1) ^ d + 1) false)
          (encPair encIn encBool) encBits := by fun_prop
      have hpair : ComputableInPolyTime
          (fun r : (List Bool × List Bool) × Bool => [true, r.2])
          (encPair encIn encBool) encBits :=
        (Turing.MultiTapeTM.bits_encList_polyTime encBool).2.comp (by fun_prop)
      exact ComputableInPolyTime.bitsAppend hpair hrep
    have hv1 := hv.comp h1; have hz1 := hzeroQ.comp h1
    have heq_h : ComputableInPolyTime
        (fun r : (List Bool × List Bool) × Bool =>
          decide ((r.1.2.drop (c * (r.1.1.length + 1) ^ d + 3)).take
            (c * (r.1.1.length + 1) ^ d + 3) = haltCfg (c * (r.1.1.length + 1) ^ d) r.2))
        (encPair encIn encBool) encBool := by fun_prop
    exact ComputableInPolyTime.bool_and.comp (heq_h.prod hz1)
  let queryF (p : List Bool × List Bool) (q : List Bool × List Bool × List Bool) : Bool :=
    let s := c * (p.1.length + 1) ^ d
    let w := s + 3
    let v := (p.2.drop w).take w
    let b := p.2.getD (2 * w) false
    let qv := (p.2.drop (2 * w + 1)).take s
    let ulen := (p.2.drop (2 * w + 1 + s)).take (s + 1)
    decide (q.1.length ≤ s) && decide (q.2.1.length ≤ s) && decide (q.2.2.length ≤ s) &&
      decide (qv = q.1 ++ List.replicate (s - q.1.length) false) &&
      decide (ulen = (List.range (s + 1)).map fun k => decide (k = q.1.length)) &&
      decide (v = cfgOfMem s (if b then q.2.2 else q.2.1))
  let haltF (p : List Bool × List Bool) (b : Bool) : Bool :=
    decide ((p.2.drop (c * (p.1.length + 1) ^ d + 3)).take
      (c * (p.1.length + 1) ^ d + 3) = haltCfg (c * (p.1.length + 1) ^ d) b) &&
    (!(p.2.getD (2 * (c * (p.1.length + 1) ^ d + 3)) false) &&
      ((p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1)).take
        (c * (p.1.length + 1) ^ d)).all (!·) &&
      ((p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1 +
        c * (p.1.length + 1) ^ d)).take (c * (p.1.length + 1) ^ d + 1)).all (!·))
  let nextF (p : List Bool × List Bool) (m : List Bool) : Bool :=
    decide (m.length ≤ c * (p.1.length + 1) ^ d) &&
    decide ((p.2.drop (c * (p.1.length + 1) ^ d + 3)).take
      (c * (p.1.length + 1) ^ d + 3) = cfgOfMem (c * (p.1.length + 1) ^ d) m) &&
    (!(p.2.getD (2 * (c * (p.1.length + 1) ^ d + 3)) false) &&
      ((p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1)).take
        (c * (p.1.length + 1) ^ d)).all (!·) &&
      ((p.2.drop (2 * (c * (p.1.length + 1) ^ d + 3) + 1 +
        c * (p.1.length + 1) ^ d)).take (c * (p.1.length + 1) ^ d + 1)).all (!·))
  have hrest_elim := ComputableInPolyTime.sumElimSnd (left := queryF) (right := haltF)
    hquery_branch hhalt_branch
  have hall_elim := ComputableInPolyTime.sumElimSnd (left := nextF)
    (right := fun p (s : (List Bool × List Bool × List Bool) ⊕ Bool) =>
      s.elim (queryF p) (haltF p)) hnext_branch hrest_elim
  have hstep_branch := hall_elim.comp (ComputableInPolyTime.id'.prod hact_sum)
  have huveq : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        p.2.take (c * (p.1.length + 1) ^ d + 3) ==
          (p.2.drop (c * (p.1.length + 1) ^ d + 3)).take (c * (p.1.length + 1) ^ d + 3))
      encIn encBool :=
    (by fun_prop : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide
        (p.2.take (c * (p.1.length + 1) ^ d + 3) =
          (p.2.drop (c * (p.1.length + 1) ^ d + 3)).take (c * (p.1.length + 1) ^ d + 3)))
      encIn encBool).of_enc_eq fun _ =>
        congrArg encBool (by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff])
  exact (huveq.ite' hzeroQ
    (hisRun.ite' hstep_branch (ComputableInPolyTime.const false))).of_enc_eq fun p => by
      dsimp only [Function.comp_def, edgeTestMachine]
      by_cases huv : (p.2.take (c * (p.1.length + 1) ^ d + 3) ==
          (p.2.drop (c * (p.1.length + 1) ^ d + 3)).take (c * (p.1.length + 1) ^ d + 3)) = true
      · simp [huv]
      · simp only [huv, Bool.false_eq_true, ↓reduceIte]
        by_cases hr : isRunningCfg (c * (p.1.length + 1) ^ d)
            (p.2.take (c * (p.1.length + 1) ^ d + 3)) = true
        · simp only [hr, ↓reduceIte]
          cases M.step (p.1, decodeRunningMem (p.2.take (c * (p.1.length + 1) ^ d + 3))) <;> rfl
        · simp [hr]


end Papers.arxiv_2504_19470
