module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Size

/-!
# Logarithmic-Space List and Range Combinators

This module develops general streaming combinators for `Turing.MultiTapeTM.ComputableInLogSpace`
on framed lists, bit strings, and unary-bounded ranges:

- `logspace_listFlatten`: flattening a framed list of framed lists (`List.flatten`) via a
  2-state finite-state transducer.
- `logspace_listBoolToBits`: decoding a framed list of Booleans to a raw bit word via a 3-state
  finite-state transducer.
- `logspace_bitsFindTrue`: counting leading `false` bits (`takeWhile (!·)`) in unary via a
  2-state transducer.
- `logspace_pairRange`: streaming `(a, n) ↦ (List.range n).map (fun i => (a, i))` via a 4-register
  `CounterProgram`.
- `logspace_listMap`: mapping any `ComputableInLogSpace` function over a framed list via a
  `QueryMachine` simulating the universal multi-tape machine on each frame in turn.
- Derived combinators `logspace_map_range`, `logspace_flatMap_range`, `logspace_mapToBits_range`,
  `logspace_any_range`, `logspace_all_range`, `logspace_findMin_range`, `logspace_bitsEq`, and
  `logspace_binaryToUnary_of_lt`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing MultiTapeTM CounterProgram CounterProgram.Instr CounterProgram.Expr CounterProgram.Words

/-! ### Finite-State Transducer Combinators -/

/-- A 2-state transducer that unframes every outer frame in a concatenated sequence of frames. -/
private def unframeAllT : Transducer Bool Bool where
  q₀ := false
  step
    | false, true => (true, [])
    | false, false => (false, [])
    | true, b => (false, [b])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem unframeAllT_run_frame (w rest : List Bool) :
    unframeAllT.run false (frame w ++ rest) = w ++ unframeAllT.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simpa [frame_cons, Transducer.run_cons, unframeAllT] using ih

/-- Flattening a framed list of framed lists is computable in logarithmic space. -/
theorem logspace_listFlatten {α : Type} (enc : α ↪ List Bool) :
    ComputableInLogSpace (List.flatten (α := α)) (encList (encList enc)) (encList enc) :=
  unframeAllT.computableInLogSpace fun l => by
    induction l with
    | nil => rfl
    | cons xs l ih =>
      change encList enc (xs ++ l.flatten) =
        unframeAllT.run false (frame (encList enc xs) ++ encList (encList enc) l)
      rw [encList_append, unframeAllT_run_frame]
      exact congrArg (encList enc xs ++ ·) ih

/-- A 3-state transducer decoding `encList encBool` (`[true, b, false]`) to `encBits`. -/
private def listBoolToBitsT : Transducer Bool (Fin 3) where
  q₀ := 0
  step
    | ⟨0, _⟩, true => (1, [])
    | ⟨0, _⟩, false => (0, [])
    | ⟨1, _⟩, b => (2, [b])
    | ⟨2, _⟩, _ => (0, [])
  final _ := []
  length_step_le q b := by fin_cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem listBoolToBitsT_run (bs : List Bool) :
    listBoolToBitsT.run 0 (encList encBool bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [encList_cons]
    change listBoolToBitsT.run 0 (true :: b :: false :: encList encBool bs) = b :: bs
    rw [Transducer.run_cons, Transducer.run_cons, Transducer.run_cons]
    exact congrArg (b :: ·) ih

/-- Converting a framed list of Booleans to a raw bit word is computable in logarithmic space. -/
theorem logspace_listBoolToBits :
    ComputableInLogSpace (fun bs : List Bool => bs) (encList encBool) encBits :=
  listBoolToBitsT.computableInLogSpace fun bs => (listBoolToBitsT_run bs).symm

/-- A 2-state transducer counting leading `false` bits in unary (`(bs.takeWhile (!·)).length`). -/
private def bitsFindTrueT : Transducer Bool Bool where
  q₀ := false
  step
    | false, false => (false, [true])
    | false, true => (true, [])
    | true, _ => (true, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem bitsFindTrueT_run_true (bs : List Bool) :
    bitsFindTrueT.run true bs = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simpa [Transducer.run_cons, bitsFindTrueT] using ih

private theorem bitsFindTrueT_run_false (bs : List Bool) :
    bitsFindTrueT.run false bs = List.replicate (bs.takeWhile (!·)).length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · rw [Transducer.run_cons]
      change true :: bitsFindTrueT.run false bs = _
      rw [ih]
      simp [List.replicate_succ]
    · rw [Transducer.run_cons]
      change bitsFindTrueT.run true bs = _
      rw [bitsFindTrueT_run_true]
      simp

/-- Counting leading `false` bits in unary is computable in logarithmic space. -/
theorem logspace_bitsFindTrue :
    ComputableInLogSpace (fun bs : List Bool => (bs.takeWhile (!·)).length) encBits encUnary :=
  bitsFindTrueT.computableInLogSpace fun bs => (bitsFindTrueT_run_false bs).symm

/-! ### Pairing an Input with a Unary Range (`CounterProgram`) -/

/-- Counter program streaming `(frame w ++ 1^n) ↦ encList (encPair encBits encUnary) [(w, i)]`.
Registers: `0 = |w|`, `1 = n`, `2 = outer i`, `3 = inner j`. -/
private def pairRangeProgram : CounterProgram where
  code := List.flatten [
    headerCode,
    forCode 4 2 (reg 1) 7 20,
    forCode 7 3 (add (mul (const 2) (reg 0)) (const 1)) 10 14,
    [emit true 11, read (reg 3) 12 13 13, emit true 9, emit false 9],
    forCode 14 3 (reg 2) 17 19,
    [emit true 18, emit true 16],
    [emit false 6],
    [halt []]]
  registers := 4

private theorem bounded4_ls {B a₀ a₁ a₂ a₃ : ℕ}
    (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B) (h₃ : a₃ ≤ B) :
    ∀ r ∈ [a₀, a₁, a₂, a₃], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem doubled_eq_range_flatMap (v : List Bool) :
    doubled v =
      (List.range v.length).flatMap fun j => [true, v[j]?.getD false] := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [doubled_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    exact congrArg ([true, b] ++ ·) ih

private theorem doubled_replicate_true (i : ℕ) :
    doubled (List.replicate i true) =
      (List.range i).flatMap fun _ => [true, true] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ', doubled_append, List.range_succ, List.flatMap_append, ih]
    rfl

private theorem reachesOut_pairRangeProgram (w : List Bool) (n : ℕ) :
    let X := frame w ++ List.replicate n true
    let B := X.length + 1
    ∃ regs, pairRangeProgram.ReachesOut X (pairRangeProgram.Active B) pairRangeProgram.init
      (20, regs)
      ((List.range n).flatMap fun i => frame (frame w ++ List.replicate i true)) ∧
      ∀ r ∈ regs, r ≤ B := by
  intro X B
  have hXlen : X.length = 2 * w.length + 1 + n := by
    simp [X, length_frame]
  have hB : 2 * w.length + 1 + n ≤ B := by omega
  have hhead : pairRangeProgram.ReachesOut X (pairRangeProgram.Active B) (0, [0, 0, 0, 0])
      (4, [w.length, n, 0, 0]) [] :=
    reachesOut_header (P := pairRangeProgram) (w := w) (k := n) (codeAt_of_prefix ⟨_, rfl⟩) hB
  have hout : pairRangeProgram.CodeAt 4 (forCode 4 2 (reg 1) 7 20) := codeAt_of_prefix ⟨_, rfl⟩
  have hin1 : pairRangeProgram.CodeAt 7
      (forCode 7 3 (add (mul (const 2) (reg 0)) (const 1)) 10 14) := codeAt_of_prefix ⟨_, rfl⟩
  have hin2 : pairRangeProgram.CodeAt 14 (forCode 14 3 (reg 2) 17 19) := codeAt_of_prefix ⟨_, rfl⟩
  obtain ⟨regs, hloop, hinv⟩ := reachesOut_forCode (w := X) (B := B) hout (N := n)
    (fun i regs => ∃ m, regs = [w.length, n, i, m] ∧ i ≤ n ∧ m ≤ B)
    (fun i => frame (frame w ++ List.replicate i true)) (by omega)
    (fun i regs h => by
      obtain ⟨m, rfl, hi, hm⟩ := h
      exact ⟨rfl, rfl, by simp, bounded4_ls (by omega) (by omega) (by omega) hm⟩)
    (fun i hi regs h => by
      obtain ⟨m, rfl, -, hm⟩ := h
      -- Inner loop 1: emit `doubled (frame w)` by scanning positions `0 .. 2*|w|`.
      obtain ⟨regs1, hloop1, hinv1⟩ := reachesOut_forCode (w := X) (B := B) hin1
        (N := 2 * w.length + 1)
        (fun j regs => regs = [w.length, n, i, j] ∧ j ≤ 2 * w.length + 1)
        (fun j => [true, (frame w)[j]?.getD false]) (by omega)
        (fun j regs hj => by
          obtain ⟨rfl, hjl⟩ := hj
          exact ⟨rfl, rfl, by simp, bounded4_ls (by omega) (by omega) (by omega) (by omega)⟩)
        (fun j hj regs hje => by
          obtain ⟨rfl, -⟩ := hje
          have hb := bounded4_ls (B := B) (a₀ := w.length) (a₁ := n) (a₂ := i) (a₃ := j)
            (by omega) (by omega) (by omega) (by omega)
          have hget : X[j]? = (frame w)[j]? :=
            List.getElem?_append_left (by rw [length_frame]; exact hj)
          have hlt : j < (frame w).length := by rw [length_frame]; exact hj
          refine ⟨[w.length, n, i, j], ?_, rfl, hb, by simp; omega⟩
          refine ReachesOut.emit (show pairRangeProgram.instr 10 = _ from rfl) hb ?_
          refine ReachesOut.read (show pairRangeProgram.instr 11 = _ from rfl) hb ?_
          simp only [eval_reg, List.getD_cons_zero, List.getD_cons_succ, hget,
            List.getElem?_eq_getElem hlt, Option.getD_some]
          cases (frame w)[j]
          · exact ReachesOut.emit (show pairRangeProgram.instr 13 = _ from rfl) hb
              (ReachesOut.refl _)
          · exact ReachesOut.emit (show pairRangeProgram.instr 12 = _ from rfl) hb
              (ReachesOut.refl _))
        [w.length, n, i, m] (bounded4_ls (by omega) (by omega) (by omega) hm) (by simp)
      obtain ⟨rfl, -⟩ := hinv1
      -- Inner loop 2: emit `doubled (List.replicate i true)` (`i` pairs `[true, true]`).
      obtain ⟨regs2, hloop2, hinv2⟩ := reachesOut_forCode (w := X) (B := B) hin2 (N := i)
        (fun j regs => regs = [w.length, n, i, j] ∧ j ≤ i)
        (fun _ => [true, true]) (by omega)
        (fun j regs hj => by
          obtain ⟨rfl, hjl⟩ := hj
          exact ⟨rfl, rfl, by simp, bounded4_ls (by omega) (by omega) (by omega) (by omega)⟩)
        (fun j hj regs hje => by
          obtain ⟨rfl, -⟩ := hje
          have hb := bounded4_ls (B := B) (a₀ := w.length) (a₁ := n) (a₂ := i) (a₃ := j)
            (by omega) (by omega) (by omega) (by omega)
          refine ⟨[w.length, n, i, j], ?_, rfl, hb, by simp; omega⟩
          exact ReachesOut.emit (show pairRangeProgram.instr 17 = _ from rfl) hb
            (ReachesOut.emit (show pairRangeProgram.instr 18 = _ from rfl) hb
              (ReachesOut.refl _)))
        [w.length, n, i, 2 * w.length + 1]
        (bounded4_ls (by omega) (by omega) (by omega) (by omega)) (by simp)
      obtain ⟨rfl, -⟩ := hinv2
      have hb2 := bounded4_ls (B := B) (a₀ := w.length) (a₁ := n) (a₂ := i) (a₃ := i)
        (by omega) (by omega) (by omega) (by omega)
      have hend : pairRangeProgram.ReachesOut X (pairRangeProgram.Active B)
          (19, [w.length, n, i, i]) (6, [w.length, n, i, i]) [false] :=
        ReachesOut.emit (show pairRangeProgram.instr 19 = _ from rfl) hb2 (ReachesOut.refl _)
      have htot := (hloop1.trans hloop2).trans hend
      have hout_eq :
          ((List.range (2 * w.length + 1)).flatMap fun j => [true, (frame w)[j]?.getD false]) ++
            ((List.range i).flatMap fun _ => [true, true]) ++ [false] =
          frame (frame w ++ List.replicate i true) := by
        rw [frame_eq_doubled (frame w ++ List.replicate i true), doubled_append,
          doubled_eq_range_flatMap, length_frame, doubled_replicate_true]
      refine ⟨[w.length, n, i, i], htot.of_eq hout_eq, rfl, hb2,
        ⟨i, by simp, by omega, by omega⟩⟩)
    [w.length, n, 0, 0] (bounded4_ls (by omega) (by omega) (by omega) (by omega))
    ⟨0, by simp, Nat.zero_le _, by omega⟩
  obtain ⟨m, rfl, -, hm⟩ := hinv
  exact ⟨_, hhead.trans hloop, bounded4_ls (by omega) (by omega) (by omega) hm⟩

/-- Pairing an input `a` with each index `i ∈ [0, n)` is computable in logarithmic space. -/
theorem logspace_pairRange {α : Type} (enc : α ↪ List Bool) :
    ComputableInLogSpace (fun p : α × ℕ => (List.range p.2).map fun i => (p.1, i))
      (encPair enc encUnary) (encList (encPair enc encUnary)) := by
  refine pairRangeProgram.computableInLogSpace_of_reachesOut 1 fun ⟨a, n⟩ => ?_
  rw [pow_one]
  obtain ⟨regs, hreach, hregs⟩ := reachesOut_pairRangeProgram (enc a) n
  refine ⟨(20, regs), _, [], hreach, rfl, ?_, hregs⟩
  rw [List.append_nil]
  change ((List.range n).map fun i => (a, i)).flatMap
      (frame ∘ encPair enc encUnary) = _
  rw [List.flatMap_map]
  rfl

/-! ### Mapping Any LogSpace Function Over a Framed List (`QueryMachine`) -/

section ListMap

/-- State of the streaming list-map query machine: `((phase, off), (len, cfg))`.
- `phase = 0`: check if a frame starts at offset `off`.
- `phase = 1`: measure the length `len` of the frame starting at `off`.
- `phase = 2`: simulate `df` step by step on the frame `[off, len]`.
- `phase = 3`: halted. -/
private abbrev MapState : Type := (ℕ × ℕ) × (ℕ × Universal.SCfg)

private abbrev encMapState : MapState ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encNat Universal.eCfg)

private def mapQuery (s : MapState) : ℕ :=
  if s.1.1 = 0 then s.1.2
  else if s.1.1 = 1 then s.1.2 + 2 * s.2.1
  else if s.1.1 = 2 then s.1.2 + 2 * (s.2.2.inputPos - 1) + 1
  else 0

private def mapSym (len : ℕ) (pos : ℕ) (b : Option Bool) : Option ℕ :=
  if 1 ≤ pos ∧ pos ≤ len then b.map Universal.eBit else none

private def mapNext (df : Universal.Desc) (p : MapState × Option Bool) : MapState :=
  let s := p.1
  let b := p.2
  if s.1.1 = 0 then
    if b.isSome then ((1, s.1.2), (0, Universal.init df))
    else ((3, s.1.2), (0, Universal.init df))
  else if s.1.1 = 1 then
    if b = some true then ((1, s.1.2), (s.2.1 + 1, s.2.2))
    else ((2, s.1.2), (s.2.1, Universal.init df))
  else if s.1.1 = 2 then
    if s.2.2.state.isSome then
      ((2, s.1.2), (s.2.1, (Universal.stepWith df s.2.2 (mapSym s.2.1 s.2.2.inputPos b)).1))
    else
      ((0, s.1.2 + 2 * s.2.1 + 1), (0, Universal.init df))
  else s

private def mapEmit (df : Universal.Desc) (p : MapState × Option Bool) : List Bool :=
  let s := p.1
  let b := p.2
  if s.1.1 = 2 then
    if s.2.2.state.isSome then
      match (Universal.stepWith df s.2.2 (mapSym s.2.1 s.2.2.inputPos b)).2 with
      | none => []
      | some n => [true, decide (n ≠ 0)]
    else [false]
  else []

private def mapHalted (s : MapState) : Bool := decide (s.1.1 = 3)

private def listMapMachine (df : Universal.Desc) : QueryMachine MapState where
  init := ((0, 0), (0, Universal.init df))
  query := mapQuery
  next := mapNext df
  emit := mapEmit df
  halted := mapHalted
  finish _ := []

/-! #### Linear-Space Certificates for `listMapMachine` -/

private theorem cfg_inputPos_inSpace :
    ComputableInSpace Universal.SCfg.inputPos Universal.eCfg encNat
      fun c => (Universal.eCfg c).length := by
  have h1 : ComputableInSpace
      (fun c : Universal.SCfg => (c.state, (c.inputPos, c.workTapes)))
      Universal.eCfg (encPair Universal.eSym (encPair encNat (encList Universal.eTape)))
      fun c => (Universal.eCfg c).length :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  exact ComputableInSpace.fst' (ComputableInSpace.snd' h1)

private theorem cfg_state_inSpace :
    ComputableInSpace Universal.SCfg.state Universal.eCfg Universal.eSym
      fun c => (Universal.eCfg c).length :=
  ComputableInSpace.of_inO Universal.state_inO

private theorem mapQuery_inSpace :
    ComputableInSpace mapQuery encMapState encNat fun s => (encMapState s).length := by
  open ComputableInSpace in
  have hph := fst' (fst (encPair encNat encNat) (encPair encNat Universal.eCfg))
  have hoff := snd' (fst (encPair encNat encNat) (encPair encNat Universal.eCfg))
  have hlen := fst' (snd (encPair encNat encNat) (encPair encNat Universal.eCfg))
  have hcfg := snd' (snd (encPair encNat encNat) (encPair encNat Universal.eCfg))
  have hpos := budget_comp_linear cfg_inputPos_inSpace hcfg
  have heq0 := budget_natEq hph (budget_const 0)
  have heq1 := budget_natEq hph (budget_const 1)
  have heq2 := budget_natEq hph (budget_const 2)
  have h1 := budget_natAdd hoff (budget_natMul (budget_const 2) hlen)
  have h2 := budget_natAdd (budget_natAdd hoff
    (budget_natMul (budget_const 2) (budget_natPred hpos))) (budget_const 1)
  exact (budget_ite heq0 hoff (budget_ite heq1 h1 (budget_ite heq2 h2 (budget_const 0)))).of_enc_eq
    fun s => by simp [mapQuery]

private theorem mapHalted_inSpace :
    ComputableInSpace mapHalted encMapState encBool fun s => (encMapState s).length := by
  open ComputableInSpace in
  have hph := fst' (fst (encPair encNat encNat) (encPair encNat Universal.eCfg))
  exact budget_natEq hph (budget_const 3)

private theorem mapSym_inSpace :
    ComputableInSpace
      (fun p : MapState × Option Bool => mapSym p.1.2.1 p.1.2.2.inputPos p.2)
      (QueryMachine.encStateRead encMapState) Universal.eSym
      fun p => (QueryMachine.encStateRead encMapState p).length := by
  open ComputableInSpace in
  let Bs : MapState × Option Bool → ℕ :=
    fun p => (QueryMachine.encStateRead encMapState p).length
  have hs : ComputableInSpace (fun p : MapState × Option Bool => p.1)
      (QueryMachine.encStateRead encMapState) encMapState Bs :=
    fst encMapState (encOption encBool)
  have hb : ComputableInSpace (fun p : MapState × Option Bool => p.2)
      (QueryMachine.encStateRead encMapState) (encOption encBool) Bs :=
    snd encMapState (encOption encBool)
  have hlen : ComputableInSpace (fun p : MapState × Option Bool => p.1.2.1)
      (QueryMachine.encStateRead encMapState) encNat Bs :=
    fst' (snd' hs)
  have hcfg : ComputableInSpace (fun p : MapState × Option Bool => p.1.2.2)
      (QueryMachine.encStateRead encMapState) Universal.eCfg Bs :=
    snd' (snd' hs)
  have hpos : ComputableInSpace (fun p : MapState × Option Bool => p.1.2.2.inputPos)
      (QueryMachine.encStateRead encMapState) encNat Bs :=
    budget_comp_linear cfg_inputPos_inSpace hcfg
  have hc0 : ComputableInSpace (fun _ : MapState × Option Bool => (0 : ℕ))
      (QueryMachine.encStateRead encMapState) encNat Bs := budget_const 0
  have hge1 : ComputableInSpace (fun p : MapState × Option Bool => decide (0 < p.1.2.2.inputPos))
      (QueryMachine.encStateRead encMapState) encBool Bs :=
    budget_natLt hc0 hpos
  have hle : ComputableInSpace
      (fun p : MapState × Option Bool => decide (p.1.2.2.inputPos < p.1.2.1 + 1))
      (QueryMachine.encStateRead encMapState) encBool Bs :=
    budget_natLt hpos (budget_natSucc hlen)
  have hinB : ComputableInSpace
      (fun p : MapState × Option Bool =>
        decide (0 < p.1.2.2.inputPos) && decide (p.1.2.2.inputPos < p.1.2.1 + 1))
      (QueryMachine.encStateRead encMapState) encBool Bs :=
    budget_finite (encC := encBool) (fun q : Bool × Bool => q.1 && q.2) (budget_prod hge1 hle)
  have hmapb : ComputableInSpace (fun p : MapState × Option Bool => p.2.map Universal.eBit)
      (QueryMachine.encStateRead encMapState) Universal.eSym Bs :=
    budget_finite (encC := Universal.eSym) (fun o : Option Bool => o.map Universal.eBit) hb
  have hnone : ComputableInSpace (fun _ : MapState × Option Bool => (none : Option ℕ))
      (QueryMachine.encStateRead encMapState) Universal.eSym Bs :=
    budget_const none
  refine (budget_ite hinB hmapb hnone).of_enc_eq fun p => congrArg Universal.eSym ?_
  simp only [mapSym]
  by_cases h : 1 ≤ p.1.2.2.inputPos ∧ p.1.2.2.inputPos ≤ p.1.2.1
  · have h1 : 0 < p.1.2.2.inputPos := by omega
    have h2 : p.1.2.2.inputPos < p.1.2.1 + 1 := by omega
    simp [h, h1, h2]
  · have hnot : ¬ (0 < p.1.2.2.inputPos ∧ p.1.2.2.inputPos < p.1.2.1 + 1) := by omega
    simp only [h, ↓reduceIte]
    by_cases h1 : 0 < p.1.2.2.inputPos
    · have h2 : ¬ p.1.2.2.inputPos < p.1.2.1 + 1 := fun hc => hnot ⟨h1, hc⟩
      simp [h1, h2]
    · simp [h1]

private theorem mapStepWith_inSpace (df : Universal.Desc) :
    ComputableInSpace
      (fun p : MapState × Option Bool =>
        Universal.stepWith df p.1.2.2 (mapSym p.1.2.1 p.1.2.2.inputPos p.2))
      (QueryMachine.encStateRead encMapState)
      (encPair Universal.eCfg Universal.eSym)
      fun p => (QueryMachine.encStateRead encMapState p).length := by
  open ComputableInSpace in
  let Bs : MapState × Option Bool → ℕ :=
    fun p => (QueryMachine.encStateRead encMapState p).length
  have hs : ComputableInSpace (fun p : MapState × Option Bool => p.1)
      (QueryMachine.encStateRead encMapState) encMapState Bs :=
    fst encMapState (encOption encBool)
  have hcfg : ComputableInSpace (fun p : MapState × Option Bool => p.1.2.2)
      (QueryMachine.encStateRead encMapState) Universal.eCfg Bs :=
    snd' (snd' hs)
  have hdf : ComputableInSpace (fun _ : MapState × Option Bool => df)
      (QueryMachine.encStateRead encMapState) Universal.eDesc Bs :=
    budget_const df
  have hctx : ComputableInSpace
      (fun p : MapState × Option Bool =>
        ((df, p.1.2.2), mapSym p.1.2.1 p.1.2.2.inputPos p.2))
      (QueryMachine.encStateRead encMapState) Universal.eWCtx Bs :=
    budget_prod (budget_prod hdf hcfg) mapSym_inSpace
  have hsw : ComputableInSpace
      (fun c : Universal.WCtx => Universal.stepWith c.desc c.cfg c.sym)
      Universal.eWCtx (encPair Universal.eCfg Universal.eSym)
      fun c => (Universal.eWCtx c).length :=
    of_inO Universal.stepWith_inO
  exact (budget_comp_linear hsw hctx).of_enc_eq fun _ => rfl

private theorem mapNext_inSpace (df : Universal.Desc) :
    ComputableInSpace (mapNext df) (QueryMachine.encStateRead encMapState) encMapState
      fun p => (QueryMachine.encStateRead encMapState p).length := by
  open ComputableInSpace in
  let Bs : MapState × Option Bool → ℕ := fun p => (QueryMachine.encStateRead encMapState p).length
  have hs := fst encMapState (encOption encBool)
  have hb := snd encMapState (encOption encBool)
  have hph := fst' (fst' hs)
  have hoff := snd' (fst' hs)
  have hlen := fst' (snd' hs)
  have hcfg := snd' (snd' hs)
  have hst := budget_comp_linear cfg_state_inSpace hcfg
  have hstep := fst' (mapStepWith_inSpace df)
  have hinit : ComputableInSpace (fun _ : MapState × Option Bool => Universal.init df)
      (QueryMachine.encStateRead encMapState) Universal.eCfg Bs :=
    budget_const (Universal.init df)
  have hc0 : ComputableInSpace (fun _ : MapState × Option Bool => (0 : ℕ))
      (QueryMachine.encStateRead encMapState) encNat Bs := budget_const 0
  have hc1 : ComputableInSpace (fun _ : MapState × Option Bool => (1 : ℕ))
      (QueryMachine.encStateRead encMapState) encNat Bs := budget_const 1
  have hc2 : ComputableInSpace (fun _ : MapState × Option Bool => (2 : ℕ))
      (QueryMachine.encStateRead encMapState) encNat Bs := budget_const 2
  have hc3 : ComputableInSpace (fun _ : MapState × Option Bool => (3 : ℕ))
      (QueryMachine.encStateRead encMapState) encNat Bs := budget_const 3
  have heq0 := budget_natEq hph hc0
  have heq1 := budget_natEq hph hc1
  have heq2 := budget_natEq hph hc2
  have hbSome := budget_finite (encC := encBool) Option.isSome hb
  have hbTrue := budget_finite (encC := encBool) (fun o : Option Bool => decide (o = some true)) hb
  have hstSome := budget_optionIsSome hst
  have hb0 := budget_ite hbSome
    (budget_prod (budget_prod hc1 hoff) (budget_prod hc0 hinit))
    (budget_prod (budget_prod hc3 hoff) (budget_prod hc0 hinit))
  have hb1 := budget_ite hbTrue
    (budget_prod (budget_prod hc1 hoff) (budget_prod (budget_natSucc hlen) hcfg))
    (budget_prod (budget_prod hc2 hoff) (budget_prod hlen hinit))
  have hnextOff := budget_natAdd (budget_natAdd hoff (budget_natMul hc2 hlen)) hc1
  have hb2 := budget_ite hstSome
    (budget_prod (budget_prod hc2 hoff) (budget_prod hlen hstep))
    (budget_prod (budget_prod hc0 hnextOff) (budget_prod hc0 hinit))
  exact (budget_ite heq0 hb0 (budget_ite heq1 hb1 (budget_ite heq2 hb2 hs))).of_enc_eq fun p =>
    congrArg encMapState <| by
      simp only [mapNext]
      by_cases h0 : p.1.1.1 = 0
      · simp only [h0, ↓reduceIte, decide_true]
      · by_cases h1 : p.1.1.1 = 1
        · simp only [h1, ↓reduceIte, decide_true]
          cases p.2 with
          | none => simp
          | some b => cases b <;> simp
        · by_cases h2 : p.1.1.1 = 2
          · simp only [h2, ↓reduceIte, decide_true]
            cases p.1.2.2.state <;> simp
          · simp [h0, h1, h2]

private theorem mapEmit_inSpace (df : Universal.Desc) :
    ComputableInSpace (mapEmit df) (QueryMachine.encStateRead encMapState) encBits
      fun p => (QueryMachine.encStateRead encMapState p).length := by
  open ComputableInSpace in
  have hs := fst encMapState (encOption encBool)
  have hph := fst' (fst' hs)
  have hcfg := snd' (snd' hs)
  have hst := budget_comp_linear cfg_state_inSpace hcfg
  have hout := snd' (mapStepWith_inSpace df)
  have heq2 := budget_natEq hph (budget_const 2)
  have hstSome := budget_optionIsSome hst
  have houtSome := budget_optionIsSome hout
  have houtVal := budget_optionGetD 0 hout
  have hisZero : ComputableInSpace (fun n : ℕ => decide (n = 0)) encUnary encBool
      fun n => (encUnary n).length :=
    of_inO (ComputableInO.of_linear
      (ComputableInDegree.of_isEmpty (encIn := encUnary)
        (f := fun n : ℕ => decide (n = 0)) fun n => by cases n <;> simp [encUnary_apply]))
  have houtNonzero : ComputableInSpace
      (fun p : MapState × Option Bool =>
        decide ((Universal.stepWith df p.1.2.2 (mapSym p.1.2.1 p.1.2.2.inputPos p.2)).2.getD 0 ≠ 0))
      (QueryMachine.encStateRead encMapState) encBool
      fun p => (QueryMachine.encStateRead encMapState p).length :=
    (budget_finite (encC := encBool) not (budget_comp_linear hisZero houtVal)).of_enc_eq fun p =>
      congrArg encBool <| by
        cases (Universal.stepWith df p.1.2.2 (mapSym p.1.2.1 p.1.2.2.inputPos p.2)).2.getD 0 <;>
          simp
  have hemitSym := budget_ite houtSome
    (budget_ite houtNonzero
      (budget_const (encB := encBits) [true, true])
      (budget_const (encB := encBits) [true, false]))
    (budget_const (encB := encBits) [])
  have hb2 := budget_ite hstSome hemitSym (budget_const (encB := encBits) [false])
  exact (budget_ite heq2 hb2 (budget_const [])).of_enc_eq fun p => congrArg encBits <| by
    simp only [mapEmit]
    by_cases h2 : p.1.1.1 = 2
    · simp only [h2, ↓reduceIte, decide_true]
      cases hst : p.1.2.2.state
      · simp
      · simp only [Option.isSome_some, ↓reduceIte]
        cases ho : (Universal.stepWith df p.1.2.2 (mapSym p.1.2.1 p.1.2.2.inputPos p.2)).2
        · simp
        · rename_i n
          cases n <;> simp
    · simp [h2]

/-! #### Run Correctness and Space Bound for `listMapMachine` -/

/-- One-step output formula for `QueryMachine.outputFrom` when `finish = fun _ => []`. -/
private theorem queryMachine_outputFrom_one {σ : Type*} (M : QueryMachine σ)
    (hfin : ∀ s, M.finish s = []) (w : List Bool) (s : σ) :
    M.outputFrom w s 1 = if M.halted s then [] else M.emit (s, M.read w s) := by
  simp only [QueryMachine.outputFrom, QueryMachine.output, hfin, List.append_nil,
    List.range_one, List.map_singleton, List.flatten_singleton, QueryMachine.run_zero]
  rfl

/-- Composition lemma for `QueryMachine.outputFrom` when `finish = fun _ => []`. -/
private theorem queryMachine_outputFrom_add {σ : Type*} (M : QueryMachine σ)
    (hfin : ∀ s, M.finish s = []) (w : List Bool) (s : σ) (t₁ t₂ : ℕ) :
    M.outputFrom w s (t₁ + t₂) =
      M.outputFrom w s t₁ ++ M.outputFrom w (M.runFrom w s t₁) t₂ := by
  simp only [QueryMachine.outputFrom, QueryMachine.output, hfin, List.append_nil,
    List.range_add, List.map_append, List.flatten_append, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  have hr : ({ M with init := s }).run w (t₁ + i) =
      ({ M with init := M.runFrom w s t₁ }).run w i := by
    change M.runFrom w s (t₁ + i) = M.runFrom w (M.runFrom w s t₁) i
    exact M.runFrom_add w s t₁ i
  simp only [Function.comp_apply, hr]
  rfl

/-- Measuring the frame `frame x` starting at `off` in `w` takes `x.length + 1` steps. -/
private theorem listMapMachine_scan (df : Universal.Desc) (w x : List Bool) (off : ℕ)
    (hslice : ∀ j ≤ x.length, w[off + 2 * j]? = some (decide (j < x.length))) :
    ∀ k ≤ x.length,
      (listMapMachine df).runFrom w ((1, off), (k, Universal.init df)) (x.length - k + 1) =
        ((2, off), (x.length, Universal.init df)) ∧
      (∀ t < x.length - k + 1,
        (listMapMachine df).halted
          ((listMapMachine df).runFrom w ((1, off), (k, Universal.init df)) t) = false) ∧
      (∀ t ≤ x.length - k + 1,
        let st := (listMapMachine df).runFrom w ((1, off), (k, Universal.init df)) t
        st.1.1 ≤ 2 ∧ st.1.2 = off ∧ st.2.1 ≤ x.length ∧ st.2.2 = Universal.init df) ∧
      (listMapMachine df).outputFrom w ((1, off), (k, Universal.init df))
        (x.length - k + 1) = [] := by
  intro k hk
  have hfin : ∀ s, (listMapMachine df).finish s = [] := fun _ => rfl
  induction hd : x.length - k generalizing k with
  | zero =>
    obtain rfl : k = x.length := by omega
    have hstep1 : (listMapMachine df).step w ((1, off), (x.length, Universal.init df)) =
        ((2, off), (x.length, Universal.init df)) := by
      simp [QueryMachine.step, QueryMachine.read, listMapMachine, mapHalted, mapQuery,
        hslice x.length le_rfl, mapNext]
    refine ⟨by simpa [QueryMachine.runFrom_succ] using hstep1, ?_, ?_, ?_⟩
    · intro t ht
      obtain rfl : t = 0 := by omega
      rfl
    · intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht'
      · rw [QueryMachine.runFrom_zero]
        dsimp only
        exact ⟨by omega, rfl, le_rfl, rfl⟩
      · obtain rfl : t = 1 := by omega
        rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstep1]
        dsimp only
        exact ⟨le_rfl, rfl, le_rfl, rfl⟩
    · rw [queryMachine_outputFrom_one _ hfin]
      simp [listMapMachine, mapHalted, mapEmit]
  | succ d ih =>
    have hklt : k < x.length := by omega
    have hstep1 : (listMapMachine df).step w ((1, off), (k, Universal.init df)) =
        ((1, off), (k + 1, Universal.init df)) := by
      simp [QueryMachine.step, QueryMachine.read, listMapMachine, mapHalted, mapQuery,
        hslice k hk, hklt, mapNext]
    have hrun1 : (listMapMachine df).runFrom w ((1, off), (k, Universal.init df)) 1 =
        ((1, off), (k + 1, Universal.init df)) := hstep1
    obtain ⟨hrun, hnh, hinv, hout⟩ := ih (k + 1) (by omega) (by omega)
    have hrun' : (listMapMachine df).runFrom w ((1, off), (k, Universal.init df)) (d + 1 + 1) =
        ((2, off), (x.length, Universal.init df)) := by
      rw [show d + 1 + 1 = 1 + (d + 1) by omega, QueryMachine.runFrom_add, hrun1, hrun]
    refine ⟨hrun', ?_, ?_, ?_⟩
    · intro t ht
      rcases t with _ | t
      · rfl
      · rw [show t + 1 = 1 + t by omega, QueryMachine.runFrom_add, hrun1]
        exact hnh t (by omega)
    · intro t ht
      rcases t with _ | t
      · rw [QueryMachine.runFrom_zero]
        dsimp only
        exact ⟨by omega, rfl, hk, rfl⟩
      · rw [show t + 1 = 1 + t by omega, QueryMachine.runFrom_add, hrun1]
        exact hinv t (by omega)
    · rw [show d + 1 + 1 = 1 + (d + 1) by omega,
        queryMachine_outputFrom_add _ hfin, queryMachine_outputFrom_one _ hfin, hrun1, hout]
      simp [listMapMachine, mapHalted, mapEmit]

/-- Mapping any logspace-computable function over a framed list is computable in logarithmic
space. -/
theorem logspace_listMap {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : β → γ} (hf : ComputableInLogSpace f encB encC) :
    ComputableInLogSpace (List.map f) (encList encB) (encList encC) := by
  classical
  obtain ⟨tf, cf, kf, Sf, hfinSf, tmf, htmf⟩ := hf
  let _ : Fintype Sf := Fintype.ofFinite Sf
  obtain ⟨ef, hef⟩ := Countable.exists_injective_nat Sf
  let eS : Sf ↪ ℕ := ⟨ef, hef⟩
  let df : Universal.Desc := Universal.desc eS Universal.eBit tmf
  let M := listMapMachine df
  have hfinM : ∀ s, M.finish s = [] := fun _ => rfl
  -- Choose exact halting time `u b` of `tmf` on `encB b`.
  choose u _ hu using fun b : β => exists_haltsAt_of_runsInTime (htmf b).2.1
  -- Key simulation invariant for one element `b` at offset `off` in `w`.
  have hone : ∀ (w : List Bool) (off : ℕ) (b : β),
      w.drop off = frame (encB b) ++ w.drop (off + (frame (encB b)).length) →
      let T := 1 + ((encB b).length + 1) + u b + 1
      M.runFrom w ((0, off), (0, Universal.init df)) T =
        ((0, off + (frame (encB b)).length), (0, Universal.init df)) ∧
      (∀ t < T, M.halted (M.runFrom w ((0, off), (0, Universal.init df)) t) = false) ∧
      M.outputFrom w ((0, off), (0, Universal.init df)) T = frame (encC (f b)) ∧
      (∀ t ≤ T,
        let st := M.runFrom w ((0, off), (0, Universal.init df)) t
        st.1.1 ≤ 2 ∧ st.1.2 ≤ off + (frame (encB b)).length ∧
        st.2.1 ≤ (encB b).length ∧
        (st.2.2 = Universal.init df ∨
          ∃ k ≤ u b, st.2.2 = Universal.run df ((encB b).map Universal.eBit) k)) := by
    intro w off b hdrop
    set x := encB b
    have hget : ∀ j < (frame x).length, w[off + j]? = (frame x)[j]? := by
      intro j hj
      rw [← List.getElem?_drop, hdrop, List.getElem?_append_left hj]
    have h0_bit : w[off]?.isSome = true := by
      have h0 : w[off]? = (frame x)[0]? := by simpa using hget 0 (by rw [length_frame]; omega)
      rw [h0, List.getElem?_eq_getElem (by rw [length_frame]; omega)]
      rfl
    have hstep0 : M.step w ((0, off), (0, Universal.init df)) =
        ((1, off), (0, Universal.init df)) := by
      simp [M, QueryMachine.step, QueryMachine.read, listMapMachine, mapHalted, mapQuery, mapNext,
        h0_bit]
    have hrun0_1 : M.runFrom w ((0, off), (0, Universal.init df)) 1 =
        ((1, off), (0, Universal.init df)) := hstep0
    have hslice : ∀ j ≤ x.length, w[off + 2 * j]? = some (decide (j < x.length)) := by
      intro j hj
      rw [hget (2 * j) (by rw [length_frame]; omega)]
      rcases lt_or_eq_of_le hj with hlt | rfl
      · rw [getElem?_frame_two_mul hlt, decide_eq_true hlt]
      · rw [getElem?_frame_two_mul_length, decide_eq_false (lt_irrefl _)]
    obtain ⟨hscan_run, hscan_nh, hscan_inv, hscan_out⟩ :=
      listMapMachine_scan df w x off hslice 0 (Nat.zero_le _)
    rw [Nat.sub_zero] at hscan_run hscan_nh hscan_inv hscan_out
    -- Phase 2: `u b` simulation steps of `df` on `x`.
    have hsym_eq : ∀ pos, mapSym x.length pos w[off + 2 * (pos - 1) + 1]? =
        Universal.inputSymbol (x.map Universal.eBit) pos := by
      intro pos
      unfold mapSym Universal.inputSymbol
      by_cases h1 : 1 ≤ pos ∧ pos ≤ x.length
      · have hlt : pos - 1 < x.length := by omega
        have hposne : pos ≠ 0 := by omega
        have hw : w[off + 2 * (pos - 1) + 1]? = some x[pos - 1] := by
          rw [show off + 2 * (pos - 1) + 1 = off + (2 * (pos - 1) + 1) by omega,
            hget (2 * (pos - 1) + 1) (by rw [length_frame]; omega),
            getElem?_frame_two_mul_add_one hlt, List.getElem?_eq_getElem hlt]
        simp [h1, hposne, hw, List.getElem?_eq_getElem hlt]
      · by_cases hp0 : pos = 0
        · subst hp0; simp
        · have hge : x.length ≤ pos - 1 := by omega
          simp [h1, hp0, List.getElem?_eq_none (by simpa using hge)]
    have hsim : ∀ k ≤ u b,
        M.runFrom w ((2, off), (x.length, Universal.init df)) k =
          ((2, off), (x.length, Universal.run df (x.map Universal.eBit) k)) ∧
        (∀ t < k, M.halted (M.runFrom w ((2, off), (x.length, Universal.init df)) t) = false) ∧
        M.outputFrom w ((2, off), (x.length, Universal.init df)) k =
          ((List.range k).map fun i =>
            ((Universal.step df (x.map Universal.eBit)
              (Universal.run df (x.map Universal.eBit) i)).2).elim []
              fun n => [true, decide (n ≠ 0)]).flatten := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
        simp [QueryMachine.outputFrom, QueryMachine.output, M, listMapMachine]
      | succ k ih =>
        obtain ⟨hrk, hnhk, houtk⟩ := ih (by omega)
        have hnotHalt : (Universal.run df (x.map Universal.eBit) k).state.isSome = true := by
          have hne : (Universal.run df (x.map Universal.eBit) k).state ≠ none := by
            intro hc
            have := (Universal.run_desc_halted eS tmf x (hu b) k).mp hc
            omega
          exact Option.isSome_iff_ne_none.mpr hne
        have hstepk : M.step w ((2, off), (x.length, Universal.run df (x.map Universal.eBit) k)) =
            ((2, off), (x.length, Universal.run df (x.map Universal.eBit) (k + 1))) := by
          rw [Universal.run_succ, Universal.step_eq_stepWith]
          simp [M, QueryMachine.step, QueryMachine.read, listMapMachine, mapHalted, mapQuery,
            mapNext, hnotHalt, hsym_eq]
        have hemitk : M.emit (((2, off), (x.length, Universal.run df (x.map Universal.eBit) k)),
            M.read w ((2, off), (x.length, Universal.run df (x.map Universal.eBit) k))) =
            ((Universal.step df (x.map Universal.eBit)
              (Universal.run df (x.map Universal.eBit) k)).2).elim []
              fun n => [true, decide (n ≠ 0)] := by
          rw [Universal.step_eq_stepWith]
          simp only [M, QueryMachine.read, listMapMachine, mapQuery, mapEmit, hnotHalt,
            OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, hsym_eq]
          cases (Universal.stepWith df (Universal.run df (x.map Universal.eBit) k)
              (Universal.inputSymbol (x.map Universal.eBit)
                (Universal.run df (x.map Universal.eBit) k).inputPos)).2 <;> rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [QueryMachine.runFrom_succ, hrk, hstepk]
        · intro t ht
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with hlt | rfl
          · exact hnhk t hlt
          · rw [hrk]; rfl
        · rw [queryMachine_outputFrom_add M hfinM w _ k 1, houtk, hrk,
            queryMachine_outputFrom_one M hfinM, List.range_succ, List.map_append,
            List.flatten_append, List.map_singleton, List.flatten_singleton]
          have hnh_now :
              M.halted ((2, off), (x.length, Universal.run df (x.map Universal.eBit) k)) = false :=
            rfl
          rw [hnh_now]
          exact congrArg (_ ++ ·) hemitk
    obtain ⟨hsim_run, hsim_nh, hsim_out⟩ := hsim (u b) le_rfl
    -- Convert `hsim_out` to `doubled (encC (f b))`.
    have hsim_doubled : M.outputFrom w ((2, off), (x.length, Universal.init df)) (u b) =
        doubled (encC (f b)) := by
      rw [hsim_out]
      have h1 := Universal.simulate_desc_output eS tmf x (htmf b).1 (hu b)
      have h2 := Universal.simulate_eq df (x.map Universal.eBit) (u b)
      rw [h2] at h1
      have h3 : ((List.range (u b)).map fun i =>
          (Universal.step df (x.map Universal.eBit)
            (Universal.run df (x.map Universal.eBit) i)).2.toList).flatten =
          (encC (f b)).map Universal.eBit := h1
      have h4 : ∀ l : List (Option ℕ),
          (l.map fun o => o.elim [] fun n => [true, decide (n ≠ 0)]).flatten =
          (l.map Option.toList).flatten.flatMap fun n => [true, decide (n ≠ 0)] := by
        intro l; induction l with
        | nil => rfl
        | cons o l ih =>
          cases o <;>
            simp only [Option.elim_none, Option.elim_some, Option.toList_none, Option.toList_some,
              List.map_cons, List.flatten_cons, List.nil_append, List.flatMap_cons,
              List.cons_append, ih]
      have hcomp :
          (fun i => (Universal.step df (x.map Universal.eBit)
              (Universal.run df (x.map Universal.eBit) i)).2.elim []
            fun n => [true, decide (n ≠ 0)]) =
          (fun o : Option ℕ => o.elim [] fun n => [true, decide (n ≠ 0)]) ∘
            (fun i => (Universal.step df (x.map Universal.eBit)
              (Universal.run df (x.map Universal.eBit) i)).2) := rfl
      rw [hcomp, ← List.map_map, h4, List.map_map]
      change ((List.range (u b)).map fun i =>
          (Universal.step df (x.map Universal.eBit)
            (Universal.run df (x.map Universal.eBit) i)).2.toList).flatten.flatMap
          (fun n => [true, decide (n ≠ 0)]) = _
      rw [h3, List.flatMap_map]
      unfold doubled
      refine List.flatMap_congr fun bit _ => ?_
      cases bit <;> rfl
    -- Final closing step of phase 2 (`cfg.state = none`): emits `[false]`.
    have hhalted_df : (Universal.run df (x.map Universal.eBit) (u b)).state = none :=
      (Universal.run_desc_halted eS tmf x (hu b) (u b)).mpr le_rfl
    have hstep_end :
        M.step w ((2, off), (x.length, Universal.run df (x.map Universal.eBit) (u b))) =
        ((0, off + (frame x).length), (0, Universal.init df)) := by
      simp [M, QueryMachine.step, listMapMachine, mapHalted, mapNext, hhalted_df, length_frame,
        Nat.add_assoc]
    have hrun_end :
        M.runFrom w ((2, off), (x.length, Universal.run df (x.map Universal.eBit) (u b))) 1 =
        ((0, off + (frame x).length), (0, Universal.init df)) := hstep_end
    have hout_end : M.outputFrom w
        ((2, off), (x.length, Universal.run df (x.map Universal.eBit) (u b))) 1 = [false] := by
      rw [queryMachine_outputFrom_one M hfinM]
      simp [M, listMapMachine, mapHalted, mapEmit, hhalted_df]
    have hout0 : M.outputFrom w ((0, off), (0, Universal.init df)) 1 = [] := by
      rw [queryMachine_outputFrom_one M hfinM]
      simp [M, listMapMachine, mapHalted, mapEmit]
    -- Stitch the 4 phases together!
    have hrun_all : M.runFrom w ((0, off), (0, Universal.init df))
        (1 + (x.length + 1) + u b + 1) =
        ((0, off + (frame x).length), (0, Universal.init df)) := by
      rw [QueryMachine.runFrom_add, QueryMachine.runFrom_add, QueryMachine.runFrom_add,
        hrun0_1, hscan_run, hsim_run, hrun_end]
    refine ⟨hrun_all, ?_, ?_, ?_⟩
    · intro t ht
      by_cases h1 : t = 0
      · subst h1; rfl
      · by_cases h2 : t < 1 + (x.length + 1)
        · rw [show t = 1 + (t - 1) by omega, QueryMachine.runFrom_add, hrun0_1]
          exact hscan_nh (t - 1) (by omega)
        · by_cases h3 : t < 1 + (x.length + 1) + u b
          · rw [show t = 1 + (x.length + 1) + (t - (1 + (x.length + 1))) by omega,
              QueryMachine.runFrom_add, QueryMachine.runFrom_add, hrun0_1, hscan_run]
            exact hsim_nh _ (by omega)
          · have ht_eq : t = 1 + (x.length + 1) + u b := by omega
            subst ht_eq
            rw [QueryMachine.runFrom_add, QueryMachine.runFrom_add, hrun0_1, hscan_run, hsim_run]
            rfl
    · rw [queryMachine_outputFrom_add M hfinM, queryMachine_outputFrom_add M hfinM,
        queryMachine_outputFrom_add M hfinM, hout0, List.nil_append,
        hrun0_1, hscan_out, List.nil_append,
        QueryMachine.runFrom_add, hrun0_1, hscan_run, hsim_doubled,
        QueryMachine.runFrom_add, QueryMachine.runFrom_add, hrun0_1, hscan_run, hsim_run,
        hout_end, frame_eq_doubled]
    · intro t ht
      by_cases h1 : t = 0
      · subst h1; rw [QueryMachine.runFrom_zero]; dsimp only
        exact ⟨by omega, Nat.le_add_right _ _, Nat.zero_le _, Or.inl rfl⟩
      · by_cases h2 : t ≤ 1 + (x.length + 1)
        · rw [show t = 1 + (t - 1) by omega, QueryMachine.runFrom_add, hrun0_1]
          obtain ⟨ha, hb, hc, hd⟩ := hscan_inv (t - 1) (by omega)
          exact ⟨ha, by rw [hb]; exact Nat.le_add_right _ _, hc, Or.inl hd⟩
        · by_cases h3 : t ≤ 1 + (x.length + 1) + u b
          · rw [show t = 1 + (x.length + 1) + (t - (1 + (x.length + 1))) by omega,
              QueryMachine.runFrom_add, QueryMachine.runFrom_add, hrun0_1, hscan_run,
              (hsim _ (by omega)).1]
            dsimp only
            exact ⟨le_rfl, Nat.le_add_right _ _, le_rfl, Or.inr ⟨_, by omega, rfl⟩⟩
          · have ht_eq : t = 1 + (x.length + 1) + u b + 1 := by omega
            subst ht_eq
            rw [hrun_all]
            dsimp only
            exact ⟨by omega, le_rfl, Nat.zero_le _, Or.inl rfl⟩
  -- Induct over a suffix `l` starting at offset `off` in `w = pref ++ encList encB l`.
  have hall : ∀ (pref : List Bool) (l : List β),
      let w := pref ++ encList encB l
      ∃ T : ℕ,
        M.runFrom w ((0, pref.length), (0, Universal.init df)) T =
          ((3, w.length), (0, Universal.init df)) ∧
        (∀ t < T, M.halted (M.runFrom w ((0, pref.length), (0, Universal.init df)) t) = false) ∧
        M.outputFrom w ((0, pref.length), (0, Universal.init df)) T = encList encC (l.map f) ∧
        (∀ t ≤ T,
          let st := M.runFrom w ((0, pref.length), (0, Universal.init df)) t
          st.1.1 ≤ 3 ∧ st.1.2 ≤ w.length ∧ st.2.1 ≤ w.length ∧
          (st.2.2 = Universal.init df ∨
            ∃ b ∈ l, ∃ k ≤ u b, st.2.2 = Universal.run df ((encB b).map Universal.eBit) k)) := by
    intro pref l
    induction l generalizing pref with
    | nil =>
      refine ⟨1, ?_, ?_, ?_, ?_⟩
      · simp [M, QueryMachine.runFrom_succ, QueryMachine.step, QueryMachine.read, listMapMachine,
          mapHalted, mapQuery, mapNext]
      · intro t ht
        obtain rfl : t = 0 := by omega
        rfl
      · simp [M, QueryMachine.outputFrom, QueryMachine.output, listMapMachine, mapHalted, mapEmit]
      · intro t ht
        rcases Nat.eq_zero_or_pos t with rfl | ht'
        · rw [QueryMachine.runFrom_zero]; dsimp only
          exact ⟨by omega, by simp, Nat.zero_le _, Or.inl rfl⟩
        · obtain rfl : t = 1 := by omega
          simp [M, QueryMachine.runFrom_succ, QueryMachine.step, QueryMachine.read, listMapMachine,
            mapHalted, mapQuery, mapNext]
    | cons b l ih =>
      set w := pref ++ encList encB (b :: l)
      have hw_eq : w = (pref ++ frame (encB b)) ++ encList encB l := by
        simp [w, encList_cons, List.append_assoc]
      have hdrop : w.drop pref.length =
          frame (encB b) ++ w.drop (pref.length + (frame (encB b)).length) := by
        have h1 : w.drop pref.length = frame (encB b) ++ encList encB l := by
          rw [hw_eq, List.append_assoc, List.drop_left]
        have h2 : w.drop (pref.length + (frame (encB b)).length) = encList encB l := by
          rw [hw_eq, ← List.length_append, List.drop_left]
        rw [h1, h2]
      obtain ⟨h1_run, h1_nh, h1_out, h1_inv⟩ := hone w pref.length b hdrop
      obtain ⟨T₂, h2_run, h2_nh, h2_out, h2_inv⟩ := ih (pref ++ frame (encB b))
      rw [← hw_eq, List.length_append] at h2_run h2_nh h2_out h2_inv
      let T₁ := 1 + ((encB b).length + 1) + u b + 1
      refine ⟨T₁ + T₂, ?_, ?_, ?_, ?_⟩
      · rw [QueryMachine.runFrom_add, h1_run, h2_run]
      · intro t ht
        rcases lt_or_ge t T₁ with hlt | hge
        · exact h1_nh t hlt
        · rw [show t = T₁ + (t - T₁) by omega, QueryMachine.runFrom_add, h1_run]
          exact h2_nh (t - T₁) (by omega)
      · rw [queryMachine_outputFrom_add M hfinM, h1_out, h1_run, h2_out, List.map_cons,
          encList_cons]
      · intro t ht
        rcases le_or_gt t T₁ with hle | hgt
        · obtain ⟨ha, hb, hc, hd⟩ := h1_inv t hle
          have hfx_le : pref.length + (frame (encB b)).length ≤ w.length := by
            rw [hw_eq, List.length_append, List.length_append]; omega
          have hx_le : (encB b).length ≤ w.length := by
            rw [hw_eq, List.length_append, List.length_append, length_frame]; omega
          refine ⟨by omega, hb.trans hfx_le, hc.trans hx_le, ?_⟩
          rcases hd with hd | ⟨k, hk, hrun⟩
          · exact Or.inl hd
          · exact Or.inr ⟨b, List.mem_cons_self .., k, hk, hrun⟩
        · rw [show t = T₁ + (t - T₁) by omega, QueryMachine.runFrom_add, h1_run]
          obtain ⟨ha, hb, hc, hd⟩ := h2_inv (t - T₁) (by omega)
          refine ⟨ha, hb, hc, ?_⟩
          rcases hd with hd | ⟨b', hb', k, hk, hrun⟩
          · exact Or.inl hd
          · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', k, hk, hrun⟩
  -- Extract `time` and apply `QueryMachine.computableInLogSpace`.
  choose time hrun hnh hout hinv using fun l : List β => hall [] l
  have hrun0 : ∀ l : List β, M.run (encList encB l) (time l) =
      ((3, (encList encB l).length), (0, Universal.init df)) := fun l => hrun l
  -- Space bound for `encMapState` along the run.
  let D := Universal.descLen df
  let C_cfg := 2 * D + 3 + 4 + 6 * (2 * D + 5) * (cf + 1) + df.tapes +
    (Universal.eCfg (Universal.init df)).length + 10
  have hsize : ∃ c, ∀ l : List β, ∀ t ≤ time l,
      (encMapState (M.run (encList encB l) t)).length ≤
        c * (Nat.log2 (encList encB l).length + 1) := by
    refine ⟨8 * C_cfg + 40, fun l t ht => ?_⟩
    obtain ⟨hph, hoff, hlen, hcfg⟩ := hinv l t ht
    set w := encList encB l
    set st := M.run w t
    have hph' : st.1.1 ≤ 3 := hph
    have hoff' : st.1.2 ≤ w.length := hoff
    have hlen' : st.2.1 ≤ w.length := hlen
    have hcfg' : st.2.2 = Universal.init df ∨
        ∃ b ∈ l, ∃ k ≤ u b, st.2.2 = Universal.run df ((encB b).map Universal.eBit) k := hcfg
    have hL : 1 ≤ Nat.log2 w.length + 1 := Nat.le_add_left _ _
    have h1 : (encNat st.1.1).length ≤ 2 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; omega
    have h2 : (encNat st.1.2).length ≤ Nat.log2 w.length + 1 :=
      length_encNat_le_log2 hoff'
    have h3 : (encNat st.2.1).length ≤ Nat.log2 w.length + 1 :=
      length_encNat_le_log2 hlen'
    have h4 : (Universal.eCfg st.2.2).length ≤ C_cfg * (Nat.log2 w.length + 1) := by
      rcases hcfg' with hinit | ⟨b, hb, k, _, hrun_k⟩
      · rw [hinit]
        exact (show (Universal.eCfg (Universal.init df)).length ≤ C_cfg by omega).trans
          (Nat.le_mul_of_pos_right _ hL)
      · rw [hrun_k]
        have hbx : (encB b).length ≤ w.length :=
          (length_le_encList_of_mem encB hb)
        have hsp := Universal.length_eCfg_le_space df ((encB b).map Universal.eBit) k
        have hsim_sp : Universal.simSpace df ((encB b).map Universal.eBit) k ≤
            cf * (Nat.log2 (encB b).length + 1) := by
          rw [Universal.simSpace_desc eS Universal.eBit tmf (encB b) k]
          exact RunsInSpace.space_le (htmf b).2.2 k
        have hlog_mono : Nat.log2 (encB b).length ≤ Nat.log2 w.length := by
          rcases Nat.eq_zero_or_pos (encB b).length with h0 | hpos
          · simp [h0]
          · rw [Nat.le_log2 (by omega)]
            exact (Nat.log2_self_le hpos.ne').trans hbx
        have hlen_nat : (encNat ((encB b).length + 1)).length ≤ Nat.log2 w.length + 2 :=
          length_encNat_le_log2_add_two (Nat.add_le_add_right hbx 1)
        simp only [List.length_map] at hsp
        have hmul : cf * (Nat.log2 (encB b).length + 1) ≤ cf * (Nat.log2 w.length + 1) :=
          Nat.mul_le_mul_left cf (by omega)
        have hmul2 : 3 * (2 * D + 5) * 2 * Universal.simSpace df ((encB b).map Universal.eBit) k ≤
            6 * (2 * D + 5) * (cf + 1) * (Nat.log2 w.length + 1) := by
          have := Nat.mul_le_mul_left (6 * (2 * D + 5)) (hsim_sp.trans hmul)
          nlinarith
        dsimp only [D, C_cfg] at hmul2 ⊢
        nlinarith [hsp, hmul2, hlen_nat, hL]
    have hexp : (encMapState st).length =
        2 * (2 * (encNat st.1.1).length + 1 + (encNat st.1.2).length) + 1 +
        (2 * (encNat st.2.1).length + 1 + (Universal.eCfg st.2.2).length) := by
      simp [encMapState]
    rw [hexp]
    nlinarith [h1, h2, h3, h4, hL]
  exact M.computableInLogSpace mapQuery_inSpace (mapNext_inSpace df) (mapEmit_inSpace df)
    mapHalted_inSpace (ComputableInSpace.budget_const []) time
    (fun l => by rw [hrun0 l]; rfl)
    (fun l t ht => hnh l t ht)
    (fun l => (hout l).symm)
    hsize

end ListMap

/-! ### High-Level Derived LogSpace Combinators -/

/-- Mapping a logspace function `f (a, i)` over `i ∈ [0, n a)` is computable in logarithmic
space. -/
theorem logspace_map_range {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {n : α → ℕ} {f : α × ℕ → β}
    (hn : ComputableInLogSpace n encIn encUnary)
    (hf : ComputableInLogSpace f (encPair encIn encUnary) encOut) :
    ComputableInLogSpace (fun a => (List.range (n a)).map fun i => f (a, i))
      encIn (encList encOut) := by
  have h1 := (logspace_listMap hf).comp ((logspace_pairRange encIn).comp (ComputableInLogSpace.pair
    ComputableInLogSpace.id hn))
  exact h1.congr_fun fun a => by simp [Function.comp_def]

/-- Flat-mapping a logspace list-valued function `f (a, i)` over `i ∈ [0, n a)` is computable in
logarithmic space. -/
theorem logspace_flatMap_range {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {n : α → ℕ} {f : α × ℕ → List β}
    (hn : ComputableInLogSpace n encIn encUnary)
    (hf : ComputableInLogSpace f (encPair encIn encUnary) (encList encOut)) :
    ComputableInLogSpace (fun a => (List.range (n a)).flatMap fun i => f (a, i))
      encIn (encList encOut) :=
  ((logspace_listFlatten encOut).comp (logspace_map_range hn hf)).congr_fun fun a => by
    simp [List.flatMap_def]

/-- Mapping a logspace Boolean predicate `p (a, i)` over `i ∈ [0, n a)` into a bit word (`encBits`)
is computable in logarithmic space. -/
theorem logspace_mapToBits_range {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {p : α × ℕ → Bool}
    (hn : ComputableInLogSpace n encIn encUnary)
    (hp : ComputableInLogSpace p (encPair encIn encUnary) encBool) :
    ComputableInLogSpace (fun a => (List.range (n a)).map fun i => p (a, i))
      encIn encBits :=
  logspace_listBoolToBits.comp (logspace_map_range hn hp)

/-- Checking whether `p (a, i) = true` for some `i < n a` is computable in logarithmic space. -/
theorem logspace_any_range {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {p : α × ℕ → Bool}
    (hn : ComputableInLogSpace n encIn encUnary)
    (hp : ComputableInLogSpace p (encPair encIn encUnary) encBool) :
    ComputableInLogSpace (fun a => (List.range (n a)).any fun i => p (a, i))
      encIn encBool :=
  ((ComputableInLogSpace.bitsAny id).comp (logspace_mapToBits_range hn hp)).congr_fun fun a => by
    simp [List.any_map]

/-- Checking whether `p (a, i) = true` for all `i < n a` is computable in logarithmic space. -/
theorem logspace_all_range {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {p : α × ℕ → Bool}
    (hn : ComputableInLogSpace n encIn encUnary)
    (hp : ComputableInLogSpace p (encPair encIn encUnary) encBool) :
    ComputableInLogSpace (fun a => (List.range (n a)).all fun i => p (a, i))
      encIn encBool :=
  ((ComputableInLogSpace.bitsAll id).comp (logspace_mapToBits_range hn hp)).congr_fun fun a => by
    simp [List.all_map]

/-- The smallest `i < n a` with `p (a, i) = true` (or `n a` if none), computed as the number of
leading `false` entries of `((List.range (n a)).map (fun i => p (a, i)))`. -/
@[expose] def findMinRange (n : ℕ) (p : ℕ → Bool) : ℕ :=
  (((List.range n).map p).takeWhile (!·)).length

private theorem takeWhile_not_length_le (bs : List Bool) :
    (bs.takeWhile (!·)).length ≤ bs.length := by
  induction bs with
  | nil => exact le_rfl
  | cons b bs ih =>
    cases b
    · simp only [Bool.not_false, List.takeWhile_cons_of_pos, List.length_cons,
        add_le_add_iff_right]
      exact ih
    · simp only [Bool.not_true, List.takeWhile_cons_of_neg, Bool.false_eq_true,
        not_false_eq_true, List.length_nil, Nat.zero_le]

private theorem takeWhile_not_spec (bs : List Bool) (h : ∃ i, ∃ hi : i < bs.length, bs[i] = true) :
    ∃ hlt : (bs.takeWhile (!·)).length < bs.length,
      bs[(bs.takeWhile (!·)).length]'hlt = true ∧
      ∀ j (hj : j < (bs.takeWhile (!·)).length), bs[j]'(lt_trans hj hlt) = false := by
  induction bs with
  | nil =>
    obtain ⟨_, hi, _⟩ := h
    simp at hi
  | cons b bs ih =>
    cases b
    · obtain ⟨i, hi, hbi⟩ := h
      cases i with
      | zero => simp at hbi
      | succ i =>
        obtain ⟨hlt, htrue, hmin⟩ := ih ⟨i, Nat.lt_of_succ_lt_succ hi, hbi⟩
        refine ⟨by
          simp only [Bool.not_false, List.takeWhile_cons_of_pos, List.length_cons,
            Nat.add_lt_add_iff_right]
          exact hlt, ?_, ?_⟩
        · simpa [List.takeWhile_cons] using htrue
        · intro j hj
          cases j with
          | zero => rfl
          | succ j =>
            simp only [List.takeWhile_cons, Bool.not_false, ↓reduceIte, List.length_cons] at hj
            exact hmin j (Nat.lt_of_succ_lt_succ hj)
    · refine ⟨by simp, ?_, ?_⟩
      · simp
      · intro j hj
        simp at hj

theorem findMinRange_le (n : ℕ) (p : ℕ → Bool) : findMinRange n p ≤ n := by
  unfold findMinRange
  exact (takeWhile_not_length_le _).trans (by simp)

theorem findMinRange_spec {n : ℕ} {p : ℕ → Bool} (h : ∃ i < n, p i = true) :
    findMinRange n p < n ∧ p (findMinRange n p) = true ∧
      ∀ j < findMinRange n p, p j = false := by
  obtain ⟨i, hi, hpi⟩ := h
  obtain ⟨hlt, htrue, hmin⟩ := takeWhile_not_spec ((List.range n).map p)
    ⟨i, by simp [hi], by simp [hpi]⟩
  have hidx_lt : findMinRange n p < n := by
    unfold findMinRange; simpa using hlt
  refine ⟨hidx_lt, ?_, ?_⟩
  · simpa [findMinRange, List.getElem_map, List.getElem_range] using htrue
  · intro j hj
    simpa [findMinRange, List.getElem_map, List.getElem_range] using hmin j hj

theorem findMinRange_eq_of_unique {n k : ℕ} {p : ℕ → Bool} (hk : k < n)
    (hspec : ∀ i < n, p i = decide (i = k)) : findMinRange n p = k := by
  have hex : ∃ i < n, p i = true := ⟨k, hk, by rw [hspec k hk]; simp⟩
  obtain ⟨hlt, ht, _⟩ := findMinRange_spec hex
  rw [hspec _ hlt, decide_eq_true_eq] at ht
  exact ht

/-- Computing `findMinRange (n a) (fun i => p (a, i))` in unary is computable in logarithmic
space. -/
theorem logspace_findMin_range {α : Type} {encIn : α ↪ List Bool}
    {n : α → ℕ} {p : α × ℕ → Bool}
    (hn : ComputableInLogSpace n encIn encUnary)
    (hp : ComputableInLogSpace p (encPair encIn encUnary) encBool) :
    ComputableInLogSpace (fun a => findMinRange (n a) (fun i => p (a, i)))
      encIn encUnary :=
  logspace_bitsFindTrue.comp (logspace_mapToBits_range hn hp)

/-- Testing equality of two bit words (`encPair encBits encBits → encBool`) is computable in
logarithmic space. -/
theorem logspace_bitsEq :
    ComputableInLogSpace (fun p : List Bool × List Bool => decide (p.1 = p.2))
      (encPair encBits encBits) encBool := by
  have hlen1 : ComputableInLogSpace (fun p : List Bool × List Bool => p.1.length)
      (encPair encBits encBits) encUnary := by fun_prop
  have hlen2 : ComputableInLogSpace (fun p : List Bool × List Bool => p.2.length)
      (encPair encBits encBits) encUnary := by fun_prop
  have hlenEq : ComputableInLogSpace
      (fun p : List Bool × List Bool => decide (p.1.length = p.2.length))
      (encPair encBits encBits) encBool := by fun_prop
  have hbitEq : ComputableInLogSpace
      (fun q : (List Bool × List Bool) × ℕ => decide (q.1.1[q.2]? = q.1.2[q.2]?))
      (encPair (encPair encBits encBits) encUnary) encBool := by
    have hb1 : ComputableInLogSpace (fun q : (List Bool × List Bool) × ℕ => q.1.1[q.2]?)
        (encPair (encPair encBits encBits) encUnary) (encOption encBool) :=
      computableInLogSpace_bitsGetElem?.comp'
        (ComputableInLogSpace.pair (by fun_prop) (ComputableInLogSpace.unaryToBinary (by fun_prop)))
    have hb2 : ComputableInLogSpace (fun q : (List Bool × List Bool) × ℕ => q.1.2[q.2]?)
        (encPair (encPair encBits encBits) encUnary) (encOption encBool) :=
      computableInLogSpace_bitsGetElem?.comp'
        (ComputableInLogSpace.pair (by fun_prop) (ComputableInLogSpace.unaryToBinary (by fun_prop)))
    exact (ComputableInLogSpace.of_finite (encIn := encPair (encOption encBool) (encOption encBool))
      (fun x : Option Bool × Option Bool => decide (x.1 = x.2))).comp'
      (ComputableInLogSpace.pair hb1 hb2)
  have hall := logspace_all_range hlen1 hbitEq
  exact (ComputableInLogSpace.bool_and hlenEq hall).congr_fun fun ⟨w₁, w₂⟩ => by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    constructor
    · intro h
      subst h
      exact ⟨rfl, fun _ _ => rfl⟩
    · rintro ⟨hlen, hall⟩
      refine List.ext_getElem hlen fun i h1 h2 => ?_
      have := hall i h1
      simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-- Converting a binary-encoded natural number `x a` to unary (`encUnary`), given a logspace
unary strict upper bound `x a < B a`, is computable in logarithmic space. -/
theorem logspace_binaryToUnary_of_lt {α : Type} {encIn : α ↪ List Bool}
    {x B : α → ℕ} (hx : ComputableInLogSpace x encIn encNat)
    (hB : ComputableInLogSpace B encIn encUnary) (hlt : ∀ a, x a < B a) :
    ComputableInLogSpace x encIn encUnary := by
  have hp : ComputableInLogSpace (fun q : α × ℕ => decide (encNat q.2 = encNat (x q.1)))
      (encPair encIn encUnary) encBool := by
    have hq2 : ComputableInLogSpace (fun q : α × ℕ => encNat q.2)
        (encPair encIn encUnary) encBits :=
      (ComputableInLogSpace.unaryToBinary (by fun_prop)).encoding_comp
    have hq1 : ComputableInLogSpace (fun q : α × ℕ => encNat (x q.1))
        (encPair encIn encUnary) encBits :=
      (hx.comp' (by fun_prop)).encoding_comp
    exact logspace_bitsEq.comp' (ComputableInLogSpace.pair hq2 hq1)
  exact (logspace_findMin_range hB hp).congr_fun fun a => by
    symm
    exact findMinRange_eq_of_unique (hlt a) fun i _ => by
      simp only [decide_eq_decide]
      exact encNat.injective.eq_iff

/-- Mapping a logspace function with input context over a logspace list is computable in
logarithmic space. -/
theorem logspace_listMapWithInput {α β γ : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {l : α → List β} {f : α × Option β → γ}
    (hl : ComputableInLogSpace l encIn (encList encB))
    (hf : ComputableInLogSpace f (encPair encIn (encOption encB)) encC) :
    ComputableInLogSpace (fun a => (l a).map fun x => f (a, some x)) encIn (encList encC) := by
  have hn : ComputableInLogSpace (fun a => (l a).length) encIn encUnary :=
    ComputableInLogSpace.listLength.comp' hl
  have hbody : ComputableInLogSpace (fun p : α × ℕ => f (p.1, (l p.1)[p.2]?))
      (encPair encIn encUnary) encC := by
    have hl' : ComputableInLogSpace (fun p : α × ℕ => l p.1)
        (encPair encIn encUnary) (encList encB) := hl.comp' (by fun_prop)
    have hget : ComputableInLogSpace (fun p : α × ℕ => (l p.1)[p.2]?)
        (encPair encIn encUnary) (encOption encB) :=
      ComputableInLogSpace.getElem?' hl' (by fun_prop)
    exact hf.comp' (ComputableInLogSpace.pair (by fun_prop) hget)
  exact (logspace_map_range hn hbody).congr_fun fun a => by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getElem?_eq_getElem (by simpa using h2)]

/-- Flat-mapping a logspace list-valued function with input context over a logspace list is
computable in logarithmic space. -/
theorem logspace_listFlatMapWithInput {α β γ : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {l : α → List β} {f : α × Option β → List γ}
    (hl : ComputableInLogSpace l encIn (encList encB))
    (hf : ComputableInLogSpace f (encPair encIn (encOption encB)) (encList encC)) :
    ComputableInLogSpace (fun a => (l a).flatMap fun x => f (a, some x)) encIn (encList encC) :=
  ((logspace_listFlatten encC).comp (logspace_listMapWithInput hl hf)).congr_fun fun a => by
    simp [List.flatMap_def]

end Papers.arxiv_2504_04639
