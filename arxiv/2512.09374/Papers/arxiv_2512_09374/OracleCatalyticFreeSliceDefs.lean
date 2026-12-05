module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticCompiler
public import Papers.arxiv_2512_09374.OracleCatalyticBlockHelpers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Simps.Basic

/-!
# Universal `PSPACE`-in-Freed-Catalytic-Slice Stage Compiler

This module compiles any polynomial-space deterministic `MultiTapeTM k Bool Q` computing a
function `g : List Bool → List Bool` in space `≤ pS.eval |x|` into an oracle-free `CatalyticTM`
running in `O(log |inp|)` work space on `inp = encPair encBits encBits (x, u)`:

* When `u = true :: _` (compressed mode) and the catalytic tape has a contiguous freed trailing
  slice `[pFree.eval |x|, catLen)` of length at least `2 * k * (2 * pS.eval |x| + 1)`, the stage
  simulates `tm` directly on `x` using only cells `≥ pFree.eval |x|`, leaves all prefix catalytic
  bits `< pFree.eval |x|` untouched, and outputs `g x`.
* When `u = false :: uRest` (bypass mode), the stage never writes to `catTape` and outputs `uRest`.

This single stage compiler powers Stage 1 of the two-round `CL^{NP}_{2-round}` algorithms for the
Unique-SAT Lemma, `thm:fsat`, and `MA ⊆ CL^{NP}_{2-round}`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Polynomial Evaluation in Linear Space and `frame` Bit Indexing -/

section Helpers

/-- Evaluate any fixed polynomial `p : Polynomial ℕ` within a linear space budget. -/
theorem oc_freeSlice_budget_polyEval {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    (p : Polynomial ℕ) {a : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs) :
    ComputableInSpace (fun x => p.eval (a x)) encIn encNat Bs := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa [Polynomial.eval_add] using ComputableInSpace.budget_natAdd ihp ihq
  | monomial n c =>
    simpa [Polynomial.eval_monomial] using
      ComputableInSpace.budget_natMul (ComputableInSpace.budget_const c)
        (ComputableInSpace.budget_natPow ha n)

/-- Replicate a value `k` times (for compile-time constant `k`) within any space budget. -/
theorem budget_replicate_const {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {Bs : α → ℕ} (k : ℕ) {a : α → β} (ha : ComputableInSpace a encIn encB Bs) :
    ComputableInSpace (fun x => List.replicate k (a x)) encIn (encList encB) Bs := by
  induction k with
  | zero => exact ComputableInSpace.budget_const []
  | succ k ih =>
    simpa [List.replicate_succ] using ComputableInSpace.budget_cons ha ih

theorem frame_append_getElem_even (w u : List Bool) (i : ℕ) (hi : i < w.length) :
    (frame w ++ u)[2 * i]'(by simp [length_frame]; omega) = true := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b ws ih =>
    rcases i with _ | i'
    · simp [frame_cons]
    · simp only [frame_cons, List.cons_append, Nat.mul_succ]
      exact ih i' (by simp at hi; omega)

theorem frame_append_getElem_odd (w u : List Bool) (i : ℕ) (hi : i < w.length) :
    (frame w ++ u)[2 * i + 1]'(by simp [length_frame]; omega) = w[i]'hi := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b ws ih =>
    rcases i with _ | i'
    · simp [frame_cons]
    · simp only [frame_cons, List.cons_append, Nat.mul_succ]
      exact ih i' (by simp at hi; omega)

theorem frame_append_getElem_end (w u : List Bool) :
    (frame w ++ u)[2 * w.length]'(by simp [length_frame]; omega) = false := by
  induction w with
  | nil => simp [frame_nil]
  | cons b ws ih =>
    simp only [frame_cons, List.cons_append, List.length_cons, Nat.mul_succ]
    exact ih

theorem frame_append_getElem_after (w u : List Bool) (j : ℕ) :
    (frame w ++ u)[2 * w.length + 1 + j]? = u[j]? := by
  rw [List.getElem?_append_right (by rw [length_frame]; omega), length_frame]
  congr 1; omega

/-- Every work-tape position reached in `t` steps of a `MultiTapeTM` has `natAbs ≤ space`. -/
theorem tm_workTapePos_abs_le {k : ℕ} {State : Type*} (tm : MultiTapeTM k Bool State)
    (input : List Bool) (t s : ℕ)
    (hsp : (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space ≤ s)
    (j : ℕ) (hj : j ≤ t) (i : Fin k) :
    ((tm.runFrom (tm.initCfg input) j).workTapePos i).natAbs ≤ s := by
  have hstep1 : ∀ r, |(tm.runFrom (tm.initCfg input) (r + 1)).workTapePos i -
      (tm.runFrom (tm.initCfg input) r).workTapePos i| ≤ 1 := by
    intro r
    rw [MultiTapeTM.runFrom_succ]
    cases hq : (tm.runFrom (tm.initCfg input) r).state with
    | none => rw [MultiTapeTM.step_of_halt hq]; simp
    | some q =>
      rw [MultiTapeTM.step_of_state hq]
      simp only [Action.apply, add_sub_cancel_left]
      cases ((tm.tr q _ _).workTapes i).2 <;> decide
  -- Every integer between `0` and `pos j` is visited at some step `r ≤ j`.
  have hivt : ∀ (m : ℕ) (z : ℤ),
      min 0 ((tm.runFrom (tm.initCfg input) m).workTapePos i) ≤ z →
      z ≤ max 0 ((tm.runFrom (tm.initCfg input) m).workTapePos i) →
      ∃ r ≤ m, (tm.runFrom (tm.initCfg input) r).workTapePos i = z := by
    intro m
    induction m with
    | zero =>
      intro z hlo hhi
      have h0 : (tm.runFrom (tm.initCfg input) 0).workTapePos i = 0 := rfl
      rw [h0] at hlo hhi
      exact ⟨0, le_rfl, by omega⟩
    | succ m ih =>
      intro z hlo hhi
      set pm := (tm.runFrom (tm.initCfg input) m).workTapePos i
      set pm1 := (tm.runFrom (tm.initCfg input) (m + 1)).workTapePos i
      have hd : |pm1 - pm| ≤ 1 := hstep1 m
      by_cases hz : z = pm1
      · exact ⟨m + 1, le_rfl, hz.symm⟩
      · have hlo' : min 0 pm ≤ z := by
          have : pm1 - pm = -1 ∨ pm1 - pm = 0 ∨ pm1 - pm = 1 := by
            have := abs_le.mp hd; omega
          omega
        have hhi' : z ≤ max 0 pm := by
          have : pm1 - pm = -1 ∨ pm1 - pm = 0 ∨ pm1 - pm = 1 := by
            have := abs_le.mp hd; omega
          omega
        obtain ⟨r, hr, hrz⟩ := ih z hlo' hhi'
        exact ⟨r, by omega, hrz⟩
  set pj := (tm.runFrom (tm.initCfg input) j).workTapePos i
  have hsub : Finset.Icc (min 0 pj) (max 0 pj) ⊆
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).visitedByTapeHead i := by
    intro z hz
    rw [Finset.mem_Icc] at hz
    obtain ⟨r, hr, hrz⟩ := hivt j z hz.1 hz.2
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic]
    exact ⟨r, by omega, hrz⟩
  have hcard : pj.natAbs + 1 ≤
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).spaceUsedByTape i := by
    have hc := Finset.card_le_card hsub
    rw [Int.card_Icc] at hc
    have hlen : (max 0 pj + 1 - min 0 pj).toNat = pj.natAbs + 1 := by omega
    rwa [hlen] at hc
  have hle_sum :
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).spaceUsedByTape i ≤
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).space :=
    Finset.single_le_sum (f := fun l =>
      (MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg input) t).spaceUsedByTape l)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end Helpers

/-! ### 2. Abstract `CatalyticOracleQueryMachine` in `[freeStart, catLen)` -/

section FreeSliceMachine

/-- State tuple of the freed-slice `MultiTapeTM` simulator:
`((phase, xLen, q, inPos), (wPos, idx, rCode, pow3), (b0, inSym))`. -/
abbrev FreeSliceSt :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℕ × ℕ × ℕ × ℕ) × (Bool × Option Bool)

/-- Standard prefix-free binary encoding of `FreeSliceSt`. -/
@[expose] def encFreeSliceSt : FreeSliceSt ↪ List Bool :=
  encPair
    (encPair encNat (encPair encNat (encPair encNat encNat)))
    (encPair
      (encPair (encList encNat) (encPair encNat (encPair encNat encNat)))
      (encPair encBool (encOption encBool)))

theorem encFreeSliceSt_apply (x : FreeSliceSt) :
    encFreeSliceSt x =
      encPair
        (encPair encNat (encPair encNat (encPair encNat encNat)))
        (encPair
          (encPair (encList encNat) (encPair encNat (encPair encNat encNat)))
          (encPair encBool (encOption encBool))) x := rfl

/-- Decode a 2-bit option code: `0 => none`, `1 => some false`, `2 => some true`. -/
@[expose] def fsDecodeSym : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Encode an `Option Bool` into `{0, 1, 2}`. -/
@[expose] def fsEncodeSym : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem fsEncodeSym_none : fsEncodeSym none = 0 := rfl
theorem fsEncodeSym_some_false : fsEncodeSym (some false) = 1 := rfl
theorem fsEncodeSym_some_true : fsEncodeSym (some true) = 2 := rfl

/-- Decode `k` work-tape symbols packed in base 3 into `rCode`. -/
@[expose] def fsDecodeSyms (k rCode : ℕ) : Fin k → Option Bool :=
  fun i => fsDecodeSym ((rCode / 3 ^ i.val) % 3)

/-- Encode `k` work-tape symbols in base 3. -/
@[expose] def fsEncodeSyms {k : ℕ} (f : Fin k → Option Bool) : ℕ :=
  ∑ i : Fin k, fsEncodeSym (f i) * 3 ^ i.val

theorem fsEncodeSyms_eq {k : ℕ} (f : Fin k → Option Bool) :
    fsEncodeSyms f = ∑ i : Fin k, fsEncodeSym (f i) * 3 ^ i.val := rfl

theorem fsEncodeSyms_lt {k : ℕ} (f : Fin k → Option Bool) :
    fsEncodeSyms f < 3 ^ k := by
  induction k with
  | zero => simp [fsEncodeSyms]
  | succ k ih =>
    unfold fsEncodeSyms
    rw [Fin.sum_univ_castSucc, pow_succ]
    have hprev := ih (fun i : Fin k => f i.castSucc)
    unfold fsEncodeSyms at hprev
    dsimp only at hprev
    have hlast : fsEncodeSym (f (Fin.last k)) ≤ 2 := by
      cases f (Fin.last k) with | none => decide | some b => cases b <;> decide
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmul : fsEncodeSym (f (Fin.last k)) * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ hlast
    omega

theorem fsDecodeSyms_encodeSyms {k : ℕ} (f : Fin k → Option Bool) :
    fsDecodeSyms k (fsEncodeSyms f) = f := by
  funext i
  unfold fsDecodeSyms fsEncodeSyms
  have hsplit : ∀ (m : ℕ) (g : Fin m → Option Bool) (j : Fin m),
      ((∑ l : Fin m, fsEncodeSym (g l) * 3 ^ l.val) / 3 ^ j.val) % 3 = fsEncodeSym (g j) := by
    intro m
    induction m with
    | zero => intro g j; exact Fin.elim0 j
    | succ m ih =>
      intro g j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      have h3 : ∑ x : Fin m, fsEncodeSym (g x.succ) * 3 ^ (x.val + 1) =
          3 * ∑ x : Fin m, fsEncodeSym (g x.succ) * 3 ^ x.val := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
      rw [h3]
      have h0_lt : fsEncodeSym (g 0) < 3 := by
        cases g 0 with | none => decide | some b => cases b <;> decide
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt h0_lt
      | succ j' =>
        simp only [Fin.val_succ, pow_succ, Nat.mul_comm (3 ^ j'.val) 3]
        rw [← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt h0_lt, zero_add]
        exact ih (fun x => g x.succ) j'
  rw [hsplit k f i]
  cases f i with | none => rfl | some b => cases b <;> rfl

/-- Natural-number analogue of `Turing.moveInputPos` on `[0, xLen + 1]`. -/
@[expose] def fsMoveInPos (xLen pos : ℕ) (d : SignType) : ℕ :=
  match d with
  | .neg => pos - 1
  | .zero => pos
  | .pos => if pos < xLen + 1 then pos + 1 else pos

theorem fsMoveInPos_neg (xLen pos : ℕ) : fsMoveInPos xLen pos .neg = pos - 1 := rfl
theorem fsMoveInPos_zero (xLen pos : ℕ) : fsMoveInPos xLen pos .zero = pos := rfl
theorem fsMoveInPos_pos (xLen pos : ℕ) :
    fsMoveInPos xLen pos .pos = if pos < xLen + 1 then pos + 1 else pos := rfl

theorem fsMoveInPos_eq (x : List Bool) (p : Fin (x.length + 2)) (d : SignType) :
    fsMoveInPos x.length p.val d = (Turing.moveInputPos p d).val := by
  have hp := p.isLt
  have hneg : ((SignType.neg : SignType) : ℤ) = -1 := rfl
  have hpos : ((SignType.pos : SignType) : ℤ) = 1 := rfl
  cases d with
  | neg =>
    simp only [fsMoveInPos, Turing.moveInputPos, hneg]
    split_ifs <;> simp <;> omega
  | zero =>
    simp [fsMoveInPos, Turing.moveInputPos]
  | pos =>
    simp only [fsMoveInPos, Turing.moveInputPos, hpos]
    split_ifs <;> simp <;> omega

/-- Finite-domain transition table extracted from `tm : MultiTapeTM k Bool Q`. -/
structure FsTable (k nQ : ℕ) where
  /-- Encoded symbol-write tag for each state/input/work-symbol/tape tuple. -/
  writeTag : Fin nQ × Option Bool × Fin (3 ^ k) × Fin k → ℕ
  /-- Encoded work-head move direction for each transition tuple. -/
  dir : Fin nQ × Option Bool × Fin (3 ^ k) × Fin k → ℕ
  /-- Encoded input-head move direction for each transition tuple. -/
  inDir : Fin nQ × Option Bool × Fin (3 ^ k) → ℕ
  /-- Optional output bit emitted on each transition. -/
  out : Fin nQ × Option Bool × Fin (3 ^ k) → Option Bool
  /-- Optional next control-state index (`none` for halting). -/
  nextQ : Fin nQ × Option Bool × Fin (3 ^ k) → Option ℕ

/-- Build `FsTable` from any `MultiTapeTM k Bool Q` with equivalence `eQ : Q ≃ Fin nQ`. -/
@[simps -isSimp, expose] noncomputable def fsTableOf {k nQ : ℕ} {Q : Type*}
    (tm : MultiTapeTM k Bool Q) (eQ : Q ≃ Fin nQ) : FsTable k nQ where
  writeTag := fun ⟨q, inS, rC, i⟩ =>
    match ((tm.tr (eQ.symm q) inS (fsDecodeSyms k rC.val)).workTapes i).1 with
    | none => 0
    | some none => 1
    | some (some false) => 2
    | some (some true) => 3
  dir := fun ⟨q, inS, rC, i⟩ =>
    match ((tm.tr (eQ.symm q) inS (fsDecodeSyms k rC.val)).workTapes i).2 with
    | .neg => 0
    | .zero => 1
    | .pos => 2
  inDir := fun ⟨q, inS, rC⟩ =>
    match (tm.tr (eQ.symm q) inS (fsDecodeSyms k rC.val)).inputTape with
    | .neg => 0
    | .zero => 1
    | .pos => 2
  out := fun ⟨q, inS, rC⟩ => (tm.tr (eQ.symm q) inS (fsDecodeSyms k rC.val)).output
  nextQ := fun ⟨q, inS, rC⟩ =>
    (tm.tr (eQ.symm q) inS (fsDecodeSyms k rC.val)).state.map fun q' => (eQ q').val

/-- Helper moving a shifted head position `p` by encoded direction `d ∈ {0, 1, 2}` (`-1, 0, +1`). -/
@[expose] def fsStepHead (p d : ℕ) : ℕ :=
  if d = 0 then p - 1 else if d = 2 then p + 1 else p

theorem fsStepHead_eq (p d : ℕ) :
    fsStepHead p d = if d = 0 then p - 1 else if d = 2 then p + 1 else p := rfl

/-- Construct the oracle-free `CatalyticOracleQueryMachine FreeSliceSt` simulating `tm` inside
the contiguous catalytic slice `[pFree.eval |x|, pFree.eval |x| + 2 * k * (2 * pS.eval |x| + 1))`
when `u = true :: _`, or copying `u.tail` without touching `catTape` when `u = false :: uRest`. -/
@[simps -isSimp, expose] def freeSliceMachine {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ)
    (tbl : FsTable k nQ) (pFree pS : Polynomial ℕ) :
    CatalyticOracleQueryMachine FreeSliceSt where
  init := ((0, 0, qInit, 0), ([], 0, 0, 1), (false, none))
  halted s := decide (s.1.1 = 10)
  action s :=
    let ph := s.1.1
    let xLen := s.1.2.1
    let q := s.1.2.2.1
    let inPos := s.1.2.2.2
    let wPos := s.2.1.1
    let idx := s.2.1.2.1
    let rCode := s.2.1.2.2.1
    let inSym := s.2.2.2
    let freeStart := pFree.eval xLen
    let W := 2 * pS.eval xLen + 1
    let qF : Fin nQ := ⟨q % nQ, Nat.mod_lt _ hnQ⟩
    let rF : Fin (3 ^ k) := ⟨rCode % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩
    if ph = 0 then CatOp.readInput (2 * xLen)
    else if ph = 1 then CatOp.readInput (2 * xLen + 1)
    else if ph = 2 then
      if idx < 2 * k * W then CatOp.writeCat (freeStart + idx) false else CatOp.nop
    else if ph = 3 then
      if 0 < inPos ∧ inPos ≤ xLen then CatOp.readInput (2 * (inPos - 1) + 1) else CatOp.nop
    else if ph = 4 then
      if idx < k then CatOp.readCat (freeStart + 2 * (idx * W + wPos.getD idx 0)) else CatOp.nop
    else if ph = 5 then
      CatOp.readCat (freeStart + 2 * (idx * W + wPos.getD idx 0) + 1)
    else if ph = 6 then
      if hi : idx < k then
        let tag := tbl.writeTag (qF, inSym, rF, ⟨idx, hi⟩)
        if tag = 0 then CatOp.nop
        else CatOp.writeCat (freeStart + 2 * (idx * W + wPos.getD idx 0)) (decide (2 ≤ tag))
      else CatOp.nop
    else if ph = 7 then
      if hi : idx < k then
        let tag := tbl.writeTag (qF, inSym, rF, ⟨idx, hi⟩)
        CatOp.writeCat (freeStart + 2 * (idx * W + wPos.getD idx 0) + 1) (decide (tag = 3))
      else CatOp.nop
    else if ph = 8 then
      match tbl.out (qF, inSym, rF) with
      | some b => CatOp.emitBit b
      | none => CatOp.nop
    else if ph = 9 then
      CatOp.readInput (2 * xLen + 2 + idx)
    else if ph = 11 then
      CatOp.emitBit s.2.2.1
    else CatOp.nop
  next p :=
    let s := p.1
    let rep := p.2
    let ph := s.1.1
    let xLen := s.1.2.1
    let q := s.1.2.2.1
    let inPos := s.1.2.2.2
    let wPos := s.2.1.1
    let idx := s.2.1.2.1
    let rCode := s.2.1.2.2.1
    let pow3 := s.2.1.2.2.2
    let b0 := s.2.2.1
    let inSym := s.2.2.2
    let S := pS.eval xLen
    let W := 2 * S + 1
    let qF : Fin nQ := ⟨q % nQ, Nat.mod_lt _ hnQ⟩
    let rF : Fin (3 ^ k) := ⟨rCode % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩
    if ph = 0 then
      if rep = some true then ((0, xLen + 1, q, 0), (wPos, 0, 0, 1), (false, none))
      else ((1, xLen, q, 0), (wPos, 0, 0, 1), (false, none))
    else if ph = 1 then
      if rep = some true then
        ((2, xLen, qInit, 0), (List.replicate k S, 0, 0, 1), (false, none))
      else
        ((9, xLen, q, 0), ([], 0, 0, 1), (false, none))
    else if ph = 2 then
      if idx < 2 * k * W then
        ((2, xLen, q, 0), (wPos, idx + 1, 0, 1), (false, none))
      else
        ((3, xLen, q, 1), (wPos, 0, 0, 1), (false, none))
    else if ph = 3 then
      let sym := if 0 < inPos ∧ inPos ≤ xLen then rep else none
      ((4, xLen, q, inPos), (wPos, 0, 0, 1), (false, sym))
    else if ph = 4 then
      if idx < k then
        ((5, xLen, q, inPos), (wPos, idx, rCode, pow3), (rep.getD false, inSym))
      else
        ((6, xLen, q, inPos), (wPos, 0, rCode, 1), (false, inSym))
    else if ph = 5 then
      let rb := rep.getD false
      let c := if !b0 then 0 else if !rb then 1 else 2
      ((4, xLen, q, inPos), (wPos, idx + 1, rCode + c * pow3, 3 * pow3), (false, inSym))
    else if ph = 6 then
      if hi : idx < k then
        let tag := tbl.writeTag (qF, inSym, rF, ⟨idx, hi⟩)
        let d := tbl.dir (qF, inSym, rF, ⟨idx, hi⟩)
        if tag = 0 then
          let wPos' := wPos.set idx (fsStepHead (wPos.getD idx 0) d)
          ((6, xLen, q, inPos), (wPos', idx + 1, rCode, 1), (false, inSym))
        else
          ((7, xLen, q, inPos), (wPos, idx, rCode, 1), (false, inSym))
      else
        ((8, xLen, q, inPos), (wPos, 0, rCode, 1), (false, inSym))
    else if ph = 7 then
      if hi : idx < k then
        let d := tbl.dir (qF, inSym, rF, ⟨idx, hi⟩)
        let wPos' := wPos.set idx (fsStepHead (wPos.getD idx 0) d)
        ((6, xLen, q, inPos), (wPos', idx + 1, rCode, 1), (false, inSym))
      else
        ((8, xLen, q, inPos), (wPos, 0, rCode, 1), (false, inSym))
    else if ph = 8 then
      let inD := tbl.inDir (qF, inSym, rF)
      let inPos' :=
        if inD = 0 then inPos - 1
        else if inD = 2 then (if inPos < xLen + 1 then inPos + 1 else inPos)
        else inPos
      match tbl.nextQ (qF, inSym, rF) with
      | some q' => ((3, xLen, q', inPos'), (wPos, 0, 0, 1), (false, none))
      | none => ((10, xLen, q, inPos'), (wPos, 0, 0, 1), (false, none))
    else if ph = 9 then
      match rep with
      | some b => ((11, xLen, q, 0), ([], idx, 0, 1), (b, none))
      | none => ((10, xLen, q, 0), ([], idx, 0, 1), (false, none))
    else if ph = 11 then
      ((9, xLen, q, 0), ([], idx + 1, 0, 1), (false, none))
    else s

/-- Every action of `freeSliceMachine` is oracle-free. -/
theorem freeSliceMachine_isOracleFree {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ)
    (tbl : FsTable k nQ) (pFree pS : Polynomial ℕ) (s : FreeSliceSt) :
    ((freeSliceMachine hnQ qInit tbl pFree pS).action s).IsOracleFree := by
  unfold freeSliceMachine
  dsimp only
  by_cases hp0 : s.1.1 = 0
  · simp [hp0, CatOp.IsOracleFree_eq]
  by_cases hp1 : s.1.1 = 1
  · simp [hp1, CatOp.IsOracleFree_eq]
  by_cases hp2 : s.1.1 = 2
  · rw [hp2]; simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> trivial
  by_cases hp3 : s.1.1 = 3
  · rw [hp3]; simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> trivial
  by_cases hp4 : s.1.1 = 4
  · rw [hp4]; simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> trivial
  by_cases hp5 : s.1.1 = 5
  · simp [hp5, CatOp.IsOracleFree_eq]
  by_cases hp6 : s.1.1 = 6
  · rw [hp6]; simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> trivial
  by_cases hp7 : s.1.1 = 7
  · rw [hp7]; simp only [Nat.reduceEqDiff, ↓reduceIte]; split_ifs <;> trivial
  by_cases hp8 : s.1.1 = 8
  · rw [hp8]; simp only [Nat.reduceEqDiff, ↓reduceIte]; cases tbl.out _ <;> trivial
  by_cases hp9 : s.1.1 = 9
  · simp [hp9, CatOp.IsOracleFree_eq]
  by_cases hp11 : s.1.1 = 11
  · simp [hp11, CatOp.IsOracleFree_eq]
  · simp [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp11, CatOp.IsOracleFree_eq]

section InSpaceCerts

open ComputableInSpace

private theorem fs_extractors {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f : α → FreeSliceSt} (hf : ComputableInSpace f encIn encFreeSliceSt Bs) :
    ComputableInSpace (fun x => (f x).1.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (f x).1.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (f x).1.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (f x).1.2.2.2) encIn encNat Bs ∧
    ComputableInSpace (fun x => (f x).2.1.1) encIn (encList encNat) Bs ∧
    ComputableInSpace (fun x => (f x).2.1.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (f x).2.1.2.2.1) encIn encNat Bs ∧
    ComputableInSpace (fun x => (f x).2.1.2.2.2) encIn encNat Bs ∧
    ComputableInSpace (fun x => (f x).2.2.1) encIn encBool Bs ∧
    ComputableInSpace (fun x => (f x).2.2.2) encIn (encOption encBool) Bs := by
  have h1 := fst' hf
  have h2 := snd' hf
  have h21 := fst' h2
  have h22 := snd' h2
  exact ⟨fst' h1, fst' (snd' h1), fst' (snd' (snd' h1)), snd' (snd' (snd' h1)),
    fst' h21, fst' (snd' h21), fst' (snd' (snd' h21)), snd' (snd' (snd' h21)),
    fst' h22, snd' h22⟩

private theorem budget_fsPack {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {ph xLen q inPos idx rCode pow3 : α → ℕ} {wPos : α → List ℕ}
    {b0 : α → Bool} {inSym : α → Option Bool}
    (hph : ComputableInSpace ph encIn encNat Bs)
    (hx : ComputableInSpace xLen encIn encNat Bs)
    (hq : ComputableInSpace q encIn encNat Bs)
    (hin : ComputableInSpace inPos encIn encNat Bs)
    (hw : ComputableInSpace wPos encIn (encList encNat) Bs)
    (hi : ComputableInSpace idx encIn encNat Bs)
    (hr : ComputableInSpace rCode encIn encNat Bs)
    (hp : ComputableInSpace pow3 encIn encNat Bs)
    (hb : ComputableInSpace b0 encIn encBool Bs)
    (hs : ComputableInSpace inSym encIn (encOption encBool) Bs) :
    ComputableInSpace
      (fun x => ((ph x, xLen x, q x, inPos x), (wPos x, idx x, rCode x, pow3 x),
        (b0 x, inSym x))) encIn encFreeSliceSt Bs :=
  budget_prod
    (budget_prod hph (budget_prod hx (budget_prod hq hin)))
    (budget_prod
      (budget_prod hw (budget_prod hi (budget_prod hr hp)))
      (budget_prod hb hs))

private theorem budget_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

private theorem budget_natLe {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs :=
  (budget_finite (encC := encBool) Bool.not (budget_natLt hb ha)).of_enc_eq fun x => by
    congr 1; by_cases h : a x ≤ b x <;> simp [h, show b x < a x ↔ ¬a x ≤ b x by omega]

theorem freeSliceMachine_halted_inSpace {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ)
    (tbl : FsTable k nQ) (pFree pS : Polynomial ℕ) :
    ComputableInSpace (freeSliceMachine hnQ qInit tbl pFree pS).halted encFreeSliceSt encBool
      fun s => (encFreeSliceSt s).length := by
  have hid : ComputableInSpace (fun s : FreeSliceSt => s) encFreeSliceSt encFreeSliceSt
      fun s => (encFreeSliceSt s).length := of_inO (ComputableInO.of_eq fun _ => rfl)
  exact budget_natEq (fs_extractors hid).1 (budget_const 10)

theorem freeSliceMachine_action_inSpace {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ)
    (tbl : FsTable k nQ) (pFree pS : Polynomial ℕ) :
    ComputableInSpace (freeSliceMachine hnQ qInit tbl pFree pS).action encFreeSliceSt encCatOp
      fun s => (encFreeSliceSt s).length := by
  have hid : ComputableInSpace (fun s : FreeSliceSt => s) encFreeSliceSt encFreeSliceSt
      fun s => (encFreeSliceSt s).length := of_inO (ComputableInO.of_eq fun _ => rfl)
  obtain ⟨hph, hx, hq, hin, hw, hi, hr, _, hb0, hsym⟩ := fs_extractors hid
  have hfree := oc_freeSlice_budget_polyEval pFree hx
  have hS := oc_freeSlice_budget_polyEval pS hx
  have hW := budget_natAdd (budget_natMul (budget_const 2) hS) (budget_const 1)
  have h2kW := budget_natMul (budget_const (2 * k)) hW
  have hqF := budget_finMod hnQ hq
  have hrF := budget_finMod (pow_pos (by decide : 0 < 3) k) hr
  have hcellAddr := budget_natAdd hfree
    (budget_natMul (budget_const 2)
      (budget_natAdd (budget_natMul hi hW) (budget_getD hw hi)))
  have hcellAddr1 := budget_natAdd hcellAddr (budget_const 1)
  -- Phase 6 & 7 finite table lookup on `(qF, inSym, rF, idx % k)` (guarded by `idx < k`).
  have hph6 : ComputableInSpace
      (fun s : FreeSliceSt =>
        if h : s.2.1.2.1 < k then
          let qF : Fin nQ := ⟨s.1.2.2.1 % nQ, Nat.mod_lt _ hnQ⟩
          let rF : Fin (3 ^ k) := ⟨s.2.1.2.2.1 % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩
          let tag := tbl.writeTag (qF, s.2.2.2, rF, ⟨s.2.1.2.1, h⟩)
          if tag = 0 then CatOp.nop
          else CatOp.writeCat
            (pFree.eval s.1.2.1 + 2 * (s.2.1.2.1 * (2 * pS.eval s.1.2.1 + 1) +
              s.2.1.1.getD s.2.1.2.1 0)) (decide (2 ≤ tag))
        else CatOp.nop) encFreeSliceSt encCatOp fun s => (encFreeSliceSt s).length := by
    by_cases hk : 0 < k
    · have hiF := budget_finMod hk hi
      have harg := budget_prod hqF (budget_prod hsym (budget_prod hrF hiF))
      have htag := budget_finite (encC := encNat) tbl.writeTag harg
      have hbody := budget_ite (budget_natIsZero htag)
        ComputableInSpace.budget_catOp_nop
        (ComputableInSpace.budget_catOp_writeCat hcellAddr (budget_natLe (budget_const 2) htag))
      refine (budget_ite (budget_natLt hi (budget_const k)) hbody
        ComputableInSpace.budget_catOp_nop).of_enc_eq fun s => ?_
      by_cases hlt : s.2.1.2.1 < k
      · have hmod : s.2.1.2.1 % k = s.2.1.2.1 := Nat.mod_eq_of_lt hlt
        simp [hlt, hmod]
      · simp [hlt]
    · have hk0 : k = 0 := by omega
      subst hk0
      exact ComputableInSpace.budget_catOp_nop.of_enc_eq fun s => by simp
  have hph7 : ComputableInSpace
      (fun s : FreeSliceSt =>
        if h : s.2.1.2.1 < k then
          let qF : Fin nQ := ⟨s.1.2.2.1 % nQ, Nat.mod_lt _ hnQ⟩
          let rF : Fin (3 ^ k) := ⟨s.2.1.2.2.1 % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩
          let tag := tbl.writeTag (qF, s.2.2.2, rF, ⟨s.2.1.2.1, h⟩)
          CatOp.writeCat
            (pFree.eval s.1.2.1 + 2 * (s.2.1.2.1 * (2 * pS.eval s.1.2.1 + 1) +
              s.2.1.1.getD s.2.1.2.1 0) + 1) (decide (tag = 3))
        else CatOp.nop) encFreeSliceSt encCatOp fun s => (encFreeSliceSt s).length := by
    by_cases hk : 0 < k
    · have hiF := budget_finMod hk hi
      have harg := budget_prod hqF (budget_prod hsym (budget_prod hrF hiF))
      have htag := budget_finite (encC := encNat) tbl.writeTag harg
      have hbody := ComputableInSpace.budget_catOp_writeCat hcellAddr1
        (budget_natEq htag (budget_const 3))
      refine (budget_ite (budget_natLt hi (budget_const k)) hbody
        ComputableInSpace.budget_catOp_nop).of_enc_eq fun s => ?_
      by_cases hlt : s.2.1.2.1 < k
      · have hmod : s.2.1.2.1 % k = s.2.1.2.1 := Nat.mod_eq_of_lt hlt
        simp [hlt, hmod]
      · simp [hlt]
    · have hk0 : k = 0 := by omega
      subst hk0
      exact ComputableInSpace.budget_catOp_nop.of_enc_eq fun s => by simp
  have hph8 := budget_finite (encC := encCatOp)
    (fun arg : Fin nQ × Option Bool × Fin (3 ^ k) =>
      match tbl.out arg with | some b => CatOp.emitBit b | none => CatOp.nop)
    (budget_prod hqF (budget_prod hsym hrF))
  have hph0 := ComputableInSpace.budget_catOp_readInput (budget_natMul (budget_const 2) hx)
  have hph1 := ComputableInSpace.budget_catOp_readInput
    (budget_natAdd (budget_natMul (budget_const 2) hx) (budget_const 1))
  have hph2 := budget_ite (budget_natLt hi h2kW)
    (ComputableInSpace.budget_catOp_writeCat (budget_natAdd hfree hi) (budget_const false))
    ComputableInSpace.budget_catOp_nop
  have hph3 := budget_ite
    (budget_boolAnd (budget_natLt (budget_const 0) hin) (budget_natLe hin hx))
    (ComputableInSpace.budget_catOp_readInput
      (budget_natAdd (budget_natMul (budget_const 2) (budget_natPred hin)) (budget_const 1)))
    ComputableInSpace.budget_catOp_nop
  have hph4 := budget_ite (budget_natLt hi (budget_const k))
    (ComputableInSpace.budget_catOp_readCat hcellAddr)
    ComputableInSpace.budget_catOp_nop
  have hph5 := ComputableInSpace.budget_catOp_readCat hcellAddr1
  have hph9 := ComputableInSpace.budget_catOp_readInput
    (budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hx) (budget_const 2)) hi)
  have hph11 := ComputableInSpace.budget_catOp_emitBit hb0
  have hall :=
    budget_ite (budget_natEq hph (budget_const 0)) hph0 <|
    budget_ite (budget_natEq hph (budget_const 1)) hph1 <|
    budget_ite (budget_natEq hph (budget_const 2)) hph2 <|
    budget_ite (budget_natEq hph (budget_const 3)) hph3 <|
    budget_ite (budget_natEq hph (budget_const 4)) hph4 <|
    budget_ite (budget_natEq hph (budget_const 5)) hph5 <|
    budget_ite (budget_natEq hph (budget_const 6)) hph6 <|
    budget_ite (budget_natEq hph (budget_const 7)) hph7 <|
    budget_ite (budget_natEq hph (budget_const 8)) hph8 <|
    budget_ite (budget_natEq hph (budget_const 9)) hph9 <|
    budget_ite (budget_natEq hph (budget_const 11)) hph11
      ComputableInSpace.budget_catOp_nop
  refine hall.of_enc_eq fun s => ?_
  unfold freeSliceMachine
  dsimp only
  congr 1
  by_cases hp0 : s.1.1 = 0
  · simp [hp0]
  by_cases hp1 : s.1.1 = 1
  · simp [hp1]
  by_cases hp2 : s.1.1 = 2
  · simp [hp2]
  by_cases hp3 : s.1.1 = 3
  · simp [hp3]
  by_cases hp4 : s.1.1 = 4
  · simp [hp4]
  by_cases hp5 : s.1.1 = 5
  · simp [hp5]
  by_cases hp6 : s.1.1 = 6
  · simp [hp6]
  by_cases hp7 : s.1.1 = 7
  · simp [hp7]
  by_cases hp8 : s.1.1 = 8
  · simp [hp8]
  by_cases hp9 : s.1.1 = 9
  · simp [hp9]
  by_cases hp11 : s.1.1 = 11
  · simp [hp11]
  · simp [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp11]

theorem freeSliceMachine_next_inSpace {k nQ : ℕ} (hnQ : 0 < nQ) (qInit : ℕ)
    (tbl : FsTable k nQ) (pFree pS : Polynomial ℕ) :
    ComputableInSpace (freeSliceMachine hnQ qInit tbl pFree pS).next
      (encPair encFreeSliceSt (encOption encBool)) encFreeSliceSt
      fun p => (encPair encFreeSliceSt (encOption encBool) p).length := by
  let encP := encPair encFreeSliceSt (encOption encBool)
  have hid : ComputableInSpace (fun p : FreeSliceSt × Option Bool => p) encP encP
      fun p => (encP p).length := of_inO (ComputableInO.of_eq fun _ => rfl)
  have hs := fst' hid
  have hrep := snd' hid
  obtain ⟨hph, hx, hq, hin, hw, hi, hr, hpw, hb0, hsym⟩ := fs_extractors hs
  have hS := oc_freeSlice_budget_polyEval pS hx
  have hW := budget_natAdd (budget_natMul (budget_const 2) hS) (budget_const 1)
  have h2kW := budget_natMul (budget_const (2 * k)) hW
  have hqF := budget_finMod hnQ hq
  have hrF := budget_finMod (pow_pos (by decide : 0 < 3) k) hr
  have hrepTrue : ComputableInSpace (fun p : FreeSliceSt × Option Bool => decide (p.2 = some true))
      encP encBool fun p => (encP p).length :=
    budget_finite (encC := encBool) (fun o : Option Bool => decide (o = some true)) hrep
  have hrepGet := budget_optionGetD false hrep
  have h0 := budget_ite hrepTrue
    (budget_fsPack (budget_const 0) (budget_natSucc hx) hq (budget_const 0) hw (budget_const 0)
      (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
    (budget_fsPack (budget_const 1) hx hq (budget_const 0) hw (budget_const 0)
      (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
  have h1 := budget_ite hrepTrue
    (budget_fsPack (budget_const 2) hx (budget_const qInit) (budget_const 0)
      (budget_replicate_const k hS) (budget_const 0) (budget_const 0) (budget_const 1)
      (budget_const false) (budget_const none))
    (budget_fsPack (budget_const 9) hx hq (budget_const 0) (budget_const []) (budget_const 0)
      (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
  have h2 := budget_ite (budget_natLt hi h2kW)
    (budget_fsPack (budget_const 2) hx hq (budget_const 0) hw (budget_natSucc hi)
      (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
    (budget_fsPack (budget_const 3) hx hq (budget_const 1) hw (budget_const 0)
      (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
  have hsym3 := budget_ite
    (budget_boolAnd (budget_natLt (budget_const 0) hin) (budget_natLe hin hx))
    hrep (budget_const none)
  have h3 := budget_fsPack (budget_const 4) hx hq hin hw (budget_const 0)
    (budget_const 0) (budget_const 1) (budget_const false) hsym3
  have h4 := budget_ite (budget_natLt hi (budget_const k))
    (budget_fsPack (budget_const 5) hx hq hin hw hi hr hpw hrepGet hsym)
    (budget_fsPack (budget_const 6) hx hq hin hw (budget_const 0) hr (budget_const 1)
      (budget_const false) hsym)
  have hc5 := budget_finite (encC := encNat)
    (fun q : Bool × Bool => if !q.1 then 0 else if !q.2 then 1 else 2)
    (budget_prod hb0 hrepGet)
  have h5 := budget_fsPack (budget_const 4) hx hq hin hw (budget_natSucc hi)
    (budget_natAdd hr (budget_natMul hc5 hpw)) (budget_natMul (budget_const 3) hpw)
    (budget_const false) hsym
  have h6 : ComputableInSpace
      (fun p : FreeSliceSt × Option Bool =>
        let s := p.1
        let qF : Fin nQ := ⟨s.1.2.2.1 % nQ, Nat.mod_lt _ hnQ⟩
        let rF : Fin (3 ^ k) := ⟨s.2.1.2.2.1 % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩
        if h : s.2.1.2.1 < k then
          let tag := tbl.writeTag (qF, s.2.2.2, rF, ⟨s.2.1.2.1, h⟩)
          let d := tbl.dir (qF, s.2.2.2, rF, ⟨s.2.1.2.1, h⟩)
          if tag = 0 then
            let wPos' := s.2.1.1.set s.2.1.2.1 (fsStepHead (s.2.1.1.getD s.2.1.2.1 0) d)
            ((6, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
              (wPos', s.2.1.2.1 + 1, s.2.1.2.2.1, 1), (false, s.2.2.2))
          else
            ((7, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
              (s.2.1.1, s.2.1.2.1, s.2.1.2.2.1, 1), (false, s.2.2.2))
        else
          ((8, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
            (s.2.1.1, 0, s.2.1.2.2.1, 1), (false, s.2.2.2)))
      encP encFreeSliceSt fun p => (encP p).length := by
    have helse := budget_fsPack (budget_const 8) hx hq hin hw (budget_const 0)
      hr (budget_const 1) (budget_const false) hsym
    by_cases hk : 0 < k
    · have hiF := budget_finMod hk hi
      have harg := budget_prod hqF (budget_prod hsym (budget_prod hrF hiF))
      have htag := budget_finite (encC := encNat) tbl.writeTag harg
      have hd := budget_finite (encC := encNat) tbl.dir harg
      have hcur := budget_getD hw hi
      have hstepH := budget_ite (budget_natIsZero hd) (budget_natPred hcur)
        (budget_ite (budget_natEq hd (budget_const 2)) (budget_natSucc hcur) hcur)
      have hw' := budget_set hw hi hstepH
      have hbody := budget_ite (budget_natIsZero htag)
        (budget_fsPack (budget_const 6) hx hq hin hw' (budget_natSucc hi) hr (budget_const 1)
          (budget_const false) hsym)
        (budget_fsPack (budget_const 7) hx hq hin hw hi hr (budget_const 1)
          (budget_const false) hsym)
      refine (budget_ite (budget_natLt hi (budget_const k)) hbody helse).of_enc_eq fun p => ?_
      by_cases hlt : p.1.2.1.2.1 < k
      · have hmod : p.1.2.1.2.1 % k = p.1.2.1.2.1 := Nat.mod_eq_of_lt hlt
        simp [hlt, hmod, fsStepHead]
      · simp [hlt]
    · have hk0 : k = 0 := by omega
      subst hk0
      exact helse.of_enc_eq fun p => by simp
  have h7 : ComputableInSpace
      (fun p : FreeSliceSt × Option Bool =>
        let s := p.1
        let qF : Fin nQ := ⟨s.1.2.2.1 % nQ, Nat.mod_lt _ hnQ⟩
        let rF : Fin (3 ^ k) := ⟨s.2.1.2.2.1 % 3 ^ k, Nat.mod_lt _ (pow_pos (by decide) k)⟩
        if h : s.2.1.2.1 < k then
          let d := tbl.dir (qF, s.2.2.2, rF, ⟨s.2.1.2.1, h⟩)
          let wPos' := s.2.1.1.set s.2.1.2.1 (fsStepHead (s.2.1.1.getD s.2.1.2.1 0) d)
          ((6, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
            (wPos', s.2.1.2.1 + 1, s.2.1.2.2.1, 1), (false, s.2.2.2))
        else
          ((8, s.1.2.1, s.1.2.2.1, s.1.2.2.2),
            (s.2.1.1, 0, s.2.1.2.2.1, 1), (false, s.2.2.2)))
      encP encFreeSliceSt fun p => (encP p).length := by
    have helse := budget_fsPack (budget_const 8) hx hq hin hw (budget_const 0)
      hr (budget_const 1) (budget_const false) hsym
    by_cases hk : 0 < k
    · have hiF := budget_finMod hk hi
      have harg := budget_prod hqF (budget_prod hsym (budget_prod hrF hiF))
      have hd := budget_finite (encC := encNat) tbl.dir harg
      have hcur := budget_getD hw hi
      have hstepH := budget_ite (budget_natIsZero hd) (budget_natPred hcur)
        (budget_ite (budget_natEq hd (budget_const 2)) (budget_natSucc hcur) hcur)
      have hw' := budget_set hw hi hstepH
      have hbody := budget_fsPack (budget_const 6) hx hq hin hw' (budget_natSucc hi) hr
        (budget_const 1) (budget_const false) hsym
      refine (budget_ite (budget_natLt hi (budget_const k)) hbody helse).of_enc_eq fun p => ?_
      by_cases hlt : p.1.2.1.2.1 < k
      · have hmod : p.1.2.1.2.1 % k = p.1.2.1.2.1 := Nat.mod_eq_of_lt hlt
        simp [hlt, hmod, fsStepHead]
      · simp [hlt]
    · have hk0 : k = 0 := by omega
      subst hk0
      exact helse.of_enc_eq fun p => by simp
  have harg8 := budget_prod hqF (budget_prod hsym hrF)
  have hinD8 := budget_finite (encC := encNat) tbl.inDir harg8
  have hinPos8 := budget_ite (budget_natIsZero hinD8) (budget_natPred hin)
    (budget_ite (budget_natEq hinD8 (budget_const 2))
      (budget_ite (budget_natLt hin (budget_natSucc hx)) (budget_natSucc hin) hin) hin)
  have hnextQ8 := budget_finite (encC := encOption encNat) tbl.nextQ harg8
  have h8 := budget_ite (budget_optionIsSome hnextQ8)
    (budget_fsPack (budget_const 3) hx (budget_optionGetD 0 hnextQ8) hinPos8 hw
      (budget_const 0) (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
    (budget_fsPack (budget_const 10) hx hq hinPos8 hw
      (budget_const 0) (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
  have h9 := budget_ite (budget_optionIsSome hrep)
    (budget_fsPack (budget_const 11) hx hq (budget_const 0) (budget_const []) hi
      (budget_const 0) (budget_const 1) hrepGet (budget_const none))
    (budget_fsPack (budget_const 10) hx hq (budget_const 0) (budget_const []) hi
      (budget_const 0) (budget_const 1) (budget_const false) (budget_const none))
  have h11 := budget_fsPack (budget_const 9) hx hq (budget_const 0) (budget_const [])
    (budget_natSucc hi) (budget_const 0) (budget_const 1) (budget_const false) (budget_const none)
  have hall :=
    budget_ite (budget_natEq hph (budget_const 0)) h0 <|
    budget_ite (budget_natEq hph (budget_const 1)) h1 <|
    budget_ite (budget_natEq hph (budget_const 2)) h2 <|
    budget_ite (budget_natEq hph (budget_const 3)) h3 <|
    budget_ite (budget_natEq hph (budget_const 4)) h4 <|
    budget_ite (budget_natEq hph (budget_const 5)) h5 <|
    budget_ite (budget_natEq hph (budget_const 6)) h6 <|
    budget_ite (budget_natEq hph (budget_const 7)) h7 <|
    budget_ite (budget_natEq hph (budget_const 8)) h8 <|
    budget_ite (budget_natEq hph (budget_const 9)) h9 <|
    budget_ite (budget_natEq hph (budget_const 11)) h11 hs
  refine hall.of_enc_eq fun p => ?_
  unfold freeSliceMachine
  dsimp only
  congr 1
  by_cases hp0 : p.1.1.1 = 0
  · simp [hp0]
  by_cases hp1 : p.1.1.1 = 1
  · simp [hp1]
  by_cases hp2 : p.1.1.1 = 2
  · simp [hp2]
  by_cases hp3 : p.1.1.1 = 3
  · simp [hp3]
  by_cases hp4 : p.1.1.1 = 4
  · simp [hp4]
  by_cases hp5 : p.1.1.1 = 5
  · simp [hp5]
  by_cases hp6 : p.1.1.1 = 6
  · simp [hp6]
  by_cases hp7 : p.1.1.1 = 7
  · simp [hp7]
  by_cases hp8 : p.1.1.1 = 8
  · simp only [hp8, ↓reduceIte, decide_true]
    cases tbl.nextQ _ <;> simp
  by_cases hp9 : p.1.1.1 = 9
  · simp only [hp9, ↓reduceIte, decide_true]
    cases p.2 <;> simp
  by_cases hp11 : p.1.1.1 = 11
  · simp [hp11]
  · simp [hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp11]

end InSpaceCerts


end FreeSliceMachine

end Papers.arxiv_2512_09374
