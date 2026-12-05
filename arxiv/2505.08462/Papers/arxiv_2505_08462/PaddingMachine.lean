module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08462.BinaryPadding
public import Papers.arxiv_2505_08462.CounterMachine
public import Papers.arxiv_2505_08462.QuantumVerifier
public import Papers.arxiv_2505_08462.QuantumVerifierCompose
public import Papers.arxiv_2505_08462.ShlCore
public import Papers.arxiv_2505_08462.ShlMachine

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_08462.CounterMachineCompiler

/-!
# Section 3.2 `O(log n / log log n)`-Space Quantum Verifier for Padded Problems

This module constructs the deterministic classical preprocessing phase `padCheckMachine` (built as
a four-counter program `padCheckProg` reusing `shlStepCode` and compiled via
`CounterProg.compile`), proves that it decides `{ x | ∃ w, IsCeilPadding x w }` within space
`O(log n / log log n)` and cubic time on *all* inputs (`padCheckMachine_spec`), and composes it
with any `QMASPACE(O(log n))` quantum verifier for `A` via `composeClassicalQuantum` to obtain a
polynomial-time `O(log n / log log n)`-space quantum verifier for `padPromiseCeil A` using `o(n)`
proof qubits (`padded_mem_QMASPACE_sublog` and `padded_mem_QMASPACE_sublog_space`).
-/

public section

namespace Papers.arxiv_2505_08462

open Filter Asymptotics

/-! ### Phase 2 Counter Program for Padding Validation -/

/-- Control labels for Phase 2 of `padCheckProg`, executed after `shlStepCode` verifies that the
upper track is `shlWord k` (`k > 0`) and deposits `L = Nat.log 2 k + 1` in register `r0`. -/
inductive PadPhase2Lbl
  | chkOnes_step | chkOnes_br
  | rew1_step | rew1_br
  | scanLow_bits | scanLow_bitsBr | scanLow_pads | scanLow_padsBr
  | rew2_step | rew2_br
  | sz_copy | sz_loop | sz_restore | sz_div | sz_inc
  | cd_copyM | cd_outer | cd_restore3 | cd_inc2 | cd_copyD | cd_inner | cd_dec3 | cd_clear0
  | pow_initClear | pow_initOne | pow_loop | pow_mul
  | cnt_step | cnt_br | cnt_dec
  | rew3_step | rew3_br
  | acc | rej
  deriving DecidableEq, Repr

/-- Explicit enumeration of `PadPhase2Lbl` establishing finiteness. -/
def padPhase2LblList : List PadPhase2Lbl :=
  [.chkOnes_step, .chkOnes_br, .rew1_step, .rew1_br,
   .scanLow_bits, .scanLow_bitsBr, .scanLow_pads, .scanLow_padsBr, .rew2_step, .rew2_br,
   .sz_copy, .sz_loop, .sz_restore, .sz_div, .sz_inc,
   .cd_copyM, .cd_outer, .cd_restore3, .cd_inc2, .cd_copyD, .cd_inner, .cd_dec3, .cd_clear0,
   .pow_initClear, .pow_initOne, .pow_loop, .pow_mul,
   .cnt_step, .cnt_br, .cnt_dec, .rew3_step, .rew3_br, .acc, .rej]

instance : Fintype PadPhase2Lbl where
  elems := padPhase2LblList.toFinset
  complete l := List.mem_toFinset.mpr (by cases l <;> decide)

/-- Phase 2 instruction table verifying `k = 2^L - 1`, checking lower-track format `{0,1}^* #^+`,
computing `d = |bin(L)|`, `i = ⌈L / d⌉`, `2^i`, and testing `|w| ≤ 2^i`. -/
@[expose] def padPhase2Code : PadPhase2Lbl → CounterInstr PadSym (ShlLbl ⊕ PadPhase2Lbl)
  | .chkOnes_step => .moveI .left (Sum.inr .chkOnes_br)
  | .chkOnes_br => .branchI fun s => match s with
      | .sym (.one, _) => Sum.inr .chkOnes_step
      | .sym (.sep, _) => Sum.inr .rew1_step
      | _ => Sum.inr .rej
  | .rew1_step => .moveI .left (Sum.inr .rew1_br)
  | .rew1_br => .branchI fun s => match s with
      | .leftEnd => Sum.inr .scanLow_bits
      | _ => Sum.inr .rew1_step
  | .scanLow_bits => .moveI .right (Sum.inr .scanLow_bitsBr)
  | .scanLow_bitsBr => .branchI fun s => match s with
      | .sym (_, .zero) | .sym (_, .one) => Sum.inr .scanLow_bits
      | .sym (_, .pad) => Sum.inr .scanLow_pads
      | _ => Sum.inr .rej
  | .scanLow_pads => .moveI .right (Sum.inr .scanLow_padsBr)
  | .scanLow_padsBr => .branchI fun s => match s with
      | .sym (_, .pad) => Sum.inr .scanLow_pads
      | .rightEnd => Sum.inr .rew2_step
      | _ => Sum.inr .rej
  | .rew2_step => .moveI .left (Sum.inr .rew2_br)
  | .rew2_br => .branchI fun s => match s with
      | .leftEnd => Sum.inr .sz_copy
      | _ => Sum.inr .rew2_step
  | .sz_copy => .copy 0 2 (Sum.inr .sz_loop)
  | .sz_loop => .decBranch 2 (Sum.inr .cd_copyM) (Sum.inr .sz_restore)
  | .sz_restore => .inc 2 (Sum.inr .sz_div)
  | .sz_div => .div2 2 (Sum.inr .sz_inc)
  | .sz_inc => .inc 1 (Sum.inr .sz_loop)
  | .cd_copyM => .copy 0 3 (Sum.inr .cd_outer)
  | .cd_outer => .decBranch 3 (Sum.inr .cd_clear0) (Sum.inr .cd_restore3)
  | .cd_restore3 => .inc 3 (Sum.inr .cd_inc2)
  | .cd_inc2 => .inc 2 (Sum.inr .cd_copyD)
  | .cd_copyD => .copy 1 0 (Sum.inr .cd_inner)
  | .cd_inner => .decBranch 0 (Sum.inr .cd_outer) (Sum.inr .cd_dec3)
  | .cd_dec3 => .decBranch 3 (Sum.inr .cd_clear0) (Sum.inr .cd_inner)
  | .cd_clear0 => .clear 0 (Sum.inr .pow_initClear)
  | .pow_initClear => .clear 1 (Sum.inr .pow_initOne)
  | .pow_initOne => .inc 1 (Sum.inr .pow_loop)
  | .pow_loop => .decBranch 2 (Sum.inr .cnt_step) (Sum.inr .pow_mul)
  | .pow_mul => .mul2 1 (Sum.inr .pow_loop)
  | .cnt_step => .moveI .right (Sum.inr .cnt_br)
  | .cnt_br => .branchI fun s => match s with
      | .sym (_, .zero) | .sym (_, .one) => Sum.inr .cnt_dec
      | .sym (_, .pad) => Sum.inr .rew3_step
      | _ => Sum.inr .rej
  | .cnt_dec => .decBranch 1 (Sum.inr .rej) (Sum.inr .cnt_step)
  | .rew3_step => .moveI .left (Sum.inr .rew3_br)
  | .rew3_br => .branchI fun s => match s with
      | .leftEnd => Sum.inr .acc
      | _ => Sum.inr .rew3_step
  | .acc | .rej => .branchI fun _ => Sum.inr .rej

/-- Full four-counter program checking `{ x : List PadSym | ∃ w, IsCeilPadding x w }`. -/
@[expose] def padCheckProg : CounterProg PadSym where
  L := ShlLbl ⊕ PadPhase2Lbl
  init := Sum.inl .start
  acc := Sum.inr .acc
  rej := Sum.inr .rej
  hAccNeRej := by simp
  code
    | Sum.inl l => shlStepCode Prod.fst Sum.inl (Sum.inr .chkOnes_step) (Sum.inr .rej) l
    | Sum.inr l => padPhase2Code l

/-- Compiled deterministic single-work-tape classical preprocessor for Section 3.2. -/
@[expose] def padCheckMachine : ClassicalMachine PadSym WorkCell :=
  padCheckProg.compile

/-! ### Phase 2 Arithmetic and Subroutine Lemmas -/

private theorem pad_nh_inl (l : ShlLbl) :
    Sum.inl l ≠ padCheckProg.acc ∧ Sum.inl l ≠ padCheckProg.rej :=
  ⟨by simp [padCheckProg], by simp [padCheckProg]⟩

private theorem pad_code_inl (l : ShlLbl) :
    padCheckProg.code (Sum.inl l) =
      shlStepCode Prod.fst Sum.inl (Sum.inr .chkOnes_step) (Sum.inr .rej) l := rfl

private theorem read_padSym_eq (x : List PadSym) {pos : ℕ} {a : PadSym}
    (hpos : 1 ≤ pos) (hget : x[pos - 1]? = some a) :
    readInput x pos = .sym a := by
  have hne : pos ≠ 0 := by omega
  simp [readInput_eq, hne, hget]

private theorem rewind_reaches (stepLbl brLbl nextLbl : PadPhase2Lbl)
    (hnh1 : stepLbl ≠ .acc ∧ stepLbl ≠ .rej) (hnh2 : brLbl ≠ .acc ∧ brLbl ≠ .rej)
    (hstep : padPhase2Code stepLbl = .moveI .left (Sum.inr brLbl))
    (hbr : padPhase2Code brLbl = .branchI fun s => match s with
      | .leftEnd => Sum.inr nextLbl | _ => Sum.inr stepLbl)
    (x : List PadSym) (posI S : ℕ) (regs : Fin 4 → ℕ)
    (hpos1 : 1 ≤ posI) (hpos2 : posI ≤ x.length + 1) (hS : maxRegSize regs ≤ S) :
    padCheckProg.ReachesNH x ⟨Sum.inr stepLbl, posI, regs⟩ ⟨Sum.inr nextLbl, 0, regs⟩
      (2 * posI) S := by
  obtain ⟨k, hk⟩ : ∃ k, posI = k + 1 := ⟨posI - 1, by omega⟩
  subst hk
  induction k with
  | zero =>
    apply CounterProg.ReachesNH.step_moveI
      ⟨fun h => hnh1.1 (Sum.inr.inj h), fun h => hnh1.2 (Sum.inr.inj h)⟩
      hstep (by omega) ⟨by omega, fun _ => by decide⟩ hS
    apply CounterProg.ReachesNH.step_branchI
      ⟨fun h => hnh2.1 (Sum.inr.inj h), fun h => hnh2.2 (Sum.inr.inj h)⟩
      hbr (by simp [Move.apply_eq]) hS
    simpa [Move.apply_eq, readInput_eq] using CounterProg.ReachesNH.refl (P := padCheckProg) hS
  | succ k ih =>
    apply CounterProg.ReachesNH.step_moveI
      ⟨fun h => hnh1.1 (Sum.inr.inj h), fun h => hnh1.2 (Sum.inr.inj h)⟩
      hstep (by omega) ⟨by omega, fun _ => by decide⟩ hS
    apply CounterProg.ReachesNH.step_branchI
      ⟨fun h => hnh2.1 (Sum.inr.inj h), fun h => hnh2.2 (Sum.inr.inj h)⟩
      hbr (by simp [Move.apply_eq]; omega) hS
    have hlt : k < x.length := by omega
    have hr : readInput x (k + 1 + 1 - 1) = .sym x[k] := by
      rw [show k + 1 + 1 - 1 = k + 1 by omega]
      exact readInput_of_lt x hlt
    simp only [Move.apply_eq, hr]
    simpa [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] using ih (by omega) (by omega)

private theorem chkOnes_reaches (x : List PadSym) (r0 B d M : ℕ)
    (hB : 1 ≤ B) (hbound : B + d ≤ x.length) (hr0 : r0 ≤ M)
    (hones : ∀ j < d, (x.map Prod.fst)[B + j]? = some .one)
    (hsep : (x.map Prod.fst)[B - 1]? = some .sep) :
    padCheckProg.ReachesNH x ⟨Sum.inr .chkOnes_step, B + d + 1, mkRegs r0 0 0 0⟩
      ⟨Sum.inr .rew1_step, B, mkRegs r0 0 0 0⟩ (2 * d + 2) M.size := by
  induction d with
  | zero =>
    apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
      (by omega) ⟨by omega, fun _ => by decide⟩
      (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
      (by simp [Move.apply_eq]; omega)
      (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    have hlt : B - 1 < x.length := by omega
    have hfst : x[B - 1].1 = .sep := by
      have hg := hsep
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at hg
      exact Option.some.inj (by simpa using hg)
    have hr : readInput x (B + 0 + 1 - 1) = .sym x[B - 1] := by
      have hne : B ≠ 0 := by omega
      simp [readInput_eq, hne, hlt]
    rcases hpair : x[B - 1] with ⟨u, l⟩
    rw [hpair] at hfst hr; dsimp only at hfst; subst hfst
    simp only [Move.apply_eq, hr]
    exact CounterProg.ReachesNH.refl
      (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  | succ d ih =>
    apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
      (by omega) ⟨by omega, fun _ => by decide⟩
      (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
      (by simp [Move.apply_eq]; omega)
      (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
    have hlt : B + d < x.length := by omega
    have hfst : x[B + d].1 = .one := by
      have hg := hones d (Nat.lt_succ_self d)
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at hg
      exact Option.some.inj (by simpa using hg)
    have hr : readInput x (B + (d + 1) + 1 - 1) = .sym x[B + d] := by
      simp [readInput_eq, hlt]
    rcases hpair : x[B + d] with ⟨u, l⟩
    rw [hpair] at hfst hr; dsimp only at hfst; subst hfst
    simp only [Move.apply_eq, hr]
    exact ih (by omega) (fun j hj => hones j (by omega))

private theorem chkOnes_reject (x : List PadSym) (r0 B d M : ℕ)
    (hbound : B + d ≤ x.length) (hr0 : r0 ≤ M)
    (hfail : ¬ ∀ j < d, (x.map Prod.fst)[B + j]? = some .one)
    (hnoSep : ∀ j < d, (x.map Prod.fst)[B + j]? ≠ some .sep) :
    ∃ T ≤ 2 * d, ∃ posI' regs',
      padCheckProg.ReachesNH x ⟨Sum.inr .chkOnes_step, B + d + 1, mkRegs r0 0 0 0⟩
        ⟨Sum.inr .rej, posI', regs'⟩ T M.size := by
  induction d with
  | zero => exact absurd (fun _ h => by omega) hfail
  | succ d ih =>
    by_cases hd1 : (x.map Prod.fst)[B + d]? = some .one
    · have hfail' : ¬ ∀ j < d, (x.map Prod.fst)[B + j]? = some .one := by
        intro hall; apply hfail; intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
        · exact hall j h
        · exact hd1
      obtain ⟨T', hT', posI', regs', hrec⟩ := ih (by omega) hfail' (fun j hj => hnoSep j (by omega))
      refine ⟨T' + 2, by omega, posI', regs', ?_⟩
      apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
        (by omega) ⟨by omega, fun _ => by decide⟩
        (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
        (by simp [Move.apply_eq]; omega)
        (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      have hlt : B + d < x.length := by omega
      have hfst : x[B + d].1 = .one := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt] at hd1
        exact Option.some.inj (by simpa using hd1)
      have hr : readInput x (B + (d + 1) + 1 - 1) = .sym x[B + d] := by simp [readInput_eq, hlt]
      rcases hpair : x[B + d] with ⟨u, l⟩
      rw [hpair] at hfst hr; dsimp only at hfst; subst hfst
      simp only [Move.apply_eq, hr]
      exact hrec
    · refine ⟨2, by omega, B + d + 1, mkRegs r0 0 0 0, ?_⟩
      apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
        (by omega) ⟨by omega, fun _ => by decide⟩
        (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
        (by simp [Move.apply_eq]; omega)
        (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      have hlt : B + d < x.length := by omega
      have hne1 : x[B + d].1 ≠ .one := fun h => hd1 (by simp [hlt, h])
      have hneSep : x[B + d].1 ≠ .sep :=
        fun h => hnoSep d (Nat.lt_succ_self d) (by simp [hlt, h])
      have hr : readInput x (B + (d + 1) + 1 - 1) = .sym x[B + d] := by simp [readInput_eq, hlt]
      rcases hpair : x[B + d] with ⟨u, l⟩
      rw [hpair] at hne1 hneSep hr; dsimp only at hne1 hneSep
      simp only [Move.apply_eq, hr]
      cases u with
      | zero =>
        exact CounterProg.ReachesNH.refl
          (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      | one => exact absurd rfl hne1
      | sep => exact absurd rfl hneSep

private theorem scanLow_step_right (x : List PadSym) (pos M r0 T : ℕ)
    (lbl branchLbl : PadPhase2Lbl) (br : TapeSym PadSym → Sum ShlLbl PadPhase2Lbl)
    (hmove : padCheckProg.code (Sum.inr lbl) = .moveI .right (Sum.inr branchLbl))
    (hbr : padCheckProg.code (Sum.inr branchLbl) = .branchI br)
    (hnh1 : (Sum.inr lbl : padCheckProg.L) ≠ padCheckProg.acc ∧
      (Sum.inr lbl : padCheckProg.L) ≠ padCheckProg.rej)
    (hnh2 : (Sum.inr branchLbl : padCheckProg.L) ≠ padCheckProg.acc ∧
      (Sum.inr branchLbl : padCheckProg.L) ≠ padCheckProg.rej)
    (hlt : pos < x.length) (hr0 : r0 ≤ M) (dst : CounterState padCheckProg.L)
    (hrest : padCheckProg.ReachesNH x
      ⟨br (readInput x (pos + 1)), pos + 1, mkRegs r0 0 0 0⟩ dst T M.size) :
    padCheckProg.ReachesNH x ⟨Sum.inr lbl, pos, mkRegs r0 0 0 0⟩ dst (T + 2) M.size := by
  apply CounterProg.ReachesNH.step_moveI hnh1 hmove (by omega) ⟨fun _ => by decide, by omega⟩
    (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  apply CounterProg.ReachesNH.step_branchI hnh2 hbr (by simp [Move.apply_eq]; omega)
    (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  simpa [Move.apply_eq] using hrest

private theorem scanLow_bits_loop (x : List PadSym) (pos k M : ℕ) (r0 : ℕ)
    (hk : pos + k ≤ x.length) (hr0 : r0 ≤ M)
    (hbits : ∀ j < k, x[pos + j]?.map Prod.snd = some .zero ∨
      x[pos + j]?.map Prod.snd = some .one) :
    padCheckProg.ReachesNH x ⟨Sum.inr .scanLow_bits, pos, mkRegs r0 0 0 0⟩
      ⟨Sum.inr .scanLow_bits, pos + k, mkRegs r0 0 0 0⟩ (2 * k) M.size := by
  induction k generalizing pos with
  | zero =>
    simpa using CounterProg.ReachesNH.refl (P := padCheckProg)
      (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  | succ k ih =>
    have hlt : pos < x.length := by omega
    have h0 := hbits 0 (Nat.succ_pos k)
    simp only [Nat.add_zero, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.some.injEq] at h0
    have hr : readInput x (pos + 1) = .sym x[pos] := by simp [readInput_eq, hlt]
    rcases hpair : x[pos] with ⟨u, l⟩
    rw [hpair] at h0 hr; dsimp only at h0
    have hrec := ih (pos + 1) (by omega) fun j hj => by
      have := hbits (j + 1) (by omega); rwa [show pos + (j + 1) = pos + 1 + j by omega] at this
    refine scanLow_step_right x pos M r0 (2 * k) .scanLow_bits .scanLow_bitsBr _
      rfl rfl (by simp [padCheckProg]) (by simp [padCheckProg]) hlt hr0 _ ?_
    rcases h0 with rfl | rfl <;>
      simpa [hr, show pos + 1 + k = pos + (k + 1) by omega] using hrec

private theorem scanLow_pads_loop (x : List PadSym) (pos k M r0 : ℕ)
    (hk : pos + k ≤ x.length) (hr0 : r0 ≤ M)
    (hpads : ∀ j < k, x[pos + j]?.map Prod.snd = some .pad) :
    padCheckProg.ReachesNH x ⟨Sum.inr .scanLow_pads, pos, mkRegs r0 0 0 0⟩
      ⟨Sum.inr .scanLow_pads, pos + k, mkRegs r0 0 0 0⟩ (2 * k) M.size := by
  induction k generalizing pos with
  | zero =>
    simpa using CounterProg.ReachesNH.refl (P := padCheckProg)
      (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
  | succ k ih =>
    have hlt : pos < x.length := by omega
    have h0 := hpads 0 (Nat.succ_pos k)
    simp only [Nat.add_zero, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.some.injEq] at h0
    have hr : readInput x (pos + 1) = .sym x[pos] := by simp [readInput_eq, hlt]
    rcases hpair : x[pos] with ⟨u, l⟩
    rw [hpair] at h0 hr; dsimp only at h0; subst h0
    have hrec := ih (pos + 1) (by omega) fun j hj => by
      have := hpads (j + 1) (by omega); rwa [show pos + (j + 1) = pos + 1 + j by omega] at this
    refine scanLow_step_right x pos M r0 (2 * k) .scanLow_pads .scanLow_padsBr _
      rfl rfl (by simp [padCheckProg]) (by simp [padCheckProg]) hlt hr0 _ ?_
    simpa [hr, show pos + 1 + k = pos + (k + 1) by omega] using hrec

private theorem scanLow_pads_reject (x : List PadSym) (pos k M r0 : ℕ)
    (hk : pos + k = x.length) (hr0 : r0 ≤ M)
    (hfail : ¬ ∀ j < k, x[pos + j]?.map Prod.snd = some .pad) :
    ∃ T ≤ 2 * k, ∃ posI' regs',
      padCheckProg.ReachesNH x ⟨Sum.inr .scanLow_pads, pos, mkRegs r0 0 0 0⟩
        ⟨Sum.inr .rej, posI', regs'⟩ T M.size := by
  induction k generalizing pos with
  | zero => exact absurd (fun _ h => by omega) hfail
  | succ k ih =>
    by_cases h0 : x[pos]?.map Prod.snd = some .pad
    · have hfail' : ¬ ∀ j < k, x[pos + 1 + j]?.map Prod.snd = some .pad := by
        intro hall; apply hfail; intro j hj
        cases j with
        | zero => simpa using h0
        | succ j => rw [show pos + (j + 1) = pos + 1 + j by omega]; exact hall j (by omega)
      obtain ⟨T', hT', posI', regs', hrec⟩ := ih (pos + 1) (by omega) hfail'
      refine ⟨T' + 2, by omega, posI', regs', ?_⟩
      refine scanLow_step_right x pos M r0 T' .scanLow_pads .scanLow_padsBr _
        rfl rfl (by simp [padCheckProg]) (by simp [padCheckProg]) (by omega) hr0 _ ?_
      have hlt : pos < x.length := by omega
      simp only [List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at h0
      have hr : readInput x (pos + 1) = .sym x[pos] := by simp [readInput_eq, hlt]
      rcases hpair : x[pos] with ⟨u, l⟩
      rw [hpair] at h0 hr; dsimp only at h0; subst h0
      simpa [hr] using hrec
    · refine ⟨2, by omega, pos + 1, mkRegs r0 0 0 0, ?_⟩
      apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
        (by omega) ⟨fun _ => by decide, by omega⟩
        (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
        (by simp [Move.apply_eq]; omega)
        (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))
      have hlt : pos < x.length := by omega
      have hne : x[pos].2 ≠ .pad := fun h => h0 (by simp [hlt, h])
      have hr : readInput x (pos + 1) = .sym x[pos] := by simp [readInput_eq, hlt]
      rcases hpair : x[pos] with ⟨u, l⟩
      rw [hpair] at hne hr; dsimp only at hne
      simp only [Move.apply_eq, hr]
      cases l with
      | pad => exact absurd rfl hne
      | zero | one =>
        exact CounterProg.ReachesNH.refl
          (maxRegSize_mkRegs hr0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))

private theorem sz_loop_reaches (x : List PadSym) (L acc n M : ℕ)
    (hL : L ≤ M) (hn : n ≤ M) (hacc : acc + n.size ≤ M) :
    padCheckProg.ReachesNH x ⟨Sum.inr .sz_loop, 0, mkRegs L acc n 0⟩
      ⟨Sum.inr .cd_copyM, 0, mkRegs L (acc + n.size) 0 0⟩ (4 * n.size + 1) M.size := by
  induction n using Nat.strongRecOn generalizing acc with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp only [Nat.size_zero, Nat.add_zero, Nat.mul_zero, zero_add]
      apply CounterProg.ReachesNH.step_decZero (by simp [padCheckProg]) rfl
        (by omega) rfl (maxRegSize_mkRegs hL hacc (Nat.zero_le _) (Nat.zero_le _))
      exact CounterProg.ReachesNH.refl
        (maxRegSize_mkRegs hL hacc (Nat.zero_le _) (Nat.zero_le _))
    · have hsz : n.size = (n / 2).size + 1 := by
        have hm := Nat.div_add_mod n 2
        have hm2 := Nat.mod_lt n (by omega)
        by_cases hdiv0 : n / 2 = 0
        · have hn1 : n = 1 := by omega
          subst hn1; simp
        · have hle_n : n < 2 ^ ((n / 2).size + 1) := by
            have h1 : n / 2 < 2 ^ (n / 2).size := Nat.size_le.mp (le_refl (n / 2).size)
            rw [pow_succ]; omega
          have hpow_le : 2 ^ (n / 2).size ≤ n := by
            have h1 : 1 ≤ (n / 2).size := Nat.size_pos.mpr (by omega)
            have hnot : ¬ (n / 2).size ≤ (n / 2).size - 1 := by omega
            rw [Nat.size_le] at hnot
            have hpow2 : 2 ^ (n / 2).size = 2 * 2 ^ ((n / 2).size - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel h1]
            omega
          have hs1 : n.size ≤ (n / 2).size + 1 := Nat.size_le.mpr hle_n
          have hs2 : ¬ n.size ≤ (n / 2).size := by rw [Nat.size_le]; omega
          omega
      rw [hsz, show 4 * ((n / 2).size + 1) + 1 = (4 * (n / 2).size + 1) + 4 by omega]
      apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
        (by omega) (by simp; omega)
        (maxRegSize_mkRegs hL (by omega) hn (Nat.zero_le _))
      simp only [mkRegs_2, update_mkRegs_2]
      apply CounterProg.ReachesNH.step_inc (by simp [padCheckProg]) rfl
        (by omega) (maxRegSize_mkRegs hL (by omega) (by omega) (Nat.zero_le _))
      simp only [mkRegs_2, update_mkRegs_2, Nat.sub_add_cancel hn_pos]
      apply CounterProg.ReachesNH.step_div2 (by simp [padCheckProg]) rfl
        (by omega) (maxRegSize_mkRegs hL (by omega) hn (Nat.zero_le _))
      simp only [mkRegs_2, update_mkRegs_2]
      apply CounterProg.ReachesNH.step_inc (by simp [padCheckProg]) rfl
        (by omega) (maxRegSize_mkRegs hL (by omega) (by omega) (Nat.zero_le _))
      simp only [mkRegs_1, update_mkRegs_1]
      have hrec := ih (n / 2) (Nat.div_lt_self hn_pos (by omega)) (acc + 1)
        (le_trans (Nat.div_le_self n 2) hn) (by omega)
      simpa [show acc + 1 + (n / 2).size = acc + ((n / 2).size + 1) by omega] using hrec

private theorem cd_inner_reaches (x : List PadSym) (r0 d acc m M : ℕ)
    (hr0 : r0 ≤ M) (hd : d ≤ M) (hacc : acc ≤ M) (hm : m ≤ M) (h0d : r0 ≤ d) :
    (r0 ≤ m → padCheckProg.ReachesNH x ⟨Sum.inr .cd_inner, 0, mkRegs r0 d acc m⟩
      ⟨Sum.inr .cd_outer, 0, mkRegs 0 d acc (m - r0)⟩ (2 * r0 + 1) M.size) ∧
    (m < r0 → padCheckProg.ReachesNH x ⟨Sum.inr .cd_inner, 0, mkRegs r0 d acc m⟩
      ⟨Sum.inr .cd_clear0, 0, mkRegs (r0 - m - 1) d acc 0⟩ (2 * m + 2) M.size) := by
  induction r0 generalizing m with
  | zero =>
    constructor
    · intro _
      apply CounterProg.ReachesNH.step_decZero (by simp [padCheckProg]) rfl
        (by omega) rfl (maxRegSize_mkRegs (Nat.zero_le _) hd hacc hm)
      simpa using CounterProg.ReachesNH.refl (P := padCheckProg)
        (maxRegSize_mkRegs (Nat.zero_le _) hd hacc hm)
    · intro hlt; omega
  | succ r0 ih =>
    constructor
    · intro hle
      have hpos_m : 0 < m := by omega
      apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
        (by omega) (by simp) (maxRegSize_mkRegs hr0 hd hacc hm)
      simp only [mkRegs_0, Nat.add_sub_cancel, update_mkRegs_0]
      apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
        (by omega) (by simp; omega) (maxRegSize_mkRegs (by omega) hd hacc hm)
      simp only [mkRegs_3, update_mkRegs_3]
      have hrec := (ih (m - 1) (by omega) (by omega) (by omega)).1 (by omega)
      simpa [show m - 1 - r0 = m - (r0 + 1) by omega] using hrec
    · intro hlt
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
          (by omega) (by simp) (maxRegSize_mkRegs hr0 hd hacc hm)
        simp only [mkRegs_0, Nat.add_sub_cancel, update_mkRegs_0]
        apply CounterProg.ReachesNH.step_decZero (by simp [padCheckProg]) rfl
          (by omega) rfl (maxRegSize_mkRegs (by omega) hd hacc hm)
        exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs (by omega) hd hacc hm)
      · apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
          (by omega) (by simp) (maxRegSize_mkRegs hr0 hd hacc hm)
        simp only [mkRegs_0, Nat.add_sub_cancel, update_mkRegs_0]
        apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
          (by omega) (by simp; omega) (maxRegSize_mkRegs (by omega) hd hacc hm)
        simp only [mkRegs_3, update_mkRegs_3]
        have hrec := (ih (m - 1) (by omega) (by omega) (by omega)).2 (by omega)
        simpa [show r0 - (m - 1) - 1 = r0 + 1 - m - 1 by omega,
          show 2 * (m - 1) + 2 = 2 * m by omega] using hrec

private theorem cd_outer_reaches (x : List PadSym) (r0 d acc m M : ℕ)
    (hd1 : 1 ≤ d) (hr0 : r0 ≤ M) (hd : d ≤ M) (hm : m ≤ M)
    (hacc : acc + (m + d - 1) / d ≤ M) :
    ∃ T ≤ 8 * m + 6, ∃ r0', r0' ≤ M ∧
      padCheckProg.ReachesNH x ⟨Sum.inr .cd_outer, 0, mkRegs r0 d acc m⟩
        ⟨Sum.inr .cd_clear0, 0, mkRegs r0' d (acc + (m + d - 1) / d) 0⟩ T M.size := by
  induction m using Nat.strongRecOn generalizing r0 acc with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hdiv : (0 + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv, Nat.add_zero] at hacc ⊢
      refine ⟨1, by omega, r0, hr0, ?_⟩
      apply CounterProg.ReachesNH.step_decZero (by simp [padCheckProg]) rfl
        (by omega) rfl (maxRegSize_mkRegs hr0 hd hacc (Nat.zero_le _))
      exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hr0 hd hacc (Nat.zero_le _))
    · have hle_acc1 : acc + 1 ≤ M := by
        have h1 : 1 ≤ (m + d - 1) / d := by rw [Nat.le_div_iff_mul_le hd1]; omega
        omega
      have hpre : padCheckProg.ReachesNH x ⟨Sum.inr .cd_outer, 0, mkRegs r0 d acc m⟩
          ⟨Sum.inr .cd_inner, 0, mkRegs d d (acc + 1) m⟩ 4 M.size := by
        apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
          (by omega) (by simp; omega)
          (maxRegSize_mkRegs hr0 hd (by omega) hm)
        simp only [mkRegs_3, update_mkRegs_3]
        apply CounterProg.ReachesNH.step_inc (by simp [padCheckProg]) rfl
          (by omega) (maxRegSize_mkRegs hr0 hd (by omega) (by omega))
        simp only [mkRegs_3, update_mkRegs_3,
          Nat.sub_add_cancel hm_pos]
        apply CounterProg.ReachesNH.step_inc (by simp [padCheckProg]) rfl
          (by omega) (maxRegSize_mkRegs hr0 hd (by omega) hm)
        simp only [mkRegs_2, update_mkRegs_2]
        apply CounterProg.ReachesNH.step_copy (by simp [padCheckProg]) rfl
          (by omega) (maxRegSize_mkRegs hr0 hd hle_acc1 hm)
        simp only [update_mkRegs_0]
        exact CounterProg.ReachesNH.refl (maxRegSize_mkRegs hd hd hle_acc1 hm)
      by_cases hdm : d ≤ m
      · have hdiv_rec : (m + d - 1) / d = (m - d + d - 1) / d + 1 := by
          rw [show m + d - 1 = (m - d + d - 1) + d by omega, Nat.add_div_right _ hd1]
        have hin := (cd_inner_reaches x d d (acc + 1) m M hd hd hle_acc1 hm (le_refl _)).1 hdm
        obtain ⟨T', hT', r0', hr0', hrec⟩ :=
          ih (m - d) (by omega) 0 (acc + 1) (Nat.zero_le _) (by omega) (by omega)
        refine ⟨4 + (2 * d + 1) + T', by omega, r0', hr0', ?_⟩
        rw [hdiv_rec, show acc + ((m - d + d - 1) / d + 1) = acc + 1 + (m - d + d - 1) / d by omega]
        simpa [max_self] using (hpre.trans hin).trans hrec
      · have hmlt : m < d := by omega
        have hdiv : (m + d - 1) / d = 1 := by
          have hlt2 : (m + d - 1) / d < 2 := Nat.div_lt_of_lt_mul (by omega)
          have hge1 : 1 ≤ (m + d - 1) / d := by rw [Nat.le_div_iff_mul_le hd1]; omega
          omega
        have hin := (cd_inner_reaches x d d (acc + 1) m M hd hd hle_acc1 hm (le_refl _)).2 hmlt
        refine ⟨4 + (2 * m + 2), by omega, d - m - 1, by omega, ?_⟩
        simpa [max_self, hdiv] using hpre.trans hin

private theorem pow_loop_reaches (x : List PadSym) (v k : ℕ) (hv : 0 < v) :
    padCheckProg.ReachesNH x ⟨Sum.inr .pow_loop, 0, mkRegs 0 v k 0⟩
      ⟨Sum.inr .cnt_step, 0, mkRegs 0 (v * 2 ^ k) 0 0⟩ (2 * k + 1) (v * 2 ^ k).size := by
  induction k generalizing v with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_zero, mul_one]
    apply CounterProg.ReachesNH.step_decZero (by simp [padCheckProg]) rfl
      (by omega) rfl (maxRegSize_mkRegs (Nat.zero_le _) (le_refl _) (Nat.zero_le _) (Nat.zero_le _))
    exact CounterProg.ReachesNH.refl
      (maxRegSize_mkRegs (Nat.zero_le _) (le_refl _) (Nat.zero_le _) (Nat.zero_le _))
  | succ k ih =>
    have hv_le : v ≤ v * 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; nlinarith
    have hpow_le : k + 1 ≤ v * 2 ^ (k + 1) := by
      have hk1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      nlinarith
    have h2v_le : 2 * v ≤ v * 2 ^ (k + 1) := by
      rw [pow_succ']
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
      (by omega) (by simp)
      (maxRegSize_mkRegs (Nat.zero_le _) hv_le hpow_le (Nat.zero_le _))
    simp only [mkRegs_2, Nat.add_sub_cancel, update_mkRegs_2]
    apply CounterProg.ReachesNH.step_mul2 (by simp [padCheckProg]) rfl
      (by omega) (maxRegSize_mkRegs (Nat.zero_le _) hv_le (by omega) (Nat.zero_le _))
    simp only [mkRegs_1, update_mkRegs_1]
    have hrec := ih (2 * v) (by omega)
    have hmul_eq : 2 * v * 2 ^ k = v * 2 ^ (k + 1) := by rw [pow_succ']; ring
    rw [hmul_eq] at hrec
    exact hrec

private theorem cnt_bits_loop (x : List PadSym) (pos d rem S : ℕ)
    (hpos : pos + d ≤ x.length) (hrem : d ≤ rem) (hS : rem.size ≤ S)
    (hbits : ∀ j < d, x[pos + j]?.map Prod.snd = some .zero ∨
      x[pos + j]?.map Prod.snd = some .one) :
    padCheckProg.ReachesNH x ⟨Sum.inr .cnt_step, pos, mkRegs 0 rem 0 0⟩
      ⟨Sum.inr .cnt_step, pos + d, mkRegs 0 (rem - d) 0 0⟩ (3 * d) S := by
  induction d generalizing pos rem with
  | zero =>
    simpa using CounterProg.ReachesNH.refl (P := padCheckProg)
      (le_trans (maxRegSize_mkRegs (Nat.zero_le _) (le_refl _) (Nat.zero_le _) (Nat.zero_le _)) hS)
  | succ d ih =>
    apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
      (by omega) ⟨fun _ => by decide, by omega⟩
      (le_trans (maxRegSize_mkRegs (Nat.zero_le _) (le_refl _) (Nat.zero_le _) (Nat.zero_le _)) hS)
    apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
      (by simp [Move.apply_eq]; omega)
      (le_trans (maxRegSize_mkRegs (Nat.zero_le _) (le_refl _) (Nat.zero_le _) (Nat.zero_le _)) hS)
    have hlt : pos < x.length := by omega
    have h0 := hbits 0 (Nat.succ_pos d)
    simp only [Nat.add_zero, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.some.injEq] at h0
    have hr : readInput x (pos + 1) = .sym x[pos] := by simp [readInput_eq, hlt]
    rcases hpair : x[pos] with ⟨u, l⟩
    rw [hpair] at h0 hr; dsimp only at h0
    rcases h0 with rfl | rfl <;> (
      simp only [Move.apply_eq, hr]
      apply CounterProg.ReachesNH.step_decPos (by simp [padCheckProg]) rfl
        (by omega) (by simp; omega)
        (le_trans (maxRegSize_mkRegs (Nat.zero_le _) (le_refl _) (Nat.zero_le _)
          (Nat.zero_le _)) hS)
      simp only [mkRegs_1, update_mkRegs_1]
      have hrec := ih (pos + 1) (rem - 1) (by omega) (by omega)
        (le_trans (Nat.size_le_size (Nat.sub_le rem 1)) hS) fun j hj => by
        have := hbits (j + 1) (by omega)
        rwa [show pos + (j + 1) = pos + 1 + j by omega] at this
      simpa [show pos + 1 + d = pos + (d + 1) by omega,
        show rem - 1 - d = rem - (d + 1) by omega] using hrec)

theorem natSize_eq_binStr_length {L : ℕ} (hL : 1 ≤ L) : L.size = (binStr L).length := by
  rw [binStr_length_eq]
  have h1 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
  have h2 : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  have hs1 : L.size ≤ Nat.log 2 L + 1 := Nat.size_le.mpr h2
  have hs2 : ¬ L.size ≤ Nat.log 2 L := by rw [Nat.size_le]; omega
  omega

theorem loglog_size_le_sublogSpace :
    ∃ c : ℕ, ∀ n : ℕ, (Nat.log 2 (n + 1) + 1).size ≤ c * sublogSpace n + c := by
  have ho := loglog_isLittleO_sublogSpace
  rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ho zero_lt_one)
  refine ⟨Nat.log 2 (max N 1 + 1) + 5, fun n => ?_⟩
  rcases lt_or_ge n (max N 1) with hlt | hge
  · have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (max N 1 + 1) := Nat.log_mono_right (by omega)
    have hsz : (Nat.log 2 (n + 1) + 1).size ≤ Nat.log 2 (n + 1) + 1 :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  · have hn0 : n ≠ 0 := by omega
    have hsub := hN n (le_trans (le_max_left _ _) hge)
    simp only [one_mul, Real.norm_natCast] at hsub
    have hsubN : Nat.log 2 (Nat.log 2 n) ≤ sublogSpace n := by exact_mod_cast hsub
    have h1 : Nat.log 2 (n + 1) ≤ Nat.log 2 (2 * n) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
      rw [mul_comm, Nat.log_mul_base (by norm_num) hn0]
    have hsz : (Nat.log 2 (n + 1) + 1).size ≤ Nat.log 2 (Nat.log 2 n + 2) + 1 := by
      have := natSize_eq_binStr_length (L := Nat.log 2 (n + 1) + 1) (by omega)
      rw [this, binStr_length_eq]
      exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have h3 : Nat.log 2 (Nat.log 2 n + 2) ≤ Nat.log 2 (Nat.log 2 n) + 2 := by
      rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h0 | hpos
      · rw [h0]; decide
      · calc Nat.log 2 (Nat.log 2 n + 2)
            ≤ Nat.log 2 (4 * Nat.log 2 n) := Nat.log_mono_right (by omega)
          _ = Nat.log 2 (2 * (2 * Nat.log 2 n)) := by ring_nf
          _ = Nat.log 2 (2 * Nat.log 2 n) + 1 := by
              rw [mul_comm 2 _, Nat.log_mul_base (by norm_num) (by omega)]
          _ = Nat.log 2 (Nat.log 2 n) + 2 := by
              rw [mul_comm 2 _, Nat.log_mul_base (by norm_num) (by omega)]
    have h5 : 1 ≤ Nat.log 2 (max N 1 + 1) + 5 := by omega
    nlinarith

private theorem decodeLower_length_le (l : List LowerSym) : (decodeLower l).length ≤ l.length := by
  induction l with
  | nil => simp [decodeLower_nil]
  | cons a t ih => cases a <;> simp [decodeLower_cons] <;> omega

private theorem map_boolToLower_decodeLower_eq_take (l : List LowerSym) :
    (decodeLower l).map boolToLower = l.take (decodeLower l).length := by
  induction l with
  | nil => simp [decodeLower_nil]
  | cons a t ih =>
    cases a with
    | zero => simp [decodeLower_cons, boolToLower_eq, ih]
    | one => simp [decodeLower_cons, boolToLower_eq, ih]
    | pad => simp [decodeLower_cons]

private theorem getElem_decodeLower_pad (l : List LowerSym)
    (h : (decodeLower l).length < l.length) : l[(decodeLower l).length] = .pad := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases a with
    | zero =>
      simp only [decodeLower_cons, List.length_cons] at h ⊢
      exact ih (by omega)
    | one =>
      simp only [decodeLower_cons, List.length_cons] at h ⊢
      exact ih (by omega)
    | pad => simp [decodeLower_cons]

private theorem size_two_pow_eq (q : ℕ) : (2 ^ q).size = q + 1 := by
  have h1 : (2 ^ q).size ≤ q + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self q))
  have h2 : ¬ (2 ^ q).size ≤ q := by rw [Nat.size_le]; omega
  omega

private theorem binUpper_injective : Function.Injective binUpper := by
  intro a b h
  exact binStr_injective (List.map_injective_iff.mpr boolToUpper_injective h)

/-! ### Full Specification of `padCheckProg` and `padCheckMachine` -/

/-- Exact specification of `padCheckProg`: on every `x : List PadSym`, halts in quadratic abstract
time and `O(log |x| / log log |x|)` register-size space, accepting at `posI = 0` iff
`∃ w, IsCeilPadding x w`. -/
theorem padCheckProg_spec (x : List PadSym) :
    let Sx := max (Nat.log 2 (x.length + 1) + 1).size (sublogSpace x.length + 2)
    ((∃ w, IsCeilPadding x w) ∧ ∃ T0 ≤ 64 * (x.length + 1) ^ 2 + 64, ∃ regs',
      padCheckProg.ReachesNH x padCheckProg.initState ⟨padCheckProg.acc, 0, regs'⟩ T0 Sx) ∨
    ((¬ ∃ w, IsCeilPadding x w) ∧ ∃ T0 ≤ 64 * (x.length + 1) ^ 2 + 64, ∃ posI' regs',
      padCheckProg.ReachesNH x padCheckProg.initState ⟨padCheckProg.rej, posI', regs'⟩ T0 Sx) := by
  intro Sx
  set M := Nat.log 2 (x.length + 1) + 1
  have hMSx : M.size ≤ Sx := le_max_left _ _
  have hshl := shlCore_spec padCheckProg Prod.fst Sum.inl (Sum.inr .chkOnes_step) (Sum.inr .rej)
    pad_nh_inl pad_code_inl x
  rcases hshl with ⟨k, hk, hfst, T1, hT1, hr1⟩ | ⟨hnotShl, T1, hT1, posI', regs', hr1⟩
  · -- Phase 1 succeeded: `x.map Prod.fst = shlWord k` with `k > 0`.
    set L := Nat.log 2 k + 1
    have hL1 : 1 ≤ L := by omega
    have hxlen : x.length = (shlWord k).length := by simpa using congrArg List.length hfst
    have hk_lt : k < x.length := by rw [hxlen]; exact shlWord_length_gt k
    have hLM : L ≤ M := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
    have hpre : (x.map Prod.fst).take (shlWord k).length = shlWord k := by simp [hfst]
    have hBinfo := getElem?_of_take_shlWord hk hpre
    dsimp only at hBinfo
    set B := (shlWord k).length - L
    have hB1 : 1 ≤ B := hBinfo.1
    have hBL : B + L = (shlWord k).length := hBinfo.2.1
    have hBsep : (x.map Prod.fst)[B - 1]? = some .sep := hBinfo.2.2.1
    have hBblk : ∀ j (hj : j < L),
        (x.map Prod.fst)[B + j]? = some ((binUpper k)[j]'(by rw [binUpper_length]; exact hj)) :=
      hBinfo.2.2.2
    have hr1' : padCheckProg.ReachesNH x padCheckProg.initState
        ⟨Sum.inr .chkOnes_step, x.length + 1, mkRegs L 0 0 0⟩ T1 Sx :=
      hr1.mono_space hMSx
    by_cases hpow : k = 2 ^ L - 1
    · -- `x.map Prod.fst = uWord L`.
      have hbin_k : binUpper k = List.replicate L .one := by
        rw [hpow]; exact binUpper_two_pow_sub_one hL1
      have hones : ∀ j < L, (x.map Prod.fst)[B + j]? = some .one := by
        intro j hj; rw [hBblk j hj]; simp [hbin_k]
      have hu_fst : x.map Prod.fst = uWord L := by rw [hfst, uWord_eq, hpow]
      have hxlen_u : x.length = (uWord L).length := by
        simpa using congrArg List.length hu_fst
      have hL_le_x : L ≤ x.length := by omega
      have hchk1 := (chkOnes_reaches x L B L M hB1 (by omega) hLM hones hBsep).mono_space hMSx
      rw [show B + L + 1 = x.length + 1 by omega] at hchk1
      have hrew1 := (rewind_reaches .rew1_step .rew1_br .scanLow_bits
        (by decide) (by decide) rfl rfl x B M.size (mkRegs L 0 0 0) hB1 (by omega)
        (maxRegSize_mkRegs hLM (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).mono_space hMSx
      -- Maximal lower-track bit prefix `w₀ = decodeLower (x.map Prod.snd)`.
      set low := x.map Prod.snd
      set w₀ := decodeLower low
      set p := w₀.length
      have hp_le : p ≤ x.length := by
        have := decodeLower_length_le low
        simpa [low] using this
      have hbits : ∀ j < p, x[0 + j]?.map Prod.snd = some .zero ∨
          x[0 + j]?.map Prod.snd = some .one := by
        intro j hj
        have hlt_x : j < x.length := by omega
        have htake := map_boolToLower_decodeLower_eq_take low
        have hget := congrArg (fun l => l[j]?) htake
        rw [List.getElem?_take_of_lt hj, List.getElem?_map, List.getElem?_eq_getElem hj,
          List.getElem?_map, List.getElem?_eq_getElem hlt_x] at hget
        simp only [Nat.zero_add, List.getElem?_eq_getElem hlt_x, Option.map_some]
        cases hwj : w₀[j] with
        | false => left; simpa [hwj, boolToLower_eq] using hget.symm
        | true => right; simpa [hwj, boolToLower_eq] using hget.symm
      have hscanB := (scanLow_bits_loop x 0 p M L (by omega) hLM hbits).mono_space hMSx
      rw [Nat.zero_add] at hscanB
      have htoBits : padCheckProg.ReachesNH x padCheckProg.initState
          ⟨Sum.inr .scanLow_bits, p, mkRegs L 0 0 0⟩
          (T1 + (2 * L + 2) + 2 * B + 2 * p) Sx := by
        simpa [max_self] using ((hr1'.trans hchk1).trans hrew1).trans hscanB
      have hregL : maxRegSize (mkRegs L 0 0 0) ≤ Sx :=
        (maxRegSize_mkRegs hLM (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).trans hMSx
      by_cases hp_lt : p < x.length
      · -- Symbol at index `p` is `.pad`; verify all subsequent lower-track symbols are `.pad`.
        have hpad_p : x[p].2 = .pad := by
          have := getElem_decodeLower_pad low (by simpa [low] using hp_lt)
          simpa [low] using this
        have hstep_pad : padCheckProg.ReachesNH x ⟨Sum.inr .scanLow_bits, p, mkRegs L 0 0 0⟩
            ⟨Sum.inr .scanLow_pads, p + 1, mkRegs L 0 0 0⟩ 2 Sx := by
          apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
            (by omega) ⟨fun _ => by decide, by omega⟩ hregL
          apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
            (by simp [Move.apply_eq]; omega) hregL
          have hr : readInput x (p + 1) = .sym x[p] := by simp [readInput_eq, hp_lt]
          rcases hpair : x[p] with ⟨u, l⟩
          rw [hpair] at hpad_p hr; dsimp only at hpad_p; subst hpad_p
          simp only [Move.apply_eq, hr]
          exact CounterProg.ReachesNH.refl hregL
        by_cases hpads : ∀ j < x.length - (p + 1), x[p + 1 + j]?.map Prod.snd = some .pad
        · -- Lower track is `w₀.map boolToLower ++ replicate (x.length - p) .pad`.
          have hlow_eq : x.map Prod.snd =
              w₀.map boolToLower ++ List.replicate (x.length - p) .pad := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              have hlt_x : i < x.length := by simpa using hi1
              rw [List.getElem_map]
              by_cases hip : i < p
              · rw [List.getElem_append_left (by simp only [List.length_map]; exact hip)]
                have htake := map_boolToLower_decodeLower_eq_take low
                have hget := congrArg (fun l => l[i]?) htake
                rw [List.getElem?_take_of_lt hip,
                  List.getElem?_eq_getElem (by simp only [List.length_map]; exact hip),
                  List.getElem?_map, List.getElem?_eq_getElem hlt_x] at hget
                exact Option.some.inj hget.symm
              · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
                rcases eq_or_lt_of_le (not_lt.mp hip) with rfl | hgt
                · exact hpad_p
                · have hg := hpads (i - (p + 1)) (by omega)
                  have heq_idx : p + 1 + (i - (p + 1)) = i := by omega
                  rw [heq_idx, List.getElem?_eq_getElem hlt_x, Option.map_some] at hg
                  exact Option.some.inj hg
          have hx_eq_make : x = makePadding L w₀ := by
            apply List.ext_getElem
            · rw [makePadding_length (by omega)]; exact hxlen_u
            · intro i hi1 hi2
              have h1 := congrArg (fun l => l[i]?) hu_fst
              have h2 := congrArg (fun l => l[i]?) hlow_eq
              have hf : (makePadding L w₀).map Prod.fst = uWord L :=
                makePadding_map_fst (by omega)
              have hs : (makePadding L w₀).map Prod.snd =
                  w₀.map boolToLower ++ List.replicate ((uWord L).length - p) .pad :=
                makePadding_map_snd (by omega)
              have h1' := congrArg (fun l => l[i]?) hf
              have h2' := congrArg (fun l => l[i]?) hs
              have hfst_eq : x[i].1 = (makePadding L w₀)[i].1 := by
                have := h1.trans h1'.symm
                rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi1,
                  List.getElem?_eq_getElem hi2] at this
                exact Option.some.inj (by simpa using this)
              have hsnd_eq : x[i].2 = (makePadding L w₀)[i].2 := by
                rw [hxlen_u] at h2
                have := h2.trans h2'.symm
                rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi1,
                  List.getElem?_eq_getElem hi2] at this
                exact Option.some.inj (by simpa using this)
              exact Prod.ext hfst_eq hsnd_eq
          -- Scan pads, rewind, compute `d = L.size`, `q = ceilDivBin L`, `2 ^ q`.
          have hscanP := (scanLow_pads_loop x (p + 1) (x.length - (p + 1)) M L
            (by omega) hLM hpads).mono_space hMSx
          rw [show p + 1 + (x.length - (p + 1)) = x.length by omega] at hscanP
          have htoRew2 : padCheckProg.ReachesNH x ⟨Sum.inr .scanLow_pads, x.length, mkRegs L 0 0 0⟩
              ⟨Sum.inr .rew2_step, x.length + 1, mkRegs L 0 0 0⟩ 2 Sx := by
            apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
              (by omega) ⟨fun _ => by decide, by omega⟩ hregL
            apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
              (by simp [Move.apply_eq]) hregL
            simp only [Move.apply_eq, readInput_end]
            exact CounterProg.ReachesNH.refl hregL
          have hrew2 := (rewind_reaches .rew2_step .rew2_br .sz_copy
            (by decide) (by decide) rfl rfl x (x.length + 1) M.size (mkRegs L 0 0 0)
            (by omega) le_rfl
            (maxRegSize_mkRegs hLM (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _))).mono_space hMSx
          have hsz_copy : padCheckProg.ReachesNH x ⟨Sum.inr .sz_copy, 0, mkRegs L 0 0 0⟩
              ⟨Sum.inr .sz_loop, 0, mkRegs L 0 L 0⟩ 1 Sx := by
            apply CounterProg.ReachesNH.step_copy (by simp [padCheckProg]) rfl
              (by omega) hregL
            simp only [mkRegs_0, update_mkRegs_2]
            exact CounterProg.ReachesNH.refl
              ((maxRegSize_mkRegs hLM (Nat.zero_le _) hLM (Nat.zero_le _)).trans hMSx)
          have hLsz_le : L.size ≤ L := Nat.size_le.mpr Nat.lt_two_pow_self
          have hsz_loop := (sz_loop_reaches x L 0 L M hLM hLM (by omega)).mono_space hMSx
          rw [Nat.zero_add] at hsz_loop
          set d := L.size
          have hd_pos : 1 ≤ d := Nat.size_pos.mpr (by omega)
          have hd_eq : d = (binStr L).length := natSize_eq_binStr_length hL1
          have hcd_copy : padCheckProg.ReachesNH x ⟨Sum.inr .cd_copyM, 0, mkRegs L d 0 0⟩
              ⟨Sum.inr .cd_outer, 0, mkRegs L d 0 L⟩ 1 Sx := by
            apply CounterProg.ReachesNH.step_copy (by simp [padCheckProg]) rfl (by omega)
              ((maxRegSize_mkRegs hLM (by omega) (Nat.zero_le _) (Nat.zero_le _)).trans hMSx)
            simp only [mkRegs_0, update_mkRegs_3]
            exact CounterProg.ReachesNH.refl
              ((maxRegSize_mkRegs hLM (by omega) (Nat.zero_le _) hLM).trans hMSx)
          have hq_eq : (L + d - 1) / d = ceilDivBin L := by rw [ceilDivBin_eq, hd_eq]
          have hq_le_L : ceilDivBin L ≤ L := ceilDivBin_le_self L
          obtain ⟨Tcd, hTcd, r0', hr0', hcd_out⟩ :=
            cd_outer_reaches x L d 0 L M hd_pos hLM (by omega) hLM
              (by rw [Nat.zero_add, hq_eq]; omega)
          rw [Nat.zero_add, hq_eq] at hcd_out
          set q := ceilDivBin L
          have hcd_out' := hcd_out.mono_space hMSx
          have hpow_pre : padCheckProg.ReachesNH x ⟨Sum.inr .cd_clear0, 0, mkRegs r0' d q 0⟩
              ⟨Sum.inr .pow_loop, 0, mkRegs 0 1 q 0⟩ 3 Sx := by
            apply CounterProg.ReachesNH.step_clear (by simp [padCheckProg]) rfl
              (by omega) ((maxRegSize_mkRegs hr0' (by omega) (by omega) (Nat.zero_le _)).trans hMSx)
            simp only [update_mkRegs_0]
            apply CounterProg.ReachesNH.step_clear (by simp [padCheckProg]) rfl (by omega)
              ((maxRegSize_mkRegs (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)).trans hMSx)
            simp only [update_mkRegs_1]
            apply CounterProg.ReachesNH.step_inc (by simp [padCheckProg]) rfl (by omega)
              ((maxRegSize_mkRegs (Nat.zero_le _) (Nat.zero_le _) (by omega)
                (Nat.zero_le _)).trans hMSx)
            simp only [mkRegs_1, update_mkRegs_1]
            exact CounterProg.ReachesNH.refl
              ((maxRegSize_mkRegs (Nat.zero_le _) (by omega) (by omega) (Nat.zero_le _)).trans hMSx)
          have hq_sub : q ≤ sublogSpace x.length + 1 := by
            rw [hxlen_u]; exact ceilDivBin_le_sublogSpace_uWord hL1
          have hpow_sz : (1 * 2 ^ q).size ≤ Sx := by
            rw [one_mul, size_two_pow_eq]
            exact le_trans (by omega) (le_max_right _ _)
          have hpow_loop := (pow_loop_reaches x 1 q one_pos).mono_space hpow_sz
          rw [one_mul] at hpow_loop
          have htoCnt : padCheckProg.ReachesNH x padCheckProg.initState
              ⟨Sum.inr .cnt_step, 0, mkRegs 0 (2 ^ q) 0 0⟩
              (T1 + (2 * L + 2) + 2 * B + 2 * p + 2 + 2 * (x.length - (p + 1)) + 2 +
                2 * (x.length + 1) + 1 + (4 * d + 1) + 1 + Tcd + 3 + (2 * q + 1)) Sx := by
            have hA := ((((htoBits.trans hstep_pad).trans hscanP).trans htoRew2).trans hrew2).trans
              hsz_copy
            have hB := ((((hsz_loop.trans hcd_copy).trans hcd_out').trans hpow_pre).trans hpow_loop)
            simpa [max_self, Nat.add_assoc] using hA.trans hB
          have h2q_sz : (2 ^ q).size ≤ Sx := by simpa [one_mul] using hpow_sz
          have hT1_sq : T1 + 40 * x.length + 40 ≤ 64 * (x.length + 1) ^ 2 + 64 := by
            have hsq : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by ring
            have hT1' : T1 ≤ 12 * (x.length * x.length) + 40 * x.length + 10 := by
              have : (12 * x.length + 40) * x.length =
                  12 * (x.length * x.length) + 40 * x.length := by ring
              omega
            omega
          by_cases hpq : p ≤ 2 ^ q
          · -- Accept! `IsCeilPadding x w₀` holds.
            have hcnt := cnt_bits_loop x 0 p (2 ^ q) Sx (by omega) hpq h2q_sz hbits
            rw [Nat.zero_add] at hcnt
            have hrem_sz : maxRegSize (mkRegs 0 (2 ^ q - p) 0 0) ≤ Sx :=
              (maxRegSize_mkRegs (Nat.zero_le _) (Nat.sub_le _ _) (Nat.zero_le _)
                (Nat.zero_le _)).trans h2q_sz
            have htoRew3 : padCheckProg.ReachesNH x
                ⟨Sum.inr .cnt_step, p, mkRegs 0 (2 ^ q - p) 0 0⟩
                ⟨Sum.inr .rew3_step, p + 1, mkRegs 0 (2 ^ q - p) 0 0⟩ 2 Sx := by
              apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
                (by omega) ⟨fun _ => by decide, by omega⟩ hrem_sz
              apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
                (by simp [Move.apply_eq]; omega) hrem_sz
              have hr : readInput x (p + 1) = .sym x[p] := by simp [readInput_eq, hp_lt]
              rcases hpair : x[p] with ⟨u, l⟩
              rw [hpair] at hpad_p hr; dsimp only at hpad_p; subst hpad_p
              simp only [Move.apply_eq, hr]
              exact CounterProg.ReachesNH.refl hrem_sz
            have hrew3 := rewind_reaches .rew3_step .rew3_br .acc (by decide) (by decide) rfl rfl
              x (p + 1) Sx (mkRegs 0 (2 ^ q - p) 0 0) (by omega) (by omega) hrem_sz
            left
            refine ⟨⟨w₀, L, hL1, hpq, hx_eq_make⟩,
              T1 + (2 * L + 2) + 2 * B + 2 * p + 2 + 2 * (x.length - (p + 1)) + 2 +
                2 * (x.length + 1) + 1 + (4 * d + 1) + 1 + Tcd + 3 + (2 * q + 1) +
                3 * p + 2 + 2 * (p + 1), by omega, mkRegs 0 (2 ^ q - p) 0 0, ?_⟩
            simpa [padCheckProg, max_self, Nat.add_assoc] using
              ((htoCnt.trans hcnt).trans htoRew3).trans hrew3
          · -- Reject! `p > 2 ^ q`, so `¬ ∃ w, IsCeilPadding x w`.
            have h2q_lt_p : 2 ^ q < p := not_le.mp hpq
            have hcnt := cnt_bits_loop x 0 (2 ^ q) (2 ^ q) Sx (by omega) le_rfl h2q_sz
              (fun j hj => hbits j (by omega))
            rw [Nat.zero_add, Nat.sub_self] at hcnt
            have h0_sz : maxRegSize (mkRegs 0 0 0 0) ≤ Sx :=
              (maxRegSize_mkRegs (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
                (Nat.zero_le _)).trans h2q_sz
            have hrej_step : padCheckProg.ReachesNH x
                ⟨Sum.inr .cnt_step, 2 ^ q, mkRegs 0 0 0 0⟩
                ⟨Sum.inr .rej, 2 ^ q + 1, mkRegs 0 0 0 0⟩ 3 Sx := by
              apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
                (by omega) ⟨fun _ => by decide, by omega⟩ h0_sz
              apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
                (by simp [Move.apply_eq]; omega) h0_sz
              have hlt_x : 2 ^ q < x.length := by omega
              have hbit := hbits (2 ^ q) h2q_lt_p
              simp only [Nat.zero_add, List.getElem?_eq_getElem hlt_x, Option.map_some,
                Option.some.injEq] at hbit
              have hr : readInput x (2 ^ q + 1) = .sym x[2 ^ q] := by simp [readInput_eq, hlt_x]
              rcases hpair : x[2 ^ q] with ⟨u, l⟩
              rw [hpair] at hbit hr; dsimp only at hbit
              rcases hbit with rfl | rfl <;> (
                simp only [Move.apply_eq, hr]
                apply CounterProg.ReachesNH.step_decZero (by simp [padCheckProg]) rfl
                  (by omega) rfl h0_sz
                exact CounterProg.ReachesNH.refl h0_sz)
            right
            refine ⟨?_,
              T1 + (2 * L + 2) + 2 * B + 2 * p + 2 + 2 * (x.length - (p + 1)) + 2 +
                2 * (x.length + 1) + 1 + (4 * d + 1) + 1 + Tcd + 3 + (2 * q + 1) +
                3 * 2 ^ q + 3, by omega, 2 ^ q + 1, mkRegs 0 0 0 0, ?_⟩
            · rintro ⟨w, m, hm1, hwle, hxm⟩
              have hle_u : w.length ≤ (uWord m).length :=
                hwle.trans (two_pow_ceilDivBin_lt_uWord_length hm1).le
              have hmL : m = L :=
                uWord_injective (by rw [← makePadding_map_fst hle_u, ← hxm, hu_fst])
              subst hmL
              have hw_eq : w = w₀ := by
                have hs := congrArg (fun l => decodeLower (l.map Prod.snd)) hxm
                rw [makePadding_map_snd hle_u, decodeLower_append_replicate_pad] at hs
                exact hs.symm
              subst hw_eq
              exact hpq hwle
            · simpa [padCheckProg, max_self, Nat.add_assoc] using
                (htoCnt.trans hcnt).trans hrej_step
        · -- Some symbol after index `p` is not `.pad`: reject!
          obtain ⟨Tr, hTr, posI', regs', hrejP⟩ :=
            scanLow_pads_reject x (p + 1) (x.length - (p + 1)) M L (by omega) hLM hpads
          have hT1_sq : T1 + 40 * x.length + 40 ≤ 64 * (x.length + 1) ^ 2 + 64 := by
            have hsq : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by ring
            have hT1' : T1 ≤ 12 * (x.length * x.length) + 40 * x.length + 10 := by
              have : (12 * x.length + 40) * x.length =
                  12 * (x.length * x.length) + 40 * x.length := by ring
              omega
            omega
          right
          refine ⟨?_, T1 + (2 * L + 2) + 2 * B + 2 * p + 2 + Tr, by omega, posI', regs', ?_⟩
          · rintro ⟨w, m, hm1, hwle, hxm⟩
            have hle_u : w.length ≤ (uWord m).length :=
              hwle.trans (two_pow_ceilDivBin_lt_uWord_length hm1).le
            have hw_eq : w = w₀ := by
              have hs := congrArg (fun l => decodeLower (l.map Prod.snd)) hxm
              rw [makePadding_map_snd hle_u, decodeLower_append_replicate_pad] at hs
              exact hs.symm
            subst hw_eq
            apply hpads
            intro j hj
            have hget := congrArg (fun l => l[p + 1 + j]?) (congrArg (List.map Prod.snd) hxm)
            rw [makePadding_map_snd hle_u, List.getElem?_map] at hget
            have hlen_u : (uWord m).length = x.length := by
              rw [← makePadding_length hle_u, ← hxm]
            rw [List.getElem?_append_right (by simp; omega)] at hget
            have hlt_rep :
                p + 1 + j - (w₀.map boolToLower).length < (uWord m).length - w₀.length := by
              simp only [List.length_map]; omega
            rw [List.getElem?_replicate, ite_eq_left hlt_rep] at hget
            exact hget
          · simpa [padCheckProg, max_self, Nat.add_assoc] using
              (htoBits.trans hstep_pad).trans (hrejP.mono_space hMSx)
      · -- `p = x.length`: no `.pad` on lower track, hit `rightEnd` and reject!
        have hp_eq : p = x.length := by omega
        have hstep_rej : padCheckProg.ReachesNH x ⟨Sum.inr .scanLow_bits, p, mkRegs L 0 0 0⟩
            ⟨Sum.inr .rej, p + 1, mkRegs L 0 0 0⟩ 2 Sx := by
          apply CounterProg.ReachesNH.step_moveI (by simp [padCheckProg]) rfl
            (by omega) ⟨fun _ => by decide, by omega⟩ hregL
          apply CounterProg.ReachesNH.step_branchI (by simp [padCheckProg]) rfl
            (by simp [Move.apply_eq]; omega) hregL
          simp only [Move.apply_eq, hp_eq, readInput_end]
          exact CounterProg.ReachesNH.refl hregL
        have hT1_sq : T1 + 40 * x.length + 40 ≤ 64 * (x.length + 1) ^ 2 + 64 := by
          have hsq : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by ring
          have hT1' : T1 ≤ 12 * (x.length * x.length) + 40 * x.length + 10 := by
            have : (12 * x.length + 40) * x.length =
                12 * (x.length * x.length) + 40 * x.length := by ring
            omega
          omega
        right
        refine ⟨?_, T1 + (2 * L + 2) + 2 * B + 2 * p + 2, by omega, p + 1, mkRegs L 0 0 0, ?_⟩
        · rintro ⟨w, m, hm1, hwle, hxm⟩
          have hlt_u : w.length < (uWord m).length :=
            lt_of_le_of_lt hwle (two_pow_ceilDivBin_lt_uWord_length hm1)
          have hw_eq : w = w₀ := by
            have hs := congrArg (fun l => decodeLower (l.map Prod.snd)) hxm
            rw [makePadding_map_snd hlt_u.le, decodeLower_append_replicate_pad] at hs
            exact hs.symm
          have hlen_eq : x.length = (uWord m).length := by
            rw [hxm, makePadding_length hlt_u.le]
          rw [hw_eq] at hlt_u
          change p < (uWord m).length at hlt_u
          omega
        · simpa [padCheckProg, max_self, Nat.add_assoc] using htoBits.trans hstep_rej
    · -- `k ≠ 2 ^ L - 1`: `chkOnes` rejects because the last block is not all `1`s.
      have hfail : ¬ ∀ j < L, (x.map Prod.fst)[B + j]? = some .one := by
        intro hall
        apply hpow
        apply binUpper_injective
        rw [binUpper_two_pow_sub_one hL1]
        apply List.ext_getElem
        · rw [binUpper_length, List.length_replicate]
        · intro j hj1 hj2
          have hjL : j < L := by rw [binUpper_length] at hj1; exact hj1
          have h1 := hBblk j hjL
          have h2 := hall j hjL
          rw [List.getElem_replicate]
          exact Option.some.inj (h1.symm.trans h2)
      have hnoSep : ∀ j < L, (x.map Prod.fst)[B + j]? ≠ some .sep := by
        intro j hj heq
        have h1 := hBblk j hj
        have hsep : (binUpper k)[j]'(by rw [binUpper_length]; exact hj) = .sep :=
          Option.some.inj (h1.symm.trans heq)
        exact sep_not_mem_binUpper k (hsep ▸ List.getElem_mem _)
      obtain ⟨Tr, hTr, posI', regs', hrej1⟩ := chkOnes_reject x L B L M (by omega) hLM hfail hnoSep
      rw [show B + L + 1 = x.length + 1 by omega] at hrej1
      right
      refine ⟨?_, T1 + Tr, ?_, posI', regs', ?_⟩
      · rintro ⟨w, m, hm1, hwle, hxm⟩
        have hle_u : w.length ≤ (uWord m).length :=
          hwle.trans (two_pow_ceilDivBin_lt_uWord_length hm1).le
        have hshl_eq : shlWord k = shlWord (2 ^ m - 1) := by
          rw [← hfst, hxm, makePadding_map_fst hle_u]; rfl
        have hk_eq : k = 2 ^ m - 1 := shlWord_injective hshl_eq
        have hmL : m = L := by
          have hlen := congrArg List.length (congrArg binUpper hk_eq)
          rw [binUpper_length, binUpper_two_pow_sub_one hm1, List.length_replicate] at hlen
          exact hlen.symm
        exact hpow (hmL ▸ hk_eq)
      · have hsq : (x.length + 1) ^ 2 = x.length * x.length + 2 * x.length + 1 := by ring
        have hT1' : T1 ≤ 12 * (x.length * x.length) + 40 * x.length + 10 := by
          have : (12 * x.length + 40) * x.length = 12 * (x.length * x.length) + 40 * x.length := by
            ring
          omega
        omega
      · simpa [padCheckProg, max_self] using hr1'.trans (hrej1.mono_space hMSx)
  · -- Phase 1 rejected: `x.map Prod.fst ∉ shlLang`.
    right
    refine ⟨?_, T1, ?_, posI', regs', hr1.mono_space hMSx⟩
    · rintro ⟨w, ⟨m, hm1, hwle, rfl⟩⟩
      apply hnotShl
      have hle_u : w.length ≤ (uWord m).length :=
        hwle.trans (two_pow_ceilDivBin_lt_uWord_length hm1).le
      rw [makePadding_map_fst hle_u]
      exact ⟨2 ^ m - 1, by have := Nat.le_self_pow (by omega : m ≠ 0) 2; omega, rfl⟩
    · have h1 : (12 * x.length + 40) * x.length + 10 ≤ 64 * (x.length + 1) ^ 2 + 64 := by
        nlinarith
      exact hT1.trans h1

/-- Extract the *first* halting step from any halting `ClassicalMachine.Reaches` certificate. -/
theorem ClassicalMachine.Reaches.first_halt {α K : Type} {M : ClassicalMachine α K}
    {w : List α} {c₁ c₂ : Cfg M} {t B : ℕ}
    (h : M.Reaches w c₁ c₂ t B) (hhalt : c₂.s = M.sAcc ∨ c₂.s = M.sRej) :
    ∃ t' ≤ t,
      M.Reaches w c₁ c₂ t' B ∧
      ∀ r < t', (M.run w r c₁).s ≠ M.sAcc ∧ (M.run w r c₁).s ≠ M.sRej := by
  classical
  have hex : ∃ r, (M.run w r c₁).s = M.sAcc ∨ (M.run w r c₁).s = M.sRej :=
    ⟨t, by rwa [h.1]⟩
  let t' := Nat.find hex
  have ht'_le : t' ≤ t := Nat.find_min' hex (by rwa [h.1])
  have ht'_halt : (M.run w t' c₁).s = M.sAcc ∨ (M.run w t' c₁).s = M.sRej :=
    Nat.find_spec hex
  have hrun_eq : M.run w t' c₁ = c₂ := by
    have h1 := M.run_add w t' (t - t') c₁
    rw [Nat.add_sub_of_le ht'_le, h.1, M.run_of_halt w ht'_halt (t - t')] at h1
    exact h1.symm
  refine ⟨t', ht'_le, ⟨hrun_eq, fun r hr => h.2.1 r (hr.trans ht'_le),
    fun r hr => h.2.2 r (lt_of_lt_of_le hr ht'_le)⟩, fun r hr => ?_⟩
  have hnot := Nat.find_min hex hr
  push Not at hnot
  exact hnot

/-- Exact specification of the compiled deterministic single-work-tape preprocessor
`padCheckMachine`: on every `x : List PadSym`, it halts in cubic time and
`O(log |x| / log log |x|)` space, accepting at `(posI = 0, posC = 0)` iff
`∃ w, IsCeilPadding x w`. -/
theorem padCheckMachine_spec :
    ∃ (cP : ℕ) (TP : Polynomial ℕ), ∀ x : List PadSym,
      let B := cP * sublogSpace x.length + cP + 1
      ∃ (cEnd : Cfg padCheckMachine) (t₁ : ℕ),
        t₁ ≤ TP.eval x.length ∧
        padCheckMachine.Reaches x padCheckMachine.initCfg cEnd t₁ B ∧
        (∀ r < t₁, (padCheckMachine.run x r padCheckMachine.initCfg).s ≠ padCheckMachine.sAcc ∧
          (padCheckMachine.run x r padCheckMachine.initCfg).s ≠ padCheckMachine.sRej) ∧
        (cEnd.s = padCheckMachine.sAcc ∨ cEnd.s = padCheckMachine.sRej) ∧
        ((∃ w, IsCeilPadding x w) →
          cEnd.s = padCheckMachine.sAcc ∧ cEnd.posI = 0 ∧ cEnd.posC = 0) ∧
        ((¬ ∃ w, IsCeilPadding x w) → cEnd.s = padCheckMachine.sRej) := by
  obtain ⟨cL, hcL⟩ := loglog_size_le_sublogSpace
  let cP : ℕ := cL + 3
  let TP : Polynomial ℕ := Polynomial.C 2000 * (Polynomial.X + 1) ^ 3 + Polynomial.C 2000
  refine ⟨cP, TP, fun x => ?_⟩
  intro B
  set Sx := max (Nat.log 2 (x.length + 1) + 1).size (sublogSpace x.length + 2)
  have hSx_le_B : Sx + 1 ≤ B := by
    have h1 := hcL x.length
    have h2 : Sx ≤ (cL + 1) * sublogSpace x.length + (cL + 2) :=
      max_le (by nlinarith) (by nlinarith)
    dsimp only [B, cP]; nlinarith
  have hSx_le_x : Sx ≤ x.length + 2 := by
    have hlog1 : Nat.log 2 (x.length + 1) ≤ x.length := by
      have := Nat.log_lt_self 2 (show x.length + 1 ≠ 0 by omega); omega
    have hsz : (Nat.log 2 (x.length + 1) + 1).size ≤ x.length + 1 :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have hsub : sublogSpace x.length ≤ x.length := by
      rw [sublogSpace_eq]
      exact (Nat.div_le_self _ _).trans (Nat.log_le_self 2 x.length)
    exact max_le (by omega) (by omega)
  have htime_bd : ∀ T0, T0 ≤ 64 * (x.length + 1) ^ 2 + 64 →
      (2 * Sx + 6) * T0 + 1 ≤ TP.eval x.length := by
    intro T0 hT0
    have hTP : TP.eval x.length = 2000 * (x.length + 1) ^ 3 + 2000 := by
      simp [TP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hTP]
    have h1 : 2 * Sx + 6 ≤ 10 * (x.length + 1) := by omega
    have h2 : T0 ≤ 128 * (x.length + 1) ^ 2 := by nlinarith
    have h3 := Nat.mul_le_mul h1 h2
    nlinarith
  rcases padCheckProg_spec x with
    ⟨hex, T0, hT0, regs', hreach⟩ | ⟨hnot, T0, hT0, posI', regs', hreach⟩
  · obtain ⟨t, ht, hc⟩ := padCheckProg.compile_sound x (stFinal := _) hreach.1
    obtain ⟨t', ht', hc', hnh⟩ := hc.first_halt (Or.inl rfl)
    refine ⟨_, t', (ht'.trans ht).trans (htime_bd T0 hT0), hc'.mono_space hSx_le_B,
      hnh, Or.inl rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun hn => absurd hex hn⟩
  · obtain ⟨t, ht, hc⟩ := padCheckProg.compile_sound x (stFinal := _) hreach.1
    obtain ⟨t', ht', hc', hnh⟩ := hc.first_halt (Or.inr rfl)
    refine ⟨_, t', (ht'.trans ht).trans (htime_bd T0 hT0), hc'.mono_space hSx_le_B,
      hnh, Or.inr rfl, fun hex => absurd hex hnot, fun _ => rfl⟩

/-! ### Section 3.2 `O(log n / log log n)`-Space Quantum Verifier with `o(n)` Proof Length -/

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

/-- Any fixed polynomial in `2 ^ (sublogSpace n + 1)` is `o(n)`. -/
theorem poly_two_pow_sublogSpace_isLittleO (p : Polynomial ℕ) :
    (fun n : ℕ => ((p.eval (2 ^ (sublogSpace n + 1)) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨C, d, hpd⟩ : ∃ C d : ℕ, ∀ x, p.eval x ≤ C * (x + 1) ^ d := by
    refine ⟨(p.support.sum fun k => p.coeff k) + 1, p.natDegree, fun x => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc ∑ k ∈ p.support, p.coeff k * x ^ k
        ≤ ∑ k ∈ p.support, p.coeff k * (x + 1) ^ p.natDegree := by
          refine Finset.sum_le_sum fun k hk => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ x) k).trans
            (Nat.pow_le_pow_right (by omega) (Polynomial.le_natDegree_of_mem_supp k hk))
      _ = (∑ k ∈ p.support, p.coeff k) * (x + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
      _ ≤ ((∑ k ∈ p.support, p.coeff k) + 1) * (x + 1) ^ p.natDegree :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨K, hK⟩ := exists_nat_gt ((C * 4 ^ d : ℝ) / c)
  have hsub_o := sublogSpace_isLittleO_log
  rw [Asymptotics.isLittleO_iff] at hsub_o
  have hε : (0 : ℝ) < 1 / (2 * ((d : ℝ) + 1)) := by positivity
  filter_upwards [hsub_o hε, eventually_ge_atTop (2 ^ (2 * K + 2))] with n hn hbig
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos _) hbig
  have hlog_ge : 2 * K + 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hbig
  simp only [Real.norm_natCast] at hn
  have hd_sub : 2 * (d + 1) * sublogSpace n ≤ Nat.log 2 n := by
    have hmul : (2 * ((d : ℝ) + 1)) * (sublogSpace n : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      have h1 : (0 : ℝ) < 2 * ((d : ℝ) + 1) := by positivity
      have h2 : (sublogSpace n : ℝ) ≤ (Nat.log 2 n : ℝ) / (2 * ((d : ℝ) + 1)) := by
        simpa [one_div, div_eq_inv_mul] using hn
      have h3 := (le_div_iff₀ h1).mp h2
      linarith
    exact_mod_cast hmul
  have hexp : d * sublogSpace n + K ≤ Nat.log 2 n := by
    have h2d : 2 * (d * sublogSpace n) ≤ Nat.log 2 n := by nlinarith
    omega
  have hpow_le_n : 2 ^ (d * sublogSpace n) * 2 ^ K ≤ n := by
    calc 2 ^ (d * sublogSpace n) * 2 ^ K = 2 ^ (d * sublogSpace n + K) := (pow_add ..).symm
      _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
  have hpx : p.eval (2 ^ (sublogSpace n + 1)) ≤ C * 4 ^ d * 2 ^ (d * sublogSpace n) := by
    have h1 := hpd (2 ^ (sublogSpace n + 1))
    have h2 : 2 ^ (sublogSpace n + 1) + 1 ≤ 4 * 2 ^ sublogSpace n := by
      rw [pow_succ]
      have : 1 ≤ 2 ^ sublogSpace n := Nat.one_le_two_pow
      omega
    calc p.eval (2 ^ (sublogSpace n + 1))
        ≤ C * (2 ^ (sublogSpace n + 1) + 1) ^ d := h1
      _ ≤ C * (4 * 2 ^ sublogSpace n) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h2 d)
      _ = C * (4 ^ d * (2 ^ sublogSpace n) ^ d) := by rw [mul_pow]
      _ = C * 4 ^ d * 2 ^ (d * sublogSpace n) := by
          rw [← pow_mul, mul_comm (sublogSpace n) d, mul_assoc]
  have hC_le : (C * 4 ^ d : ℝ) ≤ c * (2 ^ K : ℝ) := by
    have h1 := (div_lt_iff₀ hc).mp hK
    have hK2 : (K : ℝ) ≤ (2 ^ K : ℝ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    nlinarith
  rw [Real.norm_natCast, Real.norm_natCast]
  calc ((p.eval (2 ^ (sublogSpace n + 1)) : ℕ) : ℝ)
      ≤ (C * 4 ^ d : ℝ) * (2 ^ (d * sublogSpace n) : ℝ) := by exact_mod_cast hpx
    _ ≤ (c * (2 ^ K : ℝ)) * (2 ^ (d * sublogSpace n) : ℝ) :=
        mul_le_mul_of_nonneg_right hC_le (by positivity)
    _ = c * ((2 ^ (d * sublogSpace n) : ℝ) * (2 ^ K : ℝ)) := by ring
    _ ≤ c * (n : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact_mod_cast hpow_le_n

/-- **Section 3.2 Main Verifier Construction**: if a promise problem `A` on `{0, 1}^*` has a
`QMASPACE(O(log n))` verifier with polynomial proof length `p(|w|)`, then its padded version
`padPromiseCeil A` lies in `QMASPACE(O(log n / log log n))` with strictly sublinear (`o(n)`)
proof length. -/
theorem padded_mem_QMASPACE_sublog
    (A : Cslib.Complexity.PromiseProblem (List Bool)) (p : Polynomial ℕ)
    (hA : InQMASPACEWithProofLen A (fun n => Nat.log 2 n + 1) (fun n => p.eval n)) :
    ∃ mBound : ℕ → ℕ,
      InQMASPACEWithProofLen (padPromiseCeil A) sublogSpace mBound ∧
      (fun n : ℕ => (mBound n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  obtain ⟨V, c₁, c₂, TV, hsafeV, hyesV, hnoV⟩ := hA
  obtain ⟨cP, TP, hP⟩ := padCheckMachine_spec
  let C₁ : ℕ := cP + c₁
  let C₂ : ℕ := cP + 2 * c₁ + c₂
  let T : Polynomial ℕ := TP + Polynomial.C 1 + TV
  let W := composeClassicalQuantum padCheckMachine V
  refine ⟨fun n => p.eval (2 ^ (sublogSpace n + 1)), ?_, poly_two_pow_sublogSpace_isLittleO p⟩
  refine ⟨W, C₁, C₂, T, ?_, ?_, ?_⟩
  · -- Safety on all inputs `x` (including inputs outside the promise)
    intro x m ψ hψ
    obtain ⟨cEnd, t₁, _, hM, hnh, hhalt, haccM, hrejM⟩ := hP x
    have hBP_le : cP * sublogSpace x.length + cP + 1 ≤ C₁ * sublogSpace x.length + C₂ + 1 := by
      dsimp only [C₁, C₂]; nlinarith
    have hM' := hM.mono_space hBP_le
    have hspec := composeClassicalQuantum_spec padCheckMachine V x
      (Nat.succ_pos (C₁ * sublogSpace x.length + C₂)) m ψ hM' hnh hhalt
    by_cases hex : ∃ w, IsCeilPadding x w
    · obtain ⟨w, mw, hmw1, hwle, hxm⟩ := hex
      have hacc_end := haccM ⟨w, mw, hmw1, hwle, hxm⟩
      have hlt_u : w.length < (uWord mw).length :=
        lt_of_le_of_lt hwle (two_pow_ceilDivBin_lt_uWord_length hmw1)
      have hlen_x : x.length = (uWord mw).length := by rw [hxm, makePadding_length hlt_u.le]
      have hlogw : Nat.log 2 w.length ≤ sublogSpace x.length + 1 := by
        calc Nat.log 2 w.length ≤ Nat.log 2 (2 ^ ceilDivBin mw) := Nat.log_mono_right hwle
          _ = ceilDivBin mw := Nat.log_pow (by norm_num) _
          _ ≤ sublogSpace (uWord mw).length + 1 := ceilDivBin_le_sublogSpace_uWord hmw1
          _ = sublogSpace x.length + 1 := by rw [hlen_x]
      have hBV_le : c₁ * (Nat.log 2 w.length + 1) + c₂ + 1 ≤
          C₁ * sublogSpace x.length + C₂ + 1 := by
        dsimp only [C₁, C₂]; nlinarith
      have hsafeW := V.safeWork_lift w m ψ (Nat.succ_pos _) hBV_le (hsafeV w m ψ hψ)
      exact (hspec.2 w mw hacc_end.1 hacc_end.2.1 hacc_end.2.2 hlt_u hxm hsafeW).1
    · exact (hspec.1 (hrejM hex)).1
  · -- Completeness on `x ∈ (padPromiseCeil A).yes`
    rintro x ⟨w, hwA, mw, hmw1, hwle, hxm⟩
    obtain ⟨m, hmle, ψ, hψ, haccV⟩ := hyesV w hwA
    have hlt_u : w.length < (uWord mw).length :=
      lt_of_le_of_lt hwle (two_pow_ceilDivBin_lt_uWord_length hmw1)
    have hlen_x : x.length = (uWord mw).length := by rw [hxm, makePadding_length hlt_u.le]
    have hw_le_pow : w.length ≤ 2 ^ (sublogSpace x.length + 1) := by
      calc w.length ≤ 2 ^ ceilDivBin mw := hwle
        _ ≤ 2 ^ (sublogSpace (uWord mw).length + 1) :=
            Nat.pow_le_pow_right (by norm_num) (ceilDivBin_le_sublogSpace_uWord hmw1)
        _ = 2 ^ (sublogSpace x.length + 1) := by rw [hlen_x]
    refine ⟨m, hmle.trans (poly_eval_mono p hw_le_pow), ψ, hψ, ?_⟩
    obtain ⟨cEnd, t₁, ht₁, hM, hnh, hhalt, haccM, _⟩ := hP x
    have hacc_end := haccM ⟨w, mw, hmw1, hwle, hxm⟩
    have hBP_le : cP * sublogSpace x.length + cP + 1 ≤ C₁ * sublogSpace x.length + C₂ + 1 := by
      dsimp only [C₁, C₂]; nlinarith
    have hlogw : Nat.log 2 w.length ≤ sublogSpace x.length + 1 := by
      calc Nat.log 2 w.length ≤ Nat.log 2 (2 ^ ceilDivBin mw) := Nat.log_mono_right hwle
        _ = ceilDivBin mw := Nat.log_pow (by norm_num) _
        _ ≤ sublogSpace (uWord mw).length + 1 := ceilDivBin_le_sublogSpace_uWord hmw1
        _ = sublogSpace x.length + 1 := by rw [hlen_x]
    have hBV_le : c₁ * (Nat.log 2 w.length + 1) + c₂ + 1 ≤
        C₁ * sublogSpace x.length + C₂ + 1 := by
      dsimp only [C₁, C₂]; nlinarith
    have hsafeW := V.safeWork_lift w m ψ (Nat.succ_pos _) hBV_le (hsafeV w m ψ hψ)
    have hspec := (composeClassicalQuantum_spec padCheckMachine V x
      (Nat.succ_pos (C₁ * sublogSpace x.length + C₂)) m ψ (hM.mono_space hBP_le) hnh hhalt).2
      w mw hacc_end.1 hacc_end.2.1 hacc_end.2.2 hlt_u hxm hsafeW
    have hTeval : T.eval x.length = TP.eval x.length + 1 + TV.eval x.length := by
      simp [T, Polynomial.eval_add]
    set t₂ := T.eval x.length - (t₁ + 1)
    have ht_eq : T.eval x.length = t₁ + 1 + t₂ := by omega
    have hTV_le : TV.eval w.length ≤ t₂ := by
      have := poly_eval_mono TV (by omega : w.length ≤ x.length)
      omega
    rw [ht_eq, (hspec.2 t₂).1]
    calc (2 / 3 : ℝ) ≤ V.acceptProbAt w (Nat.succ_pos _) m ψ (TV.eval w.length) := haccV
      _ = V.acceptProbAt w (Nat.succ_pos _) m ψ (TV.eval w.length) := rfl
      _ = V.acceptProbAt w (Nat.succ_pos (C₁ * sublogSpace x.length + C₂)) m ψ
            (TV.eval w.length) :=
          (V.acceptProbAt_lift w m ψ (Nat.succ_pos _) hBV_le (hsafeV w m ψ hψ) _).symm
      _ ≤ V.acceptProbAt w (Nat.succ_pos (C₁ * sublogSpace x.length + C₂)) m ψ t₂ :=
          V.acceptProbAt_mono w (Nat.succ_pos _) m ψ hTV_le
  · -- Soundness on `x ∈ (padPromiseCeil A).no`
    intro x hx m ψ hψ
    obtain ⟨cEnd, t₁, ht₁, hM, hnh, hhalt, haccM, hrejM⟩ := hP x
    have hBP_le : cP * sublogSpace x.length + cP + 1 ≤ C₁ * sublogSpace x.length + C₂ + 1 := by
      dsimp only [C₁, C₂]; nlinarith
    have hTeval : T.eval x.length = TP.eval x.length + 1 + TV.eval x.length := by
      simp [T, Polynomial.eval_add]
    have hspec := composeClassicalQuantum_spec padCheckMachine V x
      (Nat.succ_pos (C₁ * sublogSpace x.length + C₂)) m ψ (hM.mono_space hBP_le) hnh hhalt
    rcases hx with ⟨w, hwNo, mw, hmw1, hwle, hxm⟩ | hnotPad
    · have hacc_end := haccM ⟨w, mw, hmw1, hwle, hxm⟩
      have hlt_u : w.length < (uWord mw).length :=
        lt_of_le_of_lt hwle (two_pow_ceilDivBin_lt_uWord_length hmw1)
      have hlen_x : x.length = (uWord mw).length := by rw [hxm, makePadding_length hlt_u.le]
      have hlogw : Nat.log 2 w.length ≤ sublogSpace x.length + 1 := by
        calc Nat.log 2 w.length ≤ Nat.log 2 (2 ^ ceilDivBin mw) := Nat.log_mono_right hwle
          _ = ceilDivBin mw := Nat.log_pow (by norm_num) _
          _ ≤ sublogSpace (uWord mw).length + 1 := ceilDivBin_le_sublogSpace_uWord hmw1
          _ = sublogSpace x.length + 1 := by rw [hlen_x]
      have hBV_le : c₁ * (Nat.log 2 w.length + 1) + c₂ + 1 ≤
          C₁ * sublogSpace x.length + C₂ + 1 := by
        dsimp only [C₁, C₂]; nlinarith
      have hsafeW := V.safeWork_lift w m ψ (Nat.succ_pos _) hBV_le (hsafeV w m ψ hψ)
      have hspec2 := hspec.2 w mw hacc_end.1 hacc_end.2.1 hacc_end.2.2 hlt_u hxm hsafeW
      set t₂ := T.eval x.length - (t₁ + 1)
      have ht_eq : T.eval x.length = t₁ + 1 + t₂ := by omega
      have hTV_le : TV.eval w.length ≤ t₂ := by
        have := poly_eval_mono TV (by omega : w.length ≤ x.length)
        omega
      rw [ht_eq, (hspec2.2 t₂).2]
      calc (2 / 3 : ℝ) ≤ V.rejectProbAt w (Nat.succ_pos _) m ψ (TV.eval w.length) :=
            hnoV w hwNo m ψ hψ
        _ = V.rejectProbAt w (Nat.succ_pos (C₁ * sublogSpace x.length + C₂)) m ψ
              (TV.eval w.length) :=
            (V.rejectProbAt_lift w m ψ (Nat.succ_pos _) hBV_le (hsafeV w m ψ hψ) _).symm
        _ ≤ V.rejectProbAt w (Nat.succ_pos (C₁ * sublogSpace x.length + C₂)) m ψ t₂ :=
            V.rejectProbAt_mono w (Nat.succ_pos _) m ψ hTV_le
    · have hnot : ¬ ∃ w, IsCeilPadding x w := by
        rintro ⟨w, hw⟩; exact hnotPad ⟨w, trivial, hw⟩
      have hrej_eq := (hspec.1 (hrejM hnot)).2 (T.eval x.length) (by omega)
      rw [hrej_eq, hψ]
      norm_num

/-- Corollary of `padded_mem_QMASPACE_sublog`:
`padPromiseCeil A ∈ QMASPACE(O(log n / log log n))`. -/
theorem padded_mem_QMASPACE_sublog_space
    (A : Cslib.Complexity.PromiseProblem (List Bool)) (p : Polynomial ℕ)
    (hA : InQMASPACEWithProofLen A (fun n => Nat.log 2 n + 1) (fun n => p.eval n)) :
    InQMASPACE (padPromiseCeil A) sublogSpace :=
  let ⟨_, h, _⟩ := padded_mem_QMASPACE_sublog A p hA
  h.inQMASPACE

end Papers.arxiv_2505_08462
