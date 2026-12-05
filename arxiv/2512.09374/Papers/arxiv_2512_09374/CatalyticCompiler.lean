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

public import Papers.arxiv_2512_09374.CatalyticExecOp
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.SpaceNormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.SelectTapes
import CslibFrontier.Foundations.Data.Fin.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Level Catalytic Query Machine Compiler

This module provides a compiler from high-level abstract catalytic state machines
(`CatalyticOracleQueryMachine`) directly into native `CatalyticOracleTM` and `CatalyticTM`
machines with certified `O(log n)` workspace and polynomial time (`CTISPFun`, `CLPFun`, `CLFun`,
and oracle variants).

## Main definitions

* `Papers.arxiv_2512_09374.CatalyticOracleQueryMachine`: high-level abstract catalytic state
  machine issuing `CatOp` hardware actions and transitioning on 1-bit `Option Bool` replies.

## Main results

* `Papers.arxiv_2512_09374.CatalyticOracleQueryMachine.compile_core`: compiles any abstract
  catalytic machine with `ComputableInSpace` step functions to a native `CatalyticOracleTM`
  (oracle-free when `allowOracle = false`) with zero space blowup in the step count `T`.
* `Papers.arxiv_2512_09374.CatalyticOracleQueryMachine.compile_CLPFunWithOracle`,
  `compile_CLPFun`, `compile_CTISPFun`, `compile_CLFunWithOracle`, `compile_CLFun`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-- High-level abstract catalytic oracle machine over state type `σ`: from state `s`, while
`!halted s`, it performs hardware operation `action s : CatOp` (reading `input`, reading/writing
`catTape`, writing to `queryBuf`, querying oracle `A`, or emitting an output bit), receives a
1-bit `Option Bool` reply, and transitions to `next (s, reply)`. -/
structure CatalyticOracleQueryMachine (σ : Type*) where
  /-- Initial abstract state. -/
  init : σ
  /-- Hardware operation requested in state `s`. -/
  action : σ → CatOp
  /-- Next abstract state given current state and 1-bit hardware reply. -/
  next : σ × Option Bool → σ
  /-- Halting predicate. -/
  halted : σ → Bool

namespace CatalyticOracleQueryMachine

/-- Instantaneous abstract configuration of a `CatalyticOracleQueryMachine`. -/
structure Cfg (σ : Type*) (catLen : ℕ) where
  /-- Abstract state. -/
  state : σ
  /-- Current binary catalytic tape. -/
  catTape : Fin catLen → Bool
  /-- Current write-only oracle query buffer. -/
  queryBuf : List Bool
  /-- Emitted output bits so far. -/
  output : List Bool

/-- One abstract step relative to oracle `A` on `input`. Halted states stay fixed. -/
@[expose] noncomputable def step {σ : Type*} (M : CatalyticOracleQueryMachine σ)
    (A : Set (List Bool)) (input : List Bool) {catLen : ℕ} (c : Cfg σ catLen) : Cfg σ catLen :=
  if M.halted c.state then c
  else
    let res := execCatOpSem A input c.catTape c.queryBuf c.output (M.action c.state)
    ⟨M.next (c.state, res.2.2.2), res.1, res.2.1, res.2.2.1⟩

/-- Initial abstract configuration with catalytic tape `τ`. -/
@[expose] def initCfg {σ : Type*} (M : CatalyticOracleQueryMachine σ) {catLen : ℕ}
    (τ : Fin catLen → Bool) : Cfg σ catLen :=
  ⟨M.init, τ, [], []⟩

/-- Run `M` for `t` abstract steps. -/
@[expose] noncomputable def run {σ : Type*} (M : CatalyticOracleQueryMachine σ)
    (A : Set (List Bool)) (input : List Bool) {catLen : ℕ}
    (τ : Fin catLen → Bool) (t : ℕ) : Cfg σ catLen :=
  (M.step A input)^[t] (M.initCfg τ)

@[simp]
theorem run_zero {σ : Type*} (M : CatalyticOracleQueryMachine σ) (A : Set (List Bool))
    (input : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) :
    M.run A input τ 0 = M.initCfg τ := rfl

theorem run_succ {σ : Type*} (M : CatalyticOracleQueryMachine σ) (A : Set (List Bool))
    (input : List Bool) {catLen : ℕ} (τ : Fin catLen → Bool) (t : ℕ) :
    M.run A input τ (t + 1) = M.step A input (M.run A input τ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Automatic polynomial time bound for a tidy `MultiTapeTM` whose space is `O(S)` on an input of
length `≤ L`: if `tm` computes `y` tidily from `w` in some time `t` and space `s`, then `tm`
already computes `y` tidily in time `2 ^ (2 * coreLengthBound k State w.length s + 1)`. -/
private theorem tidy_time_le_two_pow {k : ℕ} {State : Type} [Finite State]
    {tm : MultiTapeTM k Bool State} {w y : List Bool} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace w y t s) :
    tm.ComputesTidilyInTimeAndSpace w y
      (2 ^ (2 * MultiTapeNTM.coreLengthBound k State w.length s + 1)) s := by
  obtain ⟨p, hhead, hlast, _, hspace⟩ := computesTidily_iff.mp h
  have hinit : p.head = tm.initCfg w := by
    rw [hhead]; exact (Cfg.init_eq_wordsCfg tm.q₀ w).symm
  have hrun_p : tm.runFrom (tm.initCfg w) p.length = p.last := by
    rw [← hinit, MultiTapeTM.runPath_last_eq_runFrom]
  have hhalt_p : (tm.runFrom (tm.initCfg w) p.length).state = none := by rw [hrun_p, hlast]; rfl
  have hRS : tm.toMultiTapeNTM.RunsInSpace w s := by
    intro q
    have hq_eq : q.toRunPath = MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w)
        (MultiTapeNTM.RunPath.time q.toRunPath) := by
      simpa [q.head_eq] using MultiTapeNTM.RunPath.eq_ofDeterministic q.toRunPath
    have hp_eq : p = MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) p.time := by
      simpa [hinit] using MultiTapeNTM.RunPath.eq_ofDeterministic p
    have hpt : p.time = p.length := rfl
    change (∑ i, (MultiTapeNTM.RunPath.visitedByTapeHead q.toRunPath i).card) ≤ s
    rw [hq_eq]
    by_cases hle : MultiTapeNTM.RunPath.time q.toRunPath ≤ p.time
    · refine (Finset.sum_le_sum fun i _ => Finset.card_le_card ?_).trans (hp_eq ▸ hspace)
      intro z hz
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic] at hz ⊢
      obtain ⟨j, hj, rfl⟩ := hz
      exact ⟨j, by omega, rfl⟩
    · refine (Finset.sum_le_sum fun i _ => Finset.card_le_card ?_).trans (hp_eq ▸ hspace)
      intro z hz
      rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead_ofDeterministic] at hz ⊢
      obtain ⟨j, hj, rfl⟩ := hz
      by_cases hj' : j ≤ p.time
      · exact ⟨j, by omega, rfl⟩
      · refine ⟨p.time, le_rfl, ?_⟩
        rw [hpt]
        exact congrArg (fun c : Turing.Cfg k Bool State w => c.workTapePos i)
          (MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg w) (τ := p.length) (t := j)
            (by omega) hhalt_p).symm
  have hRT : tm.toMultiTapeNTM.RunsInTime w p.length := by
    intro q hq
    have hq_eq : q.toRunPath = MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w)
        (MultiTapeNTM.RunPath.time q.toRunPath) := by
      simpa [q.head_eq] using MultiTapeNTM.RunPath.eq_ofDeterministic q.toRunPath
    change (q.toRunPath.last).state = none
    have hqt : MultiTapeNTM.RunPath.time q.toRunPath = q.time := rfl
    rw [hq_eq, MultiTapeNTM.RunPath.last_ofDeterministic, hqt]
    rw [MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg w) hq hhalt_p]
    exact hhalt_p
  set B := 2 ^ (2 * MultiTapeNTM.coreLengthBound k State w.length s + 1)
  have hRTB := MultiTapeNTM.runsInTime_of_runsInSpace hRS hRT
  have hhaltB : (tm.runFrom (tm.initCfg w) B).state = none := by
    have := hRTB (MultiTapeNTM.ComputationPath.ofDeterministic tm w B) le_rfl
    simpa [MultiTapeNTM.ComputationPath.ofDeterministic] using this
  have hlastB : tm.runFrom (tm.initCfg w) B = p.last := by
    rcases le_or_gt B p.length with hle | hlt
    · rw [← hrun_p, MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg w) hle hhaltB]
    · rw [← hrun_p, MultiTapeTM.runFrom_eq_of_halt tm (tm.initCfg w) hlt.le hhalt_p]
  refine computesTidily_iff.mpr ⟨MultiTapeNTM.RunPath.ofDeterministic tm (tm.initCfg w) B, ?_, ?_,
    le_rfl, ?_⟩
  · change tm.initCfg w = wordsCfg w (some tm.q₀) (fun _ => []) []
    exact Cfg.init_eq_wordsCfg tm.q₀ w
  · rw [MultiTapeNTM.RunPath.last_ofDeterministic, hlastB, hlast]
  · exact hRS (MultiTapeNTM.ComputationPath.ofDeterministic tm w B)

private def flagWord (b : Bool) : List Bool := if b then [true] else []

/-- Helper composing 9 sequential `CatalyticOracleTM` stages without unfolding their state types. -/
private theorem catConfined_seq9 {k : ℕ} {S1 S2 S3 S4 S5 S6 S7 S8 S9 : Type*}
    {input : List Bool} {catLen : ℕ} {A : Set (List Bool)}
    {M1 : CatalyticOracleTM k S1} {M2 : CatalyticOracleTM k S2} {M3 : CatalyticOracleTM k S3}
    {M4 : CatalyticOracleTM k S4} {M5 : CatalyticOracleTM k S5} {M6 : CatalyticOracleTM k S6}
    {M7 : CatalyticOracleTM k S7} {M8 : CatalyticOracleTM k S8} {M9 : CatalyticOracleTM k S9}
    {ws0 ws1 ws2 ws3 ws4 ws5 ws6 ws7 ws8 ws9 : Fin k → List Bool}
    {out0 out1 out2 out3 out4 out5 out6 out7 out8 out9 : List Bool}
    {τ0 τ1 τ2 τ3 τ4 τ5 τ6 τ7 τ8 τ9 : Fin catLen → Bool}
    {qb0 qb1 qb2 qb3 qb4 qb5 qb6 qb7 qb8 qb9 : List Bool}
    {t1 t2 t3 t4 t5 t6 t7 t8 t9 r : ℕ}
    (h1 : CatConfined A M1 ⟨⟨wordsCfg input (some M1.q₀) ws0 out0, τ0, 0⟩, qb0⟩
      ⟨⟨wordsCfg input none ws1 out1, τ1, 0⟩, qb1⟩ t1 r)
    (h2 : CatConfined A M2 ⟨⟨wordsCfg input (some M2.q₀) ws1 out1, τ1, 0⟩, qb1⟩
      ⟨⟨wordsCfg input none ws2 out2, τ2, 0⟩, qb2⟩ t2 r)
    (h3 : CatConfined A M3 ⟨⟨wordsCfg input (some M3.q₀) ws2 out2, τ2, 0⟩, qb2⟩
      ⟨⟨wordsCfg input none ws3 out3, τ3, 0⟩, qb3⟩ t3 r)
    (h4 : CatConfined A M4 ⟨⟨wordsCfg input (some M4.q₀) ws3 out3, τ3, 0⟩, qb3⟩
      ⟨⟨wordsCfg input none ws4 out4, τ4, 0⟩, qb4⟩ t4 r)
    (h5 : CatConfined A M5 ⟨⟨wordsCfg input (some M5.q₀) ws4 out4, τ4, 0⟩, qb4⟩
      ⟨⟨wordsCfg input none ws5 out5, τ5, 0⟩, qb5⟩ t5 r)
    (h6 : CatConfined A M6 ⟨⟨wordsCfg input (some M6.q₀) ws5 out5, τ5, 0⟩, qb5⟩
      ⟨⟨wordsCfg input none ws6 out6, τ6, 0⟩, qb6⟩ t6 r)
    (h7 : CatConfined A M7 ⟨⟨wordsCfg input (some M7.q₀) ws6 out6, τ6, 0⟩, qb6⟩
      ⟨⟨wordsCfg input none ws7 out7, τ7, 0⟩, qb7⟩ t7 r)
    (h8 : CatConfined A M8 ⟨⟨wordsCfg input (some M8.q₀) ws7 out7, τ7, 0⟩, qb7⟩
      ⟨⟨wordsCfg input none ws8 out8, τ8, 0⟩, qb8⟩ t8 r)
    (h9 : CatConfined A M9 ⟨⟨wordsCfg input (some M9.q₀) ws8 out8, τ8, 0⟩, qb8⟩
      ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t9 r) :
    let M := catSeq M1 (catSeq M2 (catSeq M3 (catSeq M4
      (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9)))))))
    ∃ t ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9,
      CatConfined A M
        ⟨⟨wordsCfg input (some M.q₀) ws0 out0, τ0, 0⟩, qb0⟩
        ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t r := by
  intro M
  obtain ⟨t89, ht89, h89⟩ := catConfined_catSeq h8 rfl h9
  rw [max_self] at h89
  change CatConfined A (catSeq M8 M9)
    ⟨⟨wordsCfg input (some (catSeq M8 M9).q₀) ws7 out7, τ7, 0⟩, qb7⟩
    ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t89 r at h89
  obtain ⟨t79, ht79, h79⟩ := catConfined_catSeq h7 rfl h89
  rw [max_self] at h79
  change CatConfined A (catSeq M7 (catSeq M8 M9))
    ⟨⟨wordsCfg input (some (catSeq M7 (catSeq M8 M9)).q₀) ws6 out6, τ6, 0⟩, qb6⟩
    ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t79 r at h79
  obtain ⟨t69, ht69, h69⟩ := catConfined_catSeq h6 rfl h79
  rw [max_self] at h69
  change CatConfined A (catSeq M6 (catSeq M7 (catSeq M8 M9)))
    ⟨⟨wordsCfg input (some (catSeq M6 (catSeq M7 (catSeq M8 M9))).q₀) ws5 out5, τ5, 0⟩, qb5⟩
    ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t69 r at h69
  obtain ⟨t59, ht59, h59⟩ := catConfined_catSeq h5 rfl h69
  rw [max_self] at h59
  change CatConfined A (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9))))
    ⟨⟨wordsCfg input (some (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9)))).q₀) ws4 out4,
      τ4, 0⟩, qb4⟩
    ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t59 r at h59
  obtain ⟨t49, ht49, h49⟩ := catConfined_catSeq h4 rfl h59
  rw [max_self] at h49
  change CatConfined A (catSeq M4 (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9)))))
    ⟨⟨wordsCfg input (some (catSeq M4 (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9))))).q₀)
      ws3 out3, τ3, 0⟩, qb3⟩
    ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t49 r at h49
  obtain ⟨t39, ht39, h39⟩ := catConfined_catSeq h3 rfl h49
  rw [max_self] at h39
  change CatConfined A
    (catSeq M3 (catSeq M4 (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9))))))
    ⟨⟨wordsCfg input (some
      (catSeq M3 (catSeq M4 (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9)))))).q₀)
      ws2 out2, τ2, 0⟩, qb2⟩
    ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t39 r at h39
  obtain ⟨t29, ht29, h29⟩ := catConfined_catSeq h2 rfl h39
  rw [max_self] at h29
  change CatConfined A
    (catSeq M2 (catSeq M3 (catSeq M4 (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9)))))))
    ⟨⟨wordsCfg input (some
      (catSeq M2 (catSeq M3 (catSeq M4 (catSeq M5 (catSeq M6 (catSeq M7 (catSeq M8 M9))))))).q₀)
      ws1 out1, τ1, 0⟩, qb1⟩
    ⟨⟨wordsCfg input none ws9 out9, τ9, 0⟩, qb9⟩ t29 r at h29
  obtain ⟨t19, ht19, h19⟩ := catConfined_catSeq h1 rfl h29
  rw [max_self] at h19
  exact ⟨t19, by omega, h19⟩

private theorem compile_time_arith
    {T tTot tI tC0 tRound Tsub powBound posMax baseS Smax C_ws cI initLen inLen catLen : ℕ}
    (h1 : tTot ≤ tI + tC0 + T * (tRound + 1) + 1)
    (hI : tI ≤ cI * (inLen + 1) + initLen + 2)
    (hC0 : tC0 ≤ Tsub + baseS * (Smax + 1) + 10)
    (hRound : tRound = 6 * Tsub + (posMax + 1) * (2 * (baseS * (Smax + 1)) + 16) +
      inLen + catLen + 20 * (baseS * (Smax + 1)) + 160)
    (hpow : 8 * Tsub ≤ powBound)
    (hbase : 40 ≤ baseS)
    (hinit : cI + initLen ≤ baseS)
    (hCws : 40 * baseS ≤ C_ws) :
    tTot ≤ (T + 1) * (powBound + (posMax + 1) * (C_ws * (Smax + 1)) +
      C_ws * inLen + catLen + C_ws) := by
  set B := baseS * (Smax + 1)
  have hB_ge : baseS ≤ B := Nat.le_mul_of_pos_right _ (Nat.succ_pos Smax)
  have hCws_B : 40 * B ≤ C_ws * (Smax + 1) := by
    have := Nat.mul_le_mul_right (Smax + 1) hCws
    simpa [B, Nat.mul_assoc] using this
  have h24B : (posMax + 1) * (2 * B + 16) + 22 * B ≤ (posMax + 1) * (C_ws * (Smax + 1)) := by
    have h22 : 22 * B ≤ (posMax + 1) * (22 * B) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos posMax)
    have hsum : (posMax + 1) * (2 * B + 16) + (posMax + 1) * (22 * B) ≤
        (posMax + 1) * (C_ws * (Smax + 1)) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hin : (cI + 1) * inLen ≤ C_ws * inLen :=
    Nat.mul_le_mul_right inLen (by omega)
  have hI' : tI ≤ cI * inLen + cI + initLen + 2 := by
    rw [Nat.mul_add, mul_one] at hI; omega
  have h3 : tRound + 1 + (tI + tC0 + 1) ≤
      powBound + (posMax + 1) * (C_ws * (Smax + 1)) + C_ws * inLen + catLen + C_ws := by
    rw [hRound]
    have hcin : inLen + cI * inLen = (cI + 1) * inLen := by
      rw [Nat.add_mul, one_mul, Nat.add_comm]
    omega
  calc tTot ≤ tI + tC0 + T * (tRound + 1) + 1 := h1
    _ ≤ (T + 1) * (tRound + 1 + (tI + tC0 + 1)) := by
        have hT : T * (tRound + 1) ≤ T * (tRound + 1 + (tI + tC0 + 1)) :=
          Nat.mul_le_mul_left T (by omega)
        rw [Nat.add_mul, one_mul]; omega
    _ ≤ (T + 1) * (powBound + (posMax + 1) * (C_ws * (Smax + 1)) +
          C_ws * inLen + catLen + C_ws) := Nat.mul_le_mul_left _ h3

private theorem mkFiniteSum {α β : Type*} (_ : Finite α) (_ : Finite β) : Finite (α ⊕ β) :=
  inferInstance

/-- Wrap `mInit`, `mCont`, and `mBody` into `catSeq mInit (catSeq mCont (catWhileNonBlank C mBody))`
with opaque state types so the kernel never unfolds nested sum types inside `compile_core`. -/
private theorem compile_core_wrap {σ : Type} {encS : σ ↪ List Bool}
    {K : ℕ} {SInit SCont SBody : Type*}
    {M : CatalyticOracleQueryMachine σ} {A : Set (List Bool)}
    {input : List Bool} {catLen : ℕ} {τ : Fin catLen → Bool}
    {V C : Fin K} {T Smax posMax baseS C_ws D_exp cI initLen tI tC0 tRound : ℕ}
    {mInit : CatalyticOracleTM K SInit} {mCont : CatalyticOracleTM K SCont}
    {mBody : CatalyticOracleTM K SBody}
    (hhaltT : M.halted (M.run A input τ T).state = true)
    (hpreT : ∀ j < T, M.halted (M.run A input τ j).state = false)
    (htI : tI ≤ cI * (input.length + 1) + initLen + 2)
    (hinitB : cI + initLen ≤ baseS)
    (htC0 : tC0 ≤ 2 ^ (D_exp * (Smax + 1) / 4) + baseS * (Smax + 1) + 10)
    (hRound : tRound = 6 * 2 ^ (D_exp * (Smax + 1) / 4) +
      (posMax + 1) * (2 * (baseS * (Smax + 1)) + 16) +
      input.length + catLen + 20 * (baseS * (Smax + 1)) + 160)
    (hpow_ge : 8 * 2 ^ (D_exp * (Smax + 1) / 4) ≤ 2 ^ (D_exp * (Smax + 1)))
    (hbase_ge : 40 ≤ baseS)
    (hCws : 40 * baseS ≤ C_ws)
    (hK_Cws : K * (40 * (baseS * (Smax + 1))) = C_ws * (Smax + 1))
    (hI' : CatConfined A mInit
      ⟨⟨wordsCfg input (some mInit.q₀) (fun _ => []) [], τ, 0⟩, []⟩
      ⟨⟨wordsCfg input none (Function.update (fun _ => []) V (encS M.init)) [], τ, 0⟩, []⟩
      tI (10 * (baseS * (Smax + 1))))
    (hC0 : CatConfined A mCont
      ⟨⟨wordsCfg input (some mCont.q₀) (Function.update (fun _ => []) V (encS M.init)) [],
        τ, 0⟩, []⟩
      ⟨⟨wordsCfg input none
          (Function.update (Function.update (fun _ => []) V (encS M.init)) C
            (flagWord (!M.halted M.init))) [], τ, 0⟩, []⟩
      tC0 (10 * (baseS * (Smax + 1))))
    (hStep : ∀ j < T,
      let cj := M.run A input τ j
      let cnext := M.run A input τ (j + 1)
      ∃ t ≤ tRound,
        CatConfined A mBody
          ⟨⟨wordsCfg input (some mBody.q₀)
              (Function.update (Function.update (fun _ => []) V (encS cj.state)) C [true])
              cj.output, cj.catTape, 0⟩, cj.queryBuf⟩
          ⟨⟨wordsCfg input none
              (Function.update (Function.update (fun _ => []) V (encS cnext.state)) C
                (flagWord (!M.halted cnext.state)))
              cnext.output, cnext.catTape, 0⟩, cnext.queryBuf⟩
          t (10 * (baseS * (Smax + 1)))) :
    let mAll := catSeq mInit (catSeq mCont (catWhileNonBlank C mBody))
    ∃ steps ≤ (T + 1) * (2 ^ (D_exp * (Smax + 1)) +
        (posMax + 1) * (C_ws * (Smax + 1)) + C_ws * input.length + catLen + C_ws),
      let fin := M.run A input τ T
      (mAll.run A input τ steps).base.tapes.state = none ∧
      (mAll.run A input τ steps).base.tapes.output = fin.output ∧
      (mAll.run A input τ steps).base.catTape = fin.catTape ∧
      mAll.workSpace A (mAll.initCfg input τ) steps ≤ C_ws * (Smax + 1) := by
  intro mAll
  set Rwin := 10 * (baseS * (Smax + 1))
  let mLoop := catWhileNonBlank C mBody
  let loopCfg (m : ℕ) : CatalyticOracleCfg K SBody input catLen :=
    let cm := M.run A input τ m
    ⟨⟨wordsCfg input (some mBody.q₀)
        (Function.update (Function.update (fun _ => []) V (encS cm.state)) C
          (flagWord (!M.halted cm.state))) cm.output, cm.catTape, 0⟩, cm.queryBuf⟩
  obtain ⟨tL, htL, hL⟩ := catConfined_catWhileNonBlank C mBody loopCfg T tRound Rwin
    (fun _ _ => rfl) (fun _ => by simp [loopCfg, wordsCfg])
    (fun m hm => by simp [loopCfg, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero, hpreT m hm,
      flagWord])
    (by simp [loopCfg, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero, hhaltT, flagWord])
    (fun m hm => by
      obtain ⟨tm, htm, hc⟩ := hStep m hm
      refine ⟨tm, htm, ?_⟩
      simpa [loopCfg, hpreT m hm, flagWord, CatalyticOracleCfg.mapState_eq,
        CatalyticCfg.mapState_eq,
        Cfg.mapState, wordsCfg] using hc)
  change CatConfined A mLoop
    ⟨⟨wordsCfg input (some mLoop.q₀)
        (Function.update (Function.update (fun _ => []) V (encS M.init)) C
          (flagWord (!M.halted M.init))) [], τ, 0⟩, []⟩
    ⟨⟨wordsCfg input none
        (Function.update (Function.update (fun _ => []) V (encS (M.run A input τ T).state)) C
          (flagWord (!M.halted (M.run A input τ T).state)))
        (M.run A input τ T).output, (M.run A input τ T).catTape, 0⟩,
      (M.run A input τ T).queryBuf⟩ tL Rwin at hL
  obtain ⟨tCL, htCL, hCL⟩ := catConfined_catSeq hC0 rfl hL
  rw [max_self] at hCL
  change CatConfined A (catSeq mCont mLoop)
    ⟨⟨wordsCfg input (some (catSeq mCont mLoop).q₀)
        (Function.update (fun _ => []) V (encS M.init)) [], τ, 0⟩, []⟩
    ⟨⟨wordsCfg input none
        (Function.update (Function.update (fun _ => []) V (encS (M.run A input τ T).state)) C
          (flagWord (!M.halted (M.run A input τ T).state)))
        (M.run A input τ T).output, (M.run A input τ T).catTape, 0⟩,
      (M.run A input τ T).queryBuf⟩ tCL Rwin at hCL
  obtain ⟨tTot, htTot, hTot⟩ := catConfined_catSeq hI' rfl hCL
  rw [max_self] at hTot
  change CatConfined A mAll
    ⟨⟨wordsCfg input (some mAll.q₀) (fun _ => []) [], τ, 0⟩, []⟩
    ⟨⟨wordsCfg input none
        (Function.update (Function.update (fun _ => []) V (encS (M.run A input τ T).state)) C
          (flagWord (!M.halted (M.run A input τ T).state)))
        (M.run A input τ T).output, (M.run A input τ T).catTape, 0⟩,
      (M.run A input τ T).queryBuf⟩ tTot Rwin at hTot
  have hinit_eq : (⟨⟨wordsCfg input (some mAll.q₀) (fun _ => []) [], τ, 0⟩, []⟩ :
      CatalyticOracleCfg K _ input catLen) = mAll.initCfg input τ :=
    CatalyticOracleCfg.ext
      (CatalyticCfg.ext (Cfg.init_eq_wordsCfg (k := K) mAll.q₀ input).symm rfl rfl) rfl
  rw [hinit_eq] at hTot
  refine ⟨tTot, ?_, ?_, ?_, ?_, ?_⟩
  · exact compile_time_arith (tI := tI) (tC0 := tC0) (tRound := tRound)
      (by omega) htI htC0 hRound hpow_ge hbase_ge hinitB hCws
  · change (mAll.runFrom A (mAll.initCfg input τ) tTot).base.tapes.state = none
    rw [hTot.reaches]; rfl
  · change (mAll.runFrom A (mAll.initCfg input τ) tTot).base.tapes.output =
        (M.run A input τ T).output
    rw [hTot.reaches]; rfl
  · change (mAll.runFrom A (mAll.initCfg input τ) tTot).base.catTape =
        (M.run A input τ T).catTape
    rw [hTot.reaches]
  · exact hTot.workSpace_le.trans (by
      have hB1 : 1 ≤ baseS * (Smax + 1) := Nat.mul_pos (by omega) (Nat.succ_pos Smax)
      have hws1 : 2 * Rwin + 1 ≤ 40 * (baseS * (Smax + 1)) := by dsimp [Rwin]; omega
      exact (Nat.mul_le_mul_left K hws1).trans hK_Cws.le)

/-- **Core Compilation Theorem**: Given a `CatalyticOracleQueryMachine σ` whose `action`, `next`,
and `halted` are computable in space linear in the encoded state (`ComputableInSpace`), there
exists a single native `CatalyticOracleTM` (which is `IsOracleFree` whenever `allowOracle = false`)
simulating `M` with workspace `O(S_max + 1)` (independent of `T`) and running time
`≤ (T + 1) * (2^(D*(Smax+1)) + (posMax+1)*(C*(Smax+1)) + C*input.length + catLen + C)`. -/
theorem compile_core {σ : Type} {encS : σ ↪ List Bool}
    (M : CatalyticOracleQueryMachine σ) (allowOracle : Bool)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length) :
    ∃ (K : ℕ) (State : Type) (_ : Finite State) (TM : CatalyticOracleTM K State) (C D : ℕ),
      (allowOracle = false → TM.IsOracleFree) ∧
      ∀ (A : Set (List Bool)) (input : List Bool) (catLen : ℕ) (τ : Fin catLen → Bool)
        (T Smax posMax : ℕ),
        (allowOracle = true ∨ ∀ j < T, (M.action (M.run A input τ j).state).IsOracleFree) →
        M.halted (M.run A input τ T).state = true →
        (∀ j < T, M.halted (M.run A input τ j).state = false) →
        (∀ j ≤ T, (encS (M.run A input τ j).state).length ≤ Smax) →
        (∀ j < T, (M.action (M.run A input τ j).state).scanPos ≤ posMax) →
        ∃ steps ≤ (T + 1) * (2 ^ (D * (Smax + 1)) +
            (posMax + 1) * (C * (Smax + 1)) + C * input.length + catLen + C),
          let fin := M.run A input τ T
          (TM.run A input τ steps).base.tapes.state = none ∧
          (TM.run A input τ steps).base.tapes.output = fin.output ∧
          (TM.run A input τ steps).base.catTape = fin.catTape ∧
          TM.workSpace A (TM.initCfg input τ) steps ≤ C * (Smax + 1) := by
  classical
  obtain ⟨cI, ⟨kI, SI, hFI, tmI, htmI⟩, -⟩ :=
    Internal.NormalForm.inO (ComputableInO.constZero (encIn := encBits) (encMid := encS) M.init)
  have hNext0 : ComputableInSpace (fun s : σ => M.next (s, none)) encS encS
      fun s => (encS s).length :=
    ComputableInSpace.budget_comp_linear hnext
      (ComputableInSpace.budget_prod (ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl))
        (ComputableInSpace.budget_const none))
  have hNextF : ComputableInSpace (fun s : σ => M.next (s, some false)) encS encS
      fun s => (encS s).length :=
    ComputableInSpace.budget_comp_linear hnext
      (ComputableInSpace.budget_prod (ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl))
        (ComputableInSpace.budget_const (some false)))
  have hNextT : ComputableInSpace (fun s : σ => M.next (s, some true)) encS encS
      fun s => (encS s).length :=
    ComputableInSpace.budget_comp_linear hnext
      (ComputableInSpace.budget_prod (ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl))
        (ComputableInSpace.budget_const (some true)))
  have hContS : ComputableInSpace (fun s : σ => flagWord (!M.halted s)) encS encBits
      fun s => (encS s).length :=
    ComputableInSpace.budget_finite (encC := encBits) (fun b : Bool => flagWord (!b)) hhalted
  obtain ⟨_, cA, ⟨kA, SA, hFA, tmA, htmA⟩, hlenA⟩ := Internal.NormalForm.space hact
  obtain ⟨_, cN0, ⟨kN0, SN0, hFN0, tmN0, htmN0⟩, -⟩ := Internal.NormalForm.space hNext0
  obtain ⟨_, cNF, ⟨kNF, SNF, hFNF, tmNF, htmNF⟩, -⟩ := Internal.NormalForm.space hNextF
  obtain ⟨_, cNT, ⟨kNT, SNT, hFNT, tmNT, htmNT⟩, -⟩ := Internal.NormalForm.space hNextT
  obtain ⟨_, cC, ⟨kC, SC, hFC, tmC, htmC⟩, -⟩ := Internal.NormalForm.space hContS
  let _ : Finite SI := hFI; let _ : Finite SA := hFA; let _ : Finite SN0 := hFN0
  let _ : Finite SNF := hFNF; let _ : Finite SNT := hFNT; let _ : Finite SC := hFC
  let M_scr := kI + kA + kN0 + kNF + kNT + kC + 8
  let K := M_scr + 6
  let V : Fin K := ⟨M_scr, by omega⟩
  let N : Fin K := ⟨M_scr + 1, by omega⟩
  let OP : Fin K := ⟨M_scr + 2, by omega⟩
  let R : Fin K := ⟨M_scr + 3, by omega⟩
  let C : Fin K := ⟨M_scr + 4, by omega⟩
  let F : Fin K := ⟨M_scr + 5, by omega⟩
  have hne : V ≠ N ∧ V ≠ OP ∧ V ≠ R ∧ V ≠ C ∧ V ≠ F ∧ N ≠ F ∧ OP ≠ R ∧ N ≠ R ∧ N ≠ C := by
    simp [V, N, OP, R, C, F, Fin.ext_iff]
  let embLow : Fin (M_scr + 2) ↪ Fin K := Fin.castLEEmb (by omega)
  let V_low : Fin (M_scr + 2) := ⟨M_scr, by omega⟩
  let N_low : Fin (M_scr + 2) := ⟨M_scr + 1, by omega⟩
  have hVN_low : V_low ≠ N_low := by simp [V_low, N_low, Fin.ext_iff]
  obtain ⟨eI, heI⟩ := Fin.exists_embedding_eq (K := K) (by omega) (Fin.last kI) V
  obtain ⟨eA, heA_in, heA_out⟩ := Fin.exists_embedding_eq₂ (m := kA + 1 + 2) (K := K) (by omega)
    (i := Fin.natAdd (kA + 1) 0) (o := (Fin.last kA).castAdd 2) (by simp [Fin.ext_iff])
    (a := V) (b := OP) hne.2.1
  obtain ⟨eN0_l, heN0_in_l, heN0_out_l⟩ := Fin.exists_embedding_eq₂ (m := kN0 + 1 + 2)
    (K := M_scr + 2) (by omega) (i := Fin.natAdd (kN0 + 1) 0) (o := (Fin.last kN0).castAdd 2)
    (by simp [Fin.ext_iff]) (a := V_low) (b := N_low) hVN_low
  obtain ⟨eNF_l, heNF_in_l, heNF_out_l⟩ := Fin.exists_embedding_eq₂ (m := kNF + 1 + 2)
    (K := M_scr + 2) (by omega) (i := Fin.natAdd (kNF + 1) 0) (o := (Fin.last kNF).castAdd 2)
    (by simp [Fin.ext_iff]) (a := V_low) (b := N_low) hVN_low
  obtain ⟨eNT_l, heNT_in_l, heNT_out_l⟩ := Fin.exists_embedding_eq₂ (m := kNT + 1 + 2)
    (K := M_scr + 2) (by omega) (i := Fin.natAdd (kNT + 1) 0) (o := (Fin.last kNT).castAdd 2)
    (by simp [Fin.ext_iff]) (a := V_low) (b := N_low) hVN_low
  let eN0 : Fin (kN0 + 1 + 2) ↪ Fin K := eN0_l.trans embLow
  let eNF : Fin (kNF + 1 + 2) ↪ Fin K := eNF_l.trans embLow
  let eNT : Fin (kNT + 1 + 2) ↪ Fin K := eNT_l.trans embLow
  have heN0_in : eN0 (Fin.natAdd (kN0 + 1) 0) = V := by
    ext; simp [eN0, heN0_in_l, embLow, V_low, V]
  have heN0_out : eN0 ((Fin.last kN0).castAdd 2) = N := by
    ext; simp [eN0, heN0_out_l, embLow, N_low, N]
  have heNF_in : eNF (Fin.natAdd (kNF + 1) 0) = V := by
    ext; simp [eNF, heNF_in_l, embLow, V_low, V]
  have heNF_out : eNF ((Fin.last kNF).castAdd 2) = N := by
    ext; simp [eNF, heNF_out_l, embLow, N_low, N]
  have heNT_in : eNT (Fin.natAdd (kNT + 1) 0) = V := by
    ext; simp [eNT, heNT_in_l, embLow, V_low, V]
  have heNT_out : eNT ((Fin.last kNT).castAdd 2) = N := by
    ext; simp [eNT, heNT_out_l, embLow, N_low, N]
  have hR_not_N0 : R ∉ Set.range eN0 := by
    rintro ⟨j, hj⟩; have h1 : (eN0_l j).val = M_scr + 3 := congrArg Fin.val hj
    have h2 := (eN0_l j).isLt; omega
  have hR_not_NF : R ∉ Set.range eNF := by
    rintro ⟨j, hj⟩; have h1 : (eNF_l j).val = M_scr + 3 := congrArg Fin.val hj
    have h2 := (eNF_l j).isLt; omega
  have hR_not_NT : R ∉ Set.range eNT := by
    rintro ⟨j, hj⟩; have h1 : (eNT_l j).val = M_scr + 3 := congrArg Fin.val hj
    have h2 := (eNT_l j).isLt; omega
  obtain ⟨eC, heC_in, heC_out⟩ := Fin.exists_embedding_eq₂ (m := kC + 1 + 2) (K := K) (by omega)
    (i := Fin.natAdd (kC + 1) 0) (o := (Fin.last kC).castAdd 2) (by simp [Fin.ext_iff])
    (a := V) (b := C) hne.2.2.2.1
  let eExec : Fin 2 ↪ Fin K :=
    ⟨![OP, R], fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        simp_all [hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.1.symm]⟩
  let eCopy : Fin (0 + 1 + 2) ↪ Fin K :=
    ⟨![V, N, F], fun a b hab => by
      fin_cases a <;> fin_cases b <;>
        simp_all [hne.1, hne.1.symm, hne.2.2.2.2.1, hne.2.2.2.2.1.symm,
          hne.2.2.2.2.2.1, hne.2.2.2.2.2.1.symm]⟩
  let mInit := liftMultiTapeTM (tmI.outputToWord.extendTapes eI)
  let mCont := liftMultiTapeTM ((tmC.onWords true).extendTapes eC)
  let mClearC := liftMultiTapeTM ((clearWork Bool).extendTapes (tapeEmb C))
  let mAct := liftMultiTapeTM ((tmA.onWords true).extendTapes eA)
  let mExec := catExtendTapes (execCatOpTM allowOracle) eExec
  let mNext0 := liftMultiTapeTM ((tmN0.onWords true).extendTapes eN0)
  let mNextF := liftMultiTapeTM ((tmNF.onWords true).extendTapes eNF)
  let mNextT := liftMultiTapeTM ((tmNT.onWords true).extendTapes eNT)
  let mBranch := catBranchWork R mNext0 mNextF mNextT
  let mClearR := liftMultiTapeTM ((clearWork Bool).extendTapes (tapeEmb R))
  let mClearV := liftMultiTapeTM ((clearWork Bool).extendTapes (tapeEmb V))
  let mCopy := liftMultiTapeTM (copyWord eCopy true)
  let mClearN := liftMultiTapeTM ((clearWork Bool).extendTapes (tapeEmb N))
  let mBody := catSeq mClearC (catSeq mAct (catSeq mExec (catSeq mBranch
    (catSeq mClearR (catSeq mClearV (catSeq mCopy (catSeq mClearN mCont)))))))
  let mLoop := catWhileNonBlank C mBody
  let mAll := catSeq mInit (catSeq mCont mLoop)
  let baseS := cI + cA + cN0 + cNF + cNT + cC + K + (encS M.init).length + 40
  let C_ws := 40 * K * baseS
  let D_exp := 20 * (8 + 2 * (Nat.card (Option SI) + Nat.card (Option SA) +
    Nat.card (Option SN0) + Nat.card (Option SNF) + Nat.card (Option SNT) +
    Nat.card (Option SC)) + 200 * K) * baseS
  have hfree_all : allowOracle = false → mAll.IsOracleFree := by
    intro h0; subst h0
    exact isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
      (isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
        (isOracleFree_catWhileNonBlank C
          (isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
            (isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
              (isOracleFree_catSeq (isOracleFree_catExtendTapes isOracleFree_execCatOpTM_false _)
                (isOracleFree_catSeq
                  (isOracleFree_catBranchWork R (isOracleFree_liftMultiTapeTM _)
                    (isOracleFree_liftMultiTapeTM _) (isOracleFree_liftMultiTapeTM _))
                  (isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
                    (isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
                      (isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
                        (isOracleFree_catSeq (isOracleFree_liftMultiTapeTM _)
                          (isOracleFree_liftMultiTapeTM _)))))))))))
  have hFinInit : Finite (SI ⊕ RewindWorkState) := mkFiniteSum hFI inferInstance
  have hFinCont : Finite (MarkWorkState ⊕ (SC ⊕ RewindWorkState) ⊕ MarkWorkState) :=
    mkFiniteSum inferInstance (mkFiniteSum (mkFiniteSum hFC inferInstance) inferInstance)
  have hFinClr : Finite (Unit ⊕ RewindWorkState) := mkFiniteSum inferInstance inferInstance
  have hFinAct : Finite (MarkWorkState ⊕ (SA ⊕ RewindWorkState) ⊕ MarkWorkState) :=
    mkFiniteSum inferInstance (mkFiniteSum (mkFiniteSum hFA inferInstance) inferInstance)
  have hFinN0 : Finite (MarkWorkState ⊕ (SN0 ⊕ RewindWorkState) ⊕ MarkWorkState) :=
    mkFiniteSum inferInstance (mkFiniteSum (mkFiniteSum hFN0 inferInstance) inferInstance)
  have hFinNF : Finite (MarkWorkState ⊕ (SNF ⊕ RewindWorkState) ⊕ MarkWorkState) :=
    mkFiniteSum inferInstance (mkFiniteSum (mkFiniteSum hFNF inferInstance) inferInstance)
  have hFinNT : Finite (MarkWorkState ⊕ (SNT ⊕ RewindWorkState) ⊕ MarkWorkState) :=
    mkFiniteSum inferInstance (mkFiniteSum (mkFiniteSum hFNT inferInstance) inferInstance)
  have hFinBr := mkFiniteSum (inferInstance : Finite Unit)
    (mkFiniteSum hFinN0 (mkFiniteSum hFinNF hFinNT))
  have hFinCopy : Finite (MarkWorkState ⊕ ((Unit ⊕ RewindState) ⊕ RewindWorkState) ⊕
      MarkWorkState) :=
    mkFiniteSum inferInstance (mkFiniteSum (mkFiniteSum (mkFiniteSum inferInstance inferInstance)
      inferInstance) inferInstance)
  have hFinBody := mkFiniteSum hFinClr (mkFiniteSum hFinAct (mkFiniteSum
    (inferInstance : Finite ExecState) (mkFiniteSum hFinBr (mkFiniteSum hFinClr
      (mkFiniteSum hFinClr (mkFiniteSum hFinCopy (mkFiniteSum hFinClr hFinCont)))))))
  have hFinAll := mkFiniteSum hFinInit (mkFiniteSum hFinCont
    (mkFiniteSum (inferInstance : Finite Unit) hFinBody))
  refine ⟨K, _, hFinAll, mAll, C_ws, D_exp, hfree_all, ?_⟩
  intro A input catLen τ T Smax posMax hallow_run hhaltT hpreT hSmax hposMax
  let Rwin := 10 * (baseS * (Smax + 1))
  let Tsub := 2 ^ (D_exp * (Smax + 1) / 4)
  have hbase_ge : 40 ≤ baseS := by dsimp [baseS]; omega
  have hK_le_base : K + 40 ≤ baseS := by dsimp [baseS]; omega
  have hbase_mul : baseS ≤ baseS * (Smax + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos Smax)
  have hSmax_mul : Smax ≤ baseS * (Smax + 1) :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < baseS)).trans' (Nat.le_succ Smax)
  have h1_mul : 1 ≤ baseS * (Smax + 1) := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have hTsub_ge : ∀ (k' : ℕ) (St' : Type) (_ : Finite St') (c' wlen : ℕ),
      k' ≤ K → Nat.card (Option St') ≤ Nat.card (Option SI) + Nat.card (Option SA) +
        Nat.card (Option SN0) + Nat.card (Option SNF) + Nat.card (Option SNT) +
        Nat.card (Option SC) →
      c' ≤ baseS → wlen ≤ Smax →
      2 ^ (2 * MultiTapeNTM.coreLengthBound k' St' wlen (c' * (wlen + 1)) + 1) ≤
        2 ^ (D_exp * (Smax + 1) / 4) := by
    intro k' St' _ c' wlen hk' hcard hc' hwlen
    apply Nat.pow_le_pow_right (by norm_num)
    unfold MultiTapeNTM.coreLengthBound
    have hlog : Nat.log2 wlen ≤ wlen := Nat.log2_le_self wlen
    set Ac := 8 + 2 * (Nat.card (Option SI) + Nat.card (Option SA) + Nat.card (Option SN0) +
      Nat.card (Option SNF) + Nat.card (Option SNT) + Nat.card (Option SC)) + 200 * K
    have h1 : 8 + 2 * Nat.card (Option St') + 200 * k' ≤ Ac := by omega
    have hc_mul : c' * (wlen + 1) ≤ baseS * (Smax + 1) :=
      Nat.mul_le_mul hc' (Nat.add_le_add_right hwlen 1)
    have h1_mul : wlen + 1 ≤ baseS * (Smax + 1) :=
      Nat.le_mul_of_pos_left _ (by dsimp [baseS]; omega) |>.trans' (by omega)
    have h2 : Nat.log2 wlen + c' * (wlen + 1) + 1 ≤ 2 * (baseS * (Smax + 1)) := by omega
    have h3 : (8 + 2 * Nat.card (Option St') + 200 * k') *
        (Nat.log2 wlen + c' * (wlen + 1) + 1) ≤ Ac * (2 * (baseS * (Smax + 1))) :=
      Nat.mul_le_mul h1 h2
    have hpos_prod : 1 ≤ Ac * baseS * (Smax + 1) := by
      have hAc1 : 1 ≤ Ac := by omega
      have hb1 : 1 ≤ baseS := by dsimp [baseS]; omega
      exact Nat.mul_pos (Nat.mul_pos hAc1 hb1) (Nat.succ_pos Smax)
    have hD_eq : D_exp * (Smax + 1) / 4 = 5 * (Ac * baseS * (Smax + 1)) := by
      have : D_exp * (Smax + 1) = 4 * (5 * (Ac * baseS * (Smax + 1))) := by
        dsimp only [D_exp]; ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [hD_eq]
    have hring : Ac * (2 * (baseS * (Smax + 1))) = 2 * (Ac * baseS * (Smax + 1)) := by ring
    omega
  have hOnWordsPres : ∀ {k' : ℕ} {St' : Type} [Finite St'] {tm' : MultiTapeTM k' Bool St'}
      {e' : Fin (k' + 1 + 2) ↪ Fin K} {O U : Fin K}
      {c' : ℕ} (hk' : k' ≤ K)
      (hcard : Nat.card (Option St') ≤ Nat.card (Option SI) + Nat.card (Option SA) +
        Nat.card (Option SN0) + Nat.card (Option SNF) + Nat.card (Option SNT) +
        Nat.card (Option SC))
      (hc' : c' ≤ baseS)
      (hin : e' (Fin.natAdd (k' + 1) 0) = V) (hout : e' ((Fin.last k').castAdd 2) = O)
      (hU : U ∉ Set.range e')
      {w y u : List Bool} {t0 : ℕ}
      (htidy : tm'.ComputesTidilyInTimeAndSpace w y t0 (c' * (w.length + 1)))
      (hw : w.length ≤ Smax) (hy : y.length ≤ baseS * (Smax + 1))
      (τc : Fin catLen → Bool) (qbc outc : List Bool),
      ∃ t ≤ Tsub + baseS * (Smax + 1) + 10,
        CatConfined A (liftMultiTapeTM ((tm'.onWords true).extendTapes e'))
          ⟨⟨wordsCfg input (some ((tm'.onWords true).extendTapes e').q₀)
              (Function.update (Function.update (fun _ => []) V w) U u) outc, τc, 0⟩, qbc⟩
          ⟨⟨wordsCfg input none
              (Function.update (Function.update (Function.update (fun _ => []) V w) U u) O y)
              outc, τc, 0⟩, qbc⟩
          t Rwin := by
    intro k' St' _ tm' e' O U c' hk' hcard hc' hin hout hU w y u t0 htidy hw hy τc qbc outc
    have htidy' := tidy_time_le_two_pow htidy
    have hbase := (htidy'.onWords true).extendTapes e'
    have hP : (fun l => Function.update (Function.update (fun _ => []) V w) U u (e' l)) =
        Function.update (fun _ => []) (Fin.natAdd (k' + 1) 0) w := by
      funext l
      have hneU : e' l ≠ U := fun h => hU ⟨l, h⟩
      rw [Function.update_of_ne hneU]
      by_cases hl : l = Fin.natAdd (k' + 1) 0
      · subst hl; simp [hin]
      · have hneV : e' l ≠ V := fun h => hl (e'.injective (h.trans hin.symm))
        simp [hl, hneV]
    obtain ⟨ws', em, ⟨⟨hproj, rfl⟩, hout_pres⟩, steps, hsteps, hconf⟩ :=
      catConfined_of_transformsTapes hbase A input
        (Function.update (Function.update (fun _ => []) V w) U u) outc hP τc 0 qbc
    have hws'_eq : ws' =
        Function.update (Function.update (Function.update (fun _ => []) V w) U u) O y := by
      funext l
      by_cases hl : l ∈ Set.range e'
      · obtain ⟨j, rfl⟩ := hl
        have hj := congrFun hproj j
        by_cases hjo : j = (Fin.last k').castAdd 2
        · subst hjo; simpa [hout] using hj
        · have hneO : e' j ≠ O := fun h => hjo (e'.injective (h.trans hout.symm))
          rw [Function.update_of_ne hneO]; simpa [hjo] using hj
      · have hneO : l ≠ O := fun h => hl ⟨(Fin.last k').castAdd 2, hout.trans h.symm⟩
        rw [hout_pres l hl, Function.update_of_ne hneO]
    rw [hws'_eq, List.append_nil] at hconf
    have ht_le := hTsub_ge k' St' inferInstance c' w.length hk' hcard hc' hw
    refine ⟨steps, by dsimp [Tsub] at *; omega, ?_⟩
    have hc_mul : c' * (w.length + 1) ≤ baseS * (Smax + 1) :=
      Nat.mul_le_mul hc' (Nat.add_le_add_right hw 1)
    have hbase_le : K + 18 ≤ baseS := by dsimp [baseS]; omega
    have hbase_mul : baseS ≤ baseS * (Smax + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos Smax)
    have hSmax_mul : Smax ≤ baseS * (Smax + 1) :=
      (Nat.le_mul_of_pos_left _ (by dsimp [baseS]; omega)).trans' (Nat.le_succ Smax)
    exact hconf.mono (r' := Rwin) (by dsimp [Rwin]; omega)
  have hOnWords : ∀ {k' : ℕ} {St' : Type} [Finite St'] {tm' : MultiTapeTM k' Bool St'}
      {e' : Fin (k' + 1 + 2) ↪ Fin K} {O : Fin K}
      {c' : ℕ} (hk' : k' ≤ K)
      (hcard : Nat.card (Option St') ≤ Nat.card (Option SI) + Nat.card (Option SA) +
        Nat.card (Option SN0) + Nat.card (Option SNF) + Nat.card (Option SNT) +
        Nat.card (Option SC))
      (hc' : c' ≤ baseS)
      (hin : e' (Fin.natAdd (k' + 1) 0) = V) (hout : e' ((Fin.last k').castAdd 2) = O)
      {w y : List Bool} {t0 : ℕ}
      (htidy : tm'.ComputesTidilyInTimeAndSpace w y t0 (c' * (w.length + 1)))
      (hw : w.length ≤ Smax) (hy : y.length ≤ baseS * (Smax + 1))
      (τc : Fin catLen → Bool) (qbc outc : List Bool),
      ∃ t ≤ Tsub + baseS * (Smax + 1) + 10,
        CatConfined A (liftMultiTapeTM ((tm'.onWords true).extendTapes e'))
          ⟨⟨wordsCfg input (some ((tm'.onWords true).extendTapes e').q₀)
              (Function.update (fun _ => []) V w) outc, τc, 0⟩, qbc⟩
          ⟨⟨wordsCfg input none
              (Function.update (Function.update (fun _ => []) V w) O y) outc, τc, 0⟩, qbc⟩
          t Rwin := by
    intro k' St' _ tm' e' O c' hk' hcard hc' hin hout w y t0 htidy hw hy τc qbc outc
    have htidy' := tidy_time_le_two_pow htidy
    have htr := htidy'.onWords_extendTapes true hin hout
    obtain ⟨ws', em, ⟨rfl, rfl⟩, steps, hsteps, hconf⟩ :=
      catConfined_of_transformsTapes htr A input (Function.update (fun _ => []) V w) outc rfl
        τc 0 qbc
    have ht_le := hTsub_ge k' St' inferInstance c' w.length hk' hcard hc' hw
    refine ⟨steps, by dsimp [Tsub] at *; omega, ?_⟩
    have hc_mul : c' * (w.length + 1) ≤ baseS * (Smax + 1) :=
      Nat.mul_le_mul hc' (Nat.add_le_add_right hw 1)
    have hbase_le : K + 18 ≤ baseS := by dsimp [baseS]; omega
    have hbase_mul : baseS ≤ baseS * (Smax + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos Smax)
    have hSmax_mul : Smax ≤ baseS * (Smax + 1) :=
      (Nat.le_mul_of_pos_left _ (by dsimp [baseS]; omega)).trans' (Nat.le_succ Smax)
    simpa only [List.append_nil] using hconf.mono (r' := Rwin) (by dsimp [Rwin]; omega)
  have hStep : ∀ j < T,
      let cj := M.run A input τ j
      let cnext := M.run A input τ (j + 1)
      ∃ t ≤ 6 * Tsub + (posMax + 1) * (2 * (baseS * (Smax + 1)) + 16) +
          input.length + catLen + 20 * (baseS * (Smax + 1)) + 160,
        CatConfined A mBody
          ⟨⟨wordsCfg input (some mBody.q₀)
              (Function.update (Function.update (fun _ => []) V (encS cj.state)) C [true])
              cj.output, cj.catTape, 0⟩, cj.queryBuf⟩
          ⟨⟨wordsCfg input none
              (Function.update (Function.update (fun _ => []) V (encS cnext.state)) C
                (flagWord (!M.halted cnext.state)))
              cnext.output, cnext.catTape, 0⟩, cnext.queryBuf⟩
          t Rwin := by
    intro j hj
    set cj := M.run A input τ j
    set cnext := M.run A input τ (j + 1)
    have hlive : M.halted cj.state = false := hpreT j hj
    set res := execCatOpSem A input cj.catTape cj.queryBuf cj.output (M.action cj.state)
    have hcnext_eq : cnext = ⟨M.next (cj.state, res.2.2.2), res.1, res.2.1, res.2.2.1⟩ := by
      change M.run A input τ (j + 1) = _
      rw [M.run_succ, step, hlive]; rfl
    have hSj : (encS cj.state).length ≤ Smax := hSmax j (le_of_lt hj)
    have hSnext : (encS cnext.state).length ≤ Smax := hSmax (j + 1) hj
    have hSnext' : (encS (M.next (cj.state, res.2.2.2))).length ≤ baseS * (Smax + 1) := by
      have : M.next (cj.state, res.2.2.2) = cnext.state := by rw [hcnext_eq]
      rw [this]; omega
    have hlen_op : (encCatOp (M.action cj.state)).length ≤ baseS * (Smax + 1) := by
      have h1 := hlenA cj.state
      have hca : cA ≤ baseS := by dsimp [baseS]; omega
      exact h1.trans (Nat.mul_le_mul hca (Nat.add_le_add_right hSj 1))
    obtain ⟨_, _, ⟨rfl, rfl⟩, t1, ht1, h1⟩ := catConfined_of_transformsTapes
      (transformsTapes_clearWork_tapeEmb (k := K) (Symbol := Bool) C [true])
      A input (Function.update (Function.update (fun _ => []) V (encS cj.state)) C [true])
      cj.output (by simp) cj.catTape 0 cj.queryBuf
    have hws1 : Function.update
        (Function.update (Function.update (fun _ => []) V (encS cj.state)) C [true]) C [] =
        Function.update (fun _ => []) V (encS cj.state) := by
      rw [Function.update_idem]; funext l
      by_cases hl : l = C
      · subst hl; simp [hne.2.2.2.1.symm]
      · simp [hl]
    rw [hws1, List.append_nil] at h1
    have h1' := h1.mono (r' := Rwin) (by dsimp [Rwin]; have : [true].length = 1 := rfl; omega)
    obtain ⟨t2, ht2, h2⟩ := hOnWords (k' := kA) (St' := SA) (by omega) (by omega) (by omega)
      heA_in heA_out (htmA cj.state) hSj hlen_op cj.catTape cj.queryBuf cj.output
    have hallow_j : allowOracle = true ∨ (M.action cj.state).IsOracleFree :=
      hallow_run.imp id fun h => h j hj
    obtain ⟨t3, ht3, h3_raw⟩ := execCatOpTM_spec (input := input) (catLen := catLen)
      A allowOracle (M.action cj.state) hallow_j cj.catTape cj.queryBuf cj.output
    let outerTapes : Fin K → ℤ → Option Bool := fun l =>
      tapeOfList (Function.update (fun _ => []) V (encS cj.state) l)
    have h3_emb := catConfined_catExtendTapes (e := eExec) (outerTapes := outerTapes)
      (outerPos := fun _ => 0) (h3_raw.mono (r' := Rwin) (by dsimp [Rwin]; omega))
      (fun _ _ => Nat.zero_le _)
    have heExec0 : eExec 0 = OP := rfl
    have heExec1 : eExec 1 = R := rfl
    have h3_head : catEmbedCfg eExec outerTapes (fun _ => 0)
        ⟨⟨wordsCfg input (some (execCatOpTM allowOracle).q₀) ![encCatOp (M.action cj.state), []]
            cj.output, cj.catTape, 0⟩, cj.queryBuf⟩ =
        ⟨⟨wordsCfg input (some mExec.q₀)
            (Function.update (Function.update (fun _ => []) V (encS cj.state)) OP
              (encCatOp (M.action cj.state))) cj.output, cj.catTape, 0⟩, cj.queryBuf⟩ := by
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext l
        dsimp only [catEmbedCfg_eq, wordsCfg]
        by_cases hl : ∃ i : Fin 2, eExec i = l
        · obtain ⟨i, rfl⟩ := hl
          have hex : ∃ i' : Fin 2, eExec i' = eExec i := ⟨i, rfl⟩
          have hch : hex.choose = i := eExec.injective hex.choose_spec
          simp only [hex, ↓reduceDIte, hch]
          fin_cases i
          · simp [heExec0]
          · simp [heExec1, hne.2.2.2.2.2.2.1.symm, hne.2.2.1.symm]
        · have hneOP : l ≠ OP := fun h => hl ⟨0, h.symm⟩
          simp only [hl, ↓reduceDIte, outerTapes, Function.update_of_ne hneOP]
      · funext l
        dsimp only [catEmbedCfg_eq, wordsCfg]
        by_cases hl : ∃ i : Fin 2, eExec i = l <;> simp [hl]
    have h3_last : catEmbedCfg eExec outerTapes (fun _ => 0)
        ⟨⟨wordsCfg input (none : Option ExecState) ![[], res.2.2.2.toList] res.2.2.1,
            res.1, 0⟩, res.2.1⟩ =
        ⟨⟨wordsCfg input (none : Option ExecState)
            (Function.update (Function.update (fun _ => []) V (encS cj.state)) R res.2.2.2.toList)
            res.2.2.1, res.1, 0⟩, res.2.1⟩ := by
      refine CatalyticOracleCfg.ext (CatalyticCfg.ext (Cfg.ext rfl rfl ?_ ?_ rfl) rfl rfl) rfl
      · funext l
        dsimp only [catEmbedCfg_eq, wordsCfg]
        by_cases hl : ∃ i : Fin 2, eExec i = l
        · obtain ⟨i, rfl⟩ := hl
          have hex : ∃ i' : Fin 2, eExec i' = eExec i := ⟨i, rfl⟩
          have hch : hex.choose = i := eExec.injective hex.choose_spec
          simp only [hex, ↓reduceDIte, hch]
          fin_cases i
          · simp [heExec0, hne.2.2.2.2.2.2.1, hne.2.1.symm]
          · simp [heExec1]
        · have hneR : l ≠ R := fun h => hl ⟨1, h.symm⟩
          simp only [hl, ↓reduceDIte, outerTapes, Function.update_of_ne hneR]
      · funext l
        dsimp only [catEmbedCfg_eq, wordsCfg]
        by_cases hl : ∃ i : Fin 2, eExec i = l <;> simp [hl]
    rw [h3_head, h3_last] at h3_emb
    have h4_ex : ∃ t4 ≤ Tsub + baseS * (Smax + 1) + 11,
        CatConfined A mBranch
          ⟨⟨wordsCfg input (some mBranch.q₀)
              (Function.update (Function.update (fun _ => []) V (encS cj.state)) R
                res.2.2.2.toList) res.2.2.1, res.1, 0⟩, res.2.1⟩
          ⟨⟨wordsCfg input none
              (Function.update (Function.update (Function.update (fun _ => []) V (encS cj.state)) R
                res.2.2.2.toList) N (encS cnext.state)) res.2.2.1, res.1, 0⟩, res.2.1⟩
          t4 Rwin := by
      have hcnext_st : cnext.state = M.next (cj.state, res.2.2.2) := by rw [hcnext_eq]
      rw [hcnext_st]
      cases hrep : res.2.2.2 with
      | none =>
        obtain ⟨t4, ht4, hc4⟩ := hOnWordsPres (k' := kN0) (St' := SN0) (by omega) (by omega)
          (by omega) heN0_in heN0_out hR_not_N0 (u := []) (htmN0 cj.state) hSj
          (by simpa [hrep] using hSnext') res.1 res.2.1 res.2.2.1
        refine ⟨t4 + 1, by omega, ?_⟩
        simpa [mBranch, catBranchWork_q₀, CatalyticOracleCfg.mapState_eq, CatalyticCfg.mapState_eq,
          Cfg.mapState, wordsCfg] using
          catConfined_catBranchWork_none R rfl (by simp [Cfg.workTapeSymbols, wordsCfg,
            tapeOfList_zero]) hc4
      | some b =>
        cases b with
        | false =>
          obtain ⟨t4, ht4, hc4⟩ := hOnWordsPres (k' := kNF) (St' := SNF) (by omega) (by omega)
            (by omega) heNF_in heNF_out hR_not_NF (u := [false]) (htmNF cj.state) hSj
            (by simpa [hrep] using hSnext') res.1 res.2.1 res.2.2.1
          refine ⟨t4 + 1, by omega, ?_⟩
          simpa [mBranch, catBranchWork_q₀, CatalyticOracleCfg.mapState_eq,
            CatalyticCfg.mapState_eq,
            Cfg.mapState, wordsCfg] using
            catConfined_catBranchWork_false R rfl (by simp [Cfg.workTapeSymbols, wordsCfg,
              tapeOfList_zero]) hc4
        | true =>
          obtain ⟨t4, ht4, hc4⟩ := hOnWordsPres (k' := kNT) (St' := SNT) (by omega) (by omega)
            (by omega) heNT_in heNT_out hR_not_NT (u := [true]) (htmNT cj.state) hSj
            (by simpa [hrep] using hSnext') res.1 res.2.1 res.2.2.1
          refine ⟨t4 + 1, by omega, ?_⟩
          simpa [mBranch, catBranchWork_q₀, CatalyticOracleCfg.mapState_eq,
            CatalyticCfg.mapState_eq,
            Cfg.mapState, wordsCfg] using
            catConfined_catBranchWork_true R rfl (by simp [Cfg.workTapeSymbols, wordsCfg,
              tapeOfList_zero]) hc4
    obtain ⟨t4, ht4, h4⟩ := h4_ex
    obtain ⟨_, _, ⟨rfl, rfl⟩, t5, ht5, h5⟩ := catConfined_of_transformsTapes
      (transformsTapes_clearWork_tapeEmb (k := K) (Symbol := Bool) R res.2.2.2.toList)
      A input (Function.update (Function.update (Function.update (fun _ => []) V (encS cj.state)) R
        res.2.2.2.toList) N (encS cnext.state)) res.2.2.1 (by simp [hne.2.2.2.2.2.2.2.1.symm])
      res.1 0 res.2.1
    have hws5 : Function.update (Function.update (Function.update (Function.update (fun _ => [])
        V (encS cj.state)) R res.2.2.2.toList) N (encS cnext.state)) R [] =
        Function.update (Function.update (fun _ => []) V (encS cj.state)) N (encS cnext.state) := by
      funext l
      by_cases hN : l = N
      · subst hN; simp [hne.2.2.2.2.2.2.2.1]
      · by_cases hR : l = R
        · subst hR; simp [hne.2.2.1.symm, hne.2.2.2.2.2.2.2.1.symm]
        · simp [hN, hR]
    rw [hws5, List.append_nil] at h5
    have h5' := h5.mono (r' := Rwin) (by
      have : res.2.2.2.toList.length ≤ 1 := by cases res.2.2.2 <;> simp
      dsimp [Rwin]; omega)
    obtain ⟨_, _, ⟨rfl, rfl⟩, t6, ht6, h6⟩ := catConfined_of_transformsTapes
      (transformsTapes_clearWork_tapeEmb (k := K) (Symbol := Bool) V (encS cj.state))
      A input (Function.update (Function.update (fun _ => []) V (encS cj.state)) N
        (encS cnext.state)) res.2.2.1 (by simp [hne.1]) res.1 0 res.2.1
    have hws6 : Function.update (Function.update (Function.update (fun _ => []) V (encS cj.state))
        N (encS cnext.state)) V [] = Function.update (fun _ => []) N (encS cnext.state) := by
      funext l
      by_cases hN : l = N
      · subst hN; simp [hne.1.symm]
      · by_cases hV : l = V
        · subst hV; simp [hN]
        · simp [hN, hV]
    rw [hws6, List.append_nil] at h6
    have h6' := h6.mono (r' := Rwin) (by dsimp [Rwin]; omega)
    have heCopy0 : eCopy 0 = V := rfl
    have heCopy1 : eCopy 1 = N := rfl
    have heCopy2 : eCopy 2 = F := rfl
    obtain ⟨_, _, ⟨rfl, rfl⟩, t7, ht7, h7⟩ := catConfined_of_transformsTapes
      (transformsTapes_copyWord eCopy true (encS cnext.state))
      A input (Function.update (fun _ => []) N (encS cnext.state)) res.2.2.1
      (by simp [heCopy0, heCopy1, heCopy2, hne.1, hne.2.2.2.2.2.1.symm]) res.1 0 res.2.1
    simp only [heCopy0, List.append_nil] at h7
    have h7' := h7.mono (r' := Rwin) (by dsimp [Rwin]; omega)
    obtain ⟨_, _, ⟨rfl, rfl⟩, t8, ht8, h8⟩ := catConfined_of_transformsTapes
      (transformsTapes_clearWork_tapeEmb (k := K) (Symbol := Bool) N (encS cnext.state))
      A input (Function.update (Function.update (fun _ => []) N (encS cnext.state)) V
        (encS cnext.state)) res.2.2.1 (by simp [hne.1.symm]) res.1 0 res.2.1
    have hws8 : Function.update (Function.update (Function.update (fun _ => []) N
        (encS cnext.state)) V (encS cnext.state)) N [] =
        Function.update (fun _ => []) V (encS cnext.state) := by
      funext l
      by_cases hV : l = V
      · subst hV; simp [hne.1]
      · by_cases hN : l = N
        · subst hN; simp [hV]
        · simp [hV, hN]
    rw [hws8, List.append_nil] at h8
    have h8' := h8.mono (r' := Rwin) (by dsimp [Rwin]; omega)
    obtain ⟨t9, ht9, h9⟩ := hOnWords (k' := kC) (St' := SC) (by omega) (by omega) (by omega)
      heC_in heC_out (htmC cnext.state) hSnext
      (by have hfw : (encBits (flagWord (!M.halted cnext.state))).length ≤ 1 := by
            cases M.halted cnext.state <;> simp [flagWord, encBits]
          exact hfw.trans h1_mul)
      res.1 res.2.1 res.2.2.1
    obtain ⟨t19, ht19, h19⟩ :=
      catConfined_seq9 h1' h2 h3_emb h4 h5' h6' h7' h8' h9
    have hc_out : res.1 = cnext.catTape ∧ res.2.1 = cnext.queryBuf ∧ res.2.2.1 = cnext.output := by
      rw [hcnext_eq]; exact ⟨rfl, rfl, rfl⟩
    rw [hc_out.1, hc_out.2.1, hc_out.2.2] at h19
    refine ⟨t19, ?_, h19⟩
    have hposj : (M.action cj.state).scanPos ≤ posMax := hposMax j hj
    have hrl : res.2.2.2.toList.length ≤ 1 := by cases res.2.2.2 <;> simp
    have hmul : ((M.action cj.state).scanPos + 1) *
          (2 * (encCatOp (M.action cj.state)).length + 4) ≤
        (posMax + 1) * (2 * (baseS * (Smax + 1)) + 16) :=
      Nat.mul_le_mul (by omega) (by omega)
    have htl : ([true] : List Bool).length = 1 := rfl
    omega
  obtain ⟨_, _, ⟨rfl, rfl⟩, tI, htI, hI⟩ := catConfined_of_transformsTapes
    ((htmI input).outputToWord_onTape heI) A input (fun _ => []) [] ⟨rfl, rfl⟩ τ 0 []
  rw [List.append_nil] at hI
  have hI' := hI.mono (r' := Rwin) (by
    have hinit_le : cI + (encS M.init).length + K + 10 ≤ baseS := by dsimp [baseS]; omega
    dsimp [Rwin]; omega)
  obtain ⟨tC0, htC0, hC0⟩ := hOnWords (k' := kC) (St' := SC) (by omega) (by omega) (by omega)
    heC_in heC_out (htmC M.init) (by simpa [initCfg] using hSmax 0 (Nat.zero_le T))
    (by have hfw : (flagWord (!M.halted M.init)).length ≤ 1 := by
          cases M.halted M.init <;> simp [flagWord]
        exact hfw.trans h1_mul) τ [] []
  let tRound := 6 * Tsub + (posMax + 1) * (2 * (baseS * (Smax + 1)) + 16) +
    input.length + catLen + 20 * (baseS * (Smax + 1)) + 160
  have hpow_ge : 8 * Tsub ≤ 2 ^ (D_exp * (Smax + 1)) := by
    have hD_ge : 40 ≤ D_exp := by
      have h1 : 8 ≤ 8 + 2 * (Nat.card (Option SI) + Nat.card (Option SA) +
          Nat.card (Option SN0) + Nat.card (Option SNF) + Nat.card (Option SNT) +
          Nat.card (Option SC)) + 200 * K := by omega
      have h2 : 20 * 8 * 40 ≤ D_exp := Nat.mul_le_mul (Nat.mul_le_mul_left 20 h1) hbase_ge
      omega
    have hD_prod : 40 ≤ D_exp * (Smax + 1) :=
      hD_ge.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hle : D_exp * (Smax + 1) / 4 + 3 ≤ D_exp * (Smax + 1) := by omega
    calc 8 * Tsub = 2 ^ 3 * 2 ^ (D_exp * (Smax + 1) / 4) := by rfl
      _ = 2 ^ (D_exp * (Smax + 1) / 4 + 3) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 2 ^ (D_exp * (Smax + 1)) := Nat.pow_le_pow_right (by norm_num) hle
  have hK1 : 1 ≤ K := by dsimp [K, M_scr]; omega
  have hCws : 40 * baseS ≤ C_ws := by
    have := Nat.mul_le_mul_right baseS (Nat.mul_le_mul_left 40 hK1)
    simpa [C_ws] using this
  have hK_Cws : K * (40 * (baseS * (Smax + 1))) = C_ws * (Smax + 1) := by
    dsimp only [C_ws]; ring
  exact compile_core_wrap (M := M) (V := V) (C := C) (T := T) (Smax := Smax) (posMax := posMax)
    (baseS := baseS) (C_ws := C_ws) (D_exp := D_exp) (cI := cI) (initLen := (encS M.init).length)
    (tI := tI) (tC0 := tC0) (tRound := tRound)
    hhaltT hpreT (by simpa [encBits] using htI) (by dsimp [baseS]; omega) htC0 rfl
    hpow_ge hbase_ge hCws hK_Cws hI' hC0 hStep

/-! ### High-Level Class Compilation Theorems (`CLP^A`, `CL^A`, `CLP`, `CL`, `CTISP`) -/

private theorem two_pow_linear_log_le_poly (D c : ℕ) :
    ∃ p : Polynomial ℕ, ∀ n, 2 ^ (D * (c * (Nat.log2 n + 1) + 1)) ≤ p.eval n := by
  let E := D * (c + 1)
  refine ⟨Polynomial.C (2 ^ E) * (Polynomial.X + Polynomial.C 1) ^ E, fun n => ?_⟩
  have hexp : D * (c * (Nat.log2 n + 1) + 1) ≤ E * (Nat.log2 n + 1) := by
    dsimp [E]; nlinarith
  have hpow : 2 ^ (Nat.log2 n) ≤ n + 1 := by
    by_cases h0 : n = 0
    · simp [h0]
    · exact (Nat.log2_self_le h0).trans (Nat.le_succ n)
  have hev : (Polynomial.C (2 ^ E) * (Polynomial.X + Polynomial.C 1) ^ E).eval n =
      2 ^ E * (n + 1) ^ E := by simp
  rw [hev]
  calc 2 ^ (D * (c * (Nat.log2 n + 1) + 1))
      ≤ 2 ^ (E * (Nat.log2 n + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
    _ = (2 * 2 ^ Nat.log2 n) ^ E := by
        rw [Nat.mul_comm, pow_mul, pow_succ', mul_comm]
    _ ≤ (2 * (n + 1)) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hpow) E
    _ = 2 ^ E * (n + 1) ^ E := mul_pow 2 (n + 1) E

/-- **Compile a high-level `CatalyticOracleQueryMachine` into `CLPFunWithOracle` (`CLP^A`)**. -/
theorem compile_CLPFunWithOracle {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {A : Set (List Bool)} {f : α → β}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (pCat pTime pPos : Polynomial ℕ) (cS : ℕ)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T ≤ pTime.eval (enc a).length,
        M.halted (M.run A (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (enc a) τ j).state = false) ∧
        (M.run A (enc a) τ T).output = encOut (f a) ∧
        (M.run A (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (enc a) τ j).state).length ≤
          cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, (M.action (M.run A (enc a) τ j).state).scanPos ≤ pPos.eval (enc a).length)) :
    CLPFunWithOracle A f enc encOut := by
  obtain ⟨K, State, hFin, TM, C, D, _, hcomp⟩ := M.compile_core true hact hnext hhalted
  obtain ⟨pPow, hpPow⟩ := two_pow_linear_log_le_poly D cS
  let pTot : Polynomial ℕ :=
    (pTime + Polynomial.C 1) *
      (pPow + (pPos + Polynomial.C 1) * Polynomial.C (C * (cS + 1)) *
        (Polynomial.X + Polynomial.C 1) + Polynomial.C C * Polynomial.X + pCat + Polynomial.C C)
  refine ⟨pTot, pCat, K, State, hFin, TM, 1, 0, C * cS, C * (cS + 1), 1, 0, fun a τ => ?_⟩
  have hcat_eq : 1 * pCat.eval (enc a).length + 0 = pCat.eval (enc a).length := by omega
  let τ' : Fin (pCat.eval (enc a).length) → Bool := fun i => τ ⟨i.val, by dsimp only; omega⟩
  obtain ⟨T, hT_le, hhalt, hpre, hout, hcat, hSmax, hpos⟩ := hrun a τ'
  obtain ⟨steps, hsteps, hs_h, hs_o, hs_c, hs_w⟩ := hcomp A (enc a) (pCat.eval (enc a).length) τ'
    T (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length) (Or.inl rfl)
    hhalt hpre hSmax hpos
  have hsteps_le : steps ≤ 1 * pTot.eval (enc a).length + 0 := by
    have h1 := hpPow (enc a).length
    have hlog_le : Nat.log2 (enc a).length + 1 ≤ (enc a).length + 1 := by
      have := Nat.log2_le_self (enc a).length; omega
    have h2 : C * (cS * (Nat.log2 (enc a).length + 1) + 1) ≤
        C * (cS + 1) * ((enc a).length + 1) := by
      have h2a : cS * (Nat.log2 (enc a).length + 1) + 1 ≤ (cS + 1) * ((enc a).length + 1) := by
        nlinarith
      exact (Nat.mul_le_mul_left C h2a).trans (by rw [Nat.mul_assoc])
    have h3 : (pPos.eval (enc a).length + 1) * (C * (cS * (Nat.log2 (enc a).length + 1) + 1)) ≤
        (pPos.eval (enc a).length + 1) * (C * (cS + 1)) * ((enc a).length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
    have hev : pTot.eval (enc a).length =
        (pTime.eval (enc a).length + 1) *
          (pPow.eval (enc a).length +
            (pPos.eval (enc a).length + 1) * (C * (cS + 1)) * ((enc a).length + 1) +
            C * (enc a).length + pCat.eval (enc a).length + C) := by
      simp [pTot]
    rw [one_mul, add_zero, hev]
    exact hsteps.trans (Nat.mul_le_mul (by omega) (by omega))
  have hws_le : C * (cS * (Nat.log2 (enc a).length + 1) + 1) ≤
      C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by ring_nf; omega
  have hfin_mono : ∀ {cLen : ℕ} (hEq : cLen = pCat.eval (enc a).length)
      (τ0 : Fin cLen → Bool),
      (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run A (enc a) τ0 (1 * pTot.eval (enc a).length + 0)).base.tapes.state = none ∧
      (TM.run A (enc a) τ0 (1 * pTot.eval (enc a).length + 0)).base.tapes.output = encOut (f a) ∧
      (TM.run A (enc a) τ0 (1 * pTot.eval (enc a).length + 0)).base.catTape = τ0 ∧
      TM.workSpace A (TM.initCfg (enc a) τ0) (1 * pTot.eval (enc a).length + 0) ≤
        C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq
    have hτeq : τ0 = τ' := funext hτ0
    subst hτeq
    have heq : TM.run A (enc a) τ' (1 * pTot.eval (enc a).length + 0) =
        TM.run A (enc a) τ' steps :=
      TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le hs_h
    refine ⟨heq.symm ▸ hs_h, heq.symm ▸ (hs_o.trans hout), heq.symm ▸ (hs_c.trans hcat), ?_⟩
    rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le hs_h]
    exact hs_w.trans hws_le
  exact hfin_mono hcat_eq τ fun _ => rfl

/-- **Compile an oracle-free `CatalyticOracleQueryMachine` directly into `CLPFun` (`CLP`)**. -/
theorem compile_CLPFun {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {f : α → β}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (pCat pTime pPos : Polynomial ℕ) (cS : ℕ)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T ≤ pTime.eval (enc a).length,
        (∀ j < T, (M.action (M.run ∅ (enc a) τ j).state).IsOracleFree) ∧
        M.halted (M.run ∅ (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run ∅ (enc a) τ j).state = false) ∧
        (M.run ∅ (enc a) τ T).output = encOut (f a) ∧
        (M.run ∅ (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run ∅ (enc a) τ j).state).length ≤
          cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, (M.action (M.run ∅ (enc a) τ j).state).scanPos ≤ pPos.eval (enc a).length)) :
    CLPFun f enc encOut := by
  obtain ⟨K, State, hFin, TM, C, D, hfree_fn, hcomp⟩ := M.compile_core false hact hnext hhalted
  have hfree : TM.IsOracleFree := hfree_fn rfl
  obtain ⟨pPow, hpPow⟩ := two_pow_linear_log_le_poly D cS
  let pTot : Polynomial ℕ :=
    (pTime + Polynomial.C 1) *
      (pPow + (pPos + Polynomial.C 1) * Polynomial.C (C * (cS + 1)) *
        (Polynomial.X + Polynomial.C 1) + Polynomial.C C * Polynomial.X + pCat + Polynomial.C C)
  refine ⟨pTot, pCat, K, State, hFin, TM.toCatalyticTM, 1, 0, C * cS, C * (cS + 1), 1, 0,
    fun a => ?_⟩
  refine TM.toCatalyticTM_computes hfree fun τ => ?_
  have hcat_eq : 1 * pCat.eval (enc a).length + 0 = pCat.eval (enc a).length := by omega
  let τ' : Fin (pCat.eval (enc a).length) → Bool := fun i => τ ⟨i.val, by dsimp only; omega⟩
  obtain ⟨T, hT_le, hof, hhalt, hpre, hout, hcat, hSmax, hpos⟩ := hrun a τ'
  obtain ⟨steps, hsteps, hs_h, hs_o, hs_c, hs_w⟩ := hcomp ∅ (enc a) (pCat.eval (enc a).length) τ'
    T (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length) (Or.inr hof)
    hhalt hpre hSmax hpos
  have hsteps_le : steps ≤ 1 * pTot.eval (enc a).length + 0 := by
    have h1 := hpPow (enc a).length
    have hlog_le : Nat.log2 (enc a).length + 1 ≤ (enc a).length + 1 := by
      have := Nat.log2_le_self (enc a).length; omega
    have h2 : C * (cS * (Nat.log2 (enc a).length + 1) + 1) ≤
        C * (cS + 1) * ((enc a).length + 1) := by
      have h2a : cS * (Nat.log2 (enc a).length + 1) + 1 ≤ (cS + 1) * ((enc a).length + 1) := by
        nlinarith
      exact (Nat.mul_le_mul_left C h2a).trans (by rw [Nat.mul_assoc])
    have h3 : (pPos.eval (enc a).length + 1) * (C * (cS * (Nat.log2 (enc a).length + 1) + 1)) ≤
        (pPos.eval (enc a).length + 1) * (C * (cS + 1)) * ((enc a).length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
    have hev : pTot.eval (enc a).length =
        (pTime.eval (enc a).length + 1) *
          (pPow.eval (enc a).length +
            (pPos.eval (enc a).length + 1) * (C * (cS + 1)) * ((enc a).length + 1) +
            C * (enc a).length + pCat.eval (enc a).length + C) := by
      simp [pTot]
    rw [one_mul, add_zero, hev]
    exact hsteps.trans (Nat.mul_le_mul (by omega) (by omega))
  have hws_le : C * (cS * (Nat.log2 (enc a).length + 1) + 1) ≤
      C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by ring_nf; omega
  have hfin_mono : ∀ {cLen : ℕ} (hEq : cLen = pCat.eval (enc a).length)
      (τ0 : Fin cLen → Bool),
      (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run ∅ (enc a) τ0 (1 * pTot.eval (enc a).length + 0)).base.tapes.state = none ∧
      (TM.run ∅ (enc a) τ0 (1 * pTot.eval (enc a).length + 0)).base.tapes.output = encOut (f a) ∧
      (TM.run ∅ (enc a) τ0 (1 * pTot.eval (enc a).length + 0)).base.catTape = τ0 ∧
      TM.workSpace ∅ (TM.initCfg (enc a) τ0) (1 * pTot.eval (enc a).length + 0) ≤
        C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq
    have hτeq : τ0 = τ' := funext hτ0
    subst hτeq
    have heq : TM.run ∅ (enc a) τ' (1 * pTot.eval (enc a).length + 0) =
        TM.run ∅ (enc a) τ' steps :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le hs_h
    refine ⟨heq.symm ▸ hs_h, heq.symm ▸ (hs_o.trans hout), heq.symm ▸ (hs_c.trans hcat), ?_⟩
    rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le hs_h]
    exact hs_w.trans hws_le
  exact hfin_mono hcat_eq τ fun _ => rfl

/-- **Uniform `CTISPFun` compilation**: compiles an oracle-free `CatalyticOracleQueryMachine` into
`CTISPFun f enc encOut tB sB cB`. -/
theorem compile_CTISPFun {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {f : α → β} {tB sB cB : ℕ → ℕ}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (cS : ℕ) (Tmax PosMax : ℕ → ℕ)
    (hrun : ∀ (a : α) (τ : Fin (cB (enc a).length) → Bool),
      ∃ T ≤ Tmax (enc a).length,
        (∀ j < T, (M.action (M.run ∅ (enc a) τ j).state).IsOracleFree) ∧
        M.halted (M.run ∅ (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run ∅ (enc a) τ j).state = false) ∧
        (M.run ∅ (enc a) τ T).output = encOut (f a) ∧
        (M.run ∅ (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run ∅ (enc a) τ j).state).length ≤ cS * (sB (enc a).length + 1)) ∧
        (∀ j < T, (M.action (M.run ∅ (enc a) τ j).state).scanPos ≤ PosMax (enc a).length))
    (htime : ∀ C D : ℕ, ∃ Kt, ∀ n,
      (Tmax n + 1) * (2 ^ (D * (cS * (sB n + 1) + 1)) +
        (PosMax n + 1) * (C * (cS * (sB n + 1) + 1)) + C * n + cB n + C) ≤ Kt * tB n + Kt) :
    CTISPFun f enc encOut tB sB cB := by
  obtain ⟨K, State, hFin, TM, C, D, hfree_fn, hcomp⟩ := M.compile_core false hact hnext hhalted
  have hfree : TM.IsOracleFree := hfree_fn rfl
  obtain ⟨Kt, hKt⟩ := htime C D
  refine ⟨K, State, hFin, TM.toCatalyticTM, Kt, Kt, C * cS, C * (cS + 1), 1, 0, fun a => ?_⟩
  refine TM.toCatalyticTM_computes hfree fun τ => ?_
  have hcat_eq : 1 * cB (enc a).length + 0 = cB (enc a).length := by omega
  let τ' : Fin (cB (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
  obtain ⟨T, hT_le, hof, hhalt, hpre, hout, hcat, hSmax, hpos⟩ := hrun a τ'
  obtain ⟨steps, hsteps, hs_h, hs_o, hs_c, hs_w⟩ := hcomp ∅ (enc a) (cB (enc a).length) τ'
    T (cS * (sB (enc a).length + 1)) (PosMax (enc a).length) (Or.inr hof)
    hhalt hpre hSmax hpos
  have hsteps_le : steps ≤ Kt * tB (enc a).length + Kt := by
    exact hsteps.trans ((Nat.mul_le_mul_right _ (by omega)).trans (hKt (enc a).length))
  have hws_le : C * (cS * (sB (enc a).length + 1) + 1) ≤
      C * cS * sB (enc a).length + C * (cS + 1) := by ring_nf; omega
  have hfin_mono : ∀ {cLen : ℕ} (hEq : cLen = cB (enc a).length) (τ0 : Fin cLen → Bool),
      (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run ∅ (enc a) τ0 (Kt * tB (enc a).length + Kt)).base.tapes.state = none ∧
      (TM.run ∅ (enc a) τ0 (Kt * tB (enc a).length + Kt)).base.tapes.output = encOut (f a) ∧
      (TM.run ∅ (enc a) τ0 (Kt * tB (enc a).length + Kt)).base.catTape = τ0 ∧
      TM.workSpace ∅ (TM.initCfg (enc a) τ0) (Kt * tB (enc a).length + Kt) ≤
        C * cS * sB (enc a).length + C * (cS + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    have heq : TM.run ∅ (enc a) τ' (Kt * tB (enc a).length + Kt) =
        TM.run ∅ (enc a) τ' steps :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le hs_h
    refine ⟨heq.symm ▸ hs_h, heq.symm ▸ (hs_o.trans hout), heq.symm ▸ (hs_c.trans hcat), ?_⟩
    rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le hs_h]
    exact hs_w.trans hws_le
  exact hfin_mono hcat_eq τ fun _ => rfl

/-- **Compile a `CatalyticOracleQueryMachine` into `CLFunWithOracle` (`CL^A`)**. -/
theorem compile_CLFunWithOracle {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {A : Set (List Bool)} {f : α → β}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (pCat : Polynomial ℕ) (cS : ℕ)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T : ℕ,
        M.halted (M.run A (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (enc a) τ j).state = false) ∧
        (M.run A (enc a) τ T).output = encOut (f a) ∧
        (M.run A (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (enc a) τ j).state).length ≤
          cS * (Nat.log2 (enc a).length + 1))) :
    CLFunWithOracle A f enc encOut := by
  classical
  obtain ⟨K, State, hFin, TM, C, D, _, hcomp⟩ := M.compile_core true hact hnext hhalted
  have hsteps_ex : ∀ (a : α), ∃ t_a : ℕ,
      TM.ComputesCatalyticallyWithOracle A (enc a) (1 * pCat.eval (enc a).length + 0)
        (encOut (f a)) t_a (C * cS * Nat.log2 (enc a).length + C * (cS + 1)) := by
    intro a
    have hcat_eq : 1 * pCat.eval (enc a).length + 0 = pCat.eval (enc a).length := by omega
    have hper : ∀ τ : Fin (1 * pCat.eval (enc a).length + 0) → Bool,
        ∃ s_τ : ℕ,
          (TM.run A (enc a) τ s_τ).base.tapes.state = none ∧
          (TM.run A (enc a) τ s_τ).base.tapes.output = encOut (f a) ∧
          (TM.run A (enc a) τ s_τ).base.catTape = τ ∧
          TM.workSpace A (TM.initCfg (enc a) τ) s_τ ≤
            C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by
      intro τ
      let τ' : Fin (pCat.eval (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
      obtain ⟨T, hhalt, hpre, hout, hcat, hSmax⟩ := hrun a τ'
      let posMax := (Finset.range T).sup fun j => (M.action (M.run A (enc a) τ' j).state).scanPos
      obtain ⟨steps, _, hs_h, hs_o, hs_c, hs_w⟩ := hcomp A (enc a) (pCat.eval (enc a).length) τ'
        T (cS * (Nat.log2 (enc a).length + 1)) posMax (Or.inl rfl) hhalt hpre hSmax
        (fun j hj => Finset.le_sup (f := fun j => (M.action (M.run A (enc a) τ' j).state).scanPos)
          (Finset.mem_range.mpr hj))
      have hws_le : C * (cS * (Nat.log2 (enc a).length + 1) + 1) ≤
          C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by ring_nf; omega
      have htrans : ∀ {cLen : ℕ} (hEq : cLen = pCat.eval (enc a).length) (τ0 : Fin cLen → Bool),
          (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
          ∃ s_τ : ℕ,
            (TM.run A (enc a) τ0 s_τ).base.tapes.state = none ∧
            (TM.run A (enc a) τ0 s_τ).base.tapes.output = encOut (f a) ∧
            (TM.run A (enc a) τ0 s_τ).base.catTape = τ0 ∧
            TM.workSpace A (TM.initCfg (enc a) τ0) s_τ ≤
              C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by
        intro cLen hEq τ0 hτ0
        subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
        exact ⟨steps, hs_h, hs_o.trans hout, hs_c.trans hcat, hs_w.trans hws_le⟩
      exact htrans hcat_eq τ fun _ => rfl
    choose s_fn hs_h hs_o hs_c hs_w using hper
    refine ⟨Finset.univ.sup s_fn, fun τ => ?_⟩
    have hle : s_fn τ ≤ Finset.univ.sup s_fn := Finset.le_sup (Finset.mem_univ τ)
    have heq : TM.run A (enc a) τ (Finset.univ.sup s_fn) = TM.run A (enc a) τ (s_fn τ) :=
      TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ) hle (hs_h τ)
    refine ⟨heq.symm ▸ hs_h τ, heq.symm ▸ hs_o τ, heq.symm ▸ hs_c τ, ?_⟩
    rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ) hle (hs_h τ)]
    exact hs_w τ
  choose t_fn ht_fn using hsteps_ex
  exact ⟨pCat, K, State, hFin, TM, C * cS, C * (cS + 1), 1, 0, t_fn, ht_fn⟩

/-- **Compile an oracle-free `CatalyticOracleQueryMachine` into `CLFun` (`CL`)**. -/
theorem compile_CLFun {α β σ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {f : α → β}
    (M : CatalyticOracleQueryMachine σ)
    (hact : ComputableInSpace M.action encS encCatOp fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (pCat : Polynomial ℕ) (cS : ℕ)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T : ℕ,
        (∀ j < T, (M.action (M.run ∅ (enc a) τ j).state).IsOracleFree) ∧
        M.halted (M.run ∅ (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run ∅ (enc a) τ j).state = false) ∧
        (M.run ∅ (enc a) τ T).output = encOut (f a) ∧
        (M.run ∅ (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run ∅ (enc a) τ j).state).length ≤
          cS * (Nat.log2 (enc a).length + 1))) :
    CLFun f enc encOut := by
  classical
  obtain ⟨K, State, hFin, TM, C, D, hfree_fn, hcomp⟩ := M.compile_core false hact hnext hhalted
  have hfree : TM.IsOracleFree := hfree_fn rfl
  have hsteps_ex : ∀ (a : α), ∃ t_a : ℕ,
      TM.toCatalyticTM.ComputesCatalytically (enc a) (1 * pCat.eval (enc a).length + 0)
        (encOut (f a)) t_a (C * cS * Nat.log2 (enc a).length + C * (cS + 1)) := by
    intro a
    have hcat_eq : 1 * pCat.eval (enc a).length + 0 = pCat.eval (enc a).length := by omega
    have hper : ∀ τ : Fin (1 * pCat.eval (enc a).length + 0) → Bool,
        ∃ s_τ : ℕ,
          (TM.run ∅ (enc a) τ s_τ).base.tapes.state = none ∧
          (TM.run ∅ (enc a) τ s_τ).base.tapes.output = encOut (f a) ∧
          (TM.run ∅ (enc a) τ s_τ).base.catTape = τ ∧
          TM.workSpace ∅ (TM.initCfg (enc a) τ) s_τ ≤
            C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by
      intro τ
      let τ' : Fin (pCat.eval (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
      obtain ⟨T, hof, hhalt, hpre, hout, hcat, hSmax⟩ := hrun a τ'
      let posMax := (Finset.range T).sup fun j => (M.action (M.run ∅ (enc a) τ' j).state).scanPos
      obtain ⟨steps, _, hs_h, hs_o, hs_c, hs_w⟩ := hcomp ∅ (enc a) (pCat.eval (enc a).length) τ'
        T (cS * (Nat.log2 (enc a).length + 1)) posMax (Or.inr hof) hhalt hpre hSmax
        (fun j hj => Finset.le_sup (f := fun j => (M.action (M.run ∅ (enc a) τ' j).state).scanPos)
          (Finset.mem_range.mpr hj))
      have hws_le : C * (cS * (Nat.log2 (enc a).length + 1) + 1) ≤
          C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by ring_nf; omega
      have htrans : ∀ {cLen : ℕ} (hEq : cLen = pCat.eval (enc a).length) (τ0 : Fin cLen → Bool),
          (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
          ∃ s_τ : ℕ,
            (TM.run ∅ (enc a) τ0 s_τ).base.tapes.state = none ∧
            (TM.run ∅ (enc a) τ0 s_τ).base.tapes.output = encOut (f a) ∧
            (TM.run ∅ (enc a) τ0 s_τ).base.catTape = τ0 ∧
            TM.workSpace ∅ (TM.initCfg (enc a) τ0) s_τ ≤
              C * cS * Nat.log2 (enc a).length + C * (cS + 1) := by
        intro cLen hEq τ0 hτ0
        subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
        exact ⟨steps, hs_h, hs_o.trans hout, hs_c.trans hcat, hs_w.trans hws_le⟩
      exact htrans hcat_eq τ fun _ => rfl
    choose s_fn hs_h hs_o hs_c hs_w using hper
    refine ⟨Finset.univ.sup s_fn, TM.toCatalyticTM_computes hfree fun τ => ?_⟩
    have hle : s_fn τ ≤ Finset.univ.sup s_fn := Finset.le_sup (Finset.mem_univ τ)
    have heq : TM.run ∅ (enc a) τ (Finset.univ.sup s_fn) = TM.run ∅ (enc a) τ (s_fn τ) :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)
    refine ⟨heq.symm ▸ hs_h τ, heq.symm ▸ hs_o τ, heq.symm ▸ hs_c τ, ?_⟩
    rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)]
    exact hs_w τ
  choose t_fn ht_fn using hsteps_ex
  exact ⟨pCat, K, State, hFin, TM.toCatalyticTM, C * cS, C * (cS + 1), 1, 0, t_fn, ht_fn⟩

end CatalyticOracleQueryMachine

/-! ### Semantic API Lemmas -/

theorem CatalyticOracleQueryMachine.step_eq {σ : Type*} (M : CatalyticOracleQueryMachine σ)
    (A : Set (List Bool)) (input : List Bool) {catLen : ℕ}
    (c : CatalyticOracleQueryMachine.Cfg σ catLen) :
    M.step A input c =
      if M.halted c.state then c
      else
        let res := execCatOpSem A input c.catTape c.queryBuf c.output (M.action c.state)
        ⟨M.next (c.state, res.2.2.2), res.1, res.2.1, res.2.2.1⟩ := rfl

theorem CatalyticOracleQueryMachine.initCfg_eq {σ : Type*} (M : CatalyticOracleQueryMachine σ)
    {catLen : ℕ} (τ : Fin catLen → Bool) :
    M.initCfg τ = ⟨M.init, τ, [], []⟩ := rfl

end Papers.arxiv_2512_09374
