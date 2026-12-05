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

public import Papers.arxiv_2502_00680.BSS
public import Papers.arxiv_2502_00680.QPS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query Schedules, Variable Layout, and Quadratic Combinators for BSS Arithmetization

This module defines per-step oracle query schedules (`StepQuerySpec`), scheduled BSS execution
(`BSSMachine.stepAns`, `BSSMachine.runWithSched`, `BSSMachine.AcceptsWithSched`), the flat variable
layout (`ArithLayout`), and the elementary degree-`≤ 2` constraint combinators (`qpAssign`,
`qpBool`, `qpConst`, `qpMulEq`, `qpComplMulZero`) used by `BSSArithDefs`, `BSSArithSound`, and
`BSSArith`.

## Main definitions

* `Papers.arxiv_2502_00680.StepQuerySpec`
* `Papers.arxiv_2502_00680.BSSMachine.stepAns`, `BSSMachine.runWithSched`,
  `BSSMachine.AcceptsWithSched`
* `Papers.arxiv_2502_00680.ArithLayout`
* `Papers.arxiv_2502_00680.qpAssign`, `qpBool`, `qpConst`, `qpMulEq`, `qpComplMulZero`

## Main results

* `Papers.arxiv_2502_00680.exists_sched_acceptsWithSched_iff_acceptsIn`
* `Papers.arxiv_2502_00680.acceptsWithSched_iff_acceptsIn_of_isOracleFree`
-/

public section

namespace Papers.arxiv_2502_00680

/-! ### Oracle query schedules for BSS arithmetization -/

/-- Specification of an oracle query at a single BSS time step against a Boolean-encoded real
oracle `bitsToReals '' B`. -/
inductive StepQuerySpec where
  /-- Query vector is `bitsToReals query`, with oracle answer `ans`. -/
  | bitQuery (query : List Bool) (ans : Bool)
  /-- Query vector has a non-`{0, 1}` coordinate at index `idx`, hence oracle answer is `false`. -/
  | nonBit (idx : ℕ)
  deriving DecidableEq, Repr

/-- Whether a real query vector `q` satisfies a `StepQuerySpec`. -/
@[expose] def StepQuerySpec.Matches : StepQuerySpec → List ℝ → Prop
  | .bitQuery b _, q => q = bitsToReals b
  | .nonBit k, q => ∃ hk : k < q.length, q[k] ≠ 0 ∧ q[k] ≠ 1

/-- Boolean oracle answer prescribed by a `StepQuerySpec`. -/
@[expose] def StepQuerySpec.answer : StepQuerySpec → Bool
  | .bitQuery _ ans => ans
  | .nonBit _ => false

/-- Consistency of a `StepQuerySpec` with a binary oracle language `B : Set (List Bool)`. -/
@[expose] def StepQuerySpec.ConsistentWith (B : Set (List Bool)) : StepQuerySpec → Prop
  | .bitQuery b ans => ans = true ↔ b ∈ B
  | .nonBit _ => True

/-- Size bound asserting a query spec fits within step budget `T`. -/
@[expose] def StepQuerySpec.SizeBound (T : ℕ) : StepQuerySpec → Prop
  | .bitQuery b _ => b.length ≤ T
  | .nonBit k => k < T

@[simp] theorem StepQuerySpec.matches_bitQuery (b : List Bool) (ans : Bool) (q : List ℝ) :
    (StepQuerySpec.bitQuery b ans).Matches q ↔ q = bitsToReals b := Iff.rfl

theorem StepQuerySpec.matches_nonBit (k : ℕ) (q : List ℝ) :
    (StepQuerySpec.nonBit k).Matches q ↔ ∃ hk : k < q.length, q[k] ≠ 0 ∧ q[k] ≠ 1 := Iff.rfl

@[simp] theorem StepQuerySpec.answer_bitQuery (b : List Bool) (ans : Bool) :
    (StepQuerySpec.bitQuery b ans).answer = ans := rfl

@[simp] theorem StepQuerySpec.answer_nonBit (k : ℕ) :
    (StepQuerySpec.nonBit k).answer = false := rfl

theorem StepQuerySpec.consistentWith_bitQuery (B : Set (List Bool)) (b : List Bool) (ans : Bool) :
    (StepQuerySpec.bitQuery b ans).ConsistentWith B ↔ (ans = true ↔ b ∈ B) := Iff.rfl

@[simp] theorem StepQuerySpec.consistentWith_nonBit (B : Set (List Bool)) (k : ℕ) :
    (StepQuerySpec.nonBit k).ConsistentWith B ↔ True := Iff.rfl

/-- Any `StepQuerySpec` consistent with `B` and matching `q` prescribes the exact membership bit
of `q ∈ bitsToReals '' B`. -/
theorem StepQuerySpec.matches_mem_bitsToReals_iff {B : Set (List Bool)} {spec : StepQuerySpec}
    {q : List ℝ} (hcon : spec.ConsistentWith B) (hmat : spec.Matches q) :
    q ∈ bitsToReals '' B ↔ spec.answer = true := by
  cases spec with
  | bitQuery b ans =>
    simp only [StepQuerySpec.Matches] at hmat
    simp only [StepQuerySpec.ConsistentWith] at hcon
    simp only [StepQuerySpec.answer]
    subst hmat
    constructor
    · rintro ⟨b', hb', heq⟩
      have := bitsToReals_injective heq
      subst this
      exact hcon.mpr hb'
    · intro hans
      exact ⟨b, hcon.mp hans, rfl⟩
  | nonBit k =>
    simp only [StepQuerySpec.Matches] at hmat
    simp only [StepQuerySpec.answer, Bool.false_eq_true, iff_false]
    rintro ⟨b, _, rfl⟩
    obtain ⟨hk, h0, h1⟩ := hmat
    simp only [length_bitsToReals] at hk
    have helem : (bitsToReals b)[k]'(by simp [hk]) = if b[k] then 1 else 0 := by simp
    rw [helem] at h0 h1
    cases hb : b[k] <;> simp_all

/-- Every real query vector of length `≤ T` admits a `B`-consistent, matching, `T`-bounded
`StepQuerySpec`. -/
theorem StepQuerySpec.exists_matching (B : Set (List Bool)) {T : ℕ} {q : List ℝ}
    (hlen : q.length ≤ T) :
    ∃ spec : StepQuerySpec,
      spec.ConsistentWith B ∧ spec.Matches q ∧ spec.SizeBound T := by
  classical
  by_cases hbit : ∀ k : Fin q.length, q[k.val] = 0 ∨ q[k.val] = 1
  · let b : List Bool := List.ofFn fun k : Fin q.length => decide (q[k.val] = 1)
    refine ⟨.bitQuery b (decide (b ∈ B)), ?_, ?_, ?_⟩
    · simp [StepQuerySpec.ConsistentWith]
    · simp only [StepQuerySpec.Matches]
      refine List.ext_getElem (by simp [b]) fun i hi₁ hi₂ => ?_
      simp only [bitsToReals_getElem, b, List.getElem_ofFn]
      rcases hbit ⟨i, hi₁⟩ with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp [StepQuerySpec.SizeBound, b, hlen]
  · push Not at hbit
    obtain ⟨⟨k, hk⟩, h0, h1⟩ := hbit
    exact ⟨.nonBit k, trivial, ⟨hk, h0, h1⟩, lt_of_lt_of_le hk hlen⟩

/-- Single BSS step where `queryOracle` branches on an explicit Boolean `ans`. -/
@[expose] noncomputable def BSSMachine.stepAns (M : RealBSSMachine) (ans : Bool)
    (cfg : BSSConfig) : BSSConfig :=
  match cfg.halted with
  | some _ => cfg
  | none =>
    match M.code[cfg.pc]? with
    | none => { cfg with halted := some false }
    | some (.const r c next) =>
        { cfg with regs := Function.update cfg.regs r c, pc := next }
    | some (.copy d s next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs s), pc := next }
    | some (.add d a b next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs a + cfg.regs b), pc := next }
    | some (.sub d a b next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs a - cfg.regs b), pc := next }
    | some (.mul d a b next) =>
        { cfg with regs := Function.update cfg.regs d (cfg.regs a * cfg.regs b), pc := next }
    | some (.div d a b next) =>
        if cfg.regs b = 0 then { cfg with halted := some false }
        else
          { cfg with regs := Function.update cfg.regs d (cfg.regs a / cfg.regs b), pc := next }
    | some (.load r next) =>
        { cfg with regs := Function.update cfg.regs r (cfg.tape cfg.head), pc := next }
    | some (.loadWitness r next) =>
        { cfg with regs := Function.update cfg.regs r (cfg.wit cfg.head), pc := next }
    | some (.store r next) =>
        { cfg with tape := Function.update cfg.tape cfg.head (cfg.regs r), pc := next }
    | some (.moveLeft next) =>
        { cfg with head := cfg.head - 1, pc := next }
    | some (.moveRight next) =>
        { cfg with head := cfg.head + 1, pc := next }
    | some (.branchGe r nextGe nextLt) =>
        { cfg with pc := if 0 ≤ cfg.regs r then nextGe else nextLt }
    | some (.queryClear next) =>
        { cfg with qlen := 0, pc := next }
    | some (.queryPush r next) =>
        { cfg with
          qtape := Function.update cfg.qtape cfg.qlen (cfg.regs r)
          qlen := cfg.qlen + 1
          pc := next }
    | some (.queryOracle nextYes nextNo) =>
        { cfg with qlen := 0, pc := if ans then nextYes else nextNo }
    | some .accept => { cfg with halted := some true }
    | some .reject => { cfg with halted := some false }

theorem BSSMachine.stepAns_of_halted {M : RealBSSMachine} {ans : Bool} {cfg : BSSConfig} {b : Bool}
    (hh : cfg.halted = some b) : M.stepAns ans cfg = cfg := by
  simp [BSSMachine.stepAns, hh]

theorem BSSMachine.stepAns_of_none {M : RealBSSMachine} {ans : Bool} {cfg : BSSConfig}
    (hh : cfg.halted = none) (hc : M.code[cfg.pc]? = none) :
    M.stepAns ans cfg = { cfg with halted := some false } := by
  simp [BSSMachine.stepAns, hh, hc]

theorem BSSMachine.stepAns_of_some {M : RealBSSMachine} {ans : Bool} {cfg : BSSConfig}
    {inst : BSSInstr ℝ} (hh : cfg.halted = none) (hc : M.code[cfg.pc]? = some inst) :
    M.stepAns ans cfg =
      match inst with
      | .const r c next => { cfg with regs := Function.update cfg.regs r c, pc := next }
      | .copy d s next => { cfg with regs := Function.update cfg.regs d (cfg.regs s), pc := next }
      | .add d a b next =>
          { cfg with regs := Function.update cfg.regs d (cfg.regs a + cfg.regs b), pc := next }
      | .sub d a b next =>
          { cfg with regs := Function.update cfg.regs d (cfg.regs a - cfg.regs b), pc := next }
      | .mul d a b next =>
          { cfg with regs := Function.update cfg.regs d (cfg.regs a * cfg.regs b), pc := next }
      | .div d a b next =>
          if cfg.regs b = 0 then { cfg with halted := some false }
          else
            { cfg with regs := Function.update cfg.regs d (cfg.regs a / cfg.regs b), pc := next }
      | .load r next =>
          { cfg with regs := Function.update cfg.regs r (cfg.tape cfg.head), pc := next }
      | .loadWitness r next =>
          { cfg with regs := Function.update cfg.regs r (cfg.wit cfg.head), pc := next }
      | .store r next =>
          { cfg with tape := Function.update cfg.tape cfg.head (cfg.regs r), pc := next }
      | .moveLeft next => { cfg with head := cfg.head - 1, pc := next }
      | .moveRight next => { cfg with head := cfg.head + 1, pc := next }
      | .branchGe r nextGe nextLt =>
          { cfg with pc := if 0 ≤ cfg.regs r then nextGe else nextLt }
      | .queryClear next => { cfg with qlen := 0, pc := next }
      | .queryPush r next =>
          { cfg with
            qtape := Function.update cfg.qtape cfg.qlen (cfg.regs r)
            qlen := cfg.qlen + 1
            pc := next }
      | .queryOracle nextYes nextNo =>
          { cfg with qlen := 0, pc := if ans then nextYes else nextNo }
      | .accept => { cfg with halted := some true }
      | .reject => { cfg with halted := some false } := by
  cases inst <;> simp [BSSMachine.stepAns, hh, hc]

/-- `stepAns` coincides with `step A` whenever `ans` agrees with oracle `A` on any executed
`queryOracle` instruction. -/
theorem BSSMachine.stepAns_eq_step {M : RealBSSMachine} {A : Set (List ℝ)} {ans : Bool}
    {cfg : BSSConfig}
    (hq : cfg.halted = none →
      (∃ nY nN, M.code[cfg.pc]? = some (.queryOracle nY nN)) →
      (cfg.currentQuery ∈ A ↔ ans = true)) :
    M.stepAns ans cfg = M.step A cfg := by
  cases hh : cfg.halted with
  | some b => rw [M.stepAns_of_halted hh, M.step_of_halted hh]
  | none =>
    cases hc : M.code[cfg.pc]? with
    | none => rw [M.stepAns_of_none hh hc, M.step_of_none hh hc]
    | some inst =>
      rw [M.stepAns_of_some hh hc]
      cases inst with
      | const r c next => rw [M.step_const hh hc]
      | copy d s next => rw [M.step_copy hh hc]
      | add d a b next => rw [M.step_add hh hc]
      | sub d a b next => rw [M.step_sub hh hc]
      | mul d a b next => rw [M.step_mul hh hc]
      | div d a b next => rw [M.step_div hh hc]
      | load r next => rw [M.step_load hh hc]
      | loadWitness r next => rw [M.step_loadWitness hh hc]
      | store r next => rw [M.step_store hh hc]
      | moveLeft next => rw [M.step_moveLeft hh hc]
      | moveRight next => rw [M.step_moveRight hh hc]
      | branchGe r g l => rw [M.step_branchGe hh hc]
      | queryClear next => rw [M.step_queryClear hh hc]
      | queryPush r next => rw [M.step_queryPush hh hc]
      | queryOracle nY nN =>
        rw [M.step_queryOracle hh hc]
        have hiff := hq hh ⟨nY, nN, hc⟩
        by_cases hmem : cfg.currentQuery ∈ A
        · simp [hmem, hiff.mp hmem]
        · have hf : ans = false := by
            cases h : ans
            · rfl
            · exact absurd (hiff.mpr h) hmem
          simp [hmem, hf]
      | accept => rw [M.step_accept hh hc]
      | reject => rw [M.step_reject hh hc]

/-- Run `M` on `(y, z)` for `t` steps using oracle answers from `sched`. -/
@[expose] noncomputable def BSSMachine.runWithSched (M : RealBSSMachine)
    (sched : List StepQuerySpec) (y z : List ℝ) : ℕ → BSSConfig
  | 0 => BSSConfig.init y z
  | t + 1 => M.stepAns (sched.getD t (.nonBit 0)).answer (M.runWithSched sched y z t)

@[simp] theorem BSSMachine.runWithSched_zero (M : RealBSSMachine) (sched : List StepQuerySpec)
    (y z : List ℝ) : M.runWithSched sched y z 0 = BSSConfig.init y z := rfl

@[simp] theorem BSSMachine.runWithSched_succ (M : RealBSSMachine) (sched : List StepQuerySpec)
    (y z : List ℝ) (t : ℕ) :
    M.runWithSched sched y z (t + 1) =
      M.stepAns (sched.getD t (.nonBit 0)).answer (M.runWithSched sched y z t) := rfl

/-- Every oracle query issued during steps `0 .. T - 1` matches `sched`. -/
@[expose] def BSSMachine.AllQueriesMatch (M : RealBSSMachine) (sched : List StepQuerySpec)
    (y z : List ℝ) (T : ℕ) : Prop :=
  ∀ t < T,
    (M.runWithSched sched y z t).halted = none →
    (∃ nY nN, M.code[(M.runWithSched sched y z t).pc]? = some (.queryOracle nY nN)) →
    (sched.getD t (.nonBit 0)).Matches (M.runWithSched sched y z t).currentQuery

/-- `M` accepts `(y, z)` within `T` steps under schedule `sched`, with every executed oracle query
matching `sched`. -/
@[expose] def BSSMachine.AcceptsWithSched (M : RealBSSMachine) (sched : List StepQuerySpec)
    (y z : List ℝ) (T : ℕ) : Prop :=
  M.AllQueriesMatch sched y z T ∧ (M.runWithSched sched y z T).halted = some true

/-- Head position and query length stay `≤ t` under `runWithSched`. -/
theorem BSSMachine.runWithSched_head_and_qlen_le (M : RealBSSMachine)
    (sched : List StepQuerySpec) (y z : List ℝ) (t : ℕ) :
    (M.runWithSched sched y z t).head ≤ t ∧ (M.runWithSched sched y z t).qlen ≤ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [BSSMachine.runWithSched_succ]
    unfold BSSMachine.stepAns
    cases (M.runWithSched sched y z t).halted with
    | some _ => exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
    | none =>
      cases M.code[(M.runWithSched sched y z t).pc]? with
      | none => exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
      | some inst =>
        cases inst <;> dsimp only
        all_goals try exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
        · split_ifs <;> exact ⟨Nat.le_succ_of_le ih.1, Nat.le_succ_of_le ih.2⟩
        · exact ⟨by omega, Nat.le_succ_of_le ih.2⟩
        · exact ⟨by omega, Nat.le_succ_of_le ih.2⟩
        · exact ⟨Nat.le_succ_of_le ih.1, Nat.zero_le _⟩
        · exact ⟨Nat.le_succ_of_le ih.1, by omega⟩
        · exact ⟨Nat.le_succ_of_le ih.1, Nat.zero_le _⟩

/-- The witness tape never changes during `runWithSched`. -/
theorem BSSMachine.runWithSched_wit (M : RealBSSMachine) (sched : List StepQuerySpec)
    (y z : List ℝ) (t : ℕ) :
    (M.runWithSched sched y z t).wit = (BSSConfig.init y z).wit := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [BSSMachine.runWithSched_succ]
    unfold BSSMachine.stepAns
    cases (M.runWithSched sched y z t).halted with
    | some _ => exact ih
    | none =>
      cases M.code[(M.runWithSched sched y z t).pc]? with
      | none => exact ih
      | some inst =>
        cases inst with
        | div _ _ _ _ => dsimp only; split_ifs <;> exact ih
        | _ => exact ih

/-- For an oracle-free machine, `runWithSched` agrees identically with `run`. -/
theorem BSSMachine.runWithSched_eq_run_of_isOracleFree {M : RealBSSMachine}
    (hfree : M.IsOracleFree) (A : Set (List ℝ)) (sched : List StepQuerySpec)
    (y z : List ℝ) (t : ℕ) :
    M.runWithSched sched y z t = M.run A y z t := by
  induction t with
  | zero => rw [BSSMachine.run_zero, BSSMachine.runWithSched_zero]
  | succ t ih =>
    rw [BSSMachine.run_succ, BSSMachine.runWithSched_succ, ih]
    exact M.stepAns_eq_step fun _ ⟨_, _, hc⟩ => absurd (hfree _ (List.mem_of_getElem? hc)) id

/-- For an oracle-free machine, `AcceptsWithSched` is equivalent to `AcceptsIn` for every schedule
and every oracle. -/
theorem acceptsWithSched_iff_acceptsIn_of_isOracleFree {M : RealBSSMachine}
    (hfree : M.IsOracleFree) (A : Set (List ℝ)) (sched : List StepQuerySpec)
    (y z : List ℝ) (T : ℕ) :
    M.AcceptsWithSched sched y z T ↔ M.AcceptsIn A y z T := by
  unfold BSSMachine.AcceptsWithSched
  rw [BSSMachine.acceptsIn_iff, BSSMachine.runWithSched_eq_run_of_isOracleFree hfree A sched y z T]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro t _ _ ⟨_, _, hcode⟩
  exact absurd (hfree _ (List.mem_of_getElem? hcode)) id

/-- Under a `B`-consistent matching schedule, `runWithSched` coincides with `run (bitsToReals '' B)`
at every step `t ≤ T`. -/
theorem BSSMachine.runWithSched_eq_run_of_consistent {M : RealBSSMachine}
    {B : Set (List Bool)} {sched : List StepQuerySpec} {y z : List ℝ} {T : ℕ}
    (hcon : ∀ t < T, (sched.getD t (.nonBit 0)).ConsistentWith B)
    (hmat : M.AllQueriesMatch sched y z T) :
    ∀ t ≤ T, M.runWithSched sched y z t = M.run (bitsToReals '' B) y z t := by
  intro t
  induction t with
  | zero => intro _; rw [BSSMachine.run_zero, BSSMachine.runWithSched_zero]
  | succ t ih =>
    intro ht
    have hlt : t < T := Nat.lt_of_succ_le ht
    have heq := ih (Nat.le_of_lt hlt)
    rw [BSSMachine.run_succ, BSSMachine.runWithSched_succ, heq]
    refine M.stepAns_eq_step fun hh hq => ?_
    have hm := hmat t hlt (by rwa [heq]) (by rwa [heq])
    rw [heq] at hm
    exact StepQuerySpec.matches_mem_bitsToReals_iff (hcon t hlt) hm

/-- Acceptance with oracle `bitsToReals '' B` is equivalent to the existence of a `T`-step
`B`-consistent bounded schedule under which `M` accepts. -/
theorem exists_sched_acceptsWithSched_iff_acceptsIn (M : RealBSSMachine)
    (B : Set (List Bool)) (y z : List ℝ) (T : ℕ) :
    M.AcceptsIn (bitsToReals '' B) y z T ↔
      ∃ sched : List StepQuerySpec,
        sched.length = T ∧
        (∀ s ∈ sched, s.ConsistentWith B ∧ s.SizeBound T) ∧
        M.AcceptsWithSched sched y z T := by
  constructor
  · intro hacc
    have hex : ∀ t : Fin T,
        ∃ spec : StepQuerySpec,
          spec.ConsistentWith B ∧
          spec.Matches (M.run (bitsToReals '' B) y z t.val).currentQuery ∧
          spec.SizeBound T := fun t => by
      refine StepQuerySpec.exists_matching B ?_
      rw [BSSConfig.currentQuery_length]
      exact (M.head_and_qlen_le (bitsToReals '' B) y z t.val).2.trans (Nat.le_of_lt t.isLt)
    let sched : List StepQuerySpec := List.ofFn fun t : Fin T => (hex t).choose
    have hlen : sched.length = T := List.length_ofFn
    have hget : ∀ t (ht : t < T), sched.getD t (.nonBit 0) = (hex ⟨t, ht⟩).choose := by
      intro t ht
      simp [sched, List.getD_eq_getElem?_getD, ht]
    have hrun : ∀ t ≤ T, M.runWithSched sched y z t = M.run (bitsToReals '' B) y z t := by
      intro t
      induction t with
      | zero => intro _; rw [BSSMachine.run_zero, BSSMachine.runWithSched_zero]
      | succ t ih =>
        intro ht
        have hlt : t < T := Nat.lt_of_succ_le ht
        have heq := ih (Nat.le_of_lt hlt)
        rw [BSSMachine.run_succ, BSSMachine.runWithSched_succ, heq, hget t hlt]
        refine M.stepAns_eq_step fun _ _ => ?_
        have hspec := (hex ⟨t, hlt⟩).choose_spec
        exact StepQuerySpec.matches_mem_bitsToReals_iff hspec.1 hspec.2.1
    refine ⟨sched, hlen, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hs
      exact ⟨(hex t).choose_spec.1, (hex t).choose_spec.2.2⟩
    · intro t ht _ _
      rw [hget t ht, hrun t (Nat.le_of_lt ht)]
      exact (hex ⟨t, ht⟩).choose_spec.2.1
    · rw [hrun T le_rfl]
      exact (BSSMachine.acceptsIn_iff ..).mp hacc
  · rintro ⟨sched, hlen, hmem, hmat, hacc⟩
    have hcon : ∀ t < T, (sched.getD t (.nonBit 0)).ConsistentWith B := by
      intro t ht
      have hlt : t < sched.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact (hmem _ (List.getElem_mem hlt)).1
    rw [BSSMachine.acceptsIn_iff,
      ← BSSMachine.runWithSched_eq_run_of_consistent hcon hmat T le_rfl]
    exact hacc

/-! ### Variable layout and quadratic constraint combinators -/

/-- Flat variable index layout for the `T`-step arithmetization of a rational BSS machine `M` on
inputs of length `n`. -/
structure ArithLayout where
  /-- Code length `C = M.code.length`. -/
  C : ℕ
  /-- Number of registers `R = M.numRegs`. -/
  R : ℕ
  /-- Input length `n`. -/
  n : ℕ
  /-- Step bound `T`. -/
  T : ℕ

/-- Build the `ArithLayout` for `(M, n, T)`. -/
@[expose] def ArithLayout.of (M : RationalBSSMachine) (n T : ℕ) : ArithLayout :=
  ⟨M.code.length, M.numRegs, n, T⟩

@[simp] theorem ArithLayout.of_C (M : RationalBSSMachine) (n T : ℕ) :
    (ArithLayout.of M n T).C = M.code.length := rfl
@[simp] theorem ArithLayout.of_R (M : RationalBSSMachine) (n T : ℕ) :
    (ArithLayout.of M n T).R = M.numRegs := rfl
@[simp] theorem ArithLayout.of_n (M : RationalBSSMachine) (n T : ℕ) :
    (ArithLayout.of M n T).n = n := rfl
@[simp] theorem ArithLayout.of_T (M : RationalBSSMachine) (n T : ℕ) :
    (ArithLayout.of M n T).T = T := rfl

/-- Number of control states (`0 .. C - 1` running, `C` out-of-range pc, `C + 1` accept, `C + 2`
reject). -/
@[expose] def ArithLayout.S (L : ArithLayout) : ℕ := L.C + 3

/-- Number of reachable head positions (`0 .. T`). -/
@[expose] def ArithLayout.H (L : ArithLayout) : ℕ := L.T + 1

/-- Number of relevant work tape cells (`0 .. max n T`). -/
@[expose] def ArithLayout.W (L : ArithLayout) : ℕ := max (L.n + 1) (L.T + 1)

/-- Number of query buffer lengths and query cells (`0 .. T`). -/
@[expose] def ArithLayout.Q (L : ArithLayout) : ℕ := L.T + 1

theorem ArithLayout.lt_S_iff (L : ArithLayout) (s : ℕ) : s < L.S ↔ s < L.C + 3 := Iff.rfl
theorem ArithLayout.lt_H_iff (L : ArithLayout) (h : ℕ) : h < L.H ↔ h ≤ L.T := by
  unfold ArithLayout.H; omega
theorem ArithLayout.lt_Q_iff (L : ArithLayout) (q : ℕ) : q < L.Q ↔ q ≤ L.T := by
  unfold ArithLayout.Q; omega
theorem ArithLayout.lt_W_iff (L : ArithLayout) (j : ℕ) : j < L.W ↔ j ≤ L.n ∨ j ≤ L.T := by
  unfold ArithLayout.W; omega

/-- Clamped program counter (`min p C`). -/
@[expose] def clampPC (C p : ℕ) : ℕ := min p C

theorem clampPC_of_le {C p : ℕ} (h : p ≤ C) : clampPC C p = p := Nat.min_eq_left h
theorem clampPC_of_ge {C p : ℕ} (h : C ≤ p) : clampPC C p = C := Nat.min_eq_right h
theorem clampPC_le (C p : ℕ) : clampPC C p ≤ C := Nat.min_le_right p C
theorem clampPC_le_self (C p : ℕ) : clampPC C p ≤ p := Nat.min_le_left p C

/-- Control-state index (`< C + 3`) of a `BSSConfig`. -/
@[expose] def configStateIdx (C : ℕ) (cfg : BSSConfig) : ℕ :=
  match cfg.halted with
  | none => clampPC C cfg.pc
  | some true => C + 1
  | some false => C + 2

theorem configStateIdx_of_halted_none {C : ℕ} {cfg : BSSConfig} (hh : cfg.halted = none) :
    configStateIdx C cfg = clampPC C cfg.pc := by simp [configStateIdx, hh]

theorem configStateIdx_of_halted_true {C : ℕ} {cfg : BSSConfig} (hh : cfg.halted = some true) :
    configStateIdx C cfg = C + 1 := by simp [configStateIdx, hh]

theorem configStateIdx_of_halted_false {C : ℕ} {cfg : BSSConfig} (hh : cfg.halted = some false) :
    configStateIdx C cfg = C + 2 := by simp [configStateIdx, hh]

/-- `configStateIdx C cfg` is always strictly less than `C + 3`. -/
theorem configStateIdx_lt (C : ℕ) (cfg : BSSConfig) : configStateIdx C cfg < C + 3 := by
  unfold configStateIdx clampPC
  cases hh : cfg.halted with
  | none => exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  | some b => cases b <;> dsimp only <;> omega

/-- Offset of head one-hot variables. -/
@[expose] def ArithLayout.offHead (L : ArithLayout) : ℕ := (L.T + 1) * L.S
/-- Offset of register variables. -/
@[expose] def ArithLayout.offReg (L : ArithLayout) : ℕ := L.offHead + (L.T + 1) * L.H
/-- Offset of work-tape variables. -/
@[expose] def ArithLayout.offTape (L : ArithLayout) : ℕ := L.offReg + (L.T + 1) * L.R
/-- Offset of query-length one-hot variables. -/
@[expose] def ArithLayout.offQlen (L : ArithLayout) : ℕ := L.offTape + (L.T + 1) * L.W
/-- Offset of query-tape variables. -/
@[expose] def ArithLayout.offQtape (L : ArithLayout) : ℕ := L.offQlen + (L.T + 1) * L.Q
/-- Offset of read-only witness variables. -/
@[expose] def ArithLayout.offWit (L : ArithLayout) : ℕ := L.offQtape + (L.T + 1) * L.Q
/-- Offset of per-step scalar auxiliary variables. -/
@[expose] def ArithLayout.offAux (L : ArithLayout) : ℕ := L.offWit + L.H
/-- Offset of per-step division-write flags. -/
@[expose] def ArithLayout.offDivW (L : ArithLayout) : ℕ := L.offAux + L.T * 18
/-- Offset of per-step store-at-cell flags. -/
@[expose] def ArithLayout.offDoSt (L : ArithLayout) : ℕ := L.offDivW + L.T * L.R
/-- Offset of per-step query-push-at-index flags. -/
@[expose] def ArithLayout.offDoPu (L : ArithLayout) : ℕ := L.offDoSt + L.T * L.H
/-- Total number of real variables in the arithmetization. -/
@[expose] def ArithLayout.numVars (L : ArithLayout) : ℕ := L.offDoPu + L.T * L.Q

/-- Expanded polynomial expression for `L.offTape`. -/
theorem ArithLayout.offTape_eq (L : ArithLayout) :
    L.offTape = (L.T + 1) * (L.C + 3) + (L.T + 1) * (L.T + 1) + (L.T + 1) * L.R := rfl

/-- Monotonicity chain of block offsets in `ArithLayout`. -/
theorem ArithLayout.offsets_le (L : ArithLayout) :
    L.offHead ≤ L.offReg ∧ L.offReg ≤ L.offTape ∧ L.offTape ≤ L.offQlen ∧
    L.offQlen ≤ L.offQtape ∧ L.offQtape ≤ L.offWit ∧ L.offWit ≤ L.offAux ∧
    L.offAux ≤ L.offDivW ∧ L.offDivW ≤ L.offDoSt ∧ L.offDoSt ≤ L.offDoPu ∧
    L.offDoPu ≤ L.numVars := by
  unfold numVars offDoPu offDoSt offDivW offAux offWit offQtape offQlen offTape offReg
  omega

/-- Variable index for control state `s` at step `t`. -/
@[expose] def ArithLayout.vState (L : ArithLayout) (t s : ℕ) : ℕ := t * L.S + s
/-- Variable index for head position `h` at step `t`. -/
@[expose] def ArithLayout.vHead (L : ArithLayout) (t h : ℕ) : ℕ := L.offHead + t * L.H + h
/-- Variable index for register `r` at step `t`. -/
@[expose] def ArithLayout.vReg (L : ArithLayout) (t r : ℕ) : ℕ := L.offReg + t * L.R + r
/-- Variable index for work tape cell `j` at step `t`. -/
@[expose] def ArithLayout.vTape (L : ArithLayout) (t j : ℕ) : ℕ := L.offTape + t * L.W + j
/-- Variable index for query length `q` at step `t`. -/
@[expose] def ArithLayout.vQlen (L : ArithLayout) (t q : ℕ) : ℕ := L.offQlen + t * L.Q + q
/-- Variable index for query tape cell `q` at step `t`. -/
@[expose] def ArithLayout.vQtape (L : ArithLayout) (t q : ℕ) : ℕ := L.offQtape + t * L.Q + q
/-- Variable index for witness cell `h`. -/
@[expose] def ArithLayout.vWit (L : ArithLayout) (h : ℕ) : ℕ := L.offWit + h
/-- Variable index for per-step scalar auxiliary `a < 18` at step `t`. -/
@[expose] def ArithLayout.vAux (L : ArithLayout) (t a : ℕ) : ℕ := L.offAux + t * 18 + a
/-- Variable index for division-write indicator `(t, r)`. -/
@[expose] def ArithLayout.vDivW (L : ArithLayout) (t r : ℕ) : ℕ := L.offDivW + t * L.R + r
/-- Variable index for store-at-cell indicator `(t, h)`. -/
@[expose] def ArithLayout.vDoSt (L : ArithLayout) (t h : ℕ) : ℕ := L.offDoSt + t * L.H + h
/-- Variable index for query-push indicator `(t, q)`. -/
@[expose] def ArithLayout.vDoPu (L : ArithLayout) (t q : ℕ) : ℕ := L.offDoPu + t * L.Q + q

/-- Helper for 2D flat array index bounds. -/
theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d := by
  have h1 : (a + 1) * d ≤ c * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, one_mul] at h1
  omega

/-- Division/modulo recovery for 2D flat array indices. -/
theorem div_mod_of_lt {t s k : ℕ} (hs : s < k) :
    (t * k + s) / k = t ∧ (t * k + s) % k = s := by
  have hk : 0 < k := by omega
  constructor
  · rw [mul_comm t k, Nat.mul_add_div hk, Nat.div_eq_of_lt hs, add_zero]
  · rw [mul_comm t k, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]

theorem ArithLayout.vState_bounds (L : ArithLayout) {t s : ℕ} (ht : t ≤ L.T) (hs : s < L.S) :
    L.vState t s < L.offHead ∧ L.vState t s / L.S = t ∧ L.vState t s % L.S = s :=
  ⟨mul_add_lt_mul (show t < L.T + 1 by omega) hs, div_mod_of_lt hs⟩

theorem ArithLayout.vHead_bounds (L : ArithLayout) {t h : ℕ} (ht : t ≤ L.T) (hh : h < L.H) :
    L.offHead ≤ L.vHead t h ∧ L.vHead t h < L.offReg ∧ L.vHead t h - L.offHead = t * L.H + h := by
  have h1 : t * L.H + h < (L.T + 1) * L.H := mul_add_lt_mul (show t < L.T + 1 by omega) hh
  unfold vHead offReg; omega

theorem ArithLayout.vReg_bounds (L : ArithLayout) {t r : ℕ} (ht : t ≤ L.T) (hr : r < L.R) :
    L.offReg ≤ L.vReg t r ∧ L.vReg t r < L.offTape ∧ L.vReg t r - L.offReg = t * L.R + r := by
  have h1 : t * L.R + r < (L.T + 1) * L.R := mul_add_lt_mul (show t < L.T + 1 by omega) hr
  unfold vReg offTape; omega

theorem ArithLayout.vTape_bounds (L : ArithLayout) {t j : ℕ} (ht : t ≤ L.T) (hj : j < L.W) :
    L.offTape ≤ L.vTape t j ∧ L.vTape t j < L.offQlen ∧ L.vTape t j - L.offTape = t * L.W + j := by
  have h1 : t * L.W + j < (L.T + 1) * L.W := mul_add_lt_mul (show t < L.T + 1 by omega) hj
  unfold vTape offQlen; omega

theorem ArithLayout.vTape_zero (L : ArithLayout) (j : ℕ) : L.vTape 0 j = L.offTape + j := by
  unfold vTape; omega

theorem ArithLayout.vQlen_bounds (L : ArithLayout) {t q : ℕ} (ht : t ≤ L.T) (hq : q < L.Q) :
    L.offQlen ≤ L.vQlen t q ∧ L.vQlen t q < L.offQtape ∧
    L.vQlen t q - L.offQlen = t * L.Q + q := by
  have h1 : t * L.Q + q < (L.T + 1) * L.Q := mul_add_lt_mul (show t < L.T + 1 by omega) hq
  unfold vQlen offQtape; omega

theorem ArithLayout.vQtape_bounds (L : ArithLayout) {t q : ℕ} (ht : t ≤ L.T) (hq : q < L.Q) :
    L.offQtape ≤ L.vQtape t q ∧ L.vQtape t q < L.offWit ∧
    L.vQtape t q - L.offQtape = t * L.Q + q := by
  have h1 : t * L.Q + q < (L.T + 1) * L.Q := mul_add_lt_mul (show t < L.T + 1 by omega) hq
  unfold vQtape offWit; omega

theorem ArithLayout.vWit_bounds (L : ArithLayout) {h : ℕ} (hh : h < L.H) :
    L.offWit ≤ L.vWit h ∧ L.vWit h < L.offAux ∧ L.vWit h - L.offWit = h := by
  unfold vWit offAux; omega

theorem ArithLayout.vAux_bounds (L : ArithLayout) {t a : ℕ} (ht : t < L.T) (ha : a < 18) :
    L.offAux ≤ L.vAux t a ∧ L.vAux t a < L.offDivW ∧ L.vAux t a - L.offAux = t * 18 + a := by
  have h1 : t * 18 + a < L.T * 18 := mul_add_lt_mul ht ha
  unfold vAux offDivW; omega

theorem ArithLayout.vDivW_bounds (L : ArithLayout) {t r : ℕ} (ht : t < L.T) (hr : r < L.R) :
    L.offDivW ≤ L.vDivW t r ∧ L.vDivW t r < L.offDoSt ∧
    L.vDivW t r - L.offDivW = t * L.R + r := by
  have h1 : t * L.R + r < L.T * L.R := mul_add_lt_mul ht hr
  unfold vDivW offDoSt; omega

theorem ArithLayout.vDoSt_bounds (L : ArithLayout) {t h : ℕ} (ht : t < L.T) (hh : h < L.H) :
    L.offDoSt ≤ L.vDoSt t h ∧ L.vDoSt t h < L.offDoPu ∧
    L.vDoSt t h - L.offDoSt = t * L.H + h := by
  have h1 : t * L.H + h < L.T * L.H := mul_add_lt_mul ht hh
  unfold vDoSt offDoPu; omega

theorem ArithLayout.vDoPu_bounds (L : ArithLayout) {t q : ℕ} (ht : t < L.T) (hq : q < L.Q) :
    L.offDoPu ≤ L.vDoPu t q ∧ L.vDoPu t q < L.numVars ∧
    L.vDoPu t q - L.offDoPu = t * L.Q + q := by
  have h1 : t * L.Q + q < L.T * L.Q := mul_add_lt_mul ht hq
  unfold vDoPu numVars; omega

theorem ArithLayout.vState_lt (L : ArithLayout) {t s : ℕ} (ht : t ≤ L.T) (hs : s < L.S) :
    L.vState t s < L.numVars := by
  have := L.vState_bounds ht hs; have := L.offsets_le; omega

theorem ArithLayout.vHead_lt (L : ArithLayout) {t h : ℕ} (ht : t ≤ L.T) (hh : h < L.H) :
    L.vHead t h < L.numVars := by
  have := L.vHead_bounds ht hh; have := L.offsets_le; omega

theorem ArithLayout.vReg_lt (L : ArithLayout) {t r : ℕ} (ht : t ≤ L.T) (hr : r < L.R) :
    L.vReg t r < L.numVars := by
  have := L.vReg_bounds ht hr; have := L.offsets_le; omega

theorem ArithLayout.vTape_lt (L : ArithLayout) {t j : ℕ} (ht : t ≤ L.T) (hj : j < L.W) :
    L.vTape t j < L.numVars := by
  have := L.vTape_bounds ht hj; have := L.offsets_le; omega

theorem ArithLayout.vQlen_lt (L : ArithLayout) {t q : ℕ} (ht : t ≤ L.T) (hq : q < L.Q) :
    L.vQlen t q < L.numVars := by
  have := L.vQlen_bounds ht hq; have := L.offsets_le; omega

theorem ArithLayout.vQtape_lt (L : ArithLayout) {t q : ℕ} (ht : t ≤ L.T) (hq : q < L.Q) :
    L.vQtape t q < L.numVars := by
  have := L.vQtape_bounds ht hq; have := L.offsets_le; omega

theorem ArithLayout.vWit_lt (L : ArithLayout) {h : ℕ} (hh : h < L.H) :
    L.vWit h < L.numVars := by
  have := L.vWit_bounds hh; have := L.offsets_le; omega

theorem ArithLayout.vAux_lt (L : ArithLayout) {t a : ℕ} (ht : t < L.T) (ha : a < 18) :
    L.vAux t a < L.numVars := by
  have := L.vAux_bounds ht ha; have := L.offsets_le; omega

theorem ArithLayout.vDivW_lt (L : ArithLayout) {t r : ℕ} (ht : t < L.T) (hr : r < L.R) :
    L.vDivW t r < L.numVars := by
  have := L.vDivW_bounds ht hr; have := L.offsets_le; omega

theorem ArithLayout.vDoSt_lt (L : ArithLayout) {t h : ℕ} (ht : t < L.T) (hh : h < L.H) :
    L.vDoSt t h < L.numVars := by
  have := L.vDoSt_bounds ht hh; have := L.offsets_le; omega

theorem ArithLayout.vDoPu_lt (L : ArithLayout) {t q : ℕ} (ht : t < L.T) (hq : q < L.Q) :
    L.vDoPu t q < L.numVars := by
  have := L.vDoPu_bounds ht hq; have := L.offsets_le; omega

/-! ### Helper evaluation of total assignments on `QuadPoly` -/

/-- Extend `x : Fin m → ℝ` by `0` outside `Fin m`. -/
@[expose] def padVal {m : ℕ} (x : Fin m → ℝ) (i : ℕ) : ℝ :=
  if h : i < m then x ⟨i, h⟩ else 0

theorem padVal_of_lt {m : ℕ} (x : Fin m → ℝ) {i : ℕ} (h : i < m) :
    padVal x i = x ⟨i, h⟩ := by
  simp [padVal, h]

theorem eval_eq_padVal {m : ℕ} (x : Fin m → ℝ) (p : QuadPoly) :
    p.eval x = (p.const : ℝ) +
      (p.lin.map fun t => (t.2 : ℝ) * padVal x t.1).sum +
      (p.quad.map fun t => (t.2 : ℝ) * padVal x t.1.1 * padVal x t.1.2).sum := by
  cases p with
  | mk const lin quad =>
    rw [QuadPoly.eval_mk]
    congr 1
    · congr 1
      refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      unfold padVal
      split_ifs <;> simp
    · refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
      unfold padVal
      split_ifs with h1 h2 h3 <;> simp_all

/-- Construct the equation `v = const + lin + quad` as a `QuadPoly`. -/
@[expose] def qpAssign (v : ℕ) (c : ℚ) (lin : List (ℕ × ℚ))
    (quad : List ((ℕ × ℕ) × ℚ)) : QuadPoly :=
  ⟨c, (v, -1) :: lin, quad⟩

@[simp] theorem qpAssign_const (v : ℕ) (c : ℚ) (lin : List (ℕ × ℚ))
    (quad : List ((ℕ × ℕ) × ℚ)) : (qpAssign v c lin quad).const = c := rfl
@[simp] theorem qpAssign_lin (v : ℕ) (c : ℚ) (lin : List (ℕ × ℚ))
    (quad : List ((ℕ × ℕ) × ℚ)) : (qpAssign v c lin quad).lin = (v, -1) :: lin := rfl
@[simp] theorem qpAssign_quad (v : ℕ) (c : ℚ) (lin : List (ℕ × ℚ))
    (quad : List ((ℕ × ℕ) × ℚ)) : (qpAssign v c lin quad).quad = quad := rfl

theorem eval_qpAssign_eq_zero {m : ℕ} (x : Fin m → ℝ) (v : ℕ) (c : ℚ)
    (lin : List (ℕ × ℚ)) (quad : List ((ℕ × ℕ) × ℚ)) :
    (qpAssign v c lin quad).eval x = 0 ↔
      padVal x v = (c : ℝ) +
        (lin.map fun t => (t.2 : ℝ) * padVal x t.1).sum +
        (quad.map fun t => (t.2 : ℝ) * padVal x t.1.1 * padVal x t.1.2).sum := by
  rw [eval_eq_padVal]
  simp only [qpAssign_const, qpAssign_lin, qpAssign_quad, List.map_cons, List.sum_cons,
    Rat.cast_neg, Rat.cast_one, neg_one_mul]
  constructor <;> intro h <;> linarith

/-- Construct the Boolean constraint `v * (v - 1) = 0`. -/
@[expose] def qpBool (v : ℕ) : QuadPoly :=
  ⟨0, [(v, -1)], [((v, v), 1)]⟩

@[simp] theorem qpBool_const (v : ℕ) : (qpBool v).const = 0 := rfl
@[simp] theorem qpBool_lin (v : ℕ) : (qpBool v).lin = [(v, -1)] := rfl
@[simp] theorem qpBool_quad (v : ℕ) : (qpBool v).quad = [((v, v), 1)] := rfl

theorem eval_qpBool_eq_zero {m : ℕ} (x : Fin m → ℝ) (v : ℕ) :
    (qpBool v).eval x = 0 ↔ padVal x v = 0 ∨ padVal x v = 1 := by
  rw [eval_eq_padVal]
  simp only [qpBool_const, qpBool_lin, qpBool_quad, Rat.cast_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Rat.cast_neg, Rat.cast_one, zero_add, add_zero, one_mul,
    neg_one_mul]
  have hfac : -(padVal x v) + padVal x v * padVal x v = padVal x v * (padVal x v - 1) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero]

/-- Construct the linear equality `v = c`. -/
@[expose] def qpConst (v : ℕ) (c : ℚ) : QuadPoly :=
  ⟨-c, [(v, 1)], []⟩

@[simp] theorem qpConst_const (v : ℕ) (c : ℚ) : (qpConst v c).const = -c := rfl
@[simp] theorem qpConst_lin (v : ℕ) (c : ℚ) : (qpConst v c).lin = [(v, 1)] := rfl
@[simp] theorem qpConst_quad (v : ℕ) (c : ℚ) : (qpConst v c).quad = [] := rfl

theorem eval_qpConst_eq_zero {m : ℕ} (x : Fin m → ℝ) (v : ℕ) (c : ℚ) :
    (qpConst v c).eval x = 0 ↔ padVal x v = (c : ℝ) := by
  rw [eval_eq_padVal]
  simp only [qpConst_const, qpConst_lin, qpConst_quad, Rat.cast_neg, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Rat.cast_one, one_mul, add_zero]
  constructor <;> intro h <;> linarith

/-- Construct `a * b = c` (`a * b - c = 0`). -/
@[expose] def qpMulEq (a b c : ℕ) : QuadPoly :=
  ⟨0, [(c, -1)], [((a, b), 1)]⟩

@[simp] theorem qpMulEq_const (a b c : ℕ) : (qpMulEq a b c).const = 0 := rfl
@[simp] theorem qpMulEq_lin (a b c : ℕ) : (qpMulEq a b c).lin = [(c, -1)] := rfl
@[simp] theorem qpMulEq_quad (a b c : ℕ) : (qpMulEq a b c).quad = [((a, b), 1)] := rfl

theorem eval_qpMulEq_eq_zero {m : ℕ} (x : Fin m → ℝ) (a b c : ℕ) :
    (qpMulEq a b c).eval x = 0 ↔ padVal x a * padVal x b = padVal x c := by
  rw [eval_eq_padVal]
  simp only [qpMulEq_const, qpMulEq_lin, qpMulEq_quad, Rat.cast_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Rat.cast_neg, Rat.cast_one, zero_add, add_zero, one_mul,
    neg_one_mul]
  constructor <;> intro h <;> linarith

/-- Construct `(1 - flag) * val = 0`. -/
@[expose] def qpComplMulZero (flag val : ℕ) : QuadPoly :=
  ⟨0, [(val, 1)], [((flag, val), -1)]⟩

theorem eval_qpComplMulZero_eq_zero {m : ℕ} (x : Fin m → ℝ) (flag val : ℕ) :
    (qpComplMulZero flag val).eval x = 0 ↔ (1 - padVal x flag) * padVal x val = 0 := by
  rw [eval_eq_padVal]
  simp only [qpComplMulZero, Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Rat.cast_one, Rat.cast_neg, zero_add, add_zero, one_mul, neg_one_mul]
  have : padVal x val + -(padVal x flag) * padVal x val = (1 - padVal x flag) * padVal x val := by
    ring
  rw [this]

/-! ### Auxiliary scalar slot indices -/

/-- Auxiliary scalar slot index `0`: division-success flag. -/
abbrev aDivOk : ℕ := 0
/-- Auxiliary scalar slot index `1`: multiplicative inverse of divisor. -/
abbrev aDivInv : ℕ := 1
/-- Auxiliary scalar slot index `2`: division denominator value. -/
abbrev aDivDen : ℕ := 2
/-- Auxiliary scalar slot index `3`: division numerator value. -/
abbrev aDivNum : ℕ := 3
/-- Auxiliary scalar slot index `4`: division quotient value. -/
abbrev aDivQuot : ℕ := 4
/-- Auxiliary scalar slot index `5`: first multiplication operand. -/
abbrev aMulA : ℕ := 5
/-- Auxiliary scalar slot index `6`: second multiplication operand. -/
abbrev aMulB : ℕ := 6
/-- Auxiliary scalar slot index `7`: multiplication product value. -/
abbrev aMulProd : ℕ := 7
/-- Auxiliary scalar slot index `8`: loaded tape value at head position. -/
abbrev aHeadVal : ℕ := 8
/-- Auxiliary scalar slot index `9`: loaded witness value at head position. -/
abbrev aWitVal : ℕ := 9
/-- Auxiliary scalar slot index `10`: stored tape value at head position. -/
abbrev aStoreVal : ℕ := 10
/-- Auxiliary scalar slot index `11`: branch test register value. -/
abbrev aBrVal : ℕ := 11
/-- Auxiliary scalar slot index `12`: branch `≥ 0` indicator bit. -/
abbrev aBrGe : ℕ := 12
/-- Auxiliary scalar slot index `13`: branch nonnegativity square witness. -/
abbrev aBrSq : ℕ := 13
/-- Auxiliary scalar slot index `14`: branch strict-inequality inverse witness. -/
abbrev aBrInv : ℕ := 14
/-- Auxiliary scalar slot index `15`: pushed oracle-query value. -/
abbrev aPushVal : ℕ := 15
/-- Auxiliary scalar slot index `16`: non-branch difference scratch value. -/
abbrev aNbDiff : ℕ := 16
/-- Auxiliary scalar slot index `17`: non-branch inverse scratch witness. -/
abbrev aNbInv : ℕ := 17

theorem toReal_code_getElem? (M : RationalBSSMachine) (pc : ℕ) :
    M.toReal.code[pc]? = M.code[pc]?.map (BSSInstr.map ((↑) : ℚ → ℝ)) := by
  simp

theorem instr_regs_lt {M : RationalBSSMachine} {pc : ℕ} {inst : BSSInstr ℚ}
    (hcode : M.code[pc]? = some inst) : inst.maxReg < M.numRegs :=
  M.maxReg_lt_numRegs (List.mem_of_getElem? hcode)

end Papers.arxiv_2502_00680
