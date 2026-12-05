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

public import Papers.arxiv_2512_09374.CatalyticZipper
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith

/-!
# Implicit-Query Catalytic Machines and Explicit Oracle Compilation

Defines `CatalyticImplicitOracleMachine`, prefix/slice helpers for disjoint catalytic segments,
read-only query-bit specifications (`QReaderSpec`), and explicit oracle compilation (`toOracleQM`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### Implicit-Query Catalytic Machines & Prefix Isolation -/

/-- A `CatOp` is read-only if it never mutates `catTape`, `queryBuf`, or `output` and never calls
the oracle. -/
@[expose] def CatOp.IsReadOnly : CatOp → Prop
  | .nop => True
  | .readInput _ => True
  | .readCat _ => True
  | _ => False

theorem CatOp.IsReadOnly.isOracleFree {op : CatOp} (h : op.IsReadOnly) : op.IsOracleFree := by
  cases op <;> simp_all [CatOp.IsReadOnly, CatOp.IsOracleFree_eq]

/-- A `CatOp` is outer-allowed on catalytic prefix `[0, c1)` if it never accesses `queryBuf`, never
calls the oracle, and restricts any catalytic read/write to `< c1`. -/
@[expose] def CatOp.IsOuterAllowed (c1 : ℕ) : CatOp → Prop
  | .nop => True
  | .emitBit _ => True
  | .readInput _ => True
  | .readCat p => p < c1
  | .writeCat p _ => p < c1
  | .pushQuery _ => False
  | .askOracle => False

theorem CatOp.IsOuterAllowed.isOracleFree {c1 : ℕ} {op : CatOp} (h : op.IsOuterAllowed c1) :
    op.IsOracleFree := by
  cases op <;> simp_all [CatOp.IsOuterAllowed, CatOp.IsOracleFree_eq]

/-- Restrict a combined catalytic tape `τ : Fin (c1 + c2) → Bool` to its outer prefix `Fin c1`. -/
@[expose] def catPrefix {c1 c2 : ℕ} (τ : Fin (c1 + c2) → Bool) : Fin c1 → Bool :=
  fun i => τ ⟨i.val, by omega⟩

/-- Restrict a combined catalytic tape `τ : Fin (c1 + c2) → Bool` to its inner suffix starting at
`c1` of length `c2Req ≤ c2`. -/
@[expose] def catSlice {c1 c2 : ℕ} (τ : Fin (c1 + c2) → Bool) (c2Req : ℕ) (h : c2Req ≤ c2) :
    Fin c2Req → Bool :=
  fun i => τ ⟨c1 + i.val, by omega⟩

/-- Splice an updated outer prefix `τ1` and suffix `τ2` into `Fin (c1 + c2) → Bool`. -/
@[expose] def catSplice {c1 c2 : ℕ} (τ1 : Fin c1 → Bool) (τ2 : Fin c2 → Bool) :
    Fin (c1 + c2) → Bool :=
  fun i => if h : i.val < c1 then τ1 ⟨i.val, h⟩ else τ2 ⟨i.val - c1, by omega⟩

@[simp]
theorem catPrefix_catSplice {c1 c2 : ℕ} (τ1 : Fin c1 → Bool) (τ2 : Fin c2 → Bool) :
    catPrefix (catSplice τ1 τ2) = τ1 := by
  funext i; simp [catPrefix, catSplice, i.isLt]

@[simp]
theorem catSlice_catSplice {c1 c2 : ℕ} (τ1 : Fin c1 → Bool) (τ2 : Fin c2 → Bool) :
    catSlice (catSplice τ1 τ2) c2 le_rfl = τ2 := by
  funext ⟨i, hi⟩
  have hnot : ¬ (c1 + i < c1) := by omega
  simp [catSlice, catSplice, hnot]

theorem catSplice_prefix_slice {c1 c2 : ℕ} (τ : Fin (c1 + c2) → Bool) :
    catSplice (catPrefix τ) (catSlice τ c2 le_rfl) = τ := by
  funext ⟨i, hi⟩
  unfold catSplice catPrefix catSlice
  split_ifs with h
  · rfl
  · exact congrArg τ (Fin.ext (by dsimp only at h ⊢; omega))

theorem execCatOpSem_isReadOnly {A B : Set (List Bool)} {c1 c2 : ℕ}
    {input qb1 qb2 out1 out2 : List Bool} {τ : Fin (c1 + c2) → Bool} {op : CatOp}
    (hro : op.IsReadOnly)
    (hpos : op.scanPos < c1 ∨ op = .nop ∨ ∃ p, op = .readInput p) :
    let r1 := execCatOpSem A input (catPrefix τ) qb1 out1 op
    let r2 := execCatOpSem B input τ qb2 out2 op
    r1.1 = catPrefix τ ∧ r1.2.1 = qb1 ∧ r1.2.2.1 = out1 ∧
    r2.1 = τ ∧ r2.2.1 = qb2 ∧ r2.2.2.1 = out2 ∧ r2.2.2.2 = r1.2.2.2 := by
  cases op with
  | nop => simp [execCatOpSem_eq]
  | readInput p => simp [execCatOpSem_eq]
  | readCat p =>
    have hp : p < c1 := by
      rcases hpos with h | h | ⟨_, h⟩
      · simpa [CatOp.scanPos_eq] using h
      · cases h
      · cases h
    have hp2 : p < c1 + c2 := by omega
    simp [execCatOpSem_eq, hp, hp2, catPrefix]
  | emitBit _ | pushQuery _ | askOracle | writeCat _ _ => simp [CatOp.IsReadOnly] at hro

theorem execCatOpSem_isOuterAllowed {A B : Set (List Bool)} {c1 c2 : ℕ}
    {input qb out : List Bool} {τ1 : Fin c1 → Bool} {τ2 : Fin c2 → Bool} {op : CatOp}
    (hal : op.IsOuterAllowed c1) :
    let r1 := execCatOpSem A input τ1 [] out op
    let r2 := execCatOpSem B input (catSplice τ1 τ2) qb out op
    r2.1 = catSplice r1.1 τ2 ∧ r2.2.1 = qb ∧ r2.2.2.1 = r1.2.2.1 ∧ r2.2.2.2 = r1.2.2.2 := by
  cases op with
  | nop => simp [execCatOpSem_eq]
  | emitBit b => simp [execCatOpSem_eq]
  | readInput p => simp [execCatOpSem_eq]
  | readCat p =>
    have hp : p < c1 := hal
    have hp2 : p < c1 + c2 := by omega
    simp [execCatOpSem_eq, hp, hp2, catSplice]
  | writeCat p b =>
    have hp : p < c1 := hal
    have hp2 : p < c1 + c2 := by omega
    simp only [execCatOpSem_eq, hp, hp2, ↓reduceDIte, and_true]
    funext ⟨i, hi⟩
    unfold catSplice
    by_cases hlt : i < c1
    · simp only [hlt, ↓reduceDIte]
      by_cases hip : i = p
      · subst hip; simp
      · have h1 : (⟨i, hi⟩ : Fin (c1 + c2)) ≠ ⟨p, hp2⟩ := fun h => hip (congrArg Fin.val h)
        have h2 : (⟨i, hlt⟩ : Fin c1) ≠ ⟨p, hp⟩ := fun h => hip (congrArg Fin.val h)
        simp [hlt, Function.update_of_ne h1, Function.update_of_ne h2]
    · have h1 : (⟨i, hi⟩ : Fin (c1 + c2)) ≠ ⟨p, hp2⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp [hlt, Function.update_of_ne h1]
  | pushQuery _ | askOracle => simp [CatOp.IsOuterAllowed] at hal

/-- High-level catalytic machine whose oracle queries are read-only logspace-addressable from
`(input, outerState, τ₁)` via the read-only query-bit machine `qMachine`. -/
structure CatalyticImplicitOracleMachine (σ ρ : Type*) where
  /-- Initial outer state. -/
  init : σ
  /-- Hardware step: `some op` performs an outer-allowed `CatOp`; `none` invokes the oracle on
  the virtual query whose `pos`-th bit is computed by `qMachine` from `qInit (s, pos)`. -/
  stepOp : σ → Option CatOp
  /-- Outer state transition on the 1-bit reply (`Option Bool`). -/
  next : σ × Option Bool → σ
  /-- Outer halting predicate. -/
  halted : σ → Bool
  /-- Initial query-reader state for reading bit `pos` of the virtual query in outer state `s`. -/
  qInit : σ × ℕ → ρ
  /-- Read-only query-bit reader (must use only `nop`/`readInput`/`readCat` on `< c1`). -/
  qMachine : CatalyticOracleQueryMachine ρ
  /-- Decoded bit (`some b` for `pos < |q|`, `none` for `pos ≥ |q|`) from a halted reader state. -/
  qOut : ρ → Option Bool

namespace CatalyticImplicitOracleMachine

/-- Abstract configuration of an implicit-query catalytic machine on catalytic tape `Fin c1`. -/
structure Cfg (σ : Type*) (c1 : ℕ) where
  /-- Current high-level control state. -/
  state : σ
  /-- Current binary contents of the catalytic tape. -/
  catTape : Fin c1 → Bool
  /-- Accumulated write-only output bits. -/
  output : List Bool

/-- One abstract step of `M` relative to oracle `A` and virtual query function `qWord`. -/
@[expose] noncomputable def step {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ)
    (A : Set (List Bool)) {c1 : ℕ} (qWord : σ → (Fin c1 → Bool) → List Bool)
    (input : List Bool) (c : Cfg σ c1) : Cfg σ c1 :=
  let _ := Classical.propDecidable
  if M.halted c.state then c
  else match M.stepOp c.state with
    | some op =>
      let res := execCatOpSem ∅ input c.catTape [] c.output op
      ⟨M.next (c.state, res.2.2.2), res.1, res.2.2.1⟩
    | none =>
      ⟨M.next (c.state, some (decide (qWord c.state c.catTape ∈ A))), c.catTape, c.output⟩

/-- Run `M` for `t` abstract outer steps from `⟨M.init, τ, []⟩`. -/
@[expose] noncomputable def run {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ)
    (A : Set (List Bool)) {c1 : ℕ} (qWord : σ → (Fin c1 → Bool) → List Bool)
    (input : List Bool) (τ : Fin c1 → Bool) (t : ℕ) : Cfg σ c1 :=
  (M.step A qWord input)^[t] ⟨M.init, τ, []⟩

@[simp]
theorem run_zero {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ) (A : Set (List Bool))
    {c1 : ℕ} (qWord : σ → (Fin c1 → Bool) → List Bool) (input : List Bool) (τ : Fin c1 → Bool) :
    M.run A qWord input τ 0 = ⟨M.init, τ, []⟩ := rfl

theorem run_succ {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ) (A : Set (List Bool))
    {c1 : ℕ} (qWord : σ → (Fin c1 → Bool) → List Bool) (input : List Bool) (τ : Fin c1 → Bool)
    (t : ℕ) :
    M.run A qWord input τ (t + 1) = M.step A qWord input (M.run A qWord input τ t) :=
  Function.iterate_succ_apply' _ _ _

/-- Pointwise specification that `M.qMachine` read-only computes `(qWord s τ1)[pos]?` in at most
`Tq` steps, encoded state size `≤ Sq`, and scan position `≤ Pq` (with all `readCat` indices
`< c1`). -/
@[expose] def QReaderSpecAt {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ)
    (encR : ρ ↪ List Bool) {c1 : ℕ} (input : List Bool)
    (qWord : σ → (Fin c1 → Bool) → List Bool)
    (s : σ) (τ1 : Fin c1 → Bool) (Tq Sq Pq : ℕ) : Prop :=
  ∀ pos ≤ (qWord s τ1).length,
    ∃ tq ≤ Tq,
      let qRun := fun j => (M.qMachine.step ∅ input)^[j] ⟨M.qInit (s, pos), τ1, [], []⟩
      M.qMachine.halted (qRun tq).state = true ∧
      (∀ j < tq, M.qMachine.halted (qRun j).state = false) ∧
      M.qOut (qRun tq).state = (qWord s τ1)[pos]? ∧
      (∀ j ≤ tq, (encR (qRun j).state).length ≤ Sq) ∧
      (∀ j < tq, (M.qMachine.action (qRun j).state).IsReadOnly ∧
        (M.qMachine.action (qRun j).state).scanPos ≤ Pq ∧
        (∀ p, M.qMachine.action (qRun j).state = .readCat p → p < c1))

/-- Uniform specification that `M.qMachine` satisfies `QReaderSpecAt` for all `(s, τ1)`. -/
@[expose] def QReaderSpec {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ)
    (encR : ρ ↪ List Bool) {c1 : ℕ} (input : List Bool)
    (qWord : σ → (Fin c1 → Bool) → List Bool) (Tq Sq Pq : ℕ) : Prop :=
  ∀ (s : σ) (τ1 : Fin c1 → Bool), M.QReaderSpecAt encR input qWord s τ1 Tq Sq Pq

/-- Running a read-only `qMachine` on an extended tape `τ : Fin (c1 + c2) → Bool` with arbitrary
`qb, out` tracks the exact same states as running on `catPrefix τ` and leaves `τ, qb, out`
unchanged. -/
theorem qReader_run_ext {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ)
    (encR : ρ ↪ List Bool) {c1 c2 : ℕ} {A : Set (List Bool)} {input qb out : List Bool}
    {qWord : σ → (Fin c1 → Bool) → List Bool} {Tq Sq Pq : ℕ}
    (s : σ) (τ : Fin (c1 + c2) → Bool) (pos : ℕ)
    (hq : M.QReaderSpecAt encR input qWord s (catPrefix τ) Tq Sq Pq)
    (hpos : pos ≤ (qWord s (catPrefix τ)).length) :
    ∃ tq ≤ Tq,
      let qRun := fun j => (M.qMachine.step A input)^[j] ⟨M.qInit (s, pos), τ, qb, out⟩
      M.qMachine.halted (qRun tq).state = true ∧
      (∀ j < tq, M.qMachine.halted (qRun j).state = false) ∧
      M.qOut (qRun tq).state = (qWord s (catPrefix τ))[pos]? ∧
      (∀ j ≤ tq, (qRun j).catTape = τ ∧ (qRun j).queryBuf = qb ∧ (qRun j).output = out) ∧
      (∀ j ≤ tq, (encR (qRun j).state).length ≤ Sq) ∧
      (∀ j < tq, (M.qMachine.action (qRun j).state).IsReadOnly ∧
        (M.qMachine.action (qRun j).state).scanPos ≤ Pq) := by
  obtain ⟨tq, htq, hhalt, hpre, hout, hS, hact⟩ := hq pos hpos
  let baseRun := fun j => (M.qMachine.step ∅ input)^[j] ⟨M.qInit (s, pos), catPrefix τ, [], []⟩
  let extRun := fun j => (M.qMachine.step A input)^[j] ⟨M.qInit (s, pos), τ, qb, out⟩
  have hsync : ∀ j ≤ tq,
      (extRun j).state = (baseRun j).state ∧
      (extRun j).catTape = τ ∧ (extRun j).queryBuf = qb ∧ (extRun j).output = out ∧
      (baseRun j).catTape = catPrefix τ ∧ (baseRun j).queryBuf = [] ∧ (baseRun j).output = [] := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      obtain ⟨hst, hτ, hqb, ho, hbτ, hbq, hbo⟩ := ih (by omega)
      have hjlt : j < tq := by omega
      have hnh : M.qMachine.halted (baseRun j).state = false := hpre j hjlt
      obtain ⟨hro, _, hcatp⟩ := hact j hjlt
      have hposOk : (M.qMachine.action (baseRun j).state).scanPos < c1 ∨
          M.qMachine.action (baseRun j).state = .nop ∨
          ∃ p, M.qMachine.action (baseRun j).state = .readInput p := by
        cases h : M.qMachine.action (baseRun j).state with
        | nop => exact Or.inr (Or.inl rfl)
        | readInput p => exact Or.inr (Or.inr ⟨p, rfl⟩)
        | readCat p => exact Or.inl (by simpa [CatOp.scanPos_eq] using hcatp p h)
        | emitBit _ | pushQuery _ | askOracle | writeCat _ _ =>
          rw [h] at hro; simp [CatOp.IsReadOnly] at hro
      have hsem := execCatOpSem_isReadOnly (A := ∅) (B := A) (input := input)
        (qb1 := []) (qb2 := qb) (out1 := []) (out2 := out) (τ := τ) hro hposOk
      have hstepE : extRun (j + 1) = M.qMachine.step A input (extRun j) :=
        Function.iterate_succ_apply' _ _ _
      have hstepB : baseRun (j + 1) = M.qMachine.step ∅ input (baseRun j) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstepE, hstepB]
      dsimp only [CatalyticOracleQueryMachine.step_eq]
      rw [hst, hnh, hτ, hqb, ho, hbτ, hbq, hbo]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨congrArg (fun r => M.qMachine.next ((baseRun j).state, r)) hsem.2.2.2.2.2.2,
        hsem.2.2.2.1, hsem.2.2.2.2.1, hsem.2.2.2.2.2.1, hsem.1, hsem.2.1, hsem.2.2.1⟩
  refine ⟨tq, htq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hsync tq le_rfl).1]; exact hhalt
  · intro j hj; rw [(hsync j hj.le).1]; exact hpre j hj
  · rw [(hsync tq le_rfl).1]; exact hout
  · intro j hj; exact ⟨(hsync j hj).2.1, (hsync j hj).2.2.1, (hsync j hj).2.2.2.1⟩
  · intro j hj; rw [(hsync j hj).1]; exact hS j hj
  · intro j hj; rw [(hsync j hj.le).1]; exact ⟨(hact j hj).1, (hact j hj).2.1⟩

/-! ### Compilation 1: Explicit Oracle Query Machine (`CL^A`, `CLP^A`, `CTISP^A`, `CSPACE^A`) -/

/-- State for compiling an implicit-query machine into an explicit `CatalyticOracleQueryMachine`. -/
abbrev SimOracleSt (σ ρ : Type*) := Bool × σ × ℕ × ρ

/-- Encoding of `SimOracleSt σ ρ`. -/
@[expose] def encSimOracleSt {σ ρ : Type} (encS : σ ↪ List Bool) (encR : ρ ↪ List Bool) :
    SimOracleSt σ ρ ↪ List Bool :=
  encPair encBool (encPair encS (encPair encNat encR))

/-- Explicit `CatalyticOracleQueryMachine` simulating `M` against oracle `A` by streaming query
bits via `M.qMachine` into `queryBuf` and issuing `CatOp.askOracle`. -/
@[expose] def toOracleQM {σ ρ : Type*} (M : CatalyticImplicitOracleMachine σ ρ) :
    CatalyticOracleQueryMachine (SimOracleSt σ ρ) where
  init := (false, M.init, 0, M.qInit (M.init, 0))
  action st :=
    let (inQ, s, _pos, r) := st
    if !inQ then
      match M.stepOp s with
      | some op => op
      | none => .nop
    else if M.qMachine.halted r then
      match M.qOut r with
      | some b => .pushQuery b
      | none => .askOracle
    else M.qMachine.action r
  next p :=
    let ((inQ, s, pos, r), rep) := p
    if !inQ then
      match M.stepOp s with
      | some _ =>
        let s' := M.next (s, rep)
        (false, s', 0, M.qInit (s', 0))
      | none => (true, s, 0, M.qInit (s, 0))
    else if M.qMachine.halted r then
      match M.qOut r with
      | some _ => (true, s, pos + 1, M.qInit (s, pos + 1))
      | none =>
        let s' := M.next (s, rep)
        (false, s', 0, M.qInit (s', 0))
    else (true, s, pos, M.qMachine.next (r, rep))
  halted st := !st.1 && M.halted st.2.1

theorem toOracleQM_parts_inSpace {σ ρ : Type} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    (M : CatalyticImplicitOracleMachine σ ρ)
    (hstepOp : ComputableInSpace M.stepOp encS (encOption encCatOp) fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hqInit : ComputableInSpace M.qInit (encPair encS encNat) encR
      fun p => (encPair encS encNat p).length)
    (hqAct : ComputableInSpace M.qMachine.action encR encCatOp fun r => (encR r).length)
    (hqNext : ComputableInSpace M.qMachine.next (encPair encR (encOption encBool)) encR
      fun p => (encPair encR (encOption encBool) p).length)
    (hqHalt : ComputableInSpace M.qMachine.halted encR encBool fun r => (encR r).length)
    (hqOut : ComputableInSpace M.qOut encR (encOption encBool) fun r => (encR r).length) :
    let encSt := encSimOracleSt encS encR
    ComputableInSpace M.toOracleQM.action encSt encCatOp (fun st => (encSt st).length) ∧
    ComputableInSpace M.toOracleQM.next (encPair encSt (encOption encBool)) encSt
      (fun p => (encPair encSt (encOption encBool) p).length) ∧
    ComputableInSpace M.toOracleQM.halted encSt encBool (fun st => (encSt st).length) := by
  let encSt := encSimOracleSt encS encR
  let Bs1 : SimOracleSt σ ρ → ℕ := fun st => (encSt st).length
  have hid1 : ComputableInSpace (id : SimOracleSt σ ρ → SimOracleSt σ ρ) encSt encSt Bs1 :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have hinQ1 := ComputableInSpace.fst' hid1
  have hrest1 := ComputableInSpace.snd' hid1
  have hs1 := ComputableInSpace.fst' hrest1
  have hr1 := ComputableInSpace.snd' (ComputableInSpace.snd' hrest1)
  have hnotInQ1 : ComputableInSpace (fun st : SimOracleSt σ ρ => !st.1) encSt encBool Bs1 :=
    ComputableInSpace.budget_finite (encC := encBool) Bool.not hinQ1
  have hact : ComputableInSpace M.toOracleQM.action encSt encCatOp Bs1 := by
    have hop := ComputableInSpace.budget_comp_linear hstepOp hs1
    have hqH := ComputableInSpace.budget_comp_linear hqHalt hr1
    have hqO := ComputableInSpace.budget_comp_linear hqOut hr1
    have hqA := ComputableInSpace.budget_comp_linear hqAct hr1
    have hbranch1 : ComputableInSpace (fun st : SimOracleSt σ ρ =>
        match M.stepOp st.2.1 with | some op => op | none => .nop) encSt encCatOp Bs1 :=
      (ComputableInSpace.budget_optionGetD CatOp.nop hop).of_enc_eq fun st => by
        dsimp only [id_eq]; cases M.stepOp st.2.1 <;> rfl
    have hbranch2 : ComputableInSpace (fun st : SimOracleSt σ ρ =>
        match M.qOut st.2.2.2 with | some b => CatOp.pushQuery b | none => .askOracle)
        encSt encCatOp Bs1 :=
      (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hqO)
        (ComputableInSpace.budget_catOp_pushQuery (ComputableInSpace.budget_optionGetD false hqO))
        ComputableInSpace.budget_catOp_askOracle).of_enc_eq fun st => by
        dsimp only [id_eq]
        have h : ∀ o : Option Bool,
            (match o with | some b => CatOp.pushQuery b | none => .askOracle) =
              if o.isSome = true then CatOp.pushQuery (o.getD false) else .askOracle :=
          fun o => by cases o <;> rfl
        exact congrArg encCatOp (h (M.qOut st.2.2.2))
    exact (ComputableInSpace.budget_ite hnotInQ1 hbranch1
      (ComputableInSpace.budget_ite hqH hbranch2 hqA)).of_enc_eq fun ⟨_, _, _, _⟩ => rfl
  have hhalt : ComputableInSpace M.toOracleQM.halted encSt encBool Bs1 :=
    (ComputableInSpace.budget_ite hnotInQ1
      (ComputableInSpace.budget_comp_linear hhalted hs1)
      (ComputableInSpace.budget_const false)).of_enc_eq fun ⟨b, _, _, _⟩ => by cases b <;> rfl
  let Bs2 : SimOracleSt σ ρ × Option Bool → ℕ :=
    fun p => (encPair encSt (encOption encBool) p).length
  have hst2 := ComputableInSpace.fst encSt (encOption encBool)
  have hrep2 := ComputableInSpace.snd encSt (encOption encBool)
  have hinQ2 := ComputableInSpace.fst' hst2
  have hrest2 := ComputableInSpace.snd' hst2
  have hs2 := ComputableInSpace.fst' hrest2
  have hpos2 := ComputableInSpace.fst' (ComputableInSpace.snd' hrest2)
  have hr2 := ComputableInSpace.snd' (ComputableInSpace.snd' hrest2)
  have hnotInQ2 := ComputableInSpace.budget_finite (encC := encBool) Bool.not hinQ2
  have hsNext2 := ComputableInSpace.budget_comp_linear hnext
    (ComputableInSpace.budget_prod hs2 hrep2)
  have hmkOuter : ComputableInSpace (fun p : SimOracleSt σ ρ × Option Bool =>
      let s' := M.next (p.1.2.1, p.2); (false, s', 0, M.qInit (s', 0)))
      (encPair encSt (encOption encBool)) encSt Bs2 :=
    ComputableInSpace.budget_prod (ComputableInSpace.budget_const false)
      (ComputableInSpace.budget_prod hsNext2
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_const 0)
          (ComputableInSpace.budget_comp_linear hqInit
            (ComputableInSpace.budget_prod hsNext2 (ComputableInSpace.budget_const 0)))))
  have hstartQ : ComputableInSpace (fun p : SimOracleSt σ ρ × Option Bool =>
      (true, p.1.2.1, 0, M.qInit (p.1.2.1, 0)))
      (encPair encSt (encOption encBool)) encSt Bs2 :=
    ComputableInSpace.budget_prod (ComputableInSpace.budget_const true)
      (ComputableInSpace.budget_prod hs2
        (ComputableInSpace.budget_prod (ComputableInSpace.budget_const 0)
          (ComputableInSpace.budget_comp_linear hqInit
            (ComputableInSpace.budget_prod hs2 (ComputableInSpace.budget_const 0)))))
  have hposSucc := ComputableInSpace.budget_natSucc hpos2
  have hnextPos : ComputableInSpace (fun p : SimOracleSt σ ρ × Option Bool =>
      (true, p.1.2.1, p.1.2.2.1 + 1, M.qInit (p.1.2.1, p.1.2.2.1 + 1)))
      (encPair encSt (encOption encBool)) encSt Bs2 :=
    ComputableInSpace.budget_prod (ComputableInSpace.budget_const true)
      (ComputableInSpace.budget_prod hs2
        (ComputableInSpace.budget_prod hposSucc
          (ComputableInSpace.budget_comp_linear hqInit
            (ComputableInSpace.budget_prod hs2 hposSucc))))
  have hstepQ : ComputableInSpace (fun p : SimOracleSt σ ρ × Option Bool =>
      (true, p.1.2.1, p.1.2.2.1, M.qMachine.next (p.1.2.2.2, p.2)))
      (encPair encSt (encOption encBool)) encSt Bs2 :=
    ComputableInSpace.budget_prod (ComputableInSpace.budget_const true)
      (ComputableInSpace.budget_prod hs2
        (ComputableInSpace.budget_prod hpos2
          (ComputableInSpace.budget_comp_linear hqNext (ComputableInSpace.budget_prod hr2 hrep2))))
  have hop2 := ComputableInSpace.budget_comp_linear hstepOp hs2
  have hqH2 := ComputableInSpace.budget_comp_linear hqHalt hr2
  have hqO2 := ComputableInSpace.budget_comp_linear hqOut hr2
  have hnext2 : ComputableInSpace M.toOracleQM.next (encPair encSt (encOption encBool)) encSt Bs2 :=
    (ComputableInSpace.budget_ite hnotInQ2
      (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hop2) hmkOuter hstartQ)
      (ComputableInSpace.budget_ite hqH2
        (ComputableInSpace.budget_ite (ComputableInSpace.budget_optionIsSome hqO2)
          hnextPos hmkOuter)
        hstepQ)).of_enc_eq fun ⟨⟨inQ, s, pos, r⟩, rep⟩ => by
      dsimp only [toOracleQM]
      cases inQ
      · cases M.stepOp s <;> rfl
      · cases M.qMachine.halted r
        · rfl
        · cases M.qOut r <;> rfl
  exact ⟨hact, hnext2, hhalt⟩

/-- Exact simulation theorem for `toOracleQM` on one query-streaming call. -/
private theorem toOracleQM_run_query {σ ρ : Type} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    (M : CatalyticImplicitOracleMachine σ ρ) (A : Set (List Bool)) {c1 : ℕ}
    (qWord : σ → (Fin c1 → Bool) → List Bool) (input out : List Bool)
    (s : σ) (τ : Fin c1 → Bool) {Tq Sq Pq : ℕ}
    (hq : M.QReaderSpecAt encR input qWord s τ Tq Sq Pq)
    (hS : (encS s).length ≤ Sq) :
    let q := qWord s τ
    ∃ t ≤ (q.length + 1) * (Tq + 1),
      let sim := fun j => (M.toOracleQM.step A input)^[j]
        ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩
      sim t = ⟨(false, M.next (s, some (@decide (q ∈ A) (Classical.propDecidable _))), 0,
          M.qInit (M.next (s, some (@decide (q ∈ A) (Classical.propDecidable _))), 0)),
          τ, [], out⟩ ∧
      (∀ j < t, M.toOracleQM.halted (sim j).state = false) ∧
      (∀ j < t, (encSimOracleSt encS encR (sim j).state).length ≤
        8 * (Sq + (Nat.log2 q.length + 1)) + 16) ∧
      (∀ j < t, (M.toOracleQM.action (sim j).state).scanPos ≤ Pq) := by
  classical
  intro q
  -- First prove streaming positions `0 .. pos` builds `q.take pos` in `queryBuf`.
  have hprefix : ∀ pos ≤ q.length,
      ∃ t ≤ pos * (Tq + 1),
        let sim := fun j => (M.toOracleQM.step A input)^[j]
          ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩
        sim t = ⟨(true, s, pos, M.qInit (s, pos)), τ, q.take pos, out⟩ ∧
        (∀ j < t, M.toOracleQM.halted (sim j).state = false) ∧
        (∀ j < t, (encSimOracleSt encS encR (sim j).state).length ≤
          8 * (Sq + (Nat.log2 q.length + 1)) + 16) ∧
        (∀ j < t, (M.toOracleQM.action (sim j).state).scanPos ≤ Pq) := by
    intro pos hpos
    induction pos with
    | zero => exact ⟨0, by omega, rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ pos ih =>
      obtain ⟨t0, ht0, hst0, hnh0, hlen0, hpos0⟩ := ih (by omega)
      dsimp only at hst0 hnh0 hlen0 hpos0
      have hposLe : pos ≤ (qWord s τ).length := by dsimp only [q] at hpos; omega
      obtain ⟨tq, htq, hqH, hqPre, hqO, hqS, hqAct⟩ := hq pos hposLe
      let baseRun := fun j => (M.qMachine.step ∅ input)^[j] ⟨M.qInit (s, pos), τ, [], []⟩
      let extRun := fun j => (M.toOracleQM.step A input)^[j]
        ⟨(true, s, pos, M.qInit (s, pos)), τ, q.take pos, out⟩
      change M.qMachine.halted (baseRun tq).state = true at hqH
      change ∀ j < tq, M.qMachine.halted (baseRun j).state = false at hqPre
      change M.qOut (baseRun tq).state = q[pos]? at hqO
      change ∀ j ≤ tq, (encR (baseRun j).state).length ≤ Sq at hqS
      change ∀ j < tq, (M.qMachine.action (baseRun j).state).IsReadOnly ∧
        (M.qMachine.action (baseRun j).state).scanPos ≤ Pq ∧
        (∀ p, M.qMachine.action (baseRun j).state = .readCat p → p < c1) at hqAct
      have hsync : ∀ j ≤ tq,
          extRun j = ⟨(true, s, pos, (baseRun j).state), τ, q.take pos, out⟩ ∧
          (baseRun j).catTape = τ ∧ (baseRun j).queryBuf = [] ∧ (baseRun j).output = [] := by
        intro j hj
        induction j with
        | zero => exact ⟨rfl, rfl, rfl, rfl⟩
        | succ j ihj =>
          obtain ⟨he, hbτ, hbq, hbo⟩ := ihj (by omega)
          have hjlt : j < tq := by omega
          have hnh := hqPre j hjlt
          obtain ⟨hro, _, _⟩ := hqAct j hjlt
          have hstepE : extRun (j + 1) = M.toOracleQM.step A input (extRun j) :=
            Function.iterate_succ_apply' _ _ _
          have hstepB : baseRun (j + 1) = M.qMachine.step ∅ input (baseRun j) :=
            Function.iterate_succ_apply' _ _ _
          rw [hstepE, hstepB, he]
          unfold toOracleQM; dsimp only [CatalyticOracleQueryMachine.step_eq]
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnh]
          rw [hbτ, hbq, hbo]
          cases ha : M.qMachine.action (baseRun j).state <;>
            simp_all [CatOp.IsReadOnly, execCatOpSem_eq]
      have hbit : q[pos]? = some (q[pos]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hpush : extRun (tq + 1) =
          ⟨(true, s, pos + 1, M.qInit (s, pos + 1)), τ, q.take (pos + 1), out⟩ := by
        rw [show extRun (tq + 1) = M.toOracleQM.step A input (extRun tq) from
          Function.iterate_succ_apply' _ _ _, (hsync tq le_rfl).1]
        unfold toOracleQM; dsimp only [CatalyticOracleQueryMachine.step_eq]
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hqH, hqO, hbit,
          execCatOpSem_eq]
        congr 1; exact (List.take_succ_eq_append_getElem (by omega : pos < q.length)).symm
      refine ⟨t0 + (tq + 1), by nlinarith, ?_, ?_, ?_, ?_⟩
      · change (M.toOracleQM.step A input)^[t0 + (tq + 1)] _ = _
        rw [Nat.add_comm, Function.iterate_add_apply, hst0]; exact hpush
      · intro j hj
        dsimp only
        by_cases hlt : j < t0
        · exact hnh0 j hlt
        · have hj' : j - t0 ≤ tq := by omega
          have heq : (M.toOracleQM.step A input)^[j] ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩ =
              extRun (j - t0) := by
            conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0]
          rw [heq, (hsync (j - t0) hj').1]; rfl
      · intro j hj
        dsimp only
        by_cases hlt : j < t0
        · exact hlen0 j hlt
        · have hj' : j - t0 ≤ tq := by omega
          have heq : (M.toOracleQM.step A input)^[j] ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩ =
              extRun (j - t0) := by
            conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0]
          rw [heq, (hsync (j - t0) hj').1]
          have hSr := hqS (j - t0) hj'
          have hPn : (encNat pos).length ≤ Nat.log2 q.length + 1 :=
            length_encNat_le_log2 (by omega)
          have hbl : (encBool true).length = 1 := rfl
          simp only [encSimOracleSt, length_encPair]
          omega
      · intro j hj
        dsimp only
        by_cases hlt : j < t0
        · exact hpos0 j hlt
        · have heq : (M.toOracleQM.step A input)^[j] ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩ =
              extRun (j - t0) := by
            conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0]
          rw [heq]
          by_cases hltq : j - t0 < tq
          · rw [(hsync (j - t0) hltq.le).1]
            simp only [toOracleQM, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hqPre _ hltq]
            exact (hqAct _ hltq).2.1
          · have heqt : j - t0 = tq := by omega
            rw [heqt, (hsync tq le_rfl).1]
            simp [toOracleQM, hqH, hqO, hbit, CatOp.scanPos_eq]
  obtain ⟨t0, ht0, hst0, hnh0, hlen0, hpos0⟩ := hprefix q.length le_rfl
  dsimp only at hst0 hnh0 hlen0 hpos0
  rw [List.take_length] at hst0
  obtain ⟨tq, htq, hqH, hqPre, hqO, hqS, hqAct⟩ := hq q.length le_rfl
  let baseRun := fun j => (M.qMachine.step ∅ input)^[j] ⟨M.qInit (s, q.length), τ, [], []⟩
  let extRun := fun j => (M.toOracleQM.step A input)^[j]
    ⟨(true, s, q.length, M.qInit (s, q.length)), τ, q, out⟩
  change M.qMachine.halted (baseRun tq).state = true at hqH
  change ∀ j < tq, M.qMachine.halted (baseRun j).state = false at hqPre
  change M.qOut (baseRun tq).state = q[q.length]? at hqO
  change ∀ j ≤ tq, (encR (baseRun j).state).length ≤ Sq at hqS
  change ∀ j < tq, (M.qMachine.action (baseRun j).state).IsReadOnly ∧
    (M.qMachine.action (baseRun j).state).scanPos ≤ Pq ∧
    (∀ p, M.qMachine.action (baseRun j).state = .readCat p → p < c1) at hqAct
  have hsync : ∀ j ≤ tq,
      extRun j = ⟨(true, s, q.length, (baseRun j).state), τ, q, out⟩ ∧
      (baseRun j).catTape = τ ∧ (baseRun j).queryBuf = [] ∧ (baseRun j).output = [] := by
    intro j hj
    induction j with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ j ihj =>
      obtain ⟨he, hbτ, hbq, hbo⟩ := ihj (by omega)
      have hjlt : j < tq := by omega
      have hnh := hqPre j hjlt
      obtain ⟨hro, _, _⟩ := hqAct j hjlt
      rw [show extRun (j + 1) = M.toOracleQM.step A input (extRun j) from
        Function.iterate_succ_apply' _ _ _,
        show baseRun (j + 1) = M.qMachine.step ∅ input (baseRun j) from
        Function.iterate_succ_apply' _ _ _, he]
      unfold toOracleQM; dsimp only [CatalyticOracleQueryMachine.step_eq]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnh]
      rw [hbτ, hbq, hbo]
      cases ha : M.qMachine.action (baseRun j).state <;>
        simp_all [CatOp.IsReadOnly, execCatOpSem_eq]
  have hnone : q[q.length]? = none := List.getElem?_eq_none le_rfl
  have hask : extRun (tq + 1) =
      ⟨(false, M.next (s, some (decide (q ∈ A))), 0,
        M.qInit (M.next (s, some (decide (q ∈ A))), 0)), τ, [], out⟩ := by
    rw [show extRun (tq + 1) = M.toOracleQM.step A input (extRun tq) from
      Function.iterate_succ_apply' _ _ _, (hsync tq le_rfl).1]
    unfold toOracleQM; dsimp only [CatalyticOracleQueryMachine.step_eq]
    simp [hqH, hqO, execCatOpSem_eq]
  refine ⟨t0 + (tq + 1), by nlinarith, ?_, ?_, ?_, ?_⟩
  · change (M.toOracleQM.step A input)^[t0 + (tq + 1)] _ = _
    rw [Nat.add_comm, Function.iterate_add_apply, hst0]; exact hask
  · intro j hj
    dsimp only
    by_cases hlt : j < t0
    · exact hnh0 j hlt
    · have hj' : j - t0 ≤ tq := by omega
      have heq : (M.toOracleQM.step A input)^[j] ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩ =
          extRun (j - t0) := by
        conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0]
      rw [heq, (hsync (j - t0) hj').1]; rfl
  · intro j hj
    dsimp only
    by_cases hlt : j < t0
    · exact hlen0 j hlt
    · have hj' : j - t0 ≤ tq := by omega
      have heq : (M.toOracleQM.step A input)^[j] ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩ =
          extRun (j - t0) := by
        conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0]
      rw [heq, (hsync (j - t0) hj').1]
      have hSr := hqS (j - t0) hj'
      have hPn : (encNat q.length).length ≤ Nat.log2 q.length + 1 := length_encNat_le_log2 le_rfl
      have hbl : (encBool true).length = 1 := rfl
      simp only [encSimOracleSt, length_encPair]
      omega
  · intro j hj
    dsimp only
    by_cases hlt : j < t0
    · exact hpos0 j hlt
    · have heq : (M.toOracleQM.step A input)^[j] ⟨(true, s, 0, M.qInit (s, 0)), τ, [], out⟩ =
          extRun (j - t0) := by
        conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0]
      rw [heq]
      by_cases hltq : j - t0 < tq
      · rw [(hsync (j - t0) hltq.le).1]
        simp only [toOracleQM, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hqPre _ hltq]
        exact (hqAct _ hltq).2.1
      · have heqt : j - t0 = tq := by omega
        rw [heqt, (hsync tq le_rfl).1]
        simp [toOracleQM, hqH, hqO, CatOp.scanPos_eq]

/-- Full simulation theorem for `toOracleQM` over `T` outer steps of `M`. -/
theorem toOracleQM_simulates {σ ρ : Type} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    (M : CatalyticImplicitOracleMachine σ ρ) (A : Set (List Bool)) {c1 : ℕ}
    (qWord : σ → (Fin c1 → Bool) → List Bool) (input : List Bool) (τ : Fin c1 → Bool)
    {T Smax Qmax Tq Sq Pq : ℕ}
    (hq : ∀ j < T, M.stepOp (M.run A qWord input τ j).state = none →
      M.QReaderSpecAt encR input qWord (M.run A qWord input τ j).state
        (M.run A qWord input τ j).catTape Tq Sq Pq)
    (hhalt : M.halted (M.run A qWord input τ T).state = true)
    (hpre : ∀ j < T, M.halted (M.run A qWord input τ j).state = false)
    (hS : ∀ j ≤ T, (encS (M.run A qWord input τ j).state).length ≤ Smax ∧
      (encR (M.qInit ((M.run A qWord input τ j).state, 0))).length ≤ Sq)
    (hOp : ∀ j < T, ∀ op, M.stepOp (M.run A qWord input τ j).state = some op →
      op.IsOuterAllowed c1 ∧ op.scanPos ≤ Pq)
    (hQlen : ∀ j < T, M.stepOp (M.run A qWord input τ j).state = none →
      (qWord (M.run A qWord input τ j).state (M.run A qWord input τ j).catTape).length ≤ Qmax) :
    ∃ Tsim ≤ T * ((Qmax + 1) * (Tq + 1) + 1),
      let fin := M.toOracleQM.run A input τ Tsim
      M.toOracleQM.halted fin.state = true ∧
      (∀ j < Tsim, M.toOracleQM.halted (M.toOracleQM.run A input τ j).state = false) ∧
      fin.output = (M.run A qWord input τ T).output ∧
      fin.catTape = (M.run A qWord input τ T).catTape ∧
      (∀ j ≤ Tsim, (encSimOracleSt encS encR (M.toOracleQM.run A input τ j).state).length ≤
        8 * (max Smax Sq + (Nat.log2 Qmax + 1)) + 16) ∧
      (∀ j < Tsim, (M.toOracleQM.action (M.toOracleQM.run A input τ j).state).scanPos ≤ Pq) := by
  have hSbound : ∀ m ≤ T,
      ∃ t ≤ m * ((Qmax + 1) * (Tq + 1) + 1),
        let cm := M.run A qWord input τ m
        M.toOracleQM.run A input τ t =
          ⟨(false, cm.state, 0, M.qInit (cm.state, 0)), cm.catTape, [], cm.output⟩ ∧
        (∀ j < t, M.toOracleQM.halted (M.toOracleQM.run A input τ j).state = false) ∧
        (∀ j ≤ t, (encSimOracleSt encS encR (M.toOracleQM.run A input τ j).state).length ≤
          8 * (max Smax Sq + (Nat.log2 Qmax + 1)) + 16) ∧
        (∀ j < t, (M.toOracleQM.action (M.toOracleQM.run A input τ j).state).scanPos ≤ Pq) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨0, by omega, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun j hj => ?_,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      rw [Nat.le_zero.mp hj]
      have h0 := hS 0 (Nat.zero_le T)
      simp only [run_zero] at h0
      have hbl : (encBool false).length = 1 := rfl
      have h0len : (encNat 0).length ≤ 1 := by simp
      simp only [CatalyticOracleQueryMachine.run_zero, CatalyticOracleQueryMachine.initCfg_eq,
        toOracleQM, encSimOracleSt, length_encPair]
      omega
    | succ m ih =>
      obtain ⟨t0, ht0, hst0, hnh0, hlen0, hpos0⟩ := ih (by omega)
      set cm := M.run A qWord input τ m
      set cnext := M.run A qWord input τ (m + 1)
      have hmT : m < T := by omega
      have hnhm : M.halted cm.state = false := hpre m hmT
      have hnext_eq : cnext = M.step A qWord input cm := run_succ M A qWord input τ m
      cases hop : M.stepOp cm.state with
      | some op =>
        obtain ⟨hal, hscan⟩ := hOp m hmT op hop
        have hstep1 : M.toOracleQM.run A input τ (t0 + 1) =
            ⟨(false, cnext.state, 0, M.qInit (cnext.state, 0)),
              cnext.catTape, [], cnext.output⟩ := by
          rw [CatalyticOracleQueryMachine.run_succ, hst0]
          unfold toOracleQM; dsimp only [CatalyticOracleQueryMachine.step_eq]
          simp only [Bool.not_false, Bool.true_and, hnhm, Bool.false_eq_true, ↓reduceIte, hop]
          rw [hnext_eq]; unfold step
          simp only [hnhm, Bool.false_eq_true, ↓reduceIte, hop]
          cases op <;> simp_all [CatOp.IsOuterAllowed, execCatOpSem_eq]
        refine ⟨t0 + 1, by nlinarith, hstep1, ?_, ?_, ?_⟩
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hnh0 j hlt
          · rw [hst0]; simp [toOracleQM, hnhm]
        · intro j hj
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact hlen0 j (Nat.lt_succ_iff.mp hlt)
          · rw [hstep1]
            have hSn : (encS cnext.state).length ≤ Smax ∧
                (encR (M.qInit (cnext.state, 0))).length ≤ Sq := hS (m + 1) hm
            have hbl : (encBool false).length = 1 := rfl
            have h0len : (encNat 0).length ≤ 1 := by simp
            simp only [encSimOracleSt, length_encPair]
            omega
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hpos0 j hlt
          · rw [hst0]; simp [toOracleQM, hop, hscan]
      | none =>
        have hql : (qWord cm.state cm.catTape).length ≤ Qmax := hQlen m hmT hop
        have hstepStart : M.toOracleQM.run A input τ (t0 + 1) =
            ⟨(true, cm.state, 0, M.qInit (cm.state, 0)), cm.catTape, [], cm.output⟩ := by
          rw [CatalyticOracleQueryMachine.run_succ, hst0]
          unfold toOracleQM; dsimp only [CatalyticOracleQueryMachine.step_eq]
          simp [hnhm, hop, execCatOpSem_eq]
        have hq' : M.QReaderSpecAt encR input qWord cm.state cm.catTape Tq (max Smax Sq) Pq := by
          intro pos' hp'
          obtain ⟨tq, htq, h1, h2, h3, h4, h5⟩ := hq m hmT hop pos' hp'
          exact ⟨tq, htq, h1, h2, h3, fun j hj => (h4 j hj).trans (le_max_right _ _), h5⟩
        obtain ⟨tq, htq, hstq, hnhq, hlenq, hposq⟩ := toOracleQM_run_query M A qWord input
          cm.output cm.state cm.catTape hq' ((hS m (by omega)).1.trans (le_max_left _ _))
        dsimp only at hstq hnhq hlenq hposq
        have hlogM : Nat.log2 (qWord cm.state cm.catTape).length ≤ Nat.log2 Qmax :=
          ComputableInSpace.nat_log2_mono hql
        have hfinQ : M.toOracleQM.run A input τ (t0 + 1 + tq) =
            ⟨(false, cnext.state, 0, M.qInit (cnext.state, 0)),
              cnext.catTape, [], cnext.output⟩ := by
          change (M.toOracleQM.step A input)^[t0 + 1 + tq] _ = _
          rw [Nat.add_comm (t0 + 1) tq, Function.iterate_add_apply]
          change (M.toOracleQM.step A input)^[tq] (M.toOracleQM.run A input τ (t0 + 1)) = _
          rw [hstepStart, hstq, hnext_eq]; unfold step
          simp [hnhm, hop]
        have htot_le : t0 + 1 + tq ≤ (m + 1) * ((Qmax + 1) * (Tq + 1) + 1) := by
          have : (qWord cm.state cm.catTape).length + 1 ≤ Qmax + 1 := by omega
          have := Nat.mul_le_mul_right (Tq + 1) this
          nlinarith
        refine ⟨t0 + 1 + tq, htot_le, hfinQ, ?_, ?_, ?_⟩
        · intro j hj
          by_cases hlt : j < t0
          · exact hnh0 j hlt
          · by_cases heq : j = t0
            · rw [heq, hst0]; simp [toOracleQM, hnhm]
            · have hsub : j - (t0 + 1) < tq := by omega
              have hrunj : M.toOracleQM.run A input τ j =
                  (M.toOracleQM.step A input)^[j - (t0 + 1)]
                    ⟨(true, cm.state, 0, M.qInit (cm.state, 0)), cm.catTape, [], cm.output⟩ := by
                change (M.toOracleQM.step A input)^[j] _ = _
                conv_lhs =>
                  rw [show j = (j - (t0 + 1)) + (t0 + 1) by omega, Function.iterate_add_apply]
                exact congrArg _ hstepStart
              rw [hrunj]; exact hnhq _ hsub
        · intro j hj
          by_cases hle : j ≤ t0
          · exact hlen0 j hle
          · by_cases heq : j = t0 + 1 + tq
            · rw [heq, hfinQ]
              have hSn : (encS cnext.state).length ≤ Smax ∧
                  (encR (M.qInit (cnext.state, 0))).length ≤ Sq := hS (m + 1) hm
              have hbl : (encBool false).length = 1 := rfl
              have h0len : (encNat 0).length ≤ 1 := by simp
              simp only [encSimOracleSt, length_encPair]
              omega
            · have hsub : j - (t0 + 1) < tq := by omega
              have hrunj : M.toOracleQM.run A input τ j =
                  (M.toOracleQM.step A input)^[j - (t0 + 1)]
                    ⟨(true, cm.state, 0, M.qInit (cm.state, 0)), cm.catTape, [], cm.output⟩ := by
                change (M.toOracleQM.step A input)^[j] _ = _
                conv_lhs =>
                  rw [show j = (j - (t0 + 1)) + (t0 + 1) by omega, Function.iterate_add_apply]
                exact congrArg _ hstepStart
              rw [hrunj]; exact (hlenq _ hsub).trans (by omega)
        · intro j hj
          by_cases hlt : j < t0
          · exact hpos0 j hlt
          · by_cases heq : j = t0
            · rw [heq, hst0]; simp [toOracleQM, hop, CatOp.scanPos_eq]
            · have hsub : j - (t0 + 1) < tq := by omega
              have hrunj : M.toOracleQM.run A input τ j =
                  (M.toOracleQM.step A input)^[j - (t0 + 1)]
                    ⟨(true, cm.state, 0, M.qInit (cm.state, 0)), cm.catTape, [], cm.output⟩ := by
                change (M.toOracleQM.step A input)^[j] _ = _
                conv_lhs =>
                  rw [show j = (j - (t0 + 1)) + (t0 + 1) by omega, Function.iterate_add_apply]
                exact congrArg _ hstepStart
              rw [hrunj]; exact hposq _ hsub
  obtain ⟨Tsim, hTsim, hfin, hnh, hlen, hpos⟩ := hSbound T le_rfl
  refine ⟨Tsim, hTsim, ?_, hnh, ?_, ?_, hlen, hpos⟩
  · rw [hfin]; simp [toOracleQM, hhalt]
  · rw [hfin]
  · rw [hfin]


end CatalyticImplicitOracleMachine

/-! ### Semantic API Lemmas -/

theorem CatOp.IsReadOnly_eq (op : CatOp) :
    op.IsReadOnly =
      match op with
      | .nop => True
      | .readInput _ => True
      | .readCat _ => True
      | _ => False := rfl

theorem CatOp.IsOuterAllowed_eq (c1 : ℕ) (op : CatOp) :
    op.IsOuterAllowed c1 =
      match op with
      | .nop => True
      | .emitBit _ => True
      | .readInput _ => True
      | .readCat p => p < c1
      | .writeCat p _ => p < c1
      | .pushQuery _ => False
      | .askOracle => False := rfl

theorem catPrefix_eq {c1 c2 : ℕ} (τ : Fin (c1 + c2) → Bool) :
    catPrefix τ = fun i => τ ⟨i.val, by omega⟩ := rfl

theorem catSlice_eq {c1 c2 : ℕ} (τ : Fin (c1 + c2) → Bool) (c2Req : ℕ) (h : c2Req ≤ c2) :
    catSlice τ c2Req h = fun i => τ ⟨c1 + i.val, by omega⟩ := rfl

theorem catSplice_eq {c1 c2 : ℕ} (τ1 : Fin c1 → Bool) (τ2 : Fin c2 → Bool) :
    catSplice τ1 τ2 =
      fun i => if h : i.val < c1 then τ1 ⟨i.val, h⟩ else τ2 ⟨i.val - c1, by omega⟩ := rfl

theorem CatalyticImplicitOracleMachine.step_eq {σ ρ : Type*}
    (M : CatalyticImplicitOracleMachine σ ρ) (A : Set (List Bool)) {c1 : ℕ}
    (qWord : σ → (Fin c1 → Bool) → List Bool) (input : List Bool)
    (c : CatalyticImplicitOracleMachine.Cfg σ c1) :
    M.step A qWord input c =
      let _ := Classical.propDecidable
      if M.halted c.state then c
      else match M.stepOp c.state with
        | some op =>
          let res := execCatOpSem ∅ input c.catTape [] c.output op
          ⟨M.next (c.state, res.2.2.2), res.1, res.2.2.1⟩
        | none =>
          ⟨M.next (c.state, some (decide (qWord c.state c.catTape ∈ A))),
            c.catTape, c.output⟩ := rfl

theorem CatalyticImplicitOracleMachine.run_eq {σ ρ : Type*}
    (M : CatalyticImplicitOracleMachine σ ρ) (A : Set (List Bool)) {c1 : ℕ}
    (qWord : σ → (Fin c1 → Bool) → List Bool) (input : List Bool)
    (τ : Fin c1 → Bool) (t : ℕ) :
    M.run A qWord input τ t = (M.step A qWord input)^[t] ⟨M.init, τ, []⟩ := rfl

end Papers.arxiv_2512_09374
