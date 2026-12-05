module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.AlgorithmsBitOps
import Mathlib.Tactic.IntervalCases

/-!
# Core Types and Pure Semantics for `StreamSpec`

This module defines the `TM2.Stmt` combinators (`branchFin`, `pushListStmt`), the stack/label/var
types (`StreamStack`, `StreamLabel`, `StreamVar`), the post-scan micro-instruction AST
(`MicroInstr`), and pure semantics (`evalMicroInstr`, `evalProg`) for `StreamSpec`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-! ### Section 1: Generic `TM2.Stmt` Control Combinators -/

/-- Multi-way branch over `Fin n` on `TM2.Stmt`. -/
def branchFin {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    (n : ℕ) → (σ → Fin n) → (Fin n → TM2.Stmt Γ Λ σ) → TM2.Stmt Γ Λ σ
  | 0, _, _ => .halt
  | 1, _, f => f 0
  | n + 2, idx, f =>
    .branch (fun v ↦ decide ((idx v).val = 0))
      (f 0)
      (branchFin (n + 1)
        (fun v ↦ ⟨min ((idx v).val - 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩)
        (fun i ↦ f i.succ))

@[simp] theorem stepAux_branchFin {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (n : ℕ) (idx : σ → Fin n) (f : Fin n → TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (branchFin n idx f) v S = TM2.stepAux (f (idx v)) v S := by
  induction n with
  | zero => exact Fin.elim0 (idx v)
  | succ n ih =>
    cases n with
    | zero =>
      simp only [branchFin]
      have h0 : idx v = 0 := Fin.ext (by omega)
      rw [h0]
    | succ n =>
      change TM2.stepAux
        (TM2.Stmt.branch (fun v ↦ decide ((idx v).val = 0)) (f 0) _) v S = _
      simp only [TM2.stepAux]
      by_cases h0 : (idx v).val = 0
      · rw [decide_eq_true h0, Bool.cond_true]
        have hidx0 : idx v = 0 := Fin.ext h0; rw [hidx0]
      · rw [decide_eq_false h0, Bool.cond_false]
        rw [ih]; have hlt := (idx v).isLt
        have hidx_eq : (⟨min ((idx v).val - 1) n,
            Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)).succ = idx v :=
          Fin.ext (by change min ((idx v).val - 1) n + 1 = (idx v).val; omega)
        rw [hidx_eq]

/-- Push a fixed list of symbols onto stack `k` within a single `TM2.Stmt`. -/
def pushListStmt {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    (k : K) : List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | b :: bs, q => .push k (fun _ ↦ b) (pushListStmt k bs q)

@[simp] theorem stepAux_pushListStmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (bs : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (pushListStmt k bs q) v S =
      TM2.stepAux q v (Function.update S k (bs.reverse ++ S k)) := by
  induction bs generalizing S with
  | nil => simp [pushListStmt]
  | cons b bs ih =>
    simp only [pushListStmt, TM2.stepAux, ih, Function.update_self, Function.update_idem,
      List.reverse_cons, List.append_assoc, List.singleton_append]

/-! ### Section 2: `StreamSpec`, `StreamStack`, `StreamLabel`, `StreamVar` -/

/-- Stack identifiers for `StreamTM2`: input, output, carry, two scratch stacks, and `numRegs`
binary counter registers. -/
inductive StreamStack (numRegs : ℕ) : Type
  | input
  | output
  | carry
  | tmpA
  | tmpB
  | reg (r : Fin numRegs)
  deriving DecidableEq

/-- Equivalence of `StreamStack numRegs` with `Fin 5 ⊕ Fin numRegs` for `Fintype`. -/
def streamStackEquiv (numRegs : ℕ) :
    StreamStack numRegs ≃ Fin 5 ⊕ Fin numRegs where
  toFun
    | .input => .inl 0
    | .output => .inl 1
    | .carry => .inl 2
    | .tmpA => .inl 3
    | .tmpB => .inl 4
    | .reg r => .inr r
  invFun
    | .inl ⟨0, _⟩ => .input
    | .inl ⟨1, _⟩ => .output
    | .inl ⟨2, _⟩ => .carry
    | .inl ⟨3, _⟩ => .tmpA
    | .inl ⟨4, _⟩ => .tmpB
    | .inr r => .reg r
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | x
    · interval_cases k <;> rfl
    · rfl

instance instFintypeStreamStack (numRegs : ℕ) : Fintype (StreamStack numRegs) :=
  Fintype.ofEquiv _ (streamStackEquiv numRegs).symm

/-- Alphabet of stack `k` in `StreamTM2`. -/
@[reducible] def streamΓ (α : Type) (numRegs : ℕ) : StreamStack numRegs → Type
  | .input => α | _ => Bool

/-- Post-scan micro-instructions operating on the `numRegs` binary counter registers. -/
inductive MicroInstr (S : Type) (numRegs maxRem maxOut : ℕ) : Type
  | loadConst (r : Fin numRegs) (bits : List Bool) (hCanon : stripTrailingFalse bits = bits)
  | subAbs (r₁ r₂ : Fin numRegs) (hne : r₁ ≠ r₂) (upd : S → Ordering → Ordering → S)
  | divConst (r : Fin numRegs) (d : ℕ) (hd : 0 < d) (hdLe : d ≤ maxRem) (upd : S → ℕ → S)
  | mulConst (r : Fin numRegs) (c : ℕ) (hcLe : c ≤ maxRem)
  | copyToOut (r : Fin numRegs)
  | emitOut (bits : S → List Bool) (hLen : ∀ s, (bits s).length ≤ maxOut)

/-- Pure mathematical state of `StreamTM2` during micro-program execution. -/
structure ExecState (S : Type) (numRegs : ℕ) : Type where
  /-- Current finite streaming state. -/
  st : S
  /-- Current natural-number register values. -/
  regs : Fin numRegs → ℕ
  /-- Output bit-stream emitted so far (in reverse push order). -/
  out : List Bool

/-- Pure semantics of a single `MicroInstr`. -/
def evalMicroInstr {S : Type} {numRegs maxRem maxOut : ℕ}
    (instr : MicroInstr S numRegs maxRem maxOut) (es : ExecState S numRegs) :
    ExecState S numRegs :=
  match instr with
  | .loadConst r bits _ =>
    { es with regs := Function.update es.regs r (natOfBits bits) }
  | .subAbs r₁ r₂ _ upd =>
    let a := es.regs r₁
    let b := es.regs r₂
    let diff := max a b - min a b
    { es with
      st := upd es.st (compare a b) (compare diff 1)
      regs := Function.update es.regs r₁ diff }
  | .divConst r d _ _ upd =>
    let a := es.regs r
    { es with
      st := upd es.st (a % d)
      regs := Function.update es.regs r (a / d) }
  | .mulConst r c _ =>
    { es with regs := Function.update es.regs r (es.regs r * c) }
  | .copyToOut r =>
    { es with out := encodeBinaryNat (es.regs r) ++ es.out }
  | .emitOut bits _ =>
    { es with out := bits es.st ++ es.out }

/-- Pure semantics of a micro-program `prog`. -/
def evalProg {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog : List (MicroInstr S numRegs maxRem maxOut)) (es : ExecState S numRegs) :
    ExecState S numRegs :=
  prog.foldl (fun acc instr ↦ evalMicroInstr instr acc) es

theorem evalMicroInstr_loadConst_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (bits : List Bool) (h : stripTrailingFalse bits = bits)
    (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (maxOut := maxOut) (.loadConst r bits h) es =
      { es with regs := Function.update es.regs r (natOfBits bits) } := rfl

theorem evalMicroInstr_subAbs_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r₁ r₂ : Fin numRegs) (hne : r₁ ≠ r₂) (upd : S → Ordering → Ordering → S)
    (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (maxOut := maxOut) (.subAbs r₁ r₂ hne upd) es =
      let diff := max (es.regs r₁) (es.regs r₂) - min (es.regs r₁) (es.regs r₂)
      { es with
        st := upd es.st (compare (es.regs r₁) (es.regs r₂)) (compare diff 1)
        regs := Function.update es.regs r₁ diff } := rfl

theorem evalMicroInstr_divConst_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (d : ℕ) (hd : 0 < d) (hdLe : d ≤ maxRem) (upd : S → ℕ → S)
    (es : ExecState S numRegs) :
    evalMicroInstr (maxOut := maxOut) (.divConst r d hd hdLe upd) es =
      { es with
        st := upd es.st (es.regs r % d)
        regs := Function.update es.regs r (es.regs r / d) } := rfl

theorem evalMicroInstr_mulConst_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (c : ℕ) (hcLe : c ≤ maxRem) (es : ExecState S numRegs) :
    evalMicroInstr (maxOut := maxOut) (.mulConst r c hcLe) es =
      { es with regs := Function.update es.regs r (es.regs r * c) } := rfl

theorem evalMicroInstr_copyToOut_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (maxOut := maxOut) (.copyToOut r) es =
      { es with out := encodeBinaryNat (es.regs r) ++ es.out } := rfl

theorem evalMicroInstr_emitOut_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (bits : S → List Bool) (hLen : ∀ s, (bits s).length ≤ maxOut) (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (.emitOut bits hLen) es =
      { es with out := bits es.st ++ es.out } := rfl

theorem evalProg_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog : List (MicroInstr S numRegs maxRem maxOut)) (es : ExecState S numRegs) :
    evalProg prog es = prog.foldl (fun acc instr ↦ evalMicroInstr instr acc) es := rfl

theorem evalProg_nil_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (es : ExecState S numRegs) :
    evalProg ([] : List (MicroInstr S numRegs maxRem maxOut)) es = es := rfl

theorem evalProg_cons_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (i : MicroInstr S numRegs maxRem maxOut) (is : List (MicroInstr S numRegs maxRem maxOut))
    (es : ExecState S numRegs) :
    evalProg (i :: is) es = evalProg is (evalMicroInstr i es) := rfl

theorem evalProg_append_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (p₁ p₂ : List (MicroInstr S numRegs maxRem maxOut)) (es : ExecState S numRegs) :
    evalProg (p₁ ++ p₂) es = evalProg p₂ (evalProg p₁ es) :=
  List.foldl_append

/-- Specification of a streaming + microcode `FinTM2` machine. -/
structure StreamSpec (α : Type) [Fintype α] (numRegs : ℕ) where
  /-- Finite streaming control state type. -/
  S : Type
  /-- Fintype instance for `S`. -/
  [sFintype : Fintype S]
  /-- Initial streaming state at start of input. -/
  initS : S
  /-- Upper bound on divisors/multipliers used in `prog`. -/
  maxRem : ℕ
  [maxRemPos : NeZero maxRem]
  /-- Upper bound on output bit-list length emitted by `.emitOut`. -/
  maxOut : ℕ
  /-- Streaming transition `(st', incs)` on each input symbol. -/
  onSym : S → α → S × (Fin numRegs → Bool)
  /-- End-of-input transition `(st', incs)` before micro-program execution. -/
  onEOF : S → S × (Fin numRegs → Bool)
  /-- Post-scan micro-program executed on the registers. -/
  prog : List (MicroInstr S numRegs maxRem maxOut)

/-- Control labels of `StreamTM2`. -/
inductive StreamLabel (progLen : ℕ) : Type
  | scan
  | scanInc
  | eofInc
  | incPop (inScan : Bool)
  | incRestore (inScan : Bool)
  | exec (pc : Fin (progLen + 1))
  | execSub (pc : Fin progLen) (phase : Fin 8)
  | cleanup
  deriving DecidableEq

/-- Equivalence of `StreamLabel progLen` with a finite sum type for `Fintype`. -/
def streamLabelEquiv (progLen : ℕ) :
    StreamLabel progLen ≃ Fin 8 ⊕ Fin (progLen + 1) ⊕ (Fin progLen × Fin 8) where
  toFun
    | .scan => .inl 0
    | .scanInc => .inl 1
    | .eofInc => .inl 2
    | .incPop true => .inl 3
    | .incPop false => .inl 4
    | .incRestore true => .inl 5
    | .incRestore false => .inl 6
    | .cleanup => .inl 7
    | .exec pc => .inr (.inl pc)
    | .execSub pc ph => .inr (.inr (pc, ph))
  invFun
    | .inl ⟨0, _⟩ => .scan
    | .inl ⟨1, _⟩ => .scanInc
    | .inl ⟨2, _⟩ => .eofInc
    | .inl ⟨3, _⟩ => .incPop true
    | .inl ⟨4, _⟩ => .incPop false
    | .inl ⟨5, _⟩ => .incRestore true
    | .inl ⟨6, _⟩ => .incRestore false
    | .inl ⟨7, _⟩ => .cleanup
    | .inr (.inl pc) => .exec pc
    | .inr (.inr (pc, ph)) => .execSub pc ph
  left_inv x := by
    cases x with
    | scan | scanInc | eofInc | cleanup | exec _ | execSub _ _ => rfl
    | incPop b | incRestore b => cases b <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | x | ⟨pc, ph⟩
    · interval_cases k <;> rfl
    · rfl
    · rfl

instance instFintypeStreamLabel (progLen : ℕ) : Fintype (StreamLabel progLen) :=
  Fintype.ofEquiv _ (streamLabelEquiv progLen).symm

/-- Internal finite state of `StreamTM2`. -/
structure StreamVar (S : Type) (numRegs maxRem maxOut : ℕ) : Type where
  /-- Current streaming state. -/
  st : S
  /-- Pending per-register increment flags from the current scan/EOF step. -/
  incs : Fin numRegs → Bool
  /-- Active register index during increment/cleanup loops. -/
  regIdx : Fin (numRegs + 1)
  /-- Flag indicating end-of-input has been reached. -/
  eof : Bool
  /-- Comparison accumulator used by `subAbs`. -/
  cmp : Ordering
  /-- Borrow bit used by `subAbs`. -/
  borrow : Bool
  /-- Flag tracking whether a nonzero bit has been seen when stripping zeros. -/
  seenOne : Bool
  /-- Trinary length cap distinguishing `0`, `1`, and `≥ 2` in `subAbs`. -/
  lenCap : Fin 3
  /-- Remainder accumulator used by `divConst` and `mulConst`. -/
  rem : Fin (2 * maxRem + 1)
  /-- Bit cursor used by `emitOut`. -/
  outIdx : Fin (maxOut + 1)
  /-- First scratch bit option. -/
  optA : Option Bool
  /-- Second scratch bit option. -/
  optB : Option Bool

/-- Encode `Ordering` as `Fin 3`. -/
def ordToFin3 : Ordering → Fin 3 | .lt => 0 | .eq => 1 | .gt => 2
/-- Decode `Fin 3` as `Ordering`. -/
def fin3ToOrd : Fin 3 → Ordering | ⟨0, _⟩ => .lt | ⟨1, _⟩ => .eq | ⟨2, _⟩ => .gt

/-- Equivalence of `StreamVar` with a product type for `Fintype`. -/
def streamVarEquiv (S : Type) (numRegs maxRem maxOut : ℕ) :
    StreamVar S numRegs maxRem maxOut ≃
      S × (Fin numRegs → Bool) × Fin (numRegs + 1) × Bool × Fin 3 ×
        Bool × Bool × Fin 3 × Fin (2 * maxRem + 1) × Fin (maxOut + 1) × Option Bool ×
          Option Bool where
  toFun v := (v.st, v.incs, v.regIdx, v.eof, ordToFin3 v.cmp,
    v.borrow, v.seenOne, v.lenCap, v.rem, v.outIdx, v.optA, v.optB)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, fin3ToOrd t.2.2.2.2.1,
    t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv v := by
    rcases v with ⟨_, _, _, _, c, _, _, _, _, _, _, _⟩
    cases c <;> rfl
  right_inv t := by
    rcases t with ⟨_, _, _, _, ⟨k, hk⟩, _, _, _, _, _, _, _⟩
    interval_cases k <;> rfl

instance instFintypeStreamVar (S : Type) [Fintype S] (numRegs maxRem maxOut : ℕ) :
    Fintype (StreamVar S numRegs maxRem maxOut) :=
  Fintype.ofEquiv _ (streamVarEquiv S numRegs maxRem maxOut).symm

/-- Initial internal variable of `StreamSpec`. -/
def StreamSpec.initVar {α : Type} [Fintype α] {numRegs : ℕ}
    (spec : StreamSpec α numRegs) : StreamVar spec.S numRegs spec.maxRem spec.maxOut where
  st := spec.initS
  incs := fun _ ↦ false
  regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩
  eof := false
  cmp := .eq
  borrow := false
  seenOne := false
  lenCap := ⟨0, by decide⟩
  rem := ⟨0, Nat.zero_lt_succ _⟩
  outIdx := ⟨0, Nat.zero_lt_succ spec.maxOut⟩
  optA := none
  optB := none

/-- Abbreviated state type `StreamVar` for `spec`. -/
abbrev SVar {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs) :=
  StreamVar spec.S numRegs spec.maxRem spec.maxOut
/-- Abbreviated label type `StreamLabel` for `spec`. -/
abbrev SLabel {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs) :=
  StreamLabel spec.prog.length
/-- Abbreviated `TM2.Stmt` type for `spec`. -/
abbrev SStmt {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs) :=
  TM2.Stmt (streamΓ α numRegs) (SLabel spec) (SVar spec)

/-! ### Section 3: Scan and Increment `TM2.Stmt` Building Blocks -/

section CoreStatements

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

/-- Increment `v.regIdx` clamped at `numRegs`. -/
def incRegIdx (v : SVar spec) : SVar spec :=
  { v with regIdx := ⟨min (v.regIdx.val + 1) numRegs, Nat.lt_succ_of_le (min_le_right _ _)⟩ }

theorem incRegIdx_def (v : SVar spec) :
    incRegIdx spec v =
      { v with regIdx := ⟨min (v.regIdx.val + 1) numRegs, Nat.lt_succ_of_le (min_le_right _ _)⟩ } :=
  rfl

/-- `TM2.Stmt` implementing the input scan step and EOF dispatch. -/
def scanStmt : SStmt spec :=
  .pop .input (fun v a? ↦
    match a? with
    | some a =>
      let res := spec.onSym v.st a
      { v with st := res.1, incs := res.2, regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩, eof := false }
    | none =>
      let res := spec.onEOF v.st
      { v with st := res.1, incs := res.2, regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩, eof := true })
    (.branch (fun v ↦ !v.eof) (.goto fun _ ↦ .scanInc) (.goto fun _ ↦ .eofInc))

theorem scanStmt_def :
    scanStmt spec =
      .pop .input (fun v a? ↦
        match a? with
        | some a =>
          let res := spec.onSym v.st a
          { v with
            st := res.1
            incs := res.2
            regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩
            eof := false }
        | none =>
          let res := spec.onEOF v.st
          { v with
            st := res.1
            incs := res.2
            regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩
            eof := true })
        (.branch (fun v ↦ !v.eof) (.goto fun _ ↦ .scanInc) (.goto fun _ ↦ .eofInc)) := rfl

/-- Dispatch register increment for the register at `v.regIdx` during scan or EOF. -/
def incDispatchStmt (inScan : Bool) : SStmt spec :=
  let nextLbl : SLabel spec := if inScan then .scanInc else .eofInc
  let doneLbl : SLabel spec :=
    if inScan then .scan else .exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩
  if hnr : 0 < numRegs then
    .branch (fun v ↦ decide (v.regIdx.val < numRegs))
      (.branch
        (fun v ↦ v.incs ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩)
        (.goto fun _ ↦ .incPop inScan)
        (.load (incRegIdx spec) (.goto fun _ ↦ nextLbl)))
      (.goto fun _ ↦ doneLbl)
  else .goto fun _ ↦ doneLbl

theorem incDispatchStmt_of_pos (inScan : Bool) (hnr : 0 < numRegs) :
    incDispatchStmt spec inScan =
      .branch (fun v ↦ decide (v.regIdx.val < numRegs))
        (.branch
          (fun v ↦ v.incs ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩)
          (.goto fun _ ↦ .incPop inScan)
          (.load (incRegIdx spec) (.goto fun _ ↦ if inScan then .scanInc else .eofInc)))
        (.goto fun _ ↦ if inScan then .scan else .exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩) := by
  simp [incDispatchStmt, hnr]

theorem incDispatchStmt_of_zero (inScan : Bool) (hnr : ¬ 0 < numRegs) :
    incDispatchStmt spec inScan =
      .goto fun _ ↦ if inScan then .scan else .exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩ := by
  simp [incDispatchStmt, hnr]

/-- Pop trailing ones while propagating carry for binary increment on the selected register. -/
def incPopStmt (inScan : Bool) : SStmt spec :=
  if hnr : 0 < numRegs then
    branchFin numRegs (fun v ↦ ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩) fun r ↦
      .pop (.reg r) (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ decide (v.optA == some true))
          (.push .carry (fun _ ↦ false) (.goto fun _ ↦ .incPop inScan))
          (.push (.reg r) (fun _ ↦ true) (.goto fun _ ↦ .incRestore inScan)))
  else .goto fun _ ↦ if inScan then .scanInc else .eofInc

theorem incPopStmt_of_pos (inScan : Bool) (hnr : 0 < numRegs) :
    incPopStmt spec inScan =
      branchFin numRegs (fun v ↦ ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩) fun r ↦
        .pop (.reg r) (fun v b? ↦ { v with optA := b? })
          (.branch (fun v ↦ decide (v.optA == some true))
            (.push .carry (fun _ ↦ false) (.goto fun _ ↦ .incPop inScan))
            (.push (.reg r) (fun _ ↦ true) (.goto fun _ ↦ .incRestore inScan))) := by
  simp [incPopStmt, hnr]

/-- Restore carry bits back onto the selected register after incrementing. -/
def incRestoreStmt (inScan : Bool) : SStmt spec :=
  let nextLbl : SLabel spec := if inScan then .scanInc else .eofInc
  if hnr : 0 < numRegs then
    .pop .carry (fun v b? ↦ { v with optA := b? })
      (.branch (fun v ↦ v.optA.isSome)
        (branchFin numRegs (fun v ↦ ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩) fun r ↦
          .push (.reg r) (fun v ↦ v.optA.getD false) (.goto fun _ ↦ .incRestore inScan))
        (.load (incRegIdx spec) (.goto fun _ ↦ nextLbl)))
  else .goto fun _ ↦ nextLbl

theorem incRestoreStmt_of_pos (inScan : Bool) (hnr : 0 < numRegs) :
    incRestoreStmt spec inScan =
      .pop .carry (fun v b? ↦ { v with optA := b? })
        (.branch (fun v ↦ v.optA.isSome)
          (branchFin numRegs (fun v ↦ ⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩) fun r ↦
            .push (.reg r) (fun v ↦ v.optA.getD false) (.goto fun _ ↦ .incRestore inScan))
          (.load (incRegIdx spec) (.goto fun _ ↦ if inScan then .scanInc else .eofInc))) := by
  simp [incRestoreStmt, hnr]

/-- Advance the micro-program counter to the next execution label. -/
def nextPC (pc : Fin spec.prog.length) : SLabel spec :=
  .exec ⟨pc.val + 1, Nat.succ_lt_succ pc.isLt⟩

end CoreStatements

end Papers.arxiv_2501_01599
