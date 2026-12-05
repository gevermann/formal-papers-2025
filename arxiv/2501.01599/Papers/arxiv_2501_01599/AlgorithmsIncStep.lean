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

public import Papers.arxiv_2501_01599.AlgorithmsTM2
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Verification of `StreamSpec.toFinTM2` Single-Register Increment

This module defines the pure scan semantics `evalScan` / `evalScanPrefix`, transparent
configuration aliases (`SCfg`, `SStk`, `auxSpaceS`), iteration wrappers, and proves single-register
increment correctness (`inc_step_single`).
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-- Pure streaming semantics over an input list `xs : List α` followed by EOF. -/
def evalScan {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs) :
    List α → spec.S → (Fin numRegs → ℕ) → spec.S × (Fin numRegs → ℕ)
  | [], st, regs =>
    let res := spec.onEOF st
    (res.1, fun r ↦ if res.2 r then regs r + 1 else regs r)
  | a :: xs, st, regs =>
    let res := spec.onSym st a
    evalScan spec xs res.1 (fun r ↦ if res.2 r then regs r + 1 else regs r)

/-- Prefix register sums after scanning the first `k` symbols of `L` with no EOF yet. -/
def evalScanPrefix {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs) :
    List α → spec.S → (Fin numRegs → ℕ) → spec.S × (Fin numRegs → ℕ)
  | [], st, regs => (st, regs)
  | a :: xs, st, regs =>
    let res := spec.onSym st a
    evalScanPrefix spec xs res.1 (fun r ↦ if res.2 r then regs r + 1 else regs r)

theorem evalScan_nil_def {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (st : spec.S) (regs : Fin numRegs → ℕ) :
    evalScan spec [] st regs =
      let res := spec.onEOF st
      (res.1, fun r ↦ if res.2 r then regs r + 1 else regs r) := rfl

theorem evalScan_cons_def {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (a : α) (xs : List α) (st : spec.S) (regs : Fin numRegs → ℕ) :
    evalScan spec (a :: xs) st regs =
      let res := spec.onSym st a
      evalScan spec xs res.1 (fun r ↦ if res.2 r then regs r + 1 else regs r) := rfl

theorem evalScanPrefix_nil_def {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (st : spec.S) (regs : Fin numRegs → ℕ) :
    evalScanPrefix spec [] st regs = (st, regs) := rfl

theorem evalScanPrefix_cons_def {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (a : α) (xs : List α) (st : spec.S) (regs : Fin numRegs → ℕ) :
    evalScanPrefix spec (a :: xs) st regs =
      let res := spec.onSym st a
      evalScanPrefix spec xs res.1 (fun r ↦ if res.2 r then regs r + 1 else regs r) := rfl

/-- Transparent stack family type for `StreamTM2`. -/
abbrev SStk (α : Type) (numRegs : ℕ) :=
  ∀ k : StreamStack numRegs, List (streamΓ α numRegs k)

/-- Transparent configuration type for `StreamTM2`. -/
abbrev SCfg {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs) :=
  TM2.Cfg (streamΓ α numRegs) (SLabel spec) (SVar spec)

/-- Single step of `spec.toFinTM2` typed over `SCfg spec`. -/
abbrev streamStep {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (c : SCfg spec) : Option (SCfg spec) :=
  spec.toFinTM2.step c

/-- Sum of lengths of all non-input stacks of `S : SStk α numRegs`. -/
def auxSpaceS {α : Type} {numRegs : ℕ} (S : SStk α numRegs) : ℕ :=
  (S .output).length + (S .carry).length + (S .tmpA).length + (S .tmpB).length +
    ∑ r : Fin numRegs, (S (.reg r)).length

theorem auxSpaceS_def {α : Type} {numRegs : ℕ} (S : SStk α numRegs) :
    auxSpaceS S = (S .output).length + (S .carry).length + (S .tmpA).length +
      (S .tmpB).length + ∑ r : Fin numRegs, (S (.reg r)).length := rfl

section IncStepProofs

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

theorem evalScanPrefix_append {xs ys : List α} {st : spec.S} {regs : Fin numRegs → ℕ} :
    evalScan spec (xs ++ ys) st regs =
      let mid := evalScanPrefix spec xs st regs
      evalScan spec ys mid.1 mid.2 := by
  induction xs generalizing st regs with
  | nil => rfl
  | cons a xs ih => simp [evalScan, evalScanPrefix, ih]

theorem evalScanPrefix_le {xs : List α} {st : spec.S} {regs : Fin numRegs → ℕ}
    (r : Fin numRegs) :
    (evalScanPrefix spec xs st regs).2 r ≤ regs r + xs.length := by
  induction xs generalizing st regs with
  | nil => simp [evalScanPrefix]
  | cons a xs ih =>
    simp only [evalScanPrefix, List.length_cons]
    refine (ih (st := (spec.onSym st a).1)
      (regs := fun r ↦ if (spec.onSym st a).2 r then regs r + 1 else regs r)).trans ?_
    split_ifs <;> omega

theorem reg_stack_auxSpace (c : SCfg spec) :
    auxSpaceOf (tm := spec.toFinTM2) c = auxSpaceS c.stk := by
  classical
  change (Finset.univ.filter (· ≠ (StreamStack.input : StreamStack numRegs))).sum
      (fun k ↦ (c.stk k).length) = auxSpaceS c.stk
  have heq : (Finset.univ.filter (· ≠ (StreamStack.input : StreamStack numRegs))) =
      ({.output, .carry, .tmpA, .tmpB} : Finset (StreamStack numRegs)) ∪
        Finset.univ.image StreamStack.reg := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    cases k <;> simp
  rw [heq, Finset.sum_union]
  · rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton, Finset.sum_image]
    · simp [auxSpaceS, add_assoc]
    · intro a _ b _ hab; exact StreamStack.reg.inj hab
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hk2
    rcases hk2 with ⟨r, rfl⟩
    simp at hk1

/-- Transparent initial configuration for `spec.toFinTM2` on input `L`. -/
def streamInitCfg (L : List α) : SCfg spec :=
  ⟨some .scan, spec.initVar, fun k ↦ match k with | .input => L | _ => []⟩

/-- Transparent halting configuration for `spec.toFinTM2` with output `L'`. -/
def streamHaltCfg (L' : List Bool) : SCfg spec :=
  ⟨none, spec.initVar, fun k ↦ match k with | .output => L' | _ => []⟩

theorem streamHaltCfg_def (L' : List Bool) :
    streamHaltCfg spec L' =
      ⟨none, spec.initVar, fun k ↦ match k with | .output => L' | _ => []⟩ := rfl

lemma streamInitCfg_eq (L : List α) :
    (initList spec.toFinTM2 L : SCfg spec) = streamInitCfg spec L := by
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k; cases k <;> simp [toFinTM2_k₀]; rfl

lemma streamHaltCfg_eq (L' : List Bool) :
    (haltList spec.toFinTM2 L' : SCfg spec) = streamHaltCfg spec L' := by
  refine congrArg (TM2.Cfg.mk _ _) ?_
  funext k; cases k <;> simp [toFinTM2_k₁]; rfl

lemma stream_step_eq (l : SLabel spec) (v : SVar spec) (S : SStk α numRegs) :
    streamStep spec ⟨some l, v, S⟩ = some (TM2.stepAux (spec.toFinTM2.m l) v S) := rfl

lemma iterate_stream_while {P Q : SCfg spec → Prop} {meas : SCfg spec → ℕ} {S : ℕ}
    (hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ S)
    (hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ S)
    (hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c')) :
    ∀ c, P c →
      ∃ k ≤ meas c + 1, ∃ c',
        (flip bind (streamStep spec))^[k] (some c) = some c' ∧ Q c' ∧
        (∀ t ≤ k, ∀ c_t : SCfg spec,
          (flip bind (streamStep spec))^[t] (some c) = some c_t → auxSpaceS c_t.stk ≤ S) := by
  intro c hc
  obtain ⟨k, hk, c', hev, hq, hsp⟩ := iterate_step_while (tm := spec.toFinTM2)
    (fun c h ↦ (reg_stack_auxSpace spec c).symm ▸ hSpaceP c h)
    (fun c h ↦ (reg_stack_auxSpace spec c).symm ▸ hSpaceQ c h) hStep c hc
  exact ⟨k, hk, c', hev, hq, fun t ht c_t hct ↦
    (reg_stack_auxSpace spec c_t) ▸ hsp t ht c_t hct⟩

lemma iterate_stream_seq {c₀ c₁ c₂ : SCfg spec} {k₁ k₂ S₁ S₂ : ℕ}
    (h₁ : (flip bind (streamStep spec))^[k₁] (some c₀) = some c₁)
    (hsp₁ : ∀ t ≤ k₁, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t] (some c₀) = some c_t → auxSpaceS c_t.stk ≤ S₁)
    (h₂ : (flip bind (streamStep spec))^[k₂] (some c₁) = some c₂)
    (hsp₂ : ∀ t ≤ k₂, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t] (some c₁) = some c_t → auxSpaceS c_t.stk ≤ S₂) :
    (flip bind (streamStep spec))^[k₁ + k₂] (some c₀) = some c₂ ∧
      (∀ t ≤ k₁ + k₂, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t] (some c₀) = some c_t →
        auxSpaceS c_t.stk ≤ max S₁ S₂) := by
  obtain ⟨hev, hsp⟩ := iterate_step_seq (tm := spec.toFinTM2)
    h₁ (fun t ht c_t hct ↦ (reg_stack_auxSpace spec c_t).symm ▸ hsp₁ t ht c_t hct)
    h₂ (fun t ht c_t hct ↦ (reg_stack_auxSpace spec c_t).symm ▸ hsp₂ t ht c_t hct)
  exact ⟨hev, fun t ht c_t hct ↦ (reg_stack_auxSpace spec c_t) ▸ hsp t ht c_t hct⟩

lemma iterate_stream_one {c₀ c₁ : SCfg spec} {S : ℕ}
    (h : streamStep spec c₀ = some c₁)
    (h0 : auxSpaceS c₀.stk ≤ S) (h1 : auxSpaceS c₁.stk ≤ S) :
    (flip bind (streamStep spec))^[1] (some c₀) = some c₁ ∧
    (∀ t ≤ 1, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t] (some c₀) = some c_t → auxSpaceS c_t.stk ≤ S) := by
  refine ⟨by rw [Function.iterate_one]; exact h, fun t ht c_t hct ↦ ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hct
    subst hct; exact h0
  · rw [Function.iterate_one] at hct
    have heq : c_t = c₁ := Option.some.inj (hct.symm.trans h)
    subst heq; exact h1

lemma stream_outputsInTimeAndAuxSpace {L : List α} {L' : List Bool} {steps T S : ℕ}
    (hsteps : steps ≤ T)
    (heval : (flip bind (streamStep spec))^[steps] (some (streamInitCfg spec L)) =
      some (streamHaltCfg spec L'))
    (hsp : ∀ t ≤ steps, ∀ c_t : SCfg spec,
      (flip bind (streamStep spec))^[t] (some (streamInitCfg spec L)) = some c_t →
      auxSpaceS c_t.stk ≤ S) :
    TM2OutputsInTimeAndAuxSpace spec.toFinTM2 L (some L') T S := by
  rw [← streamInitCfg_eq spec L, ← streamHaltCfg_eq spec L'] at heval
  refine outputsInTimeAndAuxSpace_of_halt hsteps heval fun t ht c_t hct ↦ ?_
  rw [reg_stack_auxSpace spec c_t]
  refine hsp t ht c_t ?_
  rwa [← streamInitCfg_eq spec L]

omit [Fintype α] in
private lemma auxSpaceS_reg_carry (S S₀ : SStk α numRegs) (r₀ : Fin numRegs)
    (bits : List Bool) (hBits : S₀ (.reg r₀) = bits)
    (hO : S .output = []) (hA : S .tmpA = []) (hB : S .tmpB = [])
    (hOther : ∀ r ≠ r₀, S (.reg r) = S₀ (.reg r)) :
    auxSpaceS S + bits.length =
      (S .carry).length + (S (.reg r₀)).length + ∑ r : Fin numRegs, (S₀ (.reg r)).length := by
  have hS : ∑ r : Fin numRegs, (S (.reg r)).length =
      (S (.reg r₀)).length + (Finset.univ.erase r₀).sum (fun r ↦ (S₀ (.reg r)).length) := by
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (S (.reg r)).length) (Finset.mem_univ r₀)]
    congr 1
    exact Finset.sum_congr rfl fun r hr ↦ by rw [hOther r (Finset.ne_of_mem_erase hr)]
  have hS0 : ∑ r : Fin numRegs, (S₀ (.reg r)).length =
      bits.length + (Finset.univ.erase r₀).sum (fun r ↦ (S₀ (.reg r)).length) := by
    rw [← Finset.add_sum_erase Finset.univ (fun r ↦ (S₀ (.reg r)).length) (Finset.mem_univ r₀),
      hBits]
  simp only [auxSpaceS, hO, hA, hB, List.length_nil, zero_add, add_zero]
  omega

private lemma regIdx_mod_eq (hnr : 0 < numRegs) {v : SVar spec} {r₀ : Fin numRegs}
    (hr₀ : v.regIdx.val = r₀.val) :
    (⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩ : Fin numRegs) = r₀ :=
  Fin.ext (by simp [hr₀, Nat.mod_eq_of_lt r₀.isLt])

private lemma step_incPop_true (inScan : Bool) (hnr : 0 < numRegs) (v : SVar spec)
    (r₀ : Fin numRegs) (hr₀ : v.regIdx.val = r₀.val) (S : SStk α numRegs) (bs : List Bool)
    (hStk : S (.reg r₀) = true :: bs) :
    streamStep spec ⟨some (.incPop inScan), v, S⟩ =
      some ⟨some (.incPop inScan), { v with optA := some true },
        Function.update (Function.update S (.reg r₀) bs) .carry (false :: S .carry)⟩ := by
  rw [stream_step_eq]
  change some (TM2.stepAux (incPopStmt spec inScan) v S) = _
  rw [incPopStmt_of_pos spec inScan hnr, stepAux_branchFin, regIdx_mod_eq spec hnr hr₀]
  simp [TM2.stepAux, hStk]

private lemma step_incPop_false (inScan : Bool) (hnr : 0 < numRegs) (v : SVar spec)
    (r₀ : Fin numRegs) (hr₀ : v.regIdx.val = r₀.val) (S : SStk α numRegs) (bs : List Bool)
    (hStk : S (.reg r₀) = false :: bs) :
    streamStep spec ⟨some (.incPop inScan), v, S⟩ =
      some ⟨some (.incRestore inScan), { v with optA := some false },
        Function.update S (.reg r₀) (true :: bs)⟩ := by
  rw [stream_step_eq]
  change some (TM2.stepAux (incPopStmt spec inScan) v S) = _
  rw [incPopStmt_of_pos spec inScan hnr, stepAux_branchFin, regIdx_mod_eq spec hnr hr₀]
  simp [TM2.stepAux, hStk]

private lemma step_incPop_nil (inScan : Bool) (hnr : 0 < numRegs) (v : SVar spec)
    (r₀ : Fin numRegs) (hr₀ : v.regIdx.val = r₀.val) (S : SStk α numRegs)
    (hStk : S (.reg r₀) = []) :
    streamStep spec ⟨some (.incPop inScan), v, S⟩ =
      some ⟨some (.incRestore inScan), { v with optA := none },
        Function.update S (.reg r₀) [true]⟩ := by
  rw [stream_step_eq]
  change some (TM2.stepAux (incPopStmt spec inScan) v S) = _
  rw [incPopStmt_of_pos spec inScan hnr, stepAux_branchFin, regIdx_mod_eq spec hnr hr₀]
  simp [TM2.stepAux, hStk]

private lemma step_incRestore_some (inScan : Bool) (hnr : 0 < numRegs) (v : SVar spec)
    (r₀ : Fin numRegs) (hr₀ : v.regIdx.val = r₀.val) (S : SStk α numRegs) (b : Bool)
    (bs : List Bool) (hCarry : S .carry = b :: bs) :
    streamStep spec ⟨some (.incRestore inScan), v, S⟩ =
      some ⟨some (.incRestore inScan), { v with optA := some b },
        Function.update (Function.update S .carry bs) (.reg r₀) (b :: S (.reg r₀))⟩ := by
  rw [stream_step_eq]
  change some (TM2.stepAux (incRestoreStmt spec inScan) v S) = _
  rw [incRestoreStmt_of_pos spec inScan hnr]
  simp only [TM2.stepAux, hCarry, List.head?_cons, Option.isSome_some, Bool.cond_true,
    stepAux_branchFin]
  rw [regIdx_mod_eq spec hnr hr₀]
  simp

private lemma step_incRestore_nil (inScan : Bool) (hnr : 0 < numRegs) (v : SVar spec)
    (S : SStk α numRegs) (hCarry : S .carry = []) :
    streamStep spec ⟨some (.incRestore inScan), v, S⟩ =
      some ⟨some (if inScan then .scanInc else .eofInc),
        incRegIdx spec { v with optA := none }, S⟩ := by
  rw [stream_step_eq]
  change some (TM2.stepAux (incRestoreStmt spec inScan) v S) = _
  rw [incRestoreStmt_of_pos spec inScan hnr]
  have hUpd : Function.update S .carry [] = S := by rw [← hCarry, Function.update_eq_self]
  cases inScan <;> simp [hCarry, TM2.stepAux, hUpd]

private def popTailHead : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => popTailHead bs

private lemma tzBits_add_popTailHead_length (L : List Bool) :
    tzBits L + (popTailHead L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [tzBits_nil, popTailHead]
  | cons b bs ih => cases b <;> simp [tzBits_cons_false, tzBits_cons_true, popTailHead]; omega

private lemma tzBits_split (bits pfx rest : List Bool) (hcat : pfx ++ rest = bits)
    (hp : ∀ b ∈ pfx, b = true) :
    pfx.length + tzBits rest = tzBits bits ∧ popTailHead rest = popTailHead bits := by
  induction pfx generalizing bits with
  | nil => simp_all
  | cons a pfx ih =>
    have ha : a = true := hp a (by simp)
    subst ha; simp only [List.cons_append] at hcat; subst hcat
    obtain ⟨h1, h2⟩ := ih (pfx ++ rest) rfl fun b hb ↦ hp b (by simp [hb])
    exact ⟨by simp [tzBits_cons_true]; omega, h2⟩

private lemma pop_phase_correct (inScan : Bool) (hnr : 0 < numRegs)
    (r₀ : Fin numRegs) (S₀ : SStk α numRegs)
    (hOut0 : S₀ .output = []) (hA0 : S₀ .tmpA = []) (hB0 : S₀ .tmpB = [])
    (hCarry0 : S₀ .carry = []) (bits : List Bool) (hBits : S₀ (.reg r₀) = bits)
    (v₀ : SVar spec) (hidx : v₀.regIdx = ⟨r₀.val, by omega⟩) :
    let spaceCap := (∑ r : Fin numRegs, (S₀ (.reg r)).length) + 1
    ∃ k ≤ tzBits bits + 1, ∃ opt,
      (flip bind (streamStep spec))^[k] (some ⟨some (.incPop inScan), v₀, S₀⟩) =
        some ⟨some (.incRestore inScan), { v₀ with optA := opt },
          Function.update (Function.update S₀ (.reg r₀) (popTailHead bits))
            .carry (List.replicate (tzBits bits) false)⟩ ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t] (some ⟨some (.incPop inScan), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ spaceCap) := by
  intro spaceCap
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.incPop inScan) ∧ (∃ opt, c.var = { v₀ with optA := opt }) ∧
    c.stk .output = [] ∧ c.stk .tmpA = [] ∧ c.stk .tmpB = [] ∧ c.stk .input = S₀ .input ∧
    (∀ r ≠ r₀, c.stk (.reg r) = S₀ (.reg r)) ∧
    ∃ pfx rest : List Bool, pfx ++ rest = bits ∧ (∀ b ∈ pfx, b = true) ∧
      c.stk (.reg r₀) = rest ∧ c.stk .carry = List.replicate pfx.length false
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (.incRestore inScan) ∧ (∃ opt, c.var = { v₀ with optA := opt }) ∧
    c.stk = Function.update (Function.update S₀ (.reg r₀) (popTailHead bits))
      .carry (List.replicate (tzBits bits) false)
  let meas : SCfg spec → ℕ := fun c ↦ tzBits (c.stk (.reg r₀))
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ spaceCap := by
    intro c ⟨_, _, hO, hA, hB, _, hOther, pfx, rest, hcat, _, hR0, hC⟩
    have hsp := auxSpaceS_reg_carry c.stk S₀ r₀ bits hBits hO hA hB hOther
    have hLen : pfx.length + rest.length = bits.length := by rw [← List.length_append, hcat]
    rw [hC, hR0, List.length_replicate] at hsp; omega
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ spaceCap := by
    intro c ⟨_, _, hS⟩
    have hsp := auxSpaceS_reg_carry c.stk S₀ r₀ bits hBits (by simp [hS, hOut0])
      (by simp [hS, hA0]) (by simp [hS, hB0]) (fun r hr ↦ by simp [hS, hr])
    have hne : (StreamStack.reg r₀ : StreamStack numRegs) ≠ .carry := by intro h; cases h
    rw [hS] at hsp ⊢
    simp only [Function.update_self, List.length_replicate, Function.update_of_ne hne] at hsp
    have := tzBits_add_popTailHead_length bits; omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, ⟨opt, hv⟩, hO, hA, hB, hI, hOther, pfx, rest, hcat, hp, hR0, hC⟩
    dsimp only at hl hv hO hA hB hI hOther hR0 hC; subst hl hv
    have hr₀ : ({ v₀ with optA := opt }.regIdx : Fin (numRegs + 1)).val = r₀.val := by
      simp [hidx]
    obtain ⟨htz0, hpth0⟩ := tzBits_split bits pfx rest hcat hp
    cases rest with
    | nil =>
      right
      refine ⟨_, step_incPop_nil spec inScan hnr _ r₀ hr₀ S hR0, rfl, ⟨none, rfl⟩, ?_⟩
      funext k; cases k with
      | input => simp [hI]
      | output => simp [hO, hOut0]
      | tmpA => simp [hA, hA0]
      | tmpB => simp [hB, hB0]
      | carry => simp [hC, ← htz0, tzBits_nil]
      | reg r =>
        by_cases hr : r = r₀
        · subst hr; simp [show popTailHead bits = [true] from hpth0.symm.trans rfl]
        · simp [hr, hOther r hr]
    | cons b bs =>
      cases b
      · right
        refine ⟨_, step_incPop_false spec inScan hnr _ r₀ hr₀ S bs hR0,
          rfl, ⟨some false, rfl⟩, ?_⟩
        have htz : tzBits bits = pfx.length := by simpa [tzBits_cons_false] using htz0.symm
        have hpth : popTailHead bits = true :: bs := by simpa [popTailHead] using hpth0.symm
        funext k; cases k with
        | input => simp [hI]
        | output => simp [hO, hOut0]
        | tmpA => simp [hA, hA0]
        | tmpB => simp [hB, hB0]
        | carry => simp [hC, htz]
        | reg r =>
          by_cases hr : r = r₀
          · subst hr; simp [hpth]
          · simp [hr, hOther r hr]
      · left
        refine ⟨_, step_incPop_true spec inScan hnr _ r₀ hr₀ S bs hR0, ?_, ?_⟩
        · refine ⟨rfl, ⟨some true, rfl⟩, hO, hA, hB, hI,
            fun r hr ↦ by simp [hr, hOther r hr],
            pfx ++ [true], bs, by simpa [List.append_assoc] using hcat,
            fun x hx ↦ (List.mem_append.mp hx).elim (hp x) (by simp_all),
            by simp, by rw [hC, ← List.replicate_succ]; simp⟩
        · have hne : (StreamStack.reg r₀ : StreamStack numRegs) ≠ .carry := by intro h; cases h
          change tzBits _ < tzBits (S (.reg r₀))
          dsimp only
          rw [Function.update_of_ne hne, Function.update_self, hR0, tzBits_cons_true]; omega
  obtain ⟨k, hk, c', hev, ⟨hl', ⟨opt, hv'⟩, hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep ⟨some (.incPop inScan), v₀, S₀⟩
      ⟨rfl, ⟨v₀.optA, by cases v₀; rfl⟩, hOut0, hA0, hB0, rfl, fun _ _ ↦ rfl,
        [], bits, rfl, fun _ h ↦ by simp at h, hBits, hCarry0⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hv' hS'; subst hl' hv' hS'
  exact ⟨k, by simpa [meas, hBits] using hk, opt, hev, hsp⟩

private lemma restore_phase_correct (inScan : Bool) (hnr : 0 < numRegs)
    (r₀ : Fin numRegs) (S₀ : SStk α numRegs)
    (hOut0 : S₀ .output = []) (hA0 : S₀ .tmpA = []) (hB0 : S₀ .tmpB = [])
    (hCarry0 : S₀ .carry = []) (bits : List Bool) (hBits : S₀ (.reg r₀) = bits)
    (v₀ : SVar spec) (hidx : v₀.regIdx = ⟨r₀.val, by omega⟩) (opt₀ : Option Bool) :
    let S₁ := Function.update (Function.update S₀ (.reg r₀) (popTailHead bits))
      .carry (List.replicate (tzBits bits) false)
    let spaceCap := (∑ r : Fin numRegs, (S₀ (.reg r)).length) + 1
    ∃ k ≤ tzBits bits + 1,
      (flip bind (streamStep spec))^[k]
          (some ⟨some (.incRestore inScan), { v₀ with optA := opt₀ }, S₁⟩) =
        some ⟨some (if inScan then .scanInc else .eofInc),
          incRegIdx spec { v₀ with optA := none },
          Function.update S₀ (.reg r₀) (incBits bits)⟩ ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.incRestore inScan), { v₀ with optA := opt₀ }, S₁⟩) = some c_t →
        auxSpaceS c_t.stk ≤ spaceCap) := by
  intro S₁ spaceCap
  have hRepInc : List.replicate (tzBits bits) false ++ popTailHead bits = incBits bits := by
    clear S₁ spaceCap hBits
    induction bits with
    | nil => simp [tzBits_nil, popTailHead, incBits_nil]
    | cons b bs ih =>
      cases b
      · simp [tzBits_cons_false, popTailHead, incBits_cons_false]
      · simp [tzBits_cons_true, popTailHead, incBits_cons_true, List.replicate_succ, ih]
  let P : SCfg spec → Prop := fun c ↦
    c.l = some (.incRestore inScan) ∧ (∃ opt, c.var = { v₀ with optA := opt }) ∧
    c.stk .output = [] ∧ c.stk .tmpA = [] ∧ c.stk .tmpB = [] ∧ c.stk .input = S₀ .input ∧
    (∀ r ≠ r₀, c.stk (.reg r) = S₀ (.reg r)) ∧
    ∃ nRem nDone : ℕ, nRem + nDone = tzBits bits ∧
      c.stk .carry = List.replicate nRem false ∧
      c.stk (.reg r₀) = List.replicate nDone false ++ popTailHead bits
  let Q : SCfg spec → Prop := fun c ↦
    c.l = some (if inScan then .scanInc else .eofInc) ∧
    c.var = incRegIdx spec { v₀ with optA := none } ∧
    c.stk = Function.update S₀ (.reg r₀) (incBits bits)
  let meas : SCfg spec → ℕ := fun c ↦ (c.stk .carry).length
  have hSpaceP : ∀ c, P c → auxSpaceS c.stk ≤ spaceCap := by
    intro c ⟨_, _, hO, hA, hB, _, hOther, nRem, nDone, _, hC, hR0⟩
    have hsp := auxSpaceS_reg_carry c.stk S₀ r₀ bits hBits hO hA hB hOther
    rw [hC, hR0, List.length_replicate, List.length_append, List.length_replicate] at hsp
    have := tzBits_add_popTailHead_length bits; omega
  have hSpaceQ : ∀ c, Q c → auxSpaceS c.stk ≤ spaceCap := by
    intro c ⟨_, _, hS⟩
    have hsp := auxSpaceS_reg_carry c.stk S₀ r₀ bits hBits (by simp [hS, hOut0])
      (by simp [hS, hA0]) (by simp [hS, hB0]) (fun r hr ↦ by simp [hS, hr])
    have hne : (StreamStack.carry : StreamStack numRegs) ≠ .reg r₀ := by intro h; cases h
    rw [hS] at hsp ⊢
    simp only [Function.update_of_ne hne, hCarry0, List.length_nil, Function.update_self] at hsp
    have := length_incBits_le bits; omega
  have hStep : ∀ c, P c →
      (∃ c', streamStep spec c = some c' ∧ P c' ∧ meas c' < meas c) ∨
      (∃ c', streamStep spec c = some c' ∧ Q c') := by
    rintro ⟨l, v, S⟩ ⟨hl, ⟨opt, hv⟩, hO, hA, hB, hI, hOther, nRem, nDone, hsumN, hC, hR0⟩
    dsimp only at hl hv hO hA hB hI hOther hC hR0; subst hl hv
    have hr₀ : ({ v₀ with optA := opt }.regIdx : Fin (numRegs + 1)).val = r₀.val := by
      simp [hidx]
    cases nRem with
    | zero =>
      right
      refine ⟨_, step_incRestore_nil spec inScan hnr _ S (by simpa using hC), rfl,
        by cases inScan <;> rfl, ?_⟩
      have hDone : nDone = tzBits bits := by omega
      subst hDone; funext k; cases k with
      | input | output | carry | tmpA | tmpB => simp [hI, hO, hOut0, hC, hCarry0, hA, hA0, hB, hB0]
      | reg r =>
        by_cases hr : r = r₀
        · subst hr; simp [hR0, hRepInc]
        · simp [hr, hOther r hr]
    | succ nRem' =>
      left
      have hC' : S .carry = false :: List.replicate nRem' false := by
        simpa [List.replicate_succ] using hC
      refine ⟨_, step_incRestore_some spec inScan hnr _ r₀ hr₀ S false _ hC', ?_, ?_⟩
      · refine ⟨rfl, ⟨some false, rfl⟩, hO, hA, hB, hI,
          fun r hr ↦ by simp [hr, hOther r hr],
          nRem', nDone + 1, by omega, by simp, ?_⟩
        dsimp only
        rw [Function.update_self, hR0, ← List.cons_append, ← List.replicate_succ,
          List.replicate_succ', List.append_assoc, List.singleton_append]
      · have hne : (StreamStack.carry : StreamStack numRegs) ≠ .reg r₀ := by intro h; cases h
        change (Function.update (Function.update S .carry (List.replicate nRem' false))
          (.reg r₀) (false :: S (.reg r₀)) .carry).length < (S .carry).length
        rw [Function.update_of_ne hne, Function.update_self, hC']; simp
  obtain ⟨k, hk, c', hev, ⟨hl', hv', hS'⟩, hsp⟩ :=
    iterate_stream_while spec hSpaceP hSpaceQ hStep
      ⟨some (.incRestore inScan), { v₀ with optA := opt₀ }, S₁⟩
      ⟨rfl, ⟨opt₀, rfl⟩, by simp [S₁, hOut0], by simp [S₁, hA0], by simp [S₁, hB0], by simp [S₁],
        fun r hr ↦ by simp [S₁, hr], tzBits bits, 0, by omega, by simp [S₁], by simp [S₁]⟩
  rcases c' with ⟨l', v', S'⟩; dsimp only at hl' hv' hS'; subst hl' hv' hS'
  exact ⟨k, by simpa [meas, S₁] using hk, hev, hsp⟩

/-- Incrementing register `r₀` at `incDispatch` preserves register invariants and uses
`≤ 2 * tzBits (encodeBinaryNat (regs r₀)) + 3` steps when `v.incs r₀ = true`, or `1` step
when `v.incs r₀ = false`. -/
lemma inc_step_single (inScan : Bool) (hnr : 0 < numRegs) (v : SVar spec)
    (hidx : v.regIdx.val < numRegs) (regs : Fin numRegs → ℕ) (S : SStk α numRegs)
    (hRegs : ∀ r : Fin numRegs, S (.reg r) = encodeBinaryNat (regs r))
    (hOut : S .output = []) (hCarry : S .carry = []) (hA : S .tmpA = []) (hB : S .tmpB = [])
    (m : ℕ) (hm : ∀ r : Fin numRegs, regs r ≤ m + 1) :
    let r₀ : Fin numRegs := ⟨v.regIdx.val, hidx⟩
    let regs' := if v.incs r₀ then Function.update regs r₀ (regs r₀ + 1) else regs
    let stepBound := if v.incs r₀ then 2 * tzBits (encodeBinaryNat (regs r₀)) + 3 else 1
    ∃ k ≤ stepBound, ∃ v',
      (flip bind (streamStep spec))^[k]
          (some ⟨some (if inScan then .scanInc else .eofInc), v, S⟩) =
        some ⟨some (if inScan then .scanInc else .eofInc), v',
          fun k ↦ match k with
            | .reg r => encodeBinaryNat (regs' r)
            | j => S j⟩ ∧
      v'.st = v.st ∧ v'.incs = v.incs ∧ v'.eof = v.eof ∧
      v'.regIdx = ⟨v.regIdx.val + 1, by omega⟩ ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
            (some ⟨some (if inScan then .scanInc else .eofInc), v, S⟩) = some c_t →
        auxSpaceS c_t.stk ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1) := by
  intro r₀ regs' stepBound
  have hmod : (⟨v.regIdx.val % numRegs, Nat.mod_lt _ hnr⟩ : Fin numRegs) = r₀ :=
    Fin.ext (Nat.mod_eq_of_lt hidx)
  have hSumBase : (∑ r : Fin numRegs, (S (.reg r)).length) ≤
      numRegs * (Nat.log2 (m + 1) + 1) := by
    calc ∑ r : Fin numRegs, (S (.reg r)).length
      _ ≤ ∑ _r : Fin numRegs, (Nat.log2 (m + 1) + 1) :=
          Finset.sum_le_sum fun r _ ↦ by rw [hRegs r]; exact length_encodeBinaryNat_le_of_le (hm r)
      _ = numRegs * (Nat.log2 (m + 1) + 1) := by simp
  have hBaseCap : auxSpaceS S ≤ (∑ r : Fin numRegs, (S (.reg r)).length) + 1 := by
    simp [auxSpaceS, hOut, hCarry, hA, hB]
  by_cases hInc : v.incs r₀ = true
  · have hdisp : streamStep spec ⟨some (if inScan then .scanInc else .eofInc), v, S⟩ =
        some ⟨some (.incPop inScan), v, S⟩ := by
      rw [stream_step_eq]
      cases inScan <;> simp [incDispatchStmt_of_pos spec _ hnr, hidx, hmod, hInc, TM2.stepAux]
    obtain ⟨hdisp1, hsp0⟩ := iterate_stream_one spec hdisp hBaseCap hBaseCap
    have hidxEq : v.regIdx = ⟨r₀.val, by omega⟩ := Fin.ext rfl
    obtain ⟨k1, hk1, opt, hev1, hsp1⟩ := pop_phase_correct spec inScan hnr r₀ S
      hOut hA hB hCarry (encodeBinaryNat (regs r₀)) (hRegs r₀) v hidxEq
    obtain ⟨k2, hk2, hev2, hsp2⟩ := restore_phase_correct spec inScan hnr r₀ S
      hOut hA hB hCarry (encodeBinaryNat (regs r₀)) (hRegs r₀) v hidxEq opt
    obtain ⟨hev12, hsp12⟩ := iterate_stream_seq spec hdisp1 hsp0 hev1 hsp1
    obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev12 hsp12 hev2 hsp2
    have hSeq : Function.update S (.reg r₀) (incBits (encodeBinaryNat (regs r₀))) =
        fun k ↦ match k with | .reg r => encodeBinaryNat (regs' r) | j => S j := by
      funext k; cases k with
      | input | output | carry | tmpA | tmpB => simp
      | reg r =>
        by_cases hr : r = r₀
        · subst hr; simp [regs', hInc, incBits_encodeBinaryNat]
        · simp [regs', hInc, hr, hRegs r]
    rw [hSeq] at hev
    refine ⟨1 + k1 + k2, ?_, incRegIdx spec { v with optA := none }, hev, rfl, rfl, rfl,
      by simp [incRegIdx_def]; omega, fun t ht c_t hct ↦ ?_⟩
    · simp only [stepBound, hInc, ↓reduceIte]; omega
    · have hmax := hsp t ht c_t hct; rw [max_self, max_self] at hmax; omega
  · have hIncf : v.incs r₀ = false := Bool.eq_false_iff.mpr hInc
    have hdisp : streamStep spec ⟨some (if inScan then .scanInc else .eofInc), v, S⟩ =
        some ⟨some (if inScan then .scanInc else .eofInc), incRegIdx spec v, S⟩ := by
      rw [stream_step_eq]
      cases inScan <;> simp [incDispatchStmt_of_pos spec _ hnr, hidx, hmod, hIncf, TM2.stepAux]
    obtain ⟨hev1, hsp1⟩ := iterate_stream_one spec hdisp
      (S := numRegs * (Nat.log2 (m + 1) + 1) + 1)
      (hBaseCap.trans (Nat.add_le_add_right hSumBase 1))
      (hBaseCap.trans (Nat.add_le_add_right hSumBase 1))
    have hSeq : S = fun k ↦ match k with | .reg r => encodeBinaryNat (regs' r) | j => S j := by
      funext k; cases k with
      | input | output | carry | tmpA | tmpB => rfl
      | reg r => simp [regs', hIncf, hRegs r]
    refine ⟨1, by simp [stepBound, hIncf], incRegIdx spec v,
      by rw [hev1]; exact congrArg (fun s ↦ some (TM2.Cfg.mk _ _ s)) hSeq, rfl, rfl, rfl,
      by simp [incRegIdx_def]; omega, hsp1⟩

end IncStepProofs

end Papers.arxiv_2501_01599
