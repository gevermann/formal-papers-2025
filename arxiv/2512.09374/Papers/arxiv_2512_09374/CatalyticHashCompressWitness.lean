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

public import Papers.arxiv_2512_09374.CatalyticHashCompressCompile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness-Emitting Catalytic Hash-Compression Wrapper (`lemma:check`, `lemma:sac1`)

Wraps `hashCompMachine c ℓFn ΔFn` (`CatalyticHashCompressQuery.lean`) into a witness-emitting
implicit-query catalytic machine `hashCompWitnessMachine c ℓFn ΔFn emitEvalBit` that intercepts
execution right before Phase 7, streams all `q * b` bits of `encodeHashList b hsGood` directly from
the catalytic tape onto the write-only output tape via `hcQInit`, and then runs the unmodified
evaluation and reverse rank-unranking catalytic restoration phases (optionally appending the final
decision bit `eval hsGood` when `emitEvalBit = true`).

## Main definitions
* `CTISPRelWithOracle`: native `CatalyticOracleTM` search / relation class
  `CTISP[t(n), s(n), c(n)]^A` where the output witness may depend on the initial catalytic tape `τ`.
* `hashCompWitnessMachine`: witness-emitting wrapper around `hashCompMachine`.

## Main results
* `hashComp_witness_CTISPRelWithOracle_of_constructible`
* `hashComp_witness_CTISPRelWithOracle_of_rat`
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Native Catalytic Search Relation Class `CTISPRelWithOracle` -/

section CatalyticRelClass

/-- Native catalytic search / relation class `CTISP[t(n), s(n), c(n)]^A`: a single finite-state
binary `CatalyticOracleTM` with oracle `A` that, for every input `a` and every initial catalytic
tape `τ` of length `cc₁ * c |enc a| + cc₂`, halts within `ct₁ * t |enc a| + ct₂` steps and
`cs₁ * s |enc a| + cs₂` workspace, restores `τ` identically, and writes `encOut w` for some valid
witness `w` satisfying `R a w` (possibly depending on `τ`). -/
@[expose] def CTISPRelWithOracle {α β : Type} (A : Set (List Bool)) (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) (t s c : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : CatalyticOracleTM k State)
    (ct₁ ct₂ cs₁ cs₂ cc₁ cc₂ : ℕ),
    ∀ (a : α) (τ : Fin (cc₁ * c (enc a).length + cc₂) → Bool),
      let T := ct₁ * t (enc a).length + ct₂
      let fin := M.run A (enc a) τ T
      fin.base.tapes.state = none ∧
      fin.base.catTape = τ ∧
      M.workSpace A (M.initCfg (enc a) τ) T ≤ cs₁ * s (enc a).length + cs₂ ∧
      ∃ w : β, R a w ∧ fin.base.tapes.output = encOut w

theorem CTISPRelWithOracle.of_affine_cat {α β : Type} {A : Set (List Bool)} {R : α → β → Prop}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {t s c : ℕ → ℕ} {a₁ a₂ : ℕ}
    (h : CTISPRelWithOracle A R enc encOut t s (fun n => a₁ * c n + a₂)) :
    CTISPRelWithOracle A R enc encOut t s c := by
  obtain ⟨k, State, hFin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩ := h
  refine ⟨k, State, hFin, M, ct₁, ct₂, cs₁, cs₂, cc₁ * a₁, cc₁ * a₂ + cc₂, fun a τ => ?_⟩
  have hlen : cc₁ * a₁ * c (enc a).length + (cc₁ * a₂ + cc₂) =
      cc₁ * (a₁ * c (enc a).length + a₂) + cc₂ := by ring
  let τ' : Fin (cc₁ * (a₁ * c (enc a).length + a₂) + cc₂) → Bool :=
    fun i => τ ⟨i.val, hlen.symm ▸ i.isLt⟩
  have hrun := hM a τ'
  have hcast : ∀ {cLen : ℕ} (hEq : cLen = cc₁ * (a₁ * c (enc a).length + a₂) + cc₂)
      (τ0 : Fin cLen → Bool), (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      let T := ct₁ * t (enc a).length + ct₂
      let fin := M.run A (enc a) τ0 T
      fin.base.tapes.state = none ∧
      fin.base.catTape = τ0 ∧
      M.workSpace A (M.initCfg (enc a) τ0) T ≤ cs₁ * s (enc a).length + cs₂ ∧
      ∃ w : β, R a w ∧ fin.base.tapes.output = encOut w := by
    intro cLen hEq τ0 hτ0
    subst hEq
    have hτeq : τ0 = τ' := funext hτ0
    subst hτeq
    exact hrun
  exact hcast hlen τ fun _ => rfl

end CatalyticRelClass

/-! ### 2. Witness-Emitting Implicit-Query Machine `hashCompWitnessMachine` -/

section WitnessMachineDef

/-- State of `hashCompWitnessMachine`: `(innerHCState, (witMode, emIdx))`.
* `witMode = 0`: mirror `hashCompMachine` until entering `phase = 7`.
* `witMode = 1`: read bit `emIdx` of `encodeHashList b hsGood` via `hcQInit`.
* `witMode = 2/3`: emit `false`/`true` and increment `emIdx`.
* `witMode = 4`: mirror `hashCompMachine` through evaluation and restoration (suppressing
  `phase = 12`'s `.emitBit` when `emitEvalBit = false`). -/
abbrev HCWitState := HCState × (ℕ × ℕ)

/-- Canonical binary encoding of `HCWitState`. -/
@[expose] def encHCWitState : HCWitState ↪ List Bool :=
  encPair encHCState (encPair encNat encNat)

/-- Bit length of a natural number in binary (`0` for `0`, `Nat.log2 z + 1` for `z > 0`). -/
@[expose] def natBitLen (z : ℕ) : ℕ := if z = 0 then 0 else Nat.log2 z + 1

private theorem natBitLen_eq_size (z : ℕ) : natBitLen z = z.size := by
  unfold natBitLen
  by_cases h0 : z = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    have h1 : 2 ^ Nat.log2 z ≤ z := Nat.log2_self_le h0
    have h2 : z < 2 ^ (Nat.log2 z + 1) := Nat.lt_log2_self
    have hle : z.size ≤ Nat.log2 z + 1 := Nat.size_le.mpr h2
    have hge : Nat.log2 z + 1 ≤ z.size := by
      by_contra hlt
      have hlt' : z.size ≤ Nat.log2 z := by omega
      have h3 := (Nat.lt_size_self z).trans_le (Nat.pow_le_pow_right two_pos hlt')
      omega
    omega

/-- Closed-form length of the framed Phase-7 header `frame (encHCHdr (true, n, Δ, b, q, 0))`. -/
@[expose] def hcWitHlen7 (st : HCState) : ℕ :=
  let (n, b, _, Δ, q, _) := st.1
  4 * (natBitLen n + natBitLen Δ + natBitLen b + natBitLen q) + 15

private theorem hcWitHlen7_eq (st : HCState) :
    let (n, b, _, Δ, q, _) := st.1
    hcWitHlen7 st = (frame (encHCHdr (true, n, Δ, b, q, 0))).length := by
  rcases st with ⟨⟨n, b, s, Δ, q, t⟩, regs, mask, ans, uf⟩
  dsimp only [hcWitHlen7]
  simp only [encHCHdr_eq, length_frame, length_encPair, encBool_apply, List.length_singleton,
    encNat_apply, Nat.size_eq_bits_len, natBitLen_eq_size, Nat.size_zero]
  ring

/-- Step operation of `hashCompWitnessMachine`. -/
@[expose] def hcWitStepOp (emitEvalBit : Bool) (w : HCWitState) : Option CatOp :=
  let (st, mode, idx) := w
  let (n, b, _, _, q, _) := st.1
  if mode = 0 then
    if st.2.1.1 = 7 then some .nop else hcStepOp st
  else if mode = 1 then
    if idx < q * b then (hcQInit (st, hcWitHlen7 st + n + idx)).2.2 else some .nop
  else if mode = 2 then some (.emitBit false)
  else if mode = 3 then some (.emitBit true)
  else if !emitEvalBit && st.2.1.1 = 12 then some .nop
  else hcStepOp st

/-- State transition of `hashCompWitnessMachine`. -/
@[expose] def hcWitNext (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) (emitEvalBit : Bool)
    (p : HCWitState × Option Bool) : HCWitState :=
  let ((st, mode, idx), rep) := p
  let (_, b, _, _, q, _) := st.1
  if mode = 0 then
    if st.2.1.1 = 7 then (st, 1, 0) else (hcNext c ℓFn ΔFn (st, rep), 0, 0)
  else if mode = 1 then
    if idx < q * b then (st, if rep.getD false then 3 else 2, idx) else (st, 4, 0)
  else if mode = 2 then (st, 1, idx + 1)
  else if mode = 3 then (st, 1, idx + 1)
  else if !emitEvalBit && st.2.1.1 = 12 then (hcNext c ℓFn ΔFn (st, none), 4, 0)
  else (hcNext c ℓFn ΔFn (st, rep), 4, 0)

/-- Halting predicate of `hashCompWitnessMachine`. -/
@[expose] def hcWitHalted (w : HCWitState) : Bool :=
  (w.2.1 == 4) && decide (w.1.2.1.1 = 13)

/-- Witness-emitting implicit-query catalytic hash-compression machine. -/
@[expose] def hashCompWitnessMachine (c : ℕ) (ℓFn ΔFn : ℕ → ℕ) (emitEvalBit : Bool) :
    CatalyticImplicitOracleMachine HCWitState HCQState where
  init := ((hashCompMachine c ℓFn ΔFn).init, 0, 0)
  stepOp := hcWitStepOp emitEvalBit
  next := hcWitNext c ℓFn ΔFn emitEvalBit
  halted := hcWitHalted
  qInit p := hcQInit (p.1.1, p.2)
  qMachine := hcQMachine
  qOut r := r.2.1

end WitnessMachineDef

/-! ### 3. `ComputableInSpace` of All 8 Callbacks -/

section WitnessInSpace

open Turing.MultiTapeTM.ComputableInSpace

private theorem budget_natBitLen {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {f : α → ℕ} (hf : ComputableInSpace f encIn encNat Bs) :
    ComputableInSpace (fun x => natBitLen (f x)) encIn encNat Bs :=
  (budget_ite (budget_natEq hf (budget_const 0)) (budget_const 0)
    (budget_natSucc (Papers.arxiv_2512_09374.ComputableInSpace.budget_natLog2 hf))).of_enc_eq
    fun x => by
      unfold natBitLen; simp only [decide_eq_true_eq]

private theorem budget_hcWitHlen7 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {hst : α → HCState} (h : ComputableInSpace hst encIn encHCState Bs) :
    ComputableInSpace (fun x => hcWitHlen7 (hst x)) encIn encNat Bs := by
  have hP := ComputableInSpace.fst' h
  have hn := ComputableInSpace.fst' hP
  have hP1 := ComputableInSpace.snd' hP
  have hb := ComputableInSpace.fst' hP1
  have hP2 := ComputableInSpace.snd' hP1
  have hP3 := ComputableInSpace.snd' hP2
  have hΔ := ComputableInSpace.fst' hP3
  have hq := ComputableInSpace.fst' (ComputableInSpace.snd' hP3)
  exact (budget_natAdd
    (budget_natMul (budget_const 4)
      (budget_natAdd (budget_natAdd (budget_natAdd (budget_natBitLen hn)
        (budget_natBitLen hΔ)) (budget_natBitLen hb)) (budget_natBitLen hq)))
    (budget_const 15)).of_enc_eq fun x => by
    rcases hst x with ⟨⟨n, b, s, Δ, q, t⟩, regs, mask, ans, uf⟩
    rfl

private theorem hashCompWitnessMachine_parts_inSpace (c : ℕ) {ℓFn ΔFn : ℕ → ℕ}
    (emitEvalBit : Bool)
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (hΔS : ComputableInSpace ΔFn encNat encNat (fun n => (encNat n).length + 1)) :
    let M := hashCompWitnessMachine c ℓFn ΔFn emitEvalBit
    ComputableInSpace M.stepOp encHCWitState (encOption encCatOp)
      (fun w => (encHCWitState w).length) ∧
    ComputableInSpace M.next (encPair encHCWitState (encOption encBool)) encHCWitState
      (fun p => (encPair encHCWitState (encOption encBool) p).length) ∧
    ComputableInSpace M.halted encHCWitState encBool (fun w => (encHCWitState w).length) ∧
    ComputableInSpace M.qInit (encPair encHCWitState encNat) encHCQState
      (fun p => (encPair encHCWitState encNat p).length) ∧
    ComputableInSpace M.qMachine.action encHCQState encCatOp (fun r => (encHCQState r).length) ∧
    ComputableInSpace M.qMachine.next (encPair encHCQState (encOption encBool)) encHCQState
      (fun p => (encPair encHCQState (encOption encBool) p).length) ∧
    ComputableInSpace M.qMachine.halted encHCQState encBool (fun r => (encHCQState r).length) ∧
    ComputableInSpace M.qOut encHCQState (encOption encBool)
      (fun r => (encHCQState r).length) := by
  obtain ⟨hstep0, hnext0, _, hqInit0, hqAct0, hqNext0, hqHalt0, hqOut0⟩ :=
    hashCompMachine_parts_inSpace c hℓS hΔS
  have hstepOp : ComputableInSpace (hcWitStepOp emitEvalBit) encHCWitState (encOption encCatOp)
      (fun w => (encHCWitState w).length) := by
    have hst := ComputableInSpace.fst encHCState (encPair encNat encNat)
    have hmi := ComputableInSpace.snd encHCState (encPair encNat encNat)
    have hmode := ComputableInSpace.fst' hmi
    have hidx := ComputableInSpace.snd' hmi
    have hP := ComputableInSpace.fst' hst
    have hn := ComputableInSpace.fst' hP
    have hP1 := ComputableInSpace.snd' hP
    have hb := ComputableInSpace.fst' hP1
    have hq := ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
      (ComputableInSpace.snd' hP1)))
    have hph := ComputableInSpace.fst' (ComputableInSpace.fst' (ComputableInSpace.snd' hst))
    have hbase := budget_comp_linear hstep0 hst
    have hnop := budget_const (encIn := encHCWitState) (encB := encOption encCatOp)
      (Bs := fun w => (encHCWitState w).length) (some CatOp.nop)
    have hpos := budget_natAdd (budget_natAdd (budget_hcWitHlen7 hst) hn) hidx
    have hqi := budget_comp_linear hqInit0 (budget_prod hst hpos)
    have hqop := ComputableInSpace.snd' (ComputableInSpace.snd' hqi)
    have hbr0 := budget_ite (budget_natEq hph (budget_const 7)) hnop hbase
    have hbr1 := budget_ite (budget_natLt hidx (budget_natMul hq hb)) hqop hnop
    have hbr2 := budget_const (encIn := encHCWitState) (encB := encOption encCatOp)
      (Bs := fun w => (encHCWitState w).length) (some (CatOp.emitBit false))
    have hbr3 := budget_const (encIn := encHCWitState) (encB := encOption encCatOp)
      (Bs := fun w => (encHCWitState w).length) (some (CatOp.emitBit true))
    have hbr4 := budget_ite (budget_ite (budget_const (!emitEvalBit))
      (budget_natEq hph (budget_const 12)) (budget_const false)) hnop hbase
    exact (budget_ite (budget_natEq hmode (budget_const 0)) hbr0
      (budget_ite (budget_natEq hmode (budget_const 1)) hbr1
      (budget_ite (budget_natEq hmode (budget_const 2)) hbr2
      (budget_ite (budget_natEq hmode (budget_const 3)) hbr3 hbr4)))).of_enc_eq fun w => by
      rcases w with ⟨⟨⟨n, b, s, Δ, q, t⟩, regs, mask, ans, uf⟩, mode, idx⟩
      refine congrArg (encOption encCatOp) ?_
      unfold hcWitStepOp
      cases emitEvalBit <;> simp only [Bool.not_false, Bool.not_true, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      all_goals rfl
  have hnext : ComputableInSpace (hcWitNext c ℓFn ΔFn emitEvalBit)
      (encPair encHCWitState (encOption encBool)) encHCWitState
      (fun p => (encPair encHCWitState (encOption encBool) p).length) := by
    have hw := ComputableInSpace.fst encHCWitState (encOption encBool)
    have hrep := ComputableInSpace.snd encHCWitState (encOption encBool)
    have hst := ComputableInSpace.fst' hw
    have hmi := ComputableInSpace.snd' hw
    have hmode := ComputableInSpace.fst' hmi
    have hidx := ComputableInSpace.snd' hmi
    have hP := ComputableInSpace.fst' hst
    have hP1 := ComputableInSpace.snd' hP
    have hb := ComputableInSpace.fst' hP1
    have hq := ComputableInSpace.fst' (ComputableInSpace.snd' (ComputableInSpace.snd'
      (ComputableInSpace.snd' hP1)))
    have hph := ComputableInSpace.fst' (ComputableInSpace.fst' (ComputableInSpace.snd' hst))
    have hnextRep := budget_comp_linear hnext0 (budget_prod hst hrep)
    have hnextNone :=
      budget_comp_linear hnext0 (budget_prod hst
        (budget_const (encB := encOption encBool) (none : Option Bool)))
    have h0 := budget_const (encIn := encPair encHCWitState (encOption encBool))
      (encB := encNat) (Bs := fun p => (encPair encHCWitState (encOption encBool) p).length) 0
    have h1 := budget_const (encIn := encPair encHCWitState (encOption encBool))
      (encB := encNat) (Bs := fun p => (encPair encHCWitState (encOption encBool) p).length) 1
    have h2 := budget_const (encIn := encPair encHCWitState (encOption encBool))
      (encB := encNat) (Bs := fun p => (encPair encHCWitState (encOption encBool) p).length) 2
    have h3 := budget_const (encIn := encPair encHCWitState (encOption encBool))
      (encB := encNat) (Bs := fun p => (encPair encHCWitState (encOption encBool) p).length) 3
    have h4 := budget_const (encIn := encPair encHCWitState (encOption encBool))
      (encB := encNat) (Bs := fun p => (encPair encHCWitState (encOption encBool) p).length) 4
    have hbr0 := budget_ite (budget_natEq hph (budget_const 7))
      (budget_prod hst (budget_prod h1 h0))
      (budget_prod hnextRep (budget_prod h0 h0))
    have hbr1 := budget_ite (budget_natLt hidx (budget_natMul hq hb))
      (budget_prod hst (budget_prod
        (budget_ite (budget_optionGetD false hrep) h3 h2) hidx))
      (budget_prod hst (budget_prod h4 h0))
    have hbr23 := budget_prod hst (budget_prod h1 (budget_natSucc hidx))
    have hbr4 := budget_ite (budget_ite (budget_const (!emitEvalBit))
      (budget_natEq hph (budget_const 12)) (budget_const false))
      (budget_prod hnextNone (budget_prod h4 h0))
      (budget_prod hnextRep (budget_prod h4 h0))
    exact (budget_ite (budget_natEq hmode (budget_const 0)) hbr0
      (budget_ite (budget_natEq hmode (budget_const 1)) hbr1
      (budget_ite (budget_natEq hmode (budget_const 2)) hbr23
      (budget_ite (budget_natEq hmode (budget_const 3)) hbr23 hbr4)))).of_enc_eq fun p => by
      rcases p with ⟨⟨⟨⟨n, b, s, Δ, q, t⟩, regs, mask, ans, uf⟩, mode, idx⟩, rep⟩
      refine congrArg encHCWitState ?_
      unfold hcWitNext
      cases emitEvalBit <;> simp only [Bool.not_false, Bool.not_true, Bool.true_and,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      all_goals rfl
  have hhalted : ComputableInSpace hcWitHalted encHCWitState encBool
      (fun w => (encHCWitState w).length) := by
    have hst := ComputableInSpace.fst encHCState (encPair encNat encNat)
    have hmode := ComputableInSpace.fst' (ComputableInSpace.snd encHCState (encPair encNat encNat))
    have hph := ComputableInSpace.fst' (ComputableInSpace.fst' (ComputableInSpace.snd' hst))
    exact (budget_ite (budget_natEq hmode (budget_const 4))
      (budget_natEq hph (budget_const 13)) (budget_const false)).of_enc_eq fun w => by
      unfold hcWitHalted
      by_cases h1 : w.2.1 = 4 <;> simp [h1]
  have hqInit : ComputableInSpace (fun p : HCWitState × ℕ => hcQInit (p.1.1, p.2))
      (encPair encHCWitState encNat) encHCQState
      (fun p => (encPair encHCWitState encNat p).length) :=
    budget_comp_linear hqInit0
      (budget_prod (ComputableInSpace.fst' (ComputableInSpace.fst encHCWitState encNat))
        (ComputableInSpace.snd encHCWitState encNat))
  exact ⟨hstepOp, hnext, hhalted, hqInit, hqAct0, hqNext0, hqHalt0, hqOut0⟩

end WitnessInSpace

/-! ### 4. Simulation Proof & Compilation into `CTISPRelWithOracle` -/

section WitnessSim

private theorem hcStepOp_ne_emitBit_of_lt_twelve {st : HCState} (h : st.2.1.1 < 12) (b : Bool) :
    hcStepOp st ≠ some (.emitBit b) := by
  rcases st with ⟨⟨n, b0, s, Δ, q, t⟩, ⟨ph, k, mG, bit, val, p2, cand, cnt⟩, mask, ans, uf⟩
  dsimp only at h
  dsimp only [hcStepOp_eq]
  interval_cases ph <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
  · intro heq; cases heq
  · by_cases h1 : k < t <;> by_cases h2 : mG < q <;> by_cases h3 : bit < b0 <;>
      simp only [h1, h2, h3, ↓reduceIte] <;> intro heq <;> cases heq
  · intro heq; cases heq
  · by_cases h1 : cand < val <;> simp only [h1, ↓reduceIte] <;> intro heq <;> cases heq
  · by_cases h1 : bit < b0 - s <;> simp only [h1, ↓reduceIte] <;> intro heq <;> cases heq
  · by_cases h1 : k < q <;> simp only [h1, ↓reduceIte] <;> intro heq <;> cases heq
  · by_cases h1 : bit < b0 <;> simp only [h1, ↓reduceIte] <;> intro heq <;> cases heq
  · intro heq; cases heq
  · intro heq; cases heq
  · by_cases h1 : bit < b0 - s <;> simp only [h1, ↓reduceIte] <;> intro heq <;> cases heq
  · intro heq; cases heq
  · by_cases h1 : bit < b0 <;> simp only [h1, ↓reduceIte] <;> intro heq <;> cases heq

private theorem encHCWitState_le {st : HCState} {mode idx Smax L : ℕ}
    (hst : (encHCState st).length ≤ Smax) (hmode : mode ≤ 4)
    (hidx : (encNat idx).length ≤ L) :
    (encHCWitState (st, mode, idx)).length ≤ 2 * Smax + L + 20 := by
  have hm : (encNat mode).length ≤ 3 := by interval_cases mode <;> decide
  simp only [encHCWitState, length_encPair]
  omega

private theorem witness_mirror_seg {c : ℕ} {ℓFn ΔFn : ℕ → ℕ} (emitEvalBit : Bool)
    {A : Set (List Bool)} {x : List Bool} {c1 Smax PosMax QlenMax T : ℕ}
    {s0 s1 : HCState} {τ0 τ1 : Fin c1 → Bool} {mode : ℕ} (pref : List Bool)
    (hmode : mode = 0 ∨ mode = 4)
    (hseg : HCSeg (hashCompMachine c ℓFn ΔFn) A (hcVirtualQuery x) x Smax PosMax QlenMax
      ⟨s0, τ0, []⟩ ⟨s1, τ1, []⟩ T)
    (hguard : ∀ j < T,
      let sj := (((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[j] ⟨s0, τ0, []⟩).state
      sj.2.1.1 < 12 ∧ (mode = 0 → sj.2.1.1 ≠ 7)) :
    let MW := hashCompWitnessMachine c ℓFn ΔFn emitEvalBit
    let qW : HCWitState → (Fin c1 → Bool) → List Bool := fun w τ => hcVirtualQuery x w.1 τ
    (MW.step A qW x)^[T] ⟨(s0, mode, 0), τ0, pref⟩ = ⟨(s1, mode, 0), τ1, pref⟩ ∧
    ∀ j < T,
      let cjW := (MW.step A qW x)^[j] ⟨(s0, mode, 0), τ0, pref⟩
      let cj0 := ((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[j] ⟨s0, τ0, []⟩
      cjW = ⟨(cj0.state, mode, 0), cj0.catTape, pref⟩ ∧
      MW.halted cjW.state = false ∧
      (encHCWitState cjW.state).length ≤ 2 * Smax + 20 ∧
      (encHCQState (MW.qInit (cjW.state, 0))).length ≤ Smax ∧
      (∀ op, MW.stepOp cjW.state = some op → op.IsOuterAllowed c1 ∧ op.scanPos ≤ PosMax) ∧
      (MW.stepOp cjW.state = none →
        (qW cjW.state cjW.catTape).length ≤ QlenMax ∧
        MW.QReaderSpecAt encHCQState x qW cjW.state cjW.catTape 1 Smax PosMax) := by
  intro MW qW
  have hM := hashCompMachine c ℓFn ΔFn
  have hsync : ∀ k ≤ T,
      let ck0 := ((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[k] ⟨s0, τ0, []⟩
      (MW.step A qW x)^[k] ⟨(s0, mode, 0), τ0, pref⟩ =
        ⟨(ck0.state, mode, 0), ck0.catTape, pref⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      set ck := ((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[k] ⟨s0, τ0, []⟩
      have hkT : k < T := by omega
      have hInv := hseg.2 k hkT
      have hG : ck.state.2.1.1 < 12 ∧ (mode = 0 → ck.state.2.1.1 ≠ 7) := hguard k hkT
      have hnh0 : (hashCompMachine c ℓFn ΔFn).halted ck.state = false := hInv.1
      have hnhW : MW.halted (ck.state, mode, 0) = false := by
        simp only [MW, hashCompWitnessMachine, hcWitHalted]
        have hne13 : ck.state.2.1.1 ≠ 13 := by omega
        simp [hne13]
      have hstepEq : MW.stepOp (ck.state, mode, 0) = hcStepOp ck.state := by
        rcases hmode with rfl | rfl
        · simp [MW, hashCompWitnessMachine, hcWitStepOp, hG.2 rfl]
        · have hne12 : ck.state.2.1.1 ≠ 12 := by omega
          simp [MW, hashCompWitnessMachine, hcWitStepOp, hne12]
      have hnextEq : ∀ rep, MW.next ((ck.state, mode, 0), rep) =
          (hcNext c ℓFn ΔFn (ck.state, rep), mode, 0) := fun rep => by
        rcases hmode with rfl | rfl
        · simp [MW, hashCompWitnessMachine, hcWitNext, hG.2 rfl]
        · have hne12 : ck.state.2.1.1 ≠ 12 := by omega
          simp [MW, hashCompWitnessMachine, hcWitNext, hne12]
      dsimp only [CatalyticImplicitOracleMachine.step_eq]
      simp only [hnhW, hnh0, Bool.false_eq_true, ↓reduceIte, hstepEq]
      cases hop : hcStepOp ck.state with
      | none =>
        have hqEq : qW (ck.state, mode, 0) ck.catTape = hcVirtualQuery x ck.state ck.catTape := rfl
        simp only [hashCompMachine_eq, hop, hqEq, hnextEq]
      | some op =>
        have hneEmit : ∀ b, op ≠ .emitBit b := fun b heq =>
          hcStepOp_ne_emitBit_of_lt_twelve hG.1 b (hop.trans (congrArg some heq))
        have hall : op.IsOuterAllowed c1 := (hInv.2.2.2.1 op hop).1
        simp only [hashCompMachine_eq, hop, hnextEq]
        cases op with
        | nop => simp [execCatOpSem_eq]
        | readInput p => simp [execCatOpSem_eq]
        | readCat p => simp [execCatOpSem_eq]
        | writeCat p b => simp [execCatOpSem_eq]
        | emitBit b => exact absurd rfl (hneEmit b)
        | pushQuery _ | askOracle => simp [CatOp.IsOuterAllowed_eq] at hall
  refine ⟨by rw [hsync T le_rfl, hseg.1], fun j hj => ?_⟩
  have hInv := hseg.2 j hj
  have hsj := hsync j hj.le
  set cj0 := ((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[j] ⟨s0, τ0, []⟩
  have hG : cj0.state.2.1.1 < 12 ∧ (mode = 0 → cj0.state.2.1.1 ≠ 7) := hguard j hj
  have hstepEq : MW.stepOp (cj0.state, mode, 0) = hcStepOp cj0.state := by
    rcases hmode with rfl | rfl
    · simp [MW, hashCompWitnessMachine, hcWitStepOp, hG.2 rfl]
    · have hne12 : cj0.state.2.1.1 ≠ 12 := by omega
      simp [MW, hashCompWitnessMachine, hcWitStepOp, hne12]
  refine ⟨hsj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsj]; simp only [MW, hashCompWitnessMachine, hcWitHalted]
    have hne13 : cj0.state.2.1.1 ≠ 13 := by omega
    simp [hne13]
  · rw [hsj]
    have h0len : (encNat 0).length = 0 := by decide
    have hmodeLe : mode ≤ 4 := by rcases hmode with rfl | rfl <;> omega
    exact encHCWitState_le (L := 0) hInv.2.1 hmodeLe (by rw [h0len])
  · rw [hsj]; exact hInv.2.2.1
  · intro op hop
    rw [hsj, hstepEq] at hop
    exact hInv.2.2.2.1 op hop
  · intro hnone
    rw [hsj, hstepEq] at hnone
    obtain ⟨hql, hqr⟩ := hInv.2.2.2.2 hnone
    rw [hsj]
    exact ⟨hql, hqr⟩

private theorem witness_emit_loop {c : ℕ} {ℓFn ΔFn : ℕ → ℕ} (emitEvalBit : Bool)
    {A : Set (List Bool)} {x : List Bool} {c1 b q Smax PosMax : ℕ}
    {s7 : HCState} {τEval : Fin c1 → Bool} {hsGood : List ℕ}
    (hs7P : s7.1.1 = x.length ∧ s7.1.2.1 = b ∧ s7.1.2.2.2.2.1 = q)
    (hs7S : (encHCState s7).length ≤ Smax) (hs7Q : (encHCQState (hcQInit (s7, 0))).length ≤ Smax)
    (hPosC : c1 ≤ PosMax)
    (hbits : ∀ (emIdx : ℕ), emIdx < q * b →
      ∃ (idx : ℕ) (hlt : idx < c1),
        (hcQInit (s7, hcWitHlen7 s7 + x.length + emIdx)).2.2 = some (.readCat idx) ∧
        (encodeHashList b hsGood)[emIdx]? = some (τEval ⟨idx, hlt⟩)) :
    let MW := hashCompWitnessMachine c ℓFn ΔFn emitEvalBit
    let qW : HCWitState → (Fin c1 → Bool) → List Bool := fun w τ => hcVirtualQuery x w.1 τ
    ∀ m ≤ q * b,
      (MW.step A qW x)^[2 * m] ⟨(s7, 1, 0), τEval, []⟩ =
        ⟨(s7, 1, m), τEval, (encodeHashList b hsGood).take m⟩ ∧
      ∀ j < 2 * m,
        let cj := (MW.step A qW x)^[j] ⟨(s7, 1, 0), τEval, []⟩
        MW.halted cj.state = false ∧
        (encHCWitState cj.state).length ≤ 2 * Smax + (Nat.log2 (q * b) + 1) + 20 ∧
        (encHCQState (MW.qInit (cj.state, 0))).length ≤ Smax ∧
        (∃ op, MW.stepOp cj.state = some op ∧ op.IsOuterAllowed c1 ∧ op.scanPos ≤ PosMax) := by
  intro MW qW m hm
  induction m with
  | zero => exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨hprev, hinv⟩ := ih (by omega)
    have hmLt : m < q * b := by omega
    obtain ⟨idx, hlt, hqop, hbit⟩ := hbits m hmLt
    have hstepA : MW.step A qW x ⟨(s7, 1, m), τEval, (encodeHashList b hsGood).take m⟩ =
        ⟨(s7, if τEval ⟨idx, hlt⟩ then 3 else 2, m), τEval, (encodeHashList b hsGood).take m⟩ := by
      dsimp only [CatalyticImplicitOracleMachine.step_eq]
      have hnh : MW.halted (s7, 1, m) = false := by simp [MW, hashCompWitnessMachine, hcWitHalted]
      have hop : MW.stepOp (s7, 1, m) = some (.readCat idx) := by
        simp [MW, hashCompWitnessMachine, hcWitStepOp, hs7P.1, hs7P.2.1, hs7P.2.2, hmLt, hqop]
      simp only [hnh, Bool.false_eq_true, ↓reduceIte, hop, execCatOpSem_eq, hlt, ↓reduceDIte]
      simp [MW, hashCompWitnessMachine, hcWitNext, hs7P.2.1, hs7P.2.2, hmLt]
    have htake : (encodeHashList b hsGood).take m ++ [τEval ⟨idx, hlt⟩] =
        (encodeHashList b hsGood).take (m + 1) := by
      rw [List.take_add_one, hbit]; simp
    have hstepB : MW.step A qW x
        ⟨(s7, if τEval ⟨idx, hlt⟩ then 3 else 2, m), τEval, (encodeHashList b hsGood).take m⟩ =
        ⟨(s7, 1, m + 1), τEval, (encodeHashList b hsGood).take (m + 1)⟩ := by
      cases hv : τEval ⟨idx, hlt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [CatalyticImplicitOracleMachine.step_eq]
        have hnh : MW.halted (s7, 2, m) = false := by simp [MW, hashCompWitnessMachine, hcWitHalted]
        simp only [hnh, Bool.false_eq_true, ↓reduceIte]
        simp only [MW, hashCompWitnessMachine, hcWitStepOp, hcWitNext, execCatOpSem_eq]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, hv ▸ htake]
      · simp only [↓reduceIte]
        dsimp only [CatalyticImplicitOracleMachine.step_eq]
        have hnh : MW.halted (s7, 3, m) = false := by simp [MW, hashCompWitnessMachine, hcWitHalted]
        simp only [hnh, Bool.false_eq_true, ↓reduceIte]
        simp only [MW, hashCompWitnessMachine, hcWitStepOp, hcWitNext, execCatOpSem_eq]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, hv ▸ htake]
    have hfin : (MW.step A qW x)^[2 * (m + 1)] ⟨(s7, 1, 0), τEval, []⟩ =
        ⟨(s7, 1, m + 1), τEval, (encodeHashList b hsGood).take (m + 1)⟩ := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply', hprev, hstepA, hstepB]
    have hmLen : (encNat m).length ≤ Nat.log2 (q * b) + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      exact lt_trans hmLt Nat.lt_log2_self
    refine ⟨hfin, fun j hj => ?_⟩
    by_cases h1 : j < 2 * m
    · exact hinv j h1
    · by_cases h2 : j = 2 * m
      · subst h2; rw [hprev]
        refine ⟨by simp [MW, hashCompWitnessMachine, hcWitHalted],
          encHCWitState_le hs7S (by omega) hmLen, hs7Q, .readCat idx,
          by simp [MW, hashCompWitnessMachine, hcWitStepOp, hs7P.1, hs7P.2.1, hs7P.2.2, hmLt, hqop],
          hlt, by simp only [CatOp.scanPos_eq]; omega⟩
      · have h3 : j = 2 * m + 1 := by omega
        subst h3
        rw [Function.iterate_succ_apply', hprev, hstepA]
        cases τEval ⟨idx, hlt⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp [MW, hashCompWitnessMachine, hcWitHalted],
            encHCWitState_le hs7S (by omega) hmLen, hs7Q, .emitBit false,
            by simp [MW, hashCompWitnessMachine, hcWitStepOp], trivial, Nat.zero_le _⟩
        · simp only [↓reduceIte]
          exact ⟨by simp [MW, hashCompWitnessMachine, hcWitHalted],
            encHCWitState_le hs7S (by omega) hmLen, hs7Q, .emitBit true,
            by simp [MW, hashCompWitnessMachine, hcWitStepOp], trivial, Nat.zero_le _⟩

private theorem hcWit_Smax_le {c dL L q b : ℕ} (hc : 2 ≤ c) (hdL : 1 ≤ dL) (hL1 : 1 ≤ L)
    (hqLe : q ≤ dL * L) (hb : b = c * L) :
    2 * ((4000 * (c + 2) * (dL + 1) + 4000) * L) + (Nat.log2 (q * b) + 1) + 20 ≤
      (8100 * (c + 2) * (dL + 1) + 8100) * L := by
  have hqb_le : q * b ≤ (dL * c) * L ^ 2 := by
    calc q * b = q * (c * L) := by rw [hb]
      _ ≤ (dL * L) * (c * L) := Nat.mul_le_mul hqLe le_rfl
      _ = (dL * c) * L ^ 2 := by ring
  have h1 : q * b < 2 ^ (2 * (c + dL) + 2 * L) := by
    have hdc : dL * c < 2 ^ (2 * (c + dL)) := by
      have hc1 : c < 2 ^ c := Nat.lt_two_pow_self
      have hd1 : dL < 2 ^ dL := Nat.lt_two_pow_self
      have hm := Nat.mul_lt_mul'' hd1 hc1
      rw [← pow_add] at hm
      exact hm.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hL2 : L ^ 2 < 2 ^ (2 * L) := by
      have hLlt : L < 2 ^ L := Nat.lt_two_pow_self
      rw [sq, two_mul, pow_add]; exact Nat.mul_lt_mul'' hLlt hLlt
    calc q * b ≤ dL * c * L ^ 2 := hqb_le
      _ < 2 ^ (2 * (c + dL)) * 2 ^ (2 * L) := Nat.mul_lt_mul'' hdc hL2
      _ = 2 ^ (2 * (c + dL) + 2 * L) := (pow_add ..).symm
  have hlg : Nat.log2 (q * b) ≤ 2 * (c + dL) + 2 * L := by
    rw [Nat.log2_eq_log_two]
    by_cases h0 : q * b = 0
    · simp [h0]
    · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h0
        (h1.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
  have hcd : 2 * (c + dL) + 1 ≤ 4 * (c + 2) * (dL + 1) := by nlinarith
  have hcdL : 2 * (c + dL) + 1 ≤ 4 * (c + 2) * (dL + 1) * L :=
    hcd.trans (Nat.le_mul_of_pos_right _ hL1)
  have h2L : 2 * L ≤ 16 * (c + 2) * (dL + 1) * L :=
    Nat.mul_le_mul_right L (by nlinarith)
  have h20eq : 20 * (c + 2) * (dL + 1) * L =
      4 * (c + 2) * (dL + 1) * L + 16 * (c + 2) * (dL + 1) * L := by ring
  have hlogqb : Nat.log2 (q * b) + 1 ≤ 20 * (c + 2) * (dL + 1) * L := by omega
  have h20 : 20 ≤ 100 * L := (by decide : 20 ≤ 100).trans (Nat.le_mul_of_pos_right 100 hL1)
  have h20c : 20 * (c + 2) * (dL + 1) * L ≤ 100 * (c + 2) * (dL + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hSm : (8100 * (c + 2) * (dL + 1) + 8100) * L =
      2 * ((4000 * (c + 2) * (dL + 1) + 4000) * L) +
        100 * (c + 2) * (dL + 1) * L + 100 * L := by ring
  omega

/-- End-to-end execution specification of `hashCompWitnessMachine c ℓFn ΔFn emitEvalBit`. -/
theorem hashCompWitnessMachine_run_spec (c dL : ℕ) (ℓFn ΔFn : ℕ → ℕ) (emitEvalBit : Bool)
    (good : List ℕ → ℕ → Bool) (eval : List ℕ → Bool) (A : Set (List Bool))
    (x : List Bool) {c1 : ℕ} (τ : Fin c1 → Bool)
    (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (hℓ1 : 1 ≤ ℓFn x.length) (hℓle : ℓFn x.length ≤ dL * (Nat.log2 x.length + 1))
    (hΔ1 : 1 ≤ ΔFn x.length)
    (hA_good : ∀ hs cand, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
      (hashCompQuery false x (min (ℓFn x.length) (ΔFn x.length))
        (c * (Nat.log2 x.length + 1)) hs cand ∈ A ↔ good hs cand = true))
    (hA_eval : ∀ hs, hs.length = (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 x.length + 1))) →
      (hashCompQuery true x (min (ℓFn x.length) (ΔFn x.length))
        (c * (Nat.log2 x.length + 1)) hs 0 ∈ A ↔ eval hs = true))
    (hcat : (c + 1) * ((ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length)) * (c * (Nat.log2 x.length + 1)) ≤ c1)
    (hdens : ∀ hs, hs.length < (ℓFn x.length + min (ℓFn x.length) (ΔFn x.length) - 1) /
        min (ℓFn x.length) (ΔFn x.length) →
      IsGoodHashPrefix good (c * (Nat.log2 x.length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 x.length + 1)))).filter fun h => !good hs h).length ≤
        2 ^ (c * (Nat.log2 x.length + 1) - (Nat.log2 x.length + 1))) :
    let MW := hashCompWitnessMachine c ℓFn ΔFn emitEvalBit
    let qW : HCWitState → (Fin c1 → Bool) → List Bool := fun w τ => hcVirtualQuery x w.1 τ
    let L := Nat.log2 x.length + 1
    let b := c * L
    let Δ := min (ℓFn x.length) (ΔFn x.length)
    let q := (ℓFn x.length + Δ - 1) / Δ
    let t := (c + 1) * q
    let Smax := (8100 * (c + 2) * (dL + 1) + 8100) * L
    let PosMax := x.length + c1
    let QlenMax := (2 * (300 * (c + 2) * (dL + 1) * L) + 1) + x.length + q * b
    ∃ (T : ℕ) (hsGood : List ℕ),
      T ≤ (x.length + 1) + (2 * t + q + 4) * (2 ^ b + 2 * b + 8) + (2 * q * b + 4) ∧
      hsGood.length = q ∧
      IsGoodHashPrefix good b hsGood ∧
      MW.halted (MW.run A qW x τ T).state = true ∧
      (∀ j < T, MW.halted (MW.run A qW x τ j).state = false) ∧
      (MW.run A qW x τ T).output =
        (if emitEvalBit then encodeHashList b hsGood ++ [eval hsGood]
         else encodeHashList b hsGood) ∧
      (MW.run A qW x τ T).catTape = τ ∧
      (∀ j ≤ T, (encHCWitState (MW.run A qW x τ j).state).length ≤ Smax ∧
        (encHCQState (MW.qInit ((MW.run A qW x τ j).state, 0))).length ≤ Smax) ∧
      (∀ j < T, ∀ op, MW.stepOp (MW.run A qW x τ j).state = some op →
        op.IsOuterAllowed c1 ∧ op.scanPos ≤ PosMax) ∧
      (∀ j < T, MW.stepOp (MW.run A qW x τ j).state = none →
        (qW (MW.run A qW x τ j).state (MW.run A qW x τ j).catTape).length ≤ QlenMax ∧
        MW.QReaderSpecAt encHCQState x qW (MW.run A qW x τ j).state
          (MW.run A qW x τ j).catTape 1 Smax PosMax) := by
  intro MW qW L b Δ q t Smax PosMax QlenMax
  set S0 := (4000 * (c + 2) * (dL + 1) + 4000) * L
  obtain ⟨Tpre, Tpost, s7, s12, s13, τEval, hsGood, hTle, hlenG, hprefG, hs7P, hs7ph, hs12ph,
    hs12ans, hs12op, hs12nxt, hs12nh, hs13h, hs7S, hs7Q, hs12S, hs12Q, hs13S, hs13Q,
    hPreSeg, hPreNe7, hPostSeg, hPostLt12, hBits⟩ :=
    hashCompMachine_run_phases_spec c dL ℓFn ΔFn good eval A x τ hc hdL hℓ1 hℓle hΔ1
      hA_good hA_eval hcat hdens
  have hPreLt12 : ∀ j < Tpre,
      (((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[j]
        ⟨(hashCompMachine c ℓFn ΔFn).init, τ, []⟩).state.2.1.1 < 12 := by
    intro j hj
    have hne := hPreNe7 j hj
    by_contra hge
    have h12 : 12 ≤ (((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[j]
        ⟨(hashCompMachine c ℓFn ΔFn).init, τ, []⟩).state.2.1.1 := by omega
    have h8 : 8 ≤ (((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[j]
        ⟨(hashCompMachine c ℓFn ΔFn).init, τ, []⟩).state.2.1.1 := by omega
    have hinv8 : ∀ st rep, 8 ≤ st.2.1.1 → 8 ≤ (hcNext c ℓFn ΔFn (st, rep)).2.1.1 := by
      intro st rep h
      rcases st with ⟨P, ⟨ph, k, mG, bit, val, p2, cand, cnt⟩, mask, ans, uf⟩
      dsimp only at h ⊢
      have hne : ph ≠ 0 ∧ ph ≠ 1 ∧ ph ≠ 2 ∧ ph ≠ 3 ∧ ph ≠ 4 ∧ ph ≠ 5 ∧ ph ≠ 6 ∧ ph ≠ 7 := by
        omega
      dsimp only [hcNext_eq]
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
        hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2, ↓reduceIte]
      split_ifs <;> dsimp only <;> omega
    have hprop : ∀ m (cfg : CatalyticImplicitOracleMachine.Cfg HCState c1), 8 ≤ cfg.state.2.1.1 →
        8 ≤ (((hashCompMachine c ℓFn ΔFn).step A (hcVirtualQuery x) x)^[m] cfg).state.2.1.1 := by
      intro m; induction m with
      | zero => intro _ h; exact h
      | succ m ih =>
        intro cfg h; rw [Function.iterate_succ_apply]; refine ih _ ?_
        dsimp only [CatalyticImplicitOracleMachine.step_eq]; split_ifs
        · exact h
        · cases (hashCompMachine c ℓFn ΔFn).stepOp cfg.state <;> exact hinv8 _ _ h
    have hfin := hprop (Tpre - j) _ h8
    rw [← Function.iterate_add_apply, show Tpre - j + j = Tpre by omega, hPreSeg.1] at hfin
    rw [hs7ph] at hfin; omega
  have hMir1 := witness_mirror_seg emitEvalBit (mode := 0) [] (Or.inl rfl) hPreSeg
    (fun j hj => ⟨hPreLt12 j hj, fun _ => hPreNe7 j hj⟩)
  have hStepEnter : MW.step A qW x ⟨(s7, 0, 0), τEval, []⟩ = ⟨(s7, 1, 0), τEval, []⟩ := by
    dsimp only [CatalyticImplicitOracleMachine.step_eq]
    simp [MW, hashCompWitnessMachine, hcWitHalted, hcWitStepOp, hcWitNext, hs7ph, execCatOpSem_eq]
  have hBits' : ∀ (emIdx : ℕ) (hem : emIdx < q * b),
      ∃ (idx : ℕ) (hlt : idx < c1),
        (hcQInit (s7, hcWitHlen7 s7 + x.length + emIdx)).2.2 = some (.readCat idx) ∧
        (encodeHashList b hsGood)[emIdx]? = some (τEval ⟨idx, hlt⟩) := by
    intro emIdx hem
    have hheq := hcWitHlen7_eq s7
    rw [hs7P] at hheq
    simpa only [hheq] using hBits emIdx hem
  have hLoop := witness_emit_loop (c := c) (ℓFn := ℓFn) (ΔFn := ΔFn) emitEvalBit
    (A := A) (x := x) (b := b) (q := q)
    (Smax := S0) (PosMax := PosMax) (s7 := s7) (τEval := τEval) (hsGood := hsGood)
    ⟨by rw [hs7P], by rw [hs7P], by rw [hs7P]⟩ hs7S hs7Q (Nat.le_add_left c1 x.length)
    hBits' (q * b) le_rfl
  set outW := encodeHashList b hsGood
  have htakeAll : outW.take (q * b) = outW :=
    List.take_of_length_le (by rw [length_encodeHashList, hlenG])
  have hStepExit : MW.step A qW x ⟨(s7, 1, q * b), τEval, outW⟩ = ⟨(s7, 4, 0), τEval, outW⟩ := by
    have hs7qb : s7.1.2.2.2.2.1 * s7.1.2.1 = q * b := by rw [hs7P]
    dsimp only [CatalyticImplicitOracleMachine.step_eq]
    simp [MW, hashCompWitnessMachine, hcWitHalted, hcWitStepOp, hcWitNext, hs7qb, execCatOpSem_eq]
  have hMir2 := witness_mirror_seg emitEvalBit (mode := 4) outW (Or.inr rfl) hPostSeg
    (fun j hj => ⟨hPostLt12 j hj, fun h => by omega⟩)
  set outFin := if emitEvalBit then outW ++ [eval hsGood] else outW
  have hStep12 : MW.step A qW x ⟨(s12, 4, 0), τ, outW⟩ = ⟨(s13, 4, 0), τ, outFin⟩ := by
    dsimp only [CatalyticImplicitOracleMachine.step_eq]
    have hnh : MW.halted (s12, 4, 0) = false := by
      simp [MW, hashCompWitnessMachine, hcWitHalted, hs12ph]
    simp only [hnh, Bool.false_eq_true, ↓reduceIte]
    cases he : emitEvalBit
    · simp only [MW, hashCompWitnessMachine, hcWitStepOp, hcWitNext, hs12ph, he, Bool.not_false,
        Bool.true_and, decide_true, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
        execCatOpSem_eq, outFin, Bool.false_eq_true]
      exact congrArg (fun s =>
        ({ state := (s, 4, 0), catTape := τ, output := outW } :
          CatalyticImplicitOracleMachine.Cfg HCWitState c1)) hs12nxt
    · simp only [MW, hashCompWitnessMachine, hcWitStepOp, hcWitNext, hs12ph, he, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
      have hop12 : hcStepOp s12 = some (.emitBit (eval hsGood)) := hs12op
      change (match hcStepOp s12 with
        | some op => let r := execCatOpSem ∅ x τ [] outW op
            ({ state := (hcNext c ℓFn ΔFn (s12, r.2.2.2), 4, 0),
               catTape := r.1, output := r.2.2.1 } :
              CatalyticImplicitOracleMachine.Cfg HCWitState c1)
        | none => _) = _
      simp only [hop12, execCatOpSem_eq, outFin, he, ↓reduceIte]
      exact congrArg (fun s =>
        ({ state := (s, 4, 0), catTape := τ, output := outW ++ [eval hsGood] } :
          CatalyticImplicitOracleMachine.Cfg HCWitState c1)) hs12nxt
  have hS0_le : 2 * S0 + (Nat.log2 (q * b) + 1) + 20 ≤ Smax := by
    have hΔpos : 1 ≤ Δ := by dsimp only [Δ]; omega
    have hqLe : q ≤ dL * L := by
      have h1 : (ℓFn x.length + Δ - 1) / Δ ≤ ℓFn x.length := by
        have hlt : ℓFn x.length + Δ - 1 < (ℓFn x.length + 1) * Δ := by
          rw [Nat.add_mul, one_mul]
          have : ℓFn x.length ≤ ℓFn x.length * Δ := Nat.le_mul_of_pos_right _ hΔpos
          omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt))
      exact h1.trans hℓle
    exact hcWit_Smax_le hc hdL (Nat.succ_pos _) hqLe rfl
  have h2S0_le : 2 * S0 + 20 ≤ Smax :=
    le_trans (by linarith only) hS0_le
  have hS0_le' : S0 ≤ Smax :=
    le_trans (by linarith only) h2S0_le
  set T1 := Tpre + 1
  set T2 := T1 + 2 * (q * b)
  set T3 := T2 + 1
  set T4 := T3 + Tpost
  set T := T4 + 1
  have hAtTpre : (MW.step A qW x)^[Tpre] ⟨MW.init, τ, []⟩ = ⟨(s7, 0, 0), τEval, []⟩ := hMir1.1
  have hAtT1 : (MW.step A qW x)^[T1] ⟨MW.init, τ, []⟩ = ⟨(s7, 1, 0), τEval, []⟩ := by
    change (MW.step A qW x)^[Tpre + 1] _ = _
    rw [Function.iterate_succ_apply', hAtTpre, hStepEnter]
  have hAtT2 : (MW.step A qW x)^[T2] ⟨MW.init, τ, []⟩ = ⟨(s7, 1, q * b), τEval, outW⟩ := by
    change (MW.step A qW x)^[T1 + 2 * (q * b)] _ = _
    rw [Nat.add_comm T1, Function.iterate_add_apply, hAtT1, hLoop.1, htakeAll]
  have hAtT3 : (MW.step A qW x)^[T3] ⟨MW.init, τ, []⟩ = ⟨(s7, 4, 0), τEval, outW⟩ := by
    change (MW.step A qW x)^[T2 + 1] _ = _
    rw [Function.iterate_succ_apply', hAtT2, hStepExit]
  have hAtT4 : (MW.step A qW x)^[T4] ⟨MW.init, τ, []⟩ = ⟨(s12, 4, 0), τ, outW⟩ := by
    change (MW.step A qW x)^[T3 + Tpost] _ = _
    rw [Nat.add_comm T3, Function.iterate_add_apply, hAtT3, hMir2.1]
  have hAtT : (MW.step A qW x)^[T] ⟨MW.init, τ, []⟩ = ⟨(s13, 4, 0), τ, outFin⟩ := by
    change (MW.step A qW x)^[T4 + 1] _ = _
    rw [Function.iterate_succ_apply', hAtT4, hStep12]
  have hQReaderMono : ∀ st τc,
      MW.QReaderSpecAt encHCQState x qW st τc 1 S0 PosMax →
      MW.QReaderSpecAt encHCQState x qW st τc 1 Smax PosMax := by
    intro st τc h pos hpos
    obtain ⟨tq, htq, h1, h2, h3, h4, h5⟩ := h pos hpos
    exact ⟨tq, htq, h1, h2, h3, fun i hi => (h4 i hi).trans hS0_le', h5⟩
  have h0len : (encNat 0).length = 0 := by decide
  have hqblen : (encNat (q * b)).length ≤ Nat.log2 (q * b) + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]; exact Nat.lt_log2_self
  have hs7qb : s7.1.2.2.2.2.1 * s7.1.2.1 = q * b := by rw [hs7P]
  have hop12 : hcStepOp s12 = some (.emitBit (eval hsGood)) := hs12op
  have hT_bound : T ≤ (x.length + 1) + (2 * t + q + 4) * (2 ^ b + 2 * b + 8) + (2 * q * b + 4) := by
    have hTle' : Tpre + Tpost + 1 ≤ (x.length + 1) + (2 * t + q + 4) * (2 ^ b + 2 * b + 8) := hTle
    have hqb : 2 * (q * b) = 2 * q * b := (Nat.mul_assoc 2 q b).symm
    dsimp only [T, T4, T3, T2, T1]; linarith only [hTle', hqb]
  refine ⟨T, hsGood, hT_bound, hlenG, hprefG,
    by change MW.halted ((MW.step A qW x)^[T] ⟨MW.init, τ, []⟩).state = true
       rw [hAtT]; exact by simp [MW, hashCompWitnessMachine, hcWitHalted, show s13.2.1.1 = 13 from
         of_decide_eq_true hs13h],
    ?_, by change ((MW.step A qW x)^[T] ⟨MW.init, τ, []⟩).output = _; rw [hAtT],
    by change ((MW.step A qW x)^[T] ⟨MW.init, τ, []⟩).catTape = _; rw [hAtT], ?_, ?_, ?_⟩
  · intro j hj
    by_cases h1 : j < Tpre
    · exact (hMir1.2 j h1).2.1
    · by_cases h2 : j = Tpre
      · rw [h2]; change MW.halted ((MW.step A qW x)^[Tpre] ⟨MW.init, τ, []⟩).state = false
        rw [hAtTpre]; simp [MW, hashCompWitnessMachine, hcWitHalted]
      · by_cases h3 : j < T2
        · have hsub : j - T1 < 2 * (q * b) := by omega
          have hcfg : MW.run A qW x τ j =
              (MW.step A qW x)^[j - T1] ⟨(s7, 1, 0), τEval, []⟩ := by
            change (MW.step A qW x)^[j] _ = _
            conv_lhs => rw [show j = (j - T1) + T1 by omega, Function.iterate_add_apply]
            exact congrArg _ hAtT1
          rw [hcfg]; exact (hLoop.2 _ hsub).1
        · by_cases h4 : j = T2
          · rw [h4]; change MW.halted ((MW.step A qW x)^[T2] ⟨MW.init, τ, []⟩).state = false
            rw [hAtT2]; simp [MW, hashCompWitnessMachine, hcWitHalted]
          · by_cases h5 : j < T4
            · have hsub : j - T3 < Tpost := by omega
              have hcfg : MW.run A qW x τ j =
                  (MW.step A qW x)^[j - T3] ⟨(s7, 4, 0), τEval, outW⟩ := by
                change (MW.step A qW x)^[j] _ = _
                conv_lhs => rw [show j = (j - T3) + T3 by omega, Function.iterate_add_apply]
                exact congrArg _ hAtT3
              rw [hcfg]; exact (hMir2.2 _ hsub).2.1
            · have h6 : j = T4 := by omega
              rw [h6]; change MW.halted ((MW.step A qW x)^[T4] ⟨MW.init, τ, []⟩).state = false
              rw [hAtT4]; simp [MW, hashCompWitnessMachine, hcWitHalted, hs12ph]
  · intro j hj
    by_cases h1 : j < Tpre
    · exact ⟨(hMir1.2 j h1).2.2.1.trans h2S0_le, (hMir1.2 j h1).2.2.2.1.trans hS0_le'⟩
    · by_cases h2 : j = Tpre
      · rw [h2]; dsimp only [CatalyticImplicitOracleMachine.run_eq]; rw [hAtTpre]
        exact ⟨(encHCWitState_le (L := 0) hs7S (by decide) (by rw [h0len])).trans h2S0_le,
          hs7Q.trans hS0_le'⟩
      · by_cases h3 : j < T2
        · have hsub : j - T1 < 2 * (q * b) := by omega
          have hcfg : MW.run A qW x τ j =
              (MW.step A qW x)^[j - T1] ⟨(s7, 1, 0), τEval, []⟩ := by
            change (MW.step A qW x)^[j] _ = _
            conv_lhs => rw [show j = (j - T1) + T1 by omega, Function.iterate_add_apply]
            exact congrArg _ hAtT1
          rw [hcfg]
          exact ⟨(hLoop.2 _ hsub).2.1.trans hS0_le, (hLoop.2 _ hsub).2.2.1.trans hS0_le'⟩
        · by_cases h4 : j = T2
          · rw [h4]; dsimp only [CatalyticImplicitOracleMachine.run_eq]; rw [hAtT2]
            exact ⟨(encHCWitState_le hs7S (by decide) hqblen).trans hS0_le, hs7Q.trans hS0_le'⟩
          · by_cases h5 : j < T4
            · have hsub : j - T3 < Tpost := by omega
              have hcfg : MW.run A qW x τ j =
                  (MW.step A qW x)^[j - T3] ⟨(s7, 4, 0), τEval, outW⟩ := by
                change (MW.step A qW x)^[j] _ = _
                conv_lhs => rw [show j = (j - T3) + T3 by omega, Function.iterate_add_apply]
                exact congrArg _ hAtT3
              rw [hcfg]
              exact ⟨(hMir2.2 _ hsub).2.2.1.trans h2S0_le,
                (hMir2.2 _ hsub).2.2.2.1.trans hS0_le'⟩
            · by_cases h6 : j = T4
              · rw [h6]; dsimp only [CatalyticImplicitOracleMachine.run_eq]; rw [hAtT4]
                exact ⟨(encHCWitState_le (L := 0) hs12S (by decide) (by rw [h0len])).trans h2S0_le,
                  hs12Q.trans hS0_le'⟩
              · have h7 : j = T := by omega
                rw [h7]; dsimp only [CatalyticImplicitOracleMachine.run_eq]; rw [hAtT]
                exact ⟨(encHCWitState_le (L := 0) hs13S (by decide) (by rw [h0len])).trans h2S0_le,
                  hs13Q.trans hS0_le'⟩
  · intro j hj op hop
    by_cases h1 : j < Tpre
    · exact (hMir1.2 j h1).2.2.2.2.1 op hop
    · by_cases h2 : j = Tpre
      · rw [h2] at hop
        change MW.stepOp ((MW.step A qW x)^[Tpre] ⟨MW.init, τ, []⟩).state = some op at hop
        rw [hAtTpre] at hop
        have : op = .nop := Option.some.inj (by
          simpa [MW, hashCompWitnessMachine, hcWitStepOp, hs7ph] using hop.symm)
        subst this; exact ⟨trivial, Nat.zero_le _⟩
      · by_cases h3 : j < T2
        · have hsub : j - T1 < 2 * (q * b) := by omega
          have hcfg : MW.run A qW x τ j =
              (MW.step A qW x)^[j - T1] ⟨(s7, 1, 0), τEval, []⟩ := by
            change (MW.step A qW x)^[j] _ = _
            conv_lhs => rw [show j = (j - T1) + T1 by omega, Function.iterate_add_apply]
            exact congrArg _ hAtT1
          rw [hcfg] at hop
          obtain ⟨op', hop', hok⟩ := (hLoop.2 _ hsub).2.2.2
          have : op = op' := Option.some.inj (hop.symm.trans hop')
          exact this ▸ hok
        · by_cases h4 : j = T2
          · rw [h4] at hop
            change MW.stepOp ((MW.step A qW x)^[T2] ⟨MW.init, τ, []⟩).state = some op at hop
            rw [hAtT2] at hop
            have : op = .nop := Option.some.inj (by
              simpa [MW, hashCompWitnessMachine, hcWitStepOp, hs7qb] using hop.symm)
            subst this; exact ⟨trivial, Nat.zero_le _⟩
          · by_cases h5 : j < T4
            · have hsub : j - T3 < Tpost := by omega
              have hcfg : MW.run A qW x τ j =
                  (MW.step A qW x)^[j - T3] ⟨(s7, 4, 0), τEval, outW⟩ := by
                change (MW.step A qW x)^[j] _ = _
                conv_lhs => rw [show j = (j - T3) + T3 by omega, Function.iterate_add_apply]
                exact congrArg _ hAtT3
              rw [hcfg] at hop
              exact (hMir2.2 _ hsub).2.2.2.2.1 op hop
            · have h6 : j = T4 := by omega
              rw [h6] at hop
              change MW.stepOp ((MW.step A qW x)^[T4] ⟨MW.init, τ, []⟩).state = some op at hop
              rw [hAtT4] at hop
              cases he : emitEvalBit
              · have : op = .nop := Option.some.inj (by
                  simpa [MW, hashCompWitnessMachine, hcWitStepOp, hs12ph, he] using hop.symm)
                subst this; exact ⟨trivial, Nat.zero_le _⟩
              · have : op = .emitBit (eval hsGood) := Option.some.inj (by
                  simpa [MW, hashCompWitnessMachine, hcWitStepOp, hs12ph, he, hop12]
                    using hop.symm)
                subst this; exact ⟨trivial, Nat.zero_le _⟩
  · intro j hj hnone
    by_cases h1 : j < Tpre
    · obtain ⟨hql, hqr⟩ := (hMir1.2 j h1).2.2.2.2.2 hnone
      exact ⟨hql, hQReaderMono _ _ hqr⟩
    · by_cases h2 : j = Tpre
      · rw [h2] at hnone
        change MW.stepOp ((MW.step A qW x)^[Tpre] ⟨MW.init, τ, []⟩).state = none at hnone
        rw [hAtTpre] at hnone
        simp [MW, hashCompWitnessMachine, hcWitStepOp, hs7ph] at hnone
      · by_cases h3 : j < T2
        · have hsub : j - T1 < 2 * (q * b) := by omega
          have hcfg : MW.run A qW x τ j =
              (MW.step A qW x)^[j - T1] ⟨(s7, 1, 0), τEval, []⟩ := by
            change (MW.step A qW x)^[j] _ = _
            conv_lhs => rw [show j = (j - T1) + T1 by omega, Function.iterate_add_apply]
            exact congrArg _ hAtT1
          rw [hcfg] at hnone
          obtain ⟨op', hop', _⟩ := (hLoop.2 _ hsub).2.2.2
          rw [hop'] at hnone; cases hnone
        · by_cases h4 : j = T2
          · rw [h4] at hnone
            change MW.stepOp ((MW.step A qW x)^[T2] ⟨MW.init, τ, []⟩).state = none at hnone
            rw [hAtT2] at hnone
            simp [MW, hashCompWitnessMachine, hcWitStepOp, hs7qb] at hnone
          · by_cases h5 : j < T4
            · have hsub : j - T3 < Tpost := by omega
              have hcfg : MW.run A qW x τ j =
                  (MW.step A qW x)^[j - T3] ⟨(s7, 4, 0), τEval, outW⟩ := by
                change (MW.step A qW x)^[j] _ = _
                conv_lhs => rw [show j = (j - T3) + T3 by omega, Function.iterate_add_apply]
                exact congrArg _ hAtT3
              rw [hcfg] at hnone
              obtain ⟨hql, hqr⟩ := (hMir2.2 _ hsub).2.2.2.2.2 hnone
              rw [hcfg]
              exact ⟨hql, hQReaderMono _ _ hqr⟩
            · have h6 : j = T4 := by omega
              rw [h6] at hnone
              change MW.stepOp ((MW.step A qW x)^[T4] ⟨MW.init, τ, []⟩).state = none at hnone
              rw [hAtT4] at hnone
              cases he : emitEvalBit
              · simp [MW, hashCompWitnessMachine, hcWitStepOp, hs12ph, he] at hnone
              · simp [MW, hashCompWitnessMachine, hcWitStepOp, hs12ph, he, hop12] at hnone

private theorem log2_evalPoly_le_wit (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n, Nat.log2 (p.eval n) + 1 ≤ c * (Nat.log2 n + 1) := by
  have hbound : ∃ A D : ℕ, ∀ n, p.eval n ≤ A * (n + 1) ^ D := by
    refine ⟨p.sum (fun _ c => c) + 1, p.natDegree, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc ∑ i ∈ p.support, p.coeff i * n ^ i
        ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
      _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
      _ ≤ (p.sum (fun _ c => c) + 1) * (n + 1) ^ p.natDegree :=
          Nat.mul_le_mul_right _ (by simp [Polynomial.sum])
  obtain ⟨A, D, hAD⟩ := hbound
  refine ⟨Nat.size A + 2 * D + 2, fun n => ?_⟩
  have h1 := length_encNat_le_of_le_mul_pow (hAD n)
  have h2 := log2_succ_le_length_encNat (p.eval n)
  have h3 : (encNat (p.eval n + 1)).length ≤ (encNat (p.eval n)).length + 1 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    by_cases h0 : p.eval n = 0
    · simp [h0]
    · have hlt : p.eval n + 1 < 2 ^ ((p.eval n).size + 1) := by
        have := Nat.lt_size_self (p.eval n); rw [pow_succ]; omega
      exact Nat.size_le.mpr hlt
  nlinarith

/-- Compile an implicit-query machine whose output may depend on `τ` into `CTISPRelWithOracle`. -/
theorem compile_CTISPRelWithOracle_polyTime {α β σ ρ : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {A : Set (List Bool)} {R : α → β → Prop} {cB : ℕ → ℕ}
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
    (hqOut : ComputableInSpace M.qOut encR (encOption encBool) fun r => (encR r).length)
    (pCatBound pTime pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (hcB_le : ∀ n, cB n ≤ pCatBound.eval n)
    (qWord : ∀ a : α, σ → (Fin (cB (enc a).length) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (cB (enc a).length) → Bool),
      ∃ T ≤ pTime.eval (enc a).length,
        M.halted (M.run A (qWord a) (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (qWord a) (enc a) τ j).state = false) ∧
        (∃ w : β, R a w ∧ (M.run A (qWord a) (enc a) τ T).output = encOut w) ∧
        (M.run A (qWord a) (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (qWord a) (enc a) τ j).state).length ≤
            cS * (Nat.log2 (enc a).length + 1) ∧
          (encR (M.qInit ((M.run A (qWord a) (enc a) τ j).state, 0))).length ≤
            cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, ∀ op, M.stepOp (M.run A (qWord a) (enc a) τ j).state = some op →
          op.IsOuterAllowed (cB (enc a).length) ∧ op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length))) :
    ∃ pTot : Polynomial ℕ,
      CTISPRelWithOracle A R enc encOut (fun n => pTot.eval n) Nat.log2 cB := by
  obtain ⟨hact, hnxt, hht⟩ := M.toOracleQM_parts_inSpace hstepOp hnext hhalted hqInit hqAct hqNext
    hqHalt hqOut
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le_wit pQlen
  let pTimeSim := pTime * ((pQlen + Polynomial.C 1) * (pTq + Polynomial.C 1) + Polynomial.C 1)
  let cSsim := 8 * (cS + cQ) + 16
  obtain ⟨K, State, hFin, TM, C, D, _, hcomp⟩ := M.toOracleQM.compile_core true hact hnxt hht
  have hpowPoly : ∃ pPow : Polynomial ℕ, ∀ n,
      2 ^ (D * (cSsim * (Nat.log2 n + 1) + 1)) ≤ pPow.eval n := by
    let E := D * (cSsim + 1)
    refine ⟨Polynomial.C (2 ^ E) * (Polynomial.X + Polynomial.C 1) ^ E, fun n => ?_⟩
    have hexp : D * (cSsim * (Nat.log2 n + 1) + 1) ≤ E * (Nat.log2 n + 1) := by dsimp [E]; nlinarith
    have hp : 2 ^ Nat.log2 n ≤ n + 1 := by
      by_cases h0 : n = 0
      · simp [h0]
      · exact (Nat.log2_self_le h0).trans (Nat.le_succ n)
    have hev : (Polynomial.C (2 ^ E) * (Polynomial.X + Polynomial.C 1) ^ E).eval n =
        2 ^ E * (n + 1) ^ E := by simp
    rw [hev]
    calc 2 ^ (D * (cSsim * (Nat.log2 n + 1) + 1))
        ≤ 2 ^ (E * (Nat.log2 n + 1)) := Nat.pow_le_pow_right two_pos hexp
      _ = (2 * 2 ^ Nat.log2 n) ^ E := by rw [Nat.mul_comm, pow_mul, pow_succ', mul_comm]
      _ ≤ (2 * (n + 1)) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp) E
      _ = 2 ^ E * (n + 1) ^ E := mul_pow 2 (n + 1) E
  obtain ⟨pPow, hpPow⟩ := hpowPoly
  let pTot : Polynomial ℕ :=
    (pTimeSim + Polynomial.C 1) *
      (pPow + (pPos + Polynomial.C 1) * Polynomial.C (C * (cSsim + 1)) *
        (Polynomial.X + Polynomial.C 1) + Polynomial.C C * Polynomial.X + pCatBound +
        Polynomial.C C)
  refine ⟨pTot, K, State, hFin, TM, 1, 0, C * cSsim, C * (cSsim + 1), 1, 0, fun a τ => ?_⟩
  have hcat_eq : 1 * cB (enc a).length + 0 = cB (enc a).length := by omega
  let τ' : Fin (cB (enc a).length) → Bool := fun i => τ ⟨i.val, hcat_eq.symm ▸ i.isLt⟩
  obtain ⟨T, hT, hh, hpre, ⟨w, hRw, hout⟩, hcat, hS, hOp, hQl⟩ := hrun a τ'
  obtain ⟨Tsim, hTsim, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
    M.toOracleQM_simulates A (qWord a) (enc a) τ' (fun j hj h => (hQl j hj h).2)
      hh hpre hS hOp (fun j hj h => (hQl j hj h).1)
  have hTm : Tsim ≤ pTimeSim.eval (enc a).length := by
    have hev : pTimeSim.eval (enc a).length =
        pTime.eval (enc a).length *
          ((pQlen.eval (enc a).length + 1) * (pTq.eval (enc a).length + 1) + 1) := by
      simp [pTimeSim]
    rw [hev]; exact hTsim.trans (Nat.mul_le_mul_right _ hT)
  have hSsim : ∀ j ≤ Tsim,
      (CatalyticImplicitOracleMachine.encSimOracleSt encS encR
        (M.toOracleQM.run A (enc a) τ' j).state).length ≤
        cSsim * (Nat.log2 (enc a).length + 1) := fun j hj => by
    have h1 := hsLen j hj
    have h2 := hcQ (enc a).length
    rw [max_self] at h1; dsimp only [cSsim]; nlinarith
  obtain ⟨steps, hsteps, hcH, hcO, hcC, hcW⟩ := hcomp A (enc a) (cB (enc a).length) τ'
    Tsim (cSsim * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length) (Or.inl rfl)
    hsH hsPre hSsim hsPos
  have hsteps_le : steps ≤ 1 * pTot.eval (enc a).length + 0 := by
    have h1 := hpPow (enc a).length
    have hlog_le : Nat.log2 (enc a).length + 1 ≤ (enc a).length + 1 := by
      have := Nat.log2_le_self (enc a).length; omega
    have h2 : C * (cSsim * (Nat.log2 (enc a).length + 1) + 1) ≤
        C * (cSsim + 1) * ((enc a).length + 1) := by
      have h2a : cSsim * (Nat.log2 (enc a).length + 1) + 1 ≤ (cSsim + 1) * ((enc a).length + 1) :=
        by nlinarith
      exact (Nat.mul_le_mul_left C h2a).trans (by rw [Nat.mul_assoc])
    have h3 : (pPos.eval (enc a).length + 1) * (C * (cSsim * (Nat.log2 (enc a).length + 1) + 1)) ≤
        (pPos.eval (enc a).length + 1) * (C * (cSsim + 1)) * ((enc a).length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
    have h4 := hcB_le (enc a).length
    have hev : pTot.eval (enc a).length =
        (pTimeSim.eval (enc a).length + 1) *
          (pPow.eval (enc a).length +
            (pPos.eval (enc a).length + 1) * (C * (cSsim + 1)) * ((enc a).length + 1) +
            C * (enc a).length + pCatBound.eval (enc a).length + C) := by simp [pTot]
    rw [one_mul, add_zero, hev]
    exact hsteps.trans (Nat.mul_le_mul (by omega) (by omega))
  have hws_le : C * (cSsim * (Nat.log2 (enc a).length + 1) + 1) ≤
      C * cSsim * Nat.log2 (enc a).length + C * (cSsim + 1) := by ring_nf; omega
  have hcast : ∀ {cLen : ℕ} (hEq : cLen = cB (enc a).length) (τ0 : Fin cLen → Bool),
      (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      let T0 := 1 * pTot.eval (enc a).length + 0
      (TM.run A (enc a) τ0 T0).base.tapes.state = none ∧
      (TM.run A (enc a) τ0 T0).base.catTape = τ0 ∧
      TM.workSpace A (TM.initCfg (enc a) τ0) T0 ≤
        C * cSsim * Nat.log2 (enc a).length + C * (cSsim + 1) ∧
      ∃ w0 : β, R a w0 ∧ (TM.run A (enc a) τ0 T0).base.tapes.output = encOut w0 := by
    intro cLen hEq τ0 hτ0
    subst hEq
    have hτeq : τ0 = τ' := funext hτ0
    subst hτeq
    have heq := TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le hcH
    refine ⟨?_, ?_, ?_, w, hRw, ?_⟩
    · change (TM.runFrom A (TM.initCfg (enc a) τ') _).base.tapes.state = none
      rw [heq]; exact hcH
    · change (TM.runFrom A (TM.initCfg (enc a) τ') _).base.catTape = τ'
      rw [heq]; exact hcC.trans (hsC.trans hcat)
    · rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le hcH]
      exact hcW.trans hws_le
    · change (TM.runFrom A (TM.initCfg (enc a) τ') _).base.tapes.output = encOut w
      rw [heq]; exact hcO.trans (hsO.trans hout)
  exact hcast hcat_eq τ fun _ => rfl

/-- **Master witness-emitting catalytic hash-compression compilation** for any real `α ∈ [0, 1/2]`
with a constructible schedule `ΔFn`: produces a native `CatalyticOracleTM` in
`CTISP[poly(n), log n, log^{2-α} n]^A` that outputs `encodeHashList b hsGood` (or
`encodeHashList b hsGood ++ [eval a hsGood]` when `emitEvalBit = true`) for a valid good hash
sequence `hsGood` of length `q = ⌈ℓ/Δ⌉`, restoring every catalytic tape `τ` identically. -/
theorem hashComp_witness_CTISPRelWithOracle_of_constructible {β : Type} {enc : β ↪ List Bool}
    (emitEvalBit : Bool) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (c dL : ℕ) (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (ℓFn ΔFn : ℕ → ℕ)
    (hℓ1 : ∀ n, 1 ≤ ℓFn n) (hℓle : ∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1))
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (hΔ : IsConstructibleLogAlpha α ΔFn)
    (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool)
    (A : Set (List Bool))
    (hA_good : ∀ a hs cand,
      hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery false (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔ good a hs cand = true))
    (hA_eval : ∀ a hs,
      hs.length = (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery true (enc a) (min (ℓFn (enc a).length) (ΔFn (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔ eval a hs = true))
    (hdens : ∀ a hs,
      hs.length < (ℓFn (enc a).length + min (ℓFn (enc a).length) (ΔFn (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ΔFn (enc a).length) →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 (enc a).length + 1)))).filter
        fun h => !good a hs h).length ≤
        2 ^ (c * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1))) :
    let R : β → List Bool → Prop := fun a w =>
      let L := Nat.log2 (enc a).length + 1
      let b := c * L
      let Δ := min (ℓFn (enc a).length) (ΔFn (enc a).length)
      let q := (ℓFn (enc a).length + Δ - 1) / Δ
      ∃ hsGood : List ℕ,
        hsGood.length = q ∧ IsGoodHashPrefix (good a) b hsGood ∧
        w = if emitEvalBit then encodeHashList b hsGood ++ [eval a hsGood]
            else encodeHashList b hsGood
    ∃ p : Polynomial ℕ,
      CTISPRelWithOracle A R enc encBits (fun n => p.eval n) Nat.log2 (log2MinusAlpha α) := by
  intro R
  obtain ⟨hstepOp, hnext, hhalted, hqInit, hqAct, hqNext, hqHalt, hqOut⟩ :=
    hashCompWitnessMachine_parts_inSpace c emitEvalBit hℓS hΔ.inSpace
  obtain ⟨hΔ1, ⟨cf, _, hcf⟩, _⟩ := hΔ
  let c1A := (c + 1) * c * (dL + 1)
  let cB : ℕ → ℕ := fun n => c1A * log2MinusAlpha α n
  let pCatBound : Polynomial ℕ := Polynomial.C c1A * (Polynomial.X + Polynomial.C 1) ^ 2
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) +
    Polynomial.C ((2 * c + 3) * dL + 4) * (Polynomial.X + Polynomial.C 1) *
      (Polynomial.C (2 ^ c) * (Polynomial.X + Polynomial.C 1) ^ c +
        Polynomial.C (2 * c + 8) * (Polynomial.X + Polynomial.C 1)) +
    Polynomial.C (2 * dL * c + 4) * (Polynomial.X + Polynomial.C 1) ^ 2
  let pQlen : Polynomial ℕ :=
    Polynomial.C (600 * (c + 2) * (dL + 1) + dL * c + 2) * (Polynomial.X + Polynomial.C 1) ^ 2
  let pTq : Polynomial ℕ := Polynomial.C 1
  let pPos : Polynomial ℕ := Polynomial.X + pCatBound
  let cS := 8100 * (c + 2) * (dL + 1) + 8100
  have hcB_le : ∀ n, cB n ≤ pCatBound.eval n := fun n => by
    have h1 := log2MinusAlpha_le_sq hα0 n
    have h2 : (Nat.log2 n + 1) ^ 2 ≤ (n + 1) ^ 2 :=
      Nat.pow_le_pow_left (by have := Nat.log2_le_self n; omega) 2
    have hev : pCatBound.eval n = c1A * (n + 1) ^ 2 := by simp [pCatBound]
    rw [hev]; exact Nat.mul_le_mul_left c1A (h1.trans h2)
  obtain ⟨pOut, hrel⟩ :=
    compile_CTISPRelWithOracle_polyTime (α := β) (β := List Bool)
      (enc := enc) (encOut := encBits) (encS := encHCWitState) (encR := encHCQState)
      (A := A) (R := R) (cB := cB) (hashCompWitnessMachine c ℓFn ΔFn emitEvalBit)
      hstepOp hnext hhalted hqInit hqAct hqNext hqHalt hqOut
      pCatBound pTime pQlen pTq pPos cS hcB_le
      (fun a w τ => hcVirtualQuery (enc a) w.1 τ) fun a τ => by
    have hsc := hashComp_constructible_scaling hα0 hα1 (hcf (enc a).length).1
      (hcf (enc a).length).2 hc (hℓ1 (enc a).length) (hℓle (enc a).length)
    have hrun := hashCompWitnessMachine_run_spec c dL ℓFn ΔFn emitEvalBit (good a) (eval a) A
      (enc a) τ hc hdL (hℓ1 (enc a).length) (hℓle (enc a).length) (hΔ1 (enc a).length)
      (hA_good a) (hA_eval a) hsc.2.2.2.2.2.2.2.2.2.1 (hdens a)
    obtain ⟨T, hsGood, hT, hlenG, hprefG, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun
    set n := (enc a).length
    set L := Nat.log2 n + 1
    set Δ := min (ℓFn n) (ΔFn n)
    set q := (ℓFn n + Δ - 1) / Δ
    set b := c * L
    set t := (c + 1) * q
    have hq_le : q ≤ dL * L := hsc.2.2.2.2.2.1.trans (hℓle n)
    have hL_le : L ≤ n + 1 := by have := Nat.log2_le_self n; dsimp only [L]; omega
    have h1n : 1 ≤ n + 1 := Nat.succ_pos n
    have hsq : n + 1 ≤ (n + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ h1n
    have hqb : q * b ≤ dL * c * (n + 1) ^ 2 := by
      have h1' : q * b ≤ (dL * L) * (c * L) := Nat.mul_le_mul hq_le le_rfl
      have h2' : (dL * L) * (c * L) = dL * c * L ^ 2 := by ring
      rw [h2'] at h1'
      exact h1'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL_le 2))
    have h2qb4 : 2 * q * b + 4 ≤ (2 * dL * c + 4) * (n + 1) ^ 2 := by
      have h4 : 4 ≤ 4 * (n + 1) ^ 2 := Nat.le_mul_of_pos_right 4 (by positivity)
      have h2m : 2 * q * b ≤ 2 * dL * c * (n + 1) ^ 2 := by
        rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left 2 hqb).trans (le_of_eq (by ring))
      rw [Nat.add_mul]; exact Nat.add_le_add h2m h4
    have hbaseT : (n + 1) + (2 * t + q + 4) * (2 ^ b + 2 * b + 8) ≤
        (n + 1) + ((2 * c + 3) * dL + 4) * (n + 1) *
          (2 ^ c * (n + 1) ^ c + (2 * c + 8) * (n + 1)) := by
      have hA : 2 * t + q + 4 ≤ ((2 * c + 3) * dL + 4) * (n + 1) := by
        have ht_le : t ≤ (c + 1) * dL * L := by
          dsimp only [t]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hq_le
        have h2t : 2 * t ≤ 2 * (c + 1) * dL * (n + 1) :=
          (Nat.mul_le_mul_left 2 ht_le).trans
            ((le_of_eq (by ring)).trans (Nat.mul_le_mul_left _ hL_le))
        have hq' : q ≤ dL * (n + 1) := hq_le.trans (Nat.mul_le_mul_left dL hL_le)
        have h4 : 4 ≤ 4 * (n + 1) := Nat.le_mul_of_pos_right 4 h1n
        have hexp : ((2 * c + 3) * dL + 4) * (n + 1) =
            2 * (c + 1) * dL * (n + 1) + dL * (n + 1) + 4 * (n + 1) := by ring
        omega
      have hB : 2 ^ b + 2 * b + 8 ≤ 2 ^ c * (n + 1) ^ c + (2 * c + 8) * (n + 1) := by
        have hp : 2 ^ b ≤ 2 ^ c * (n + 1) ^ c := by
          have hp0 : 2 ^ Nat.log2 n ≤ n + 1 := by
            by_cases h0 : n = 0
            · simp [h0]
            · exact (Nat.log2_self_le h0).trans (Nat.le_succ n)
          calc 2 ^ (c * (Nat.log2 n + 1))
              = (2 * 2 ^ Nat.log2 n) ^ c := by rw [Nat.mul_comm, pow_mul, pow_succ', mul_comm]
            _ ≤ (2 * (n + 1)) ^ c := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp0) c
            _ = 2 ^ c * (n + 1) ^ c := mul_pow 2 (n + 1) c
        have h2b : 2 * b + 8 ≤ (2 * c + 8) * (n + 1) := by
          have h1' : 2 * b ≤ 2 * c * (n + 1) :=
            (le_of_eq (by dsimp only [b]; ring)).trans (Nat.mul_le_mul_left _ hL_le)
          have h8 : 8 ≤ 8 * (n + 1) := Nat.le_mul_of_pos_right 8 h1n
          rw [Nat.add_mul]; exact Nat.add_le_add h1' h8
        omega
      exact Nat.add_le_add_left (Nat.mul_le_mul hA hB) _
    have hT_poly : T ≤ pTime.eval n := by
      have hev : pTime.eval n = (n + 1) + ((2 * c + 3) * dL + 4) * (n + 1) *
          (2 ^ c * (n + 1) ^ c + (2 * c + 8) * (n + 1)) + (2 * dL * c + 4) * (n + 1) ^ 2 := by
        simp [pTime]
      rw [hev]; exact hT.trans (Nat.add_le_add hbaseT h2qb4)
    have hQlen_poly : (2 * (300 * (c + 2) * (dL + 1) * L) + 1) + n + q * b ≤ pQlen.eval n := by
      have hhdr : 2 * (300 * (c + 2) * (dL + 1) * L) ≤ 600 * (c + 2) * (dL + 1) * (n + 1) ^ 2 := by
        calc 2 * (300 * (c + 2) * (dL + 1) * L) = 600 * (c + 2) * (dL + 1) * L := by ring
          _ ≤ 600 * (c + 2) * (dL + 1) * (n + 1) ^ 2 :=
              Nat.mul_le_mul_left _ (hL_le.trans hsq)
      have h1n' : 1 + n ≤ 2 * (n + 1) ^ 2 := by omega
      have hev : pQlen.eval n = (600 * (c + 2) * (dL + 1) + dL * c + 2) * (n + 1) ^ 2 := by
        simp [pQlen]
      have hexp : (600 * (c + 2) * (dL + 1) + dL * c + 2) * (n + 1) ^ 2 =
          600 * (c + 2) * (dL + 1) * (n + 1) ^ 2 + dL * c * (n + 1) ^ 2 + 2 * (n + 1) ^ 2 := by
        ring
      rw [hev, hexp]; omega
    have hPos_poly : n + cB n ≤ pPos.eval n := by
      have hev : pPos.eval n = n + pCatBound.eval n := by simp [pPos]
      rw [hev]; exact Nat.add_le_add_left (hcB_le n) n
    refine ⟨T, hT_poly, hh, hpre, ⟨_, ⟨hsGood, hlenG, hprefG, rfl⟩, hout⟩, hcat, hS,
      fun j hj op hop => ⟨(hOp j hj op hop).1, (hOp j hj op hop).2.trans hPos_poly⟩,
      fun j hj hnone => ⟨(hQl j hj hnone).1.trans hQlen_poly, ?_⟩⟩
    intro pos hpos
    obtain ⟨tq, htq, h1, h2, h3, h4, h5⟩ := (hQl j hj hnone).2 pos hpos
    exact ⟨tq, htq.trans (by simp [pTq]), h1, h2, h3, h4,
      fun i hi => ⟨(h5 i hi).1, (h5 i hi).2.1.trans hPos_poly, (h5 i hi).2.2⟩⟩
  exact ⟨pOut, CTISPRelWithOracle.of_affine_cat (a₁ := c1A) (a₂ := 0) (by simpa [cB] using hrel)⟩

/-- **Unconditional rational-`α ∈ [0, 1/2]` witness-emitting catalytic hash-compression
compilation**. -/
theorem hashComp_witness_CTISPRelWithOracle_of_rat {β : Type} {enc : β ↪ List Bool}
    (emitEvalBit : Bool) (α : ℚ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (c dL : ℕ) (hc : 2 ≤ c) (hdL : 1 ≤ dL)
    (ℓFn : ℕ → ℕ)
    (hℓ1 : ∀ n, 1 ≤ ℓFn n) (hℓle : ∀ n, ℓFn n ≤ dL * (Nat.log2 n + 1))
    (hℓS : ComputableInSpace ℓFn encNat encNat (fun n => (encNat n).length + 1))
    (good : β → List ℕ → ℕ → Bool) (eval : β → List ℕ → Bool)
    (A : Set (List Bool))
    (hA_good : ∀ a hs cand,
      hs.length < (ℓFn (enc a).length +
          min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery false (enc a)
        (min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs cand ∈ A ↔ good a hs cand = true))
    (hA_eval : ∀ a hs,
      hs.length = (ℓFn (enc a).length +
          min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) →
      (∀ h ∈ hs, h < 2 ^ (c * (Nat.log2 (enc a).length + 1))) →
      (hashCompQuery true (enc a)
        (min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length))
        (c * (Nat.log2 (enc a).length + 1)) hs 0 ∈ A ↔ eval a hs = true))
    (hdens : ∀ a hs,
      hs.length < (ℓFn (enc a).length +
          min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) - 1) /
        min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length) →
      IsGoodHashPrefix (good a) (c * (Nat.log2 (enc a).length + 1)) hs →
      ((List.range (2 ^ (c * (Nat.log2 (enc a).length + 1)))).filter
        fun h => !good a hs h).length ≤
        2 ^ (c * (Nat.log2 (enc a).length + 1) - (Nat.log2 (enc a).length + 1))) :
    let R : β → List Bool → Prop := fun a w =>
      let L := Nat.log2 (enc a).length + 1
      let b := c * L
      let Δ := min (ℓFn (enc a).length) (ratLogAlpha α.num.toNat α.den (enc a).length)
      let q := (ℓFn (enc a).length + Δ - 1) / Δ
      ∃ hsGood : List ℕ,
        hsGood.length = q ∧ IsGoodHashPrefix (good a) b hsGood ∧
        w = if emitEvalBit then encodeHashList b hsGood ++ [eval a hsGood]
            else encodeHashList b hsGood
    ∃ p : Polynomial ℕ,
      CTISPRelWithOracle A R enc encBits (fun n => p.eval n) Nat.log2 (log2MinusAlpha (α : ℝ)) :=
  hashComp_witness_CTISPRelWithOracle_of_constructible emitEvalBit
    (by exact_mod_cast hα0)
    (by
      have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 : ℝ) / 2 := by push_cast; rfl
      rw [← hhalf]; exact_mod_cast hα1)
    c dL hc hdL ℓFn (ratLogAlpha α.num.toNat α.den) hℓ1 hℓle hℓS
    (isConstructibleLogAlpha_of_rat hα0 hα1)
    good eval A hA_good hA_eval hdens

end WitnessSim

end Papers.arxiv_2512_09374
