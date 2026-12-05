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

public import Papers.arxiv_2512_09374.OracleCatalyticQueryGen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace Answer-Step State Updates Reading an `O(log n)` Catalytic Slice

This module provides:

* Framed-triple bit-indexing laws (`auxLayout_idx_drop`, `auxLayout_bit`, `length_auxLayout`).
* `StateCtx`, `encStateCtx`, `encStateIn`, `ctxReadSlice`, and `computableInLogSpace_ctxReadSlice`:
  a generic `FL` work-state update `(((x, u), (idx, bit)), τ) ↦ outFn (ctx, τ[off..off+len))`
  reading an `O(log |inp|)`-bit slice of the catalytic tape while capping `u`, `idx`, and the slice
  length by `O(Nat.size x.length + 1)` bits.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open Cslib.Complexity

/-! ### 1. Framed-Triple Bit-Indexing Laws -/

section FramedTripleLayout

/-- Layout of `aux = encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, b))`
past `frame (frame x ++ u)`. -/
theorem auxLayout_idx_drop (x u : List Bool) (idx : ℕ) (bit : Bool) (j : ℕ) :
    (encPair (encPair encBits encBits) (encPair encNat encBool)
      ((x, u), (idx, bit)))[4 * x.length + 2 * u.length + 3 + j]? =
      (frame (Nat.bits idx) ++ [bit])[j]? := by
  change (frame (frame x ++ u) ++ (frame (Nat.bits idx) ++ [bit]))[_]? = _
  exact doubleFrame_append_suf x u (frame (Nat.bits idx) ++ [bit]) j

theorem auxLayout_bit (x u : List Bool) (idx : ℕ) (bit : Bool) :
    (encPair (encPair encBits encBits) (encPair encNat encBool)
      ((x, u), (idx, bit)))[4 * x.length + 2 * u.length + 3 + 2 * (Nat.bits idx).length + 1]? =
      some bit := by
  rw [show 4 * x.length + 2 * u.length + 3 + 2 * (Nat.bits idx).length + 1 =
      4 * x.length + 2 * u.length + 3 + (2 * (Nat.bits idx).length + 1 + 0) by omega,
    auxLayout_idx_drop, frame_append_getElem?_tail]
  rfl

theorem length_auxLayout (x u : List Bool) (idx : ℕ) (bit : Bool) :
    (encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, bit))).length =
      4 * x.length + 2 * u.length + 3 + 2 * (Nat.bits idx).length + 2 := by
  change (frame (frame x ++ u) ++ (frame (Nat.bits idx) ++ [bit])).length = _
  simp only [List.length_append, length_frame, List.length_singleton]; ring

end FramedTripleLayout

/-! ### 2. Generic `FL` State Update Reading an `O(log n)` Catalytic Slice (`ctxReadSlice`) -/

section CtxReadSlice

/-- Context extracted from `(((x, u), (idx, bit)), τ)` for `stateFn`. -/
abbrev StateCtx : Type := ((ℕ × List Bool) × (ℕ × Bool)) × ℕ

/-- Encoding of `StateCtx`. -/
abbrev encStateCtx : StateCtx ↪ List Bool :=
  encPair (encPair (encPair encNat encBits) (encPair encNat encBool)) encNat

theorem encStateCtx_apply (x : StateCtx) :
    encStateCtx x =
      encPair (encPair (encPair encNat encBits) (encPair encNat encBool)) encNat x := rfl

/-- Input encoding of `OneWayInPlaceRoundStep.stateFn`. -/
abbrev encStateIn : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool ↪ List Bool :=
  encPair (encPair (encPair encBits encBits) (encPair encNat encBool)) encBits

/-- Generic `stateFn` extracting `(xLen, u.take capU, decFixed ((Nat.bits idx).take capI), bit,
τ.length)` plus an `O(Nat.size x.length + 1)`-bit catalytic slice `(τ.drop off).take (min len
capS)` and passing `(ctx, slice)` to `outFn`. -/
@[expose] def ctxReadSlice (cU cI cS : ℕ) (sOff sLen : StateCtx → ℕ)
    (outFn : StateCtx × List Bool → List Bool)
    (p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool) : List Bool :=
  let x := p.1.1.1
  let u := p.1.1.2
  let idx := p.1.2.1
  let bit := p.1.2.2
  let τ := p.2
  let capU := cU * (Nat.size x.length + 1)
  let capI := cI * (Nat.size x.length + 1)
  let capS := cS * (Nat.size x.length + 1)
  let ctx : StateCtx :=
    (((x.length, u.take capU), (decFixed ((Nat.bits idx).take capI), bit)), τ.length)
  outFn (ctx, (τ.drop (sOff ctx)).take (min (sLen ctx) capS))

theorem ctxReadSlice_eq (cU cI cS : ℕ) (sOff sLen : StateCtx → ℕ)
    (outFn : StateCtx × List Bool → List Bool)
    (p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool) :
    ctxReadSlice cU cI cS sOff sLen outFn p =
      (let x := p.1.1.1
      let u := p.1.1.2
      let idx := p.1.2.1
      let bit := p.1.2.2
      let τ := p.2
      let capU := cU * (Nat.size x.length + 1)
      let capI := cI * (Nat.size x.length + 1)
      let capS := cS * (Nat.size x.length + 1)
      let ctx : StateCtx :=
        (((x.length, u.take capU), (decFixed ((Nat.bits idx).take capI), bit)), τ.length)
      outFn (ctx, (τ.drop (sOff ctx)).take (min (sLen ctx) capS))) := rfl

/-- Internal state of the `QueryMachine` realizing `ctxReadSlice`. -/
private structure CSState where
  ph : ℕ
  xLen : ℕ
  uCap : List Bool
  iCap : List Bool
  bit : Bool
  τLen : ℕ
  τOff : ℕ
  pos : ℕ
  curOff : ℕ
  curRem : ℕ
  slAcc : List Bool

private enc_structure encCSState : CSState where
  ph : encNat, xLen : encNat, uCap : encBits, iCap : encBits, bit : encBool,
  τLen : encNat, τOff : encNat, pos : encNat, curOff : encNat, curRem : encNat, slAcc : encBits

private def csCtx (s : CSState) : StateCtx :=
  (((s.xLen, s.uCap), (decFixed s.iCap, s.bit)), s.τLen)

private def csMachine (cU cI cS : ℕ) (sOff sLen : StateCtx → ℕ)
    (outFn : StateCtx × List Bool → List Bool) : QueryMachine CSState where
  init := ⟨0, 0, [], [], false, 0, 0, 0, 0, 0, []⟩
  query s :=
    if s.ph = 0 then 2 * (s.pos + 1) + 1
    else if s.ph = 1 then 2 * s.pos + 1
    else if s.ph = 2 then 2 * (s.pos + 1) + 1
    else if s.ph = 3 then 2 * s.pos + 1
    else if s.ph = 4 then 2 * (s.pos + 1) + 1
    else if s.ph = 5 then 2 * s.pos + 1
    else if s.ph = 6 then s.τOff + s.τLen
    else if s.ph = 7 then s.τOff + s.curOff + s.pos
    else 0
  halted s := decide (s.ph = 8)
  emit _ := []
  finish s := outFn (csCtx s, s.slAcc)
  next p :=
    let s := p.1
    let ob := p.2
    if s.ph = 0 then
      if ob = some true then { s with xLen := s.xLen + 1, pos := s.pos + 4 }
      else { s with ph := 1, pos := s.pos + 2 }
    else if s.ph = 1 then
      if ob = some true then { s with ph := 2 }
      else { s with ph := 3, pos := s.pos + 1 }
    else if s.ph = 2 then
      let cap := cU * (Nat.size s.xLen + 1)
      let u' := if s.uCap.length < cap then s.uCap ++ [ob.getD false] else s.uCap
      { s with ph := 1, uCap := u', pos := s.pos + 2 }
    else if s.ph = 3 then
      if ob = some true then { s with ph := 4 }
      else { s with ph := 5, pos := s.pos + 1 }
    else if s.ph = 4 then
      let cap := cI * (Nat.size s.xLen + 1)
      let i' := if s.iCap.length < cap then s.iCap ++ [ob.getD false] else s.iCap
      { s with ph := 3, iCap := i', pos := s.pos + 2 }
    else if s.ph = 5 then
      { s with ph := 6, bit := ob.getD false, τOff := 2 * s.pos + 3, τLen := 0, pos := 0 }
    else if s.ph = 6 then
      if ob.isSome then { s with τLen := s.τLen + 1 }
      else
        let ctx := csCtx s
        let capS := cS * (Nat.size s.xLen + 1)
        let o := min (sOff ctx) s.τLen
        let r := min (min (sLen ctx) capS) (s.τLen - o)
        if 0 < r then { s with ph := 7, curOff := o, curRem := r, pos := 0, slAcc := [] }
        else { s with ph := 8, slAcc := [] }
    else if s.ph = 7 then
      let sl' := s.slAcc ++ [ob.getD false]
      if s.pos + 1 < s.curRem then { s with pos := s.pos + 1, slAcc := sl' }
      else { s with ph := 8, slAcc := sl' }
    else s

private theorem encCSState_length_le (s : CSState) :
    (encCSState s).length ≤
      2048 * ((encNat s.ph).length + (encNat s.xLen).length + s.uCap.length + s.iCap.length +
        (encNat s.τLen).length + (encNat s.τOff).length + (encNat s.pos).length +
        (encNat s.curOff).length + (encNat s.curRem).length + s.slAcc.length + 2) := by
  change (encPair encNat (encPair encNat (encPair encBits (encPair encBits (encPair encBool
    (encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encBits)))))))))
    (s.ph, s.xLen, s.uCap, s.iCap, s.bit, s.τLen, s.τOff, s.pos, s.curOff, s.curRem,
      s.slAcc)).length ≤ _
  simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
  omega

private theorem cs_hquery {cU cI cS : ℕ} {sOff sLen : StateCtx → ℕ}
    {outFn : StateCtx × List Bool → List Bool} :
    ComputableInSpace (csMachine cU cI cS sOff sLen outFn).query encCSState encNat
      (fun s => (encCSState s).length) := by
  have hs := budget_id (enc := encCSState) (.refl _)
  have hph := encCSState_ph_budget hs
  have hpos := encCSState_pos_budget hs
  have htoff := encCSState_τOff_budget hs
  have htlen := encCSState_τLen_budget hs
  have hcoff := encCSState_curOff_budget hs
  have h2p1 := budget_natAdd (budget_natMul (budget_const 2) hpos) (budget_const 1)
  have h2p3 := budget_natAdd (budget_natMul (budget_const 2) (budget_natSucc hpos)) (budget_const 1)
  refine (budget_ite (budget_natEq hph (budget_const 0)) h2p3
    (budget_ite (budget_natEq hph (budget_const 1)) h2p1
    (budget_ite (budget_natEq hph (budget_const 2)) h2p3
    (budget_ite (budget_natEq hph (budget_const 3)) h2p1
    (budget_ite (budget_natEq hph (budget_const 4)) h2p3
    (budget_ite (budget_natEq hph (budget_const 5)) h2p1
    (budget_ite (budget_natEq hph (budget_const 6)) (budget_natAdd htoff htlen)
    (budget_ite (budget_natEq hph (budget_const 7)) (budget_natAdd (budget_natAdd htoff hcoff) hpos)
      (budget_const 0))))))))).of_enc_eq fun s => by
    simp [csMachine]

private theorem cs_hnext {cU cI cS : ℕ} {sOff sLen : StateCtx → ℕ}
    {outFn : StateCtx × List Bool → List Bool}
    (hsOff : ComputableInSpace sOff encStateCtx encNat fun c => (encStateCtx c).length)
    (hsLen : ComputableInSpace sLen encStateCtx encNat fun c => (encStateCtx c).length) :
    ComputableInSpace (csMachine cU cI cS sOff sLen outFn).next
      (QueryMachine.encStateRead encCSState) encCSState
      (fun p => (QueryMachine.encStateRead encCSState p).length) := by
  let encR := QueryMachine.encStateRead encCSState
  have hs := fst encCSState (encOption encBool)
  have hob := snd encCSState (encOption encBool)
  have hph := encCSState_ph_budget hs
  have hx := encCSState_xLen_budget hs
  have hu := encCSState_uCap_budget hs
  have hi := encCSState_iCap_budget hs
  have hbit := encCSState_bit_budget hs
  have htlen := encCSState_τLen_budget hs
  have htoff := encCSState_τOff_budget hs
  have hpos := encCSState_pos_budget hs
  have hcoff := encCSState_curOff_budget hs
  have hcrem := encCSState_curRem_budget hs
  have hsl := encCSState_slAcc_budget hs
  have hob_some := budget_optionIsSome hob
  have hob_val := budget_optionGetD false hob
  have hob_true : ComputableInSpace (fun p : CSState × Option Bool => decide (p.2 = some true))
      encR encBool (fun p => (encR p).length) :=
    (budget_boolAnd hob_some hob_val).of_enc_eq fun p => by
      rcases p.2 with _ | (_ | _) <;> rfl
  have hctx : ComputableInSpace (fun p : CSState × Option Bool => csCtx p.1) encR encStateCtx
      (fun p => (encR p).length) :=
    budget_prod (budget_prod (budget_prod hx hu) (budget_prod (budget_decFixed hi) hbit)) htlen
  have hsz1 := budget_natSucc (budget_natSize hx)
  have hb0 := budget_ite hob_true
    (encCSState_mk_budget hph (budget_natSucc hx) hu hi hbit htlen htoff
      (budget_natAdd hpos (budget_const 4)) hcoff hcrem hsl)
    (encCSState_mk_budget (budget_const 1) hx hu hi hbit htlen htoff
      (budget_natAdd hpos (budget_const 2)) hcoff hcrem hsl)
  have hb1 := budget_ite hob_true
    (encCSState_mk_budget (budget_const 2) hx hu hi hbit htlen htoff hpos hcoff hcrem hsl)
    (encCSState_mk_budget (budget_const 3) hx hu hi hbit htlen htoff (budget_natSucc hpos)
      hcoff hcrem hsl)
  have hu' := budget_ite
    (budget_natLt (budget_bitsLength hu) (budget_natMul (budget_const cU) hsz1))
    (budget_bitsSnoc hu hob_val) hu
  have hb2 := encCSState_mk_budget (budget_const 1) hx hu' hi hbit htlen htoff
    (budget_natAdd hpos (budget_const 2)) hcoff hcrem hsl
  have hb3 := budget_ite hob_true
    (encCSState_mk_budget (budget_const 4) hx hu hi hbit htlen htoff hpos hcoff hcrem hsl)
    (encCSState_mk_budget (budget_const 5) hx hu hi hbit htlen htoff (budget_natSucc hpos)
      hcoff hcrem hsl)
  have hi' := budget_ite
    (budget_natLt (budget_bitsLength hi) (budget_natMul (budget_const cI) hsz1))
    (budget_bitsSnoc hi hob_val) hi
  have hb4 := encCSState_mk_budget (budget_const 3) hx hu hi' hbit htlen htoff
    (budget_natAdd hpos (budget_const 2)) hcoff hcrem hsl
  have hb5 := encCSState_mk_budget (budget_const 6) hx hu hi hob_val (budget_const 0)
    (budget_natAdd (budget_natMul (budget_const 2) hpos) (budget_const 3))
    (budget_const 0) hcoff hcrem hsl
  have ho := budget_natMin (budget_comp_linear hsOff hctx) htlen
  have hr := budget_natMin
    (budget_natMin (budget_comp_linear hsLen hctx) (budget_natMul (budget_const cS) hsz1))
    (budget_natSub htlen ho)
  have hb6 := budget_ite hob_some
    (encCSState_mk_budget hph hx hu hi hbit (budget_natSucc htlen) htoff hpos hcoff hcrem hsl)
    (budget_ite (budget_natLt (budget_const 0) hr)
      (encCSState_mk_budget (budget_const 7) hx hu hi hbit htlen htoff (budget_const 0) ho hr
        (budget_const []))
      (encCSState_mk_budget (budget_const 8) hx hu hi hbit htlen htoff hpos hcoff hcrem
        (budget_const [])))
  have hsl' := budget_bitsSnoc hsl hob_val
  have hb7 := budget_ite (budget_natLt (budget_natSucc hpos) hcrem)
    (encCSState_mk_budget hph hx hu hi hbit htlen htoff (budget_natSucc hpos) hcoff hcrem hsl')
    (encCSState_mk_budget (budget_const 8) hx hu hi hbit htlen htoff hpos hcoff hcrem hsl')
  refine (budget_ite (budget_natEq hph (budget_const 0)) hb0
    (budget_ite (budget_natEq hph (budget_const 1)) hb1
    (budget_ite (budget_natEq hph (budget_const 2)) hb2
    (budget_ite (budget_natEq hph (budget_const 3)) hb3
    (budget_ite (budget_natEq hph (budget_const 4)) hb4
    (budget_ite (budget_natEq hph (budget_const 5)) hb5
    (budget_ite (budget_natEq hph (budget_const 6)) hb6
    (budget_ite (budget_natEq hph (budget_const 7)) hb7 hs)))))))).of_enc_eq fun p => by
    refine congrArg encCSState ?_
    rcases p with ⟨s, ob⟩
    simp only [csMachine, csCtx, decide_eq_true_eq]
    by_cases h0 : s.ph = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : s.ph = 1
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : s.ph = 2
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : s.ph = 3
          · simp only [h3, ↓reduceIte]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : s.ph = 4
            · simp only [h4, ↓reduceIte]
            · simp only [h4, ↓reduceIte]
              by_cases h5 : s.ph = 5
              · simp only [h5, ↓reduceIte]
              · simp only [h5, ↓reduceIte]
                by_cases h6 : s.ph = 6
                · simp only [h6, ↓reduceIte]
                  by_cases ho' : ob.isSome = true
                  · simp [ho']
                  · simp [ho']
                · simp only [h6, ↓reduceIte]

private theorem cs_hfinish {cU cI cS : ℕ} {sOff sLen : StateCtx → ℕ}
    {outFn : StateCtx × List Bool → List Bool}
    (hout : ComputableInSpace outFn (encPair encStateCtx encBits) encBits
      fun p => (encPair encStateCtx encBits p).length) :
    ComputableInSpace (csMachine cU cI cS sOff sLen outFn).finish encCSState encBits
      (fun s => (encCSState s).length) := by
  have hs := budget_id (enc := encCSState) (.refl _)
  have hctx : ComputableInSpace csCtx encCSState encStateCtx (fun s => (encCSState s).length) :=
    budget_prod
      (budget_prod (budget_prod (encCSState_xLen_budget hs) (encCSState_uCap_budget hs))
        (budget_prod (budget_decFixed (encCSState_iCap_budget hs)) (encCSState_bit_budget hs)))
      (encCSState_τLen_budget hs)
  exact (budget_comp_linear hout (budget_prod hctx (encCSState_slAcc_budget hs))).of_enc_eq
    fun _ => rfl

/-- Phases 6 & 7 of `csMachine` factored out for clean heartbeat performance. -/
private theorem cs_run_ph67 (cU cI cS : ℕ) {sOff sLen : StateCtx → ℕ}
    {outFn : StateCtx × List Bool → List Bool} (x u : List Bool) (idx : ℕ) (bit : Bool)
    (τ : List Bool) (wLen : ℕ)
    (hwLen : (encStateIn (((x, u), (idx, bit)), τ)).length = wLen)
    (PBound : CSState → Prop)
    (hst_bd : ∀ s : CSState,
      s.ph ≤ 8 → s.xLen ≤ wLen →
      s.uCap.length ≤ cU * (Nat.size x.length + 1) →
      s.iCap.length ≤ cI * (Nat.size x.length + 1) →
      s.τLen ≤ wLen → s.τOff ≤ wLen → s.pos ≤ wLen →
      s.curOff ≤ wLen → s.curRem ≤ wLen →
      s.slAcc.length ≤ cS * (Nat.size x.length + 1) → PBound s) :
    let M := csMachine cU cI cS sOff sLen outFn
    let w := encStateIn (((x, u), (idx, bit)), τ)
    let capU := cU * (Nat.size x.length + 1)
    let capI := cI * (Nat.size x.length + 1)
    let capS := cS * (Nat.size x.length + 1)
    let uCap := u.take capU
    let iCap := (Nat.bits idx).take capI
    let idxOff := 4 * x.length + 2 * u.length + 3
    let bitPos := idxOff + 2 * (Nat.bits idx).length + 1
    let τOff := 2 * bitPos + 3
    let ctx : StateCtx := (((x.length, uCap), (decFixed iCap, bit)), τ.length)
    let sl := (τ.drop (sOff ctx)).take (min (sLen ctx) capS)
    let s6 : CSState := ⟨6, x.length, uCap, iCap, bit, 0, τOff, 0, 0, 0, []⟩
    ∃ t67 : ℕ,
      M.halted (M.runFrom w s6 t67) = true ∧
      (∀ i < t67, M.halted (M.runFrom w s6 i) = false) ∧
      M.finish (M.runFrom w s6 t67) = outFn (ctx, sl) ∧
      (∀ i ≤ t67, PBound (M.runFrom w s6 i)) := by
  intro M w capU capI capS uCap iCap idxOff bitPos τOff ctx sl s6
  set w3 := encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, bit))
  have hw_eq : w = frame w3 ++ τ := rfl
  have hw3_len : w3.length = 4 * x.length + 2 * u.length + 3 + 2 * (Nat.bits idx).length + 2 :=
    length_auxLayout x u idx bit
  have hw_len : wLen = 2 * w3.length + 1 + τ.length := by
    rw [← hwLen]; change w.length = _; rw [hw_eq, List.length_append, length_frame]
  have hτOff_eq : τOff = 2 * w3.length + 1 := by dsimp only [τOff, bitPos, idxOff]; omega
  have hph6 : ∀ k (hk : k ≤ τ.length),
      M.runFrom w s6 k = ⟨6, x.length, uCap, iCap, bit, k, τOff, 0, 0, 0, []⟩ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [QueryMachine.runFrom_succ, ih (by omega)]
      unfold QueryMachine.step QueryMachine.read
      have hq : w[τOff + k]? = some (τ[k]'(by omega)) := by
        rw [hw_eq, hτOff_eq, frame_append_getElem?_tail, List.getElem?_eq_getElem (by omega)]
      simp [M, csMachine, hq]
  have hph6_pre : ∀ i < τ.length + 1, M.halted (M.runFrom w s6 i) = false := fun i hi => by
    rw [hph6 i (by omega)]; rfl
  have hq_tau_end : w[τOff + τ.length]? = none := by
    rw [hw_eq, hτOff_eq, frame_append_getElem?_tail, List.getElem?_eq_none le_rfl]
  let o := min (sOff ctx) τ.length
  let r := min (min (sLen ctx) capS) (τ.length - o)
  have hsl_eq : sl = (τ.drop o).take r := by
    by_cases hle : sOff ctx ≤ τ.length
    · have ho : o = sOff ctx := Nat.min_eq_left hle
      dsimp only [sl, r]; rw [ho]
      by_cases hrl : min (sLen ctx) capS ≤ τ.length - sOff ctx
      · rw [Nat.min_eq_left hrl]
      · rw [Nat.min_eq_right (Nat.le_of_not_ge hrl),
          List.take_of_length_le (by simp [List.length_drop]; omega),
          List.take_of_length_le (by simp [List.length_drop])]
    · have ho : o = τ.length := Nat.min_eq_right (by omega)
      have hr : r = 0 := by simp [r, ho]
      dsimp only [sl]; rw [ho, hr, List.take_zero, List.drop_of_length_le (by omega)]; simp
  have hsl_len : sl.length = r := by rw [hsl_eq, List.length_take, List.length_drop]; omega
  have hmk_bd : ∀ ph xL uC iC b tL tO p co cr slA,
      ph ≤ 8 → xL ≤ wLen → uC.length ≤ capU → iC.length ≤ capI →
      tL ≤ wLen → tO ≤ wLen → p ≤ wLen → co ≤ wLen → cr ≤ wLen → slA.length ≤ capS →
      PBound ⟨ph, xL, uC, iC, b, tL, tO, p, co, cr, slA⟩ :=
    fun _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      hst_bd _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  by_cases hr0 : r = 0
  · have h6_halt : M.runFrom w s6 (τ.length + 1) =
        ⟨8, x.length, uCap, iCap, bit, τ.length, τOff, 0, 0, 0, []⟩ := by
      rw [QueryMachine.runFrom_succ, hph6 τ.length le_rfl]
      unfold QueryMachine.step QueryMachine.read
      have hnot : ¬ (0 < r) := by omega
      simp only [M, csMachine, hq_tau_end, Option.isSome_none, Nat.reduceEqDiff,
        Bool.false_eq_true, ↓reduceIte]
      change (if 0 < r then _ else _) = _
      rw [ite_eq_right hnot]
    have hsl_nil : sl = [] := List.eq_nil_of_length_eq_zero (hsl_len.trans hr0)
    refine ⟨τ.length + 1, by rw [h6_halt]; rfl, hph6_pre, ?_, fun i hi => ?_⟩
    · rw [h6_halt, hsl_nil]; rfl
    · by_cases hlt : i ≤ τ.length
      · rw [hph6 i hlt]
        exact hmk_bd _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (List.length_take_le capU u)
          (List.length_take_le capI _) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp)
      · have heq : i = τ.length + 1 := by omega
        subst heq; rw [h6_halt]
        exact hmk_bd _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (List.length_take_le capU u)
          (List.length_take_le capI _) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by simp)
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let s7 : CSState := ⟨7, x.length, uCap, iCap, bit, τ.length, τOff, 0, o, r, []⟩
    have h6_go : M.runFrom w s6 (τ.length + 1) = s7 := by
      rw [QueryMachine.runFrom_succ, hph6 τ.length le_rfl]
      unfold QueryMachine.step QueryMachine.read
      simp only [M, csMachine, hq_tau_end, Option.isSome_none, Nat.reduceEqDiff,
        Bool.false_eq_true, ↓reduceIte]
      change (if 0 < r then s7 else _) = s7
      rw [ite_eq_left hr_pos]
    have hph7 : ∀ j (hj : j < r),
        M.runFrom w s7 j =
          ⟨7, x.length, uCap, iCap, bit, τ.length, τOff, j, o, r, sl.take j⟩ := by
      intro j hj
      induction j with
      | zero => simp [s7]
      | succ j ih =>
        rw [QueryMachine.runFrom_succ, ih (by omega)]
        unfold QueryMachine.step QueryMachine.read
        have hq : w[τOff + o + j]? = some (sl[j]'(by omega)) := by
          rw [hw_eq, hτOff_eq, show 2 * w3.length + 1 + o + j = 2 * w3.length + 1 + (o + j) by
            omega, frame_append_getElem?_tail,
            List.getElem?_eq_getElem (by dsimp only [o, r] at *; omega)]
          congr 1
          simp only [hsl_eq, List.getElem_take, List.getElem_drop]
        simp only [M, csMachine, hq, Option.getD_some, show j + 1 < r by omega,
          Nat.reduceEqDiff, ↓reduceIte]
        exact congrArg (CSState.mk 7 x.length uCap iCap bit τ.length τOff (j + 1) o r)
          (List.take_succ_eq_append_getElem (by omega)).symm
    have hph7_end : M.runFrom w s7 r =
        ⟨8, x.length, uCap, iCap, bit, τ.length, τOff, r - 1, o, r, sl⟩ := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_eq]
      rw [QueryMachine.runFrom_succ, hph7 (r - 1) (by omega)]
      unfold QueryMachine.step QueryMachine.read
      have hq : w[τOff + o + (r - 1)]? = some (sl[r - 1]'(by omega)) := by
        rw [hw_eq, hτOff_eq, show 2 * w3.length + 1 + o + (r - 1) =
          2 * w3.length + 1 + (o + (r - 1)) by omega, frame_append_getElem?_tail,
          List.getElem?_eq_getElem (by dsimp only [o, r] at *; omega)]
        congr 1
        simp only [hsl_eq, List.getElem_take, List.getElem_drop]
      have hnot : ¬ (r - 1 + 1 < r) := by omega
      simp only [M, csMachine, hq, Option.getD_some, hnot, decide_false, Bool.false_eq_true,
        Nat.reduceEqDiff, ↓reduceIte]
      refine congrArg (CSState.mk 8 x.length uCap iCap bit τ.length τOff (r - 1) o r) ?_
      rw [← List.take_succ_eq_append_getElem (by omega), show r - 1 + 1 = sl.length by omega,
        List.take_length]
    have ho_le : o ≤ τ.length := Nat.min_le_right _ _
    have hr_le_cap : r ≤ capS := le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have hr_le_τ : r ≤ τ.length := le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
    refine ⟨(τ.length + 1) + r, ?_, ?_, ?_, ?_⟩
    · rw [QueryMachine.runFrom_add M w s6 (τ.length + 1) r, h6_go, hph7_end]; rfl
    · refine qmPre_add M w s6 hph6_pre ?_
      rw [h6_go]; intro j hj; rw [hph7 j hj]; rfl
    · rw [QueryMachine.runFrom_add M w s6 (τ.length + 1) r, h6_go, hph7_end]; rfl
    · refine qmBound_add M w s6 PBound (fun i hi => ?_) ?_
      · by_cases hlt : i ≤ τ.length
        · rw [hph6 i hlt]
          exact hmk_bd _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (List.length_take_le capU u)
            (List.length_take_le capI _) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp)
        · have heq : i = τ.length + 1 := by omega
          subst heq; rw [h6_go]
          exact hmk_bd _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (List.length_take_le capU u)
            (List.length_take_le capI _) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by simp)
      · rw [h6_go]; intro j hj
        by_cases hlt : j < r
        · rw [hph7 j hlt]
          exact hmk_bd _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (List.length_take_le capU u)
            (List.length_take_le capI _) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [List.length_take, hsl_len]; omega)
        · have heq : j = r := by omega
          subst heq; rw [hph7_end]
          exact hmk_bd _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (List.length_take_le capU u)
            (List.length_take_le capI _) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by rw [hsl_len]; omega)

/-- **Generic `FL` state-update theorem**: if `sOff`, `sLen`, and `outFn` are computable in space
linear in `encStateCtx`, then `ctxReadSlice cU cI cS sOff sLen outFn` lies in
`ComputableInLogSpace`. -/
theorem computableInLogSpace_ctxReadSlice (cU cI cS : ℕ) {sOff sLen : StateCtx → ℕ}
    {outFn : StateCtx × List Bool → List Bool}
    (hsOff : ComputableInSpace sOff encStateCtx encNat fun c => (encStateCtx c).length)
    (hsLen : ComputableInSpace sLen encStateCtx encNat fun c => (encStateCtx c).length)
    (hout : ComputableInSpace outFn (encPair encStateCtx encBits) encBits
      fun p => (encPair encStateCtx encBits p).length) :
    ComputableInLogSpace (ctxReadSlice cU cI cS sOff sLen outFn) encStateIn encBits := by
  let M := csMachine cU cI cS sOff sLen outFn
  have hQ := cs_hquery (cU := cU) (cI := cI) (cS := cS) (sOff := sOff) (sLen := sLen)
    (outFn := outFn)
  have hN := cs_hnext (cU := cU) (cI := cI) (cS := cS) (outFn := outFn) hsOff hsLen
  have hE : ComputableInSpace M.emit (QueryMachine.encStateRead encCSState) encBits
      (fun p => (QueryMachine.encStateRead encCSState p).length) := budget_const []
  have hH : ComputableInSpace M.halted encCSState encBool (fun s => (encCSState s).length) := by
    have hs := budget_id (enc := encCSState) (.refl _)
    exact (budget_natEq (encCSState_ph_budget hs) (budget_const 8)).of_enc_eq fun _ => rfl
  have hF := cs_hfinish (cU := cU) (cI := cI) (cS := cS) (sOff := sOff) (sLen := sLen) hout
  have htrace : ∀ a : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool,
      let w := encStateIn a
      ∃ t : ℕ,
        M.halted (M.run w t) = true ∧
        (∀ i < t, M.halted (M.run w i) = false) ∧
        encBits (ctxReadSlice cU cI cS sOff sLen outFn a) = M.output w t ∧
        (∀ i ≤ t, (encCSState (M.run w i)).length ≤
          2048 * (2 * (cU + cI + cS) + 16) * (Nat.log2 w.length + 1)) := by
    rintro ⟨⟨⟨x, u⟩, ⟨idx, bit⟩⟩, τ⟩
    set ib := Nat.bits idx
    set w3 := encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, bit))
    set w := encStateIn (((x, u), (idx, bit)), τ)
    have hw_eq : w = frame w3 ++ τ := rfl
    have hw3_len : w3.length = 4 * x.length + 2 * u.length + 3 + 2 * ib.length + 2 :=
      length_auxLayout x u idx bit
    have hw_len : w.length = 2 * w3.length + 1 + τ.length := by
      rw [hw_eq, List.length_append, length_frame]
    have hw_read3 : ∀ p (hp : p < w3.length), w[2 * p + 1]? = some (w3[p]'hp) := fun p hp => by
      rw [hw_eq, frame_eq_frameBody, List.append_assoc]
      exact frameBody_append_getElem?_odd w3 ([false] ++ τ) hp
    let capU := cU * (Nat.size x.length + 1)
    let capI := cI * (Nat.size x.length + 1)
    let capS := cS * (Nat.size x.length + 1)
    let uCap := u.take capU
    let iCap := ib.take capI
    let idxOff := 4 * x.length + 2 * u.length + 3
    let bitPos := idxOff + 2 * ib.length + 1
    let τOff := 2 * bitPos + 3
    let ctx : StateCtx := (((x.length, uCap), (decFixed iCap, bit)), τ.length)
    set L := Nat.log2 w.length + 1
    have hL_eq : L = Nat.log2 w.length + 1 := rfl
    have hL_pos : 1 ≤ L := by omega
    have hx_le : x.length ≤ w.length := by omega
    have hszx : Nat.size x.length ≤ L := size_le_log2_succ hx_le
    have hcapU_L : capU ≤ 2 * cU * L := by
      have : capU ≤ cU * (L + 1) := Nat.mul_le_mul_left cU (by omega)
      nlinarith only [this, hL_pos]
    have hcapI_L : capI ≤ 2 * cI * L := by
      have : capI ≤ cI * (L + 1) := Nat.mul_le_mul_left cI (by omega)
      nlinarith only [this, hL_pos]
    have hcapS_L : capS ≤ 2 * cS * L := by
      have : capS ≤ cS * (L + 1) := Nat.mul_le_mul_left cS (by omega)
      nlinarith only [this, hL_pos]
    let PBound : CSState → Prop := fun s =>
      (encCSState s).length ≤ 2048 * (2 * (cU + cI + cS) + 16) * L
    have hst_bd : ∀ (s : CSState),
        s.ph ≤ 8 → s.xLen ≤ w.length → s.uCap.length ≤ capU → s.iCap.length ≤ capI →
        s.τLen ≤ w.length → s.τOff ≤ w.length → s.pos ≤ w.length →
        s.curOff ≤ w.length → s.curRem ≤ w.length → s.slAcc.length ≤ capS → PBound s := by
      intro s hph hx' hu' hi' htl hto hpos hco hcr hsl
      have hbd := encCSState_length_le s
      have hp0 : (encNat s.ph).length ≤ 4 := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
      have hp1 := oc_length_encNat_le_log2_succ hx'
      have hp2 := oc_length_encNat_le_log2_succ htl
      have hp3 := oc_length_encNat_le_log2_succ hto
      have hp4 := oc_length_encNat_le_log2_succ hpos
      have hp5 := oc_length_encNat_le_log2_succ hco
      have hp6 := oc_length_encNat_le_log2_succ hcr
      nlinarith only [hbd, hp0, hp1, hu', hcapU_L, hi', hcapI_L, hp2, hp3, hp4, hp5, hp6,
        hsl, hcapS_L, hL_pos, hL_eq]
    -- Phase 0: scan `x`
    have hph0 : ∀ k (hk : k ≤ x.length),
        M.runFrom w M.init k = ⟨0, k, [], [], false, 0, 0, 4 * k, 0, 0, []⟩ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [QueryMachine.runFrom_succ, ih (by omega)]
        unfold QueryMachine.step QueryMachine.read
        have hq3 : w3[4 * k + 1]? = some true := by
          change (frame (frame x ++ u) ++ (frame (Nat.bits idx) ++ [bit]))[4 * k + 1]? = some true
          exact doubleFrame_append_x_tag x u _ (by omega)
        have hq : w[2 * (4 * k + 1) + 1]? = some true := by
          rw [hw_read3 (4 * k + 1) (by omega), ← List.getElem?_eq_getElem (by omega), hq3]
        simp [M, csMachine, hq]; omega
    let s1 : CSState := ⟨1, x.length, [], [], false, 0, 0, 4 * x.length + 2, 0, 0, []⟩
    have hph0_end : M.runFrom w M.init (x.length + 1) = s1 := by
      rw [QueryMachine.runFrom_succ, hph0 x.length le_rfl]
      unfold QueryMachine.step QueryMachine.read
      have hq3 : w3[4 * x.length + 1]? = some false := by
        change (frame (frame x ++ u) ++ (frame (Nat.bits idx) ++ [bit]))[4 * x.length + 1]? =
          some false
        exact doubleFrame_append_x_end x u _
      have hq : w[2 * (4 * x.length + 1) + 1]? = some false := by
        rw [hw_read3 (4 * x.length + 1) (by omega), ← List.getElem?_eq_getElem (by omega), hq3]
      simp [M, csMachine, hq, s1]
    have hph0_pre : ∀ i < x.length + 1, M.halted (M.runFrom w M.init i) = false := fun i hi => by
      rw [hph0 i (by omega)]; rfl
    have hph0_sz : ∀ i ≤ x.length + 1, PBound (M.runFrom w M.init i) := fun i hi => by
      by_cases hlt : i ≤ x.length
      · rw [hph0 i hlt]; apply hst_bd <;> dsimp only <;> first | omega | simp
      · have heq : i = x.length + 1 := by omega
        subst heq; rw [hph0_end]; apply hst_bd <;> dsimp only [s1] <;> first | omega | simp
    -- Phase 1 & 2: scan `u`
    have hph12 : ∀ j (hj : j ≤ u.length),
        M.runFrom w s1 (2 * j) =
          ⟨1, x.length, u.take (min j capU), [], false, 0, 0,
            4 * x.length + 2 + 2 * j, 0, 0, []⟩ := by
      intro j hj
      induction j with
      | zero => simp [s1]
      | succ j ih =>
        have hstep1 : M.runFrom w s1 (2 * j + 1) =
            ⟨2, x.length, u.take (min j capU), [], false, 0, 0,
              4 * x.length + 2 + 2 * j, 0, 0, []⟩ := by
          rw [QueryMachine.runFrom_succ, ih (by omega)]
          unfold QueryMachine.step QueryMachine.read
          have hq3 : w3[4 * x.length + 2 + 2 * j]? = some true := by
            change (frame (frame x ++ u) ++ _)[4 * x.length + 2 + 2 * j]? = some true
            rw [doubleFrame_append_u_drop, frame_eq_frameBody, List.append_assoc]
            exact frameBody_append_getElem?_even u _ (by omega)
          have hq : w[2 * (4 * x.length + 2 + 2 * j) + 1]? = some true := by
            rw [hw_read3 _ (by omega), ← List.getElem?_eq_getElem (by omega), hq3]
          simp [M, csMachine, hq]
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, QueryMachine.runFrom_succ, hstep1]
        unfold QueryMachine.step QueryMachine.read
        have hq3 : w3[4 * x.length + 2 + 2 * j + 1]? = some (u[j]'(by omega)) := by
          change (frame (frame x ++ u) ++ _)[4 * x.length + 2 + 2 * j + 1]? = _
          rw [show 4 * x.length + 2 + 2 * j + 1 = 4 * x.length + 2 + (2 * j + 1) by omega,
            doubleFrame_append_u_drop, frame_eq_frameBody, List.append_assoc]
          exact frameBody_append_getElem?_odd u _ (by omega)
        have hq : w[2 * (4 * x.length + 2 + 2 * j + 1) + 1]? = some (u[j]'(by omega)) := by
          rw [hw_read3 _ (by omega), ← List.getElem?_eq_getElem (by omega), hq3]
        simp only [M, csMachine, hq, Option.getD_some, Nat.reduceEqDiff, ↓reduceIte]
        refine congrArg₂ (fun a b => CSState.mk 1 x.length a [] false 0 0 b 0 0 []) ?_ (by omega)
        have hlen_t : (u.take (min j capU)).length = min j capU := by
          simp [List.length_take]; omega
        rw [hlen_t]
        by_cases hjc : j < capU
        · have h1 : min j capU < capU := by omega
          have h2 : min j capU = j := by omega
          have h3 : min (j + 1) capU = j + 1 := by omega
          rw [ite_eq_left h1, h2, h3, List.take_succ_eq_append_getElem (by omega)]
        · have h1 : ¬ min j capU < capU := by omega
          have h2 : min j capU = capU := by omega
          have h3 : min (j + 1) capU = capU := by omega
          rw [ite_eq_right h1, h2, h3]
    have hph12_odd : ∀ j (hj : j < u.length),
        M.runFrom w s1 (2 * j + 1) =
          ⟨2, x.length, u.take (min j capU), [], false, 0, 0,
            4 * x.length + 2 + 2 * j, 0, 0, []⟩ := by
      intro j hj
      rw [QueryMachine.runFrom_succ, hph12 j (by omega)]
      unfold QueryMachine.step QueryMachine.read
      have hq3 : w3[4 * x.length + 2 + 2 * j]? = some true := by
        change (frame (frame x ++ u) ++ _)[4 * x.length + 2 + 2 * j]? = some true
        rw [doubleFrame_append_u_drop, frame_eq_frameBody, List.append_assoc]
        exact frameBody_append_getElem?_even u _ hj
      have hq : w[2 * (4 * x.length + 2 + 2 * j) + 1]? = some true := by
        rw [hw_read3 _ (by omega), ← List.getElem?_eq_getElem (by omega), hq3]
      simp [M, csMachine, hq]
    let s3 : CSState := ⟨3, x.length, uCap, [], false, 0, 0, idxOff, 0, 0, []⟩
    have hph12_end : M.runFrom w s1 (2 * u.length + 1) = s3 := by
      rw [QueryMachine.runFrom_succ, hph12 u.length le_rfl]
      unfold QueryMachine.step QueryMachine.read
      have hq3 : w3[4 * x.length + 2 + 2 * u.length]? = some false := by
        change (frame (frame x ++ u) ++ _)[4 * x.length + 2 + 2 * u.length]? = some false
        rw [doubleFrame_append_u_drop]; exact frame_append_getElem?_end u _
      have hq : w[2 * (4 * x.length + 2 + 2 * u.length) + 1]? = some false := by
        rw [hw_read3 _ (by omega), ← List.getElem?_eq_getElem (by omega), hq3]
      simp only [M, csMachine, hq, Nat.reduceEqDiff, ↓reduceIte, Option.some.injEq, reduceCtorEq]
      refine congrArg₂ (fun a b => CSState.mk 3 x.length a [] false 0 0 b 0 0 []) ?_
        (by dsimp [idxOff]; omega)
      dsimp only [uCap]
      by_cases huc : u.length ≤ capU
      · rw [Nat.min_eq_left huc, List.take_of_length_le le_rfl, List.take_of_length_le huc]
      · rw [Nat.min_eq_right (by omega)]
    have hph12_pre : ∀ i < 2 * u.length + 1, M.halted (M.runFrom w s1 i) = false := fun i hi => by
      by_cases hlt : i < 2 * u.length
      · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · rw [hph12 j (by omega)]; rfl
        · rw [hph12_odd j (by omega)]; rfl
      · have heq : i = 2 * u.length := by omega
        subst heq; rw [hph12 u.length le_rfl]; rfl
    have hph12_sz : ∀ i ≤ 2 * u.length + 1, PBound (M.runFrom w s1 i) := fun i hi => by
      by_cases hlt : i < 2 * u.length
      · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · rw [hph12 j (by omega)]
          apply hst_bd <;> dsimp only <;> first | simp [List.length_take] | omega
        · rw [hph12_odd j (by omega)]
          apply hst_bd <;> dsimp only <;> first | simp [List.length_take] | omega
      · by_cases heq : i = 2 * u.length
        · subst heq; rw [hph12 u.length le_rfl]
          apply hst_bd <;> dsimp only <;> first | simp [List.length_take] | omega
        · have heq2 : i = 2 * u.length + 1 := by omega
          subst heq2; rw [hph12_end]
          apply hst_bd <;> dsimp only [s3, uCap, idxOff] <;>
            first | exact List.length_take_le capU u | omega | simp
    -- Phase 3 & 4: scan `Nat.bits idx`
    have hph34 : ∀ j (hj : j ≤ ib.length),
        M.runFrom w s3 (2 * j) =
          ⟨3, x.length, uCap, ib.take (min j capI), false, 0, 0, idxOff + 2 * j, 0, 0, []⟩ := by
      intro j hj
      induction j with
      | zero => simp [s3]
      | succ j ih =>
        have hstep1 : M.runFrom w s3 (2 * j + 1) =
            ⟨4, x.length, uCap, ib.take (min j capI), false, 0, 0, idxOff + 2 * j, 0, 0, []⟩ := by
          rw [QueryMachine.runFrom_succ, ih (by omega)]
          unfold QueryMachine.step QueryMachine.read
          have hq3 : w3[idxOff + 2 * j]? = some true := by
            rw [auxLayout_idx_drop, frame_eq_frameBody, List.append_assoc]
            exact frameBody_append_getElem?_even ib _ (by omega)
          have hq : w[2 * (idxOff + 2 * j) + 1]? = some true := by
            rw [hw_read3 _ (by dsimp only [idxOff]; omega),
              ← List.getElem?_eq_getElem (by dsimp only [idxOff]; omega), hq3]
          simp [M, csMachine, hq]
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, QueryMachine.runFrom_succ, hstep1]
        unfold QueryMachine.step QueryMachine.read
        have hq3 : w3[idxOff + 2 * j + 1]? = some (ib[j]'(by omega)) := by
          rw [show idxOff + 2 * j + 1 = idxOff + (2 * j + 1) by omega,
            auxLayout_idx_drop, frame_eq_frameBody, List.append_assoc]
          exact frameBody_append_getElem?_odd ib _ (by omega)
        have hq : w[2 * (idxOff + 2 * j + 1) + 1]? = some (ib[j]'(by omega)) := by
          rw [hw_read3 _ (by dsimp only [idxOff]; omega),
            ← List.getElem?_eq_getElem (by dsimp only [idxOff]; omega), hq3]
        simp only [M, csMachine, hq, Option.getD_some, Nat.reduceEqDiff, ↓reduceIte]
        refine congrArg₂ (fun a b => CSState.mk 3 x.length uCap a false 0 0 b 0 0 []) ?_ (by omega)
        have hlen_t : (ib.take (min j capI)).length = min j capI := by
          simp [List.length_take]; omega
        rw [hlen_t]
        by_cases hjc : j < capI
        · have h1 : min j capI < capI := by omega
          have h2 : min j capI = j := by omega
          have h3 : min (j + 1) capI = j + 1 := by omega
          rw [ite_eq_left h1, h2, h3, List.take_succ_eq_append_getElem (by omega)]
        · have h1 : ¬ min j capI < capI := by omega
          have h2 : min j capI = capI := by omega
          have h3 : min (j + 1) capI = capI := by omega
          rw [ite_eq_right h1, h2, h3]
    have hph34_odd : ∀ j (hj : j < ib.length),
        M.runFrom w s3 (2 * j + 1) =
          ⟨4, x.length, uCap, ib.take (min j capI), false, 0, 0, idxOff + 2 * j, 0, 0, []⟩ := by
      intro j hj
      rw [QueryMachine.runFrom_succ, hph34 j (by omega)]
      unfold QueryMachine.step QueryMachine.read
      have hq3 : w3[idxOff + 2 * j]? = some true := by
        rw [auxLayout_idx_drop, frame_eq_frameBody, List.append_assoc]
        exact frameBody_append_getElem?_even ib _ hj
      have hq : w[2 * (idxOff + 2 * j) + 1]? = some true := by
        rw [hw_read3 _ (by dsimp only [idxOff]; omega),
          ← List.getElem?_eq_getElem (by dsimp only [idxOff]; omega), hq3]
      simp [M, csMachine, hq]
    let s5 : CSState := ⟨5, x.length, uCap, iCap, false, 0, 0, bitPos, 0, 0, []⟩
    have hph34_end : M.runFrom w s3 (2 * ib.length + 1) = s5 := by
      rw [QueryMachine.runFrom_succ, hph34 ib.length le_rfl]
      unfold QueryMachine.step QueryMachine.read
      have hq3 : w3[idxOff + 2 * ib.length]? = some false := by
        rw [auxLayout_idx_drop]; exact frame_append_getElem?_end ib [bit]
      have hq : w[2 * (idxOff + 2 * ib.length) + 1]? = some false := by
        rw [hw_read3 _ (by dsimp only [idxOff]; omega),
          ← List.getElem?_eq_getElem (by dsimp only [idxOff]; omega), hq3]
      simp only [M, csMachine, hq, Nat.reduceEqDiff, ↓reduceIte, Option.some.injEq, reduceCtorEq]
      refine congrArg₂ (fun a b => CSState.mk 5 x.length uCap a false 0 0 b 0 0 []) ?_ rfl
      dsimp only [iCap]
      by_cases hic : ib.length ≤ capI
      · rw [Nat.min_eq_left hic, List.take_of_length_le le_rfl, List.take_of_length_le hic]
      · rw [Nat.min_eq_right (by omega)]
    have hph34_pre : ∀ i < 2 * ib.length + 1, M.halted (M.runFrom w s3 i) = false := fun i hi => by
      by_cases hlt : i < 2 * ib.length
      · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · rw [hph34 j (by omega)]; rfl
        · rw [hph34_odd j (by omega)]; rfl
      · have heq : i = 2 * ib.length := by omega
        subst heq; rw [hph34 ib.length le_rfl]; rfl
    have hph34_sz : ∀ i ≤ 2 * ib.length + 1, PBound (M.runFrom w s3 i) := fun i hi => by
      by_cases hlt : i < 2 * ib.length
      · rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
        · rw [hph34 j (by omega)]
          apply hst_bd <;> dsimp only [uCap, idxOff] <;>
            first | exact List.length_take_le capU u | simp [List.length_take] | omega
        · rw [hph34_odd j (by omega)]
          apply hst_bd <;> dsimp only [uCap, idxOff] <;>
            first | exact List.length_take_le capU u | simp [List.length_take] | omega
      · by_cases heq : i = 2 * ib.length
        · subst heq; rw [hph34 ib.length le_rfl]
          apply hst_bd <;> dsimp only [uCap, idxOff] <;>
            first | exact List.length_take_le capU u | simp [List.length_take] | omega
        · have heq2 : i = 2 * ib.length + 1 := by omega
          subst heq2; rw [hph34_end]
          apply hst_bd <;> dsimp only [s5, uCap, iCap, bitPos, idxOff] <;>
            first | exact List.length_take_le capU u | exact List.length_take_le capI ib |
              omega | simp
    -- Phase 5: read `bit` (1 step)
    let s6 : CSState := ⟨6, x.length, uCap, iCap, bit, 0, τOff, 0, 0, 0, []⟩
    have hph5_end : M.runFrom w s5 1 = s6 := by
      rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
      unfold QueryMachine.step QueryMachine.read
      have hq3 : w3[bitPos]? = some bit := auxLayout_bit x u idx bit
      have hq : w[2 * bitPos + 1]? = some bit := by
        rw [hw_read3 bitPos (by dsimp only [bitPos, idxOff]; omega),
          ← List.getElem?_eq_getElem (by dsimp only [bitPos, idxOff]; omega), hq3]
      simp [M, csMachine, s5, s6, τOff, hq]
    have hph5_pre : ∀ i < 1, M.halted (M.runFrom w s5 i) = false := fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; rfl
    have hph5_sz : ∀ i ≤ 1, PBound (M.runFrom w s5 i) := fun i hi => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · rw [QueryMachine.runFrom_zero]
        apply hst_bd <;> dsimp only [s5, uCap, iCap, bitPos, idxOff] <;>
          first | exact List.length_take_le capU u | exact List.length_take_le capI ib |
            omega | simp
      · rw [hph5_end]
        apply hst_bd <;> dsimp only [s6, uCap, iCap, τOff, bitPos, idxOff] <;>
          first | exact List.length_take_le capU u | exact List.length_take_le capI ib |
            omega | simp
    -- Phases 6 & 7 via `cs_run_ph67`
    obtain ⟨t67, h67_halt, h67_pre, h67_fin, h67_sz⟩ :=
      cs_run_ph67 cU cI cS (sOff := sOff) (sLen := sLen) (outFn := outFn) x u idx bit τ w.length
        rfl PBound hst_bd
    let t1 := x.length + 1
    let t2 := 2 * u.length + 1
    let t3 := 2 * ib.length + 1
    let t4 := 1
    have h02 : M.runFrom w M.init (t1 + t2) = s3 := by
      rw [QueryMachine.runFrom_add M w M.init t1 t2, hph0_end, hph12_end]
    have h03 : M.runFrom w M.init ((t1 + t2) + t3) = s5 := by
      rw [QueryMachine.runFrom_add M w M.init (t1 + t2) t3, h02, hph34_end]
    have h04 : M.runFrom w M.init (((t1 + t2) + t3) + t4) = s6 := by
      rw [QueryMachine.runFrom_add M w M.init ((t1 + t2) + t3) t4, h03, hph5_end]
    refine ⟨(((t1 + t2) + t3) + t4) + t67, ?_, ?_, ?_, ?_⟩
    · change M.halted (M.runFrom w M.init ((((t1 + t2) + t3) + t4) + t67)) = true
      rw [QueryMachine.runFrom_add M w M.init (((t1 + t2) + t3) + t4) t67, h04]
      exact h67_halt
    · refine qmPre_add M w M.init (qmPre_add M w M.init (qmPre_add M w M.init
        (qmPre_add M w M.init hph0_pre ?_) ?_) ?_) ?_
      · rw [hph0_end]; exact hph12_pre
      · rw [h02]; exact hph34_pre
      · rw [h03]; exact hph5_pre
      · rw [h04]; exact h67_pre
    · rw [qmOutput_eq, qmEmitSlice_eq_nil_of_emit_nil M w M.init _ (fun _ _ => rfl),
        List.nil_append]
      change outFn (ctx, (τ.drop (sOff ctx)).take (min (sLen ctx) capS)) =
        M.finish (M.runFrom w M.init ((((t1 + t2) + t3) + t4) + t67))
      rw [QueryMachine.runFrom_add M w M.init (((t1 + t2) + t3) + t4) t67, h04, h67_fin]
    · refine qmBound_add M w M.init PBound (qmBound_add M w M.init PBound
        (qmBound_add M w M.init PBound (qmBound_add M w M.init PBound hph0_sz ?_) ?_) ?_) ?_
      · rw [hph0_end]; exact hph12_sz
      · rw [h02]; exact hph34_sz
      · rw [h03]; exact hph5_sz
      · rw [h04]; exact h67_sz
  classical
  choose time hhalt hpre hout hsz using htrace
  exact M.computableInLogSpace hQ hN hE hH hF time hhalt hpre hout
    ⟨2048 * (2 * (cU + cI + cS) + 16), hsz⟩

end CtxReadSlice

end Papers.arxiv_2512_09374
