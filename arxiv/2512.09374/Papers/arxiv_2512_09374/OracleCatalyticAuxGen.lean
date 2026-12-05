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

public import Papers.arxiv_2512_09374.OracleCatalyticStateGen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace `1way-inplaceFL` Command Extractors from Auxiliary Inputs

This module provides `auxParse`, `auxParse_encPair`, `auxReadFn`, `computableInLogSpace_auxReadFn`,
and `oneWayBlockOp_of_auxFn`: a generic `FL` command extractor parsing arbitrary `w : List Bool`
(and losslessly recovering `(x.length, u, idx, bit)` on valid encoded `aux` inputs) with an
automatic `O(log |w|)` output-length bound, plugging directly into `oneWayBlockOp_comp_logSpace`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
open Cslib.Complexity

section AuxReadFn

/-- Context parsed from `aux` for `1way-inplaceFL` command extraction. -/
abbrev AuxCtx : Type := (ℕ × List Bool) × (ℕ × Bool)

/-- Encoding of `AuxCtx`. -/
abbrev encAuxCtx : AuxCtx ↪ List Bool :=
  encPair (encPair encNat encBits) (encPair encNat encBool)

theorem encAuxCtx_apply (x : AuxCtx) :
    encAuxCtx x = encPair (encPair encNat encBits) (encPair encNat encBool) x := rfl

/-- Fuel-bounded scanner matching Phase 0 of `axMachine` on arbitrary `w : List Bool`. -/
@[expose] def scanAuxXFuel : ℕ → List Bool → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, w, pos, xLen =>
    match w[pos + 1]? with
    | some true => scanAuxXFuel fuel w (pos + 4) (xLen + 1)
    | some false => some (pos + 2, xLen)
    | none => none

/-- Fuel-bounded scanner matching Phases 1-2 / 3-4 of `axMachine` on arbitrary `w : List Bool`. -/
@[expose] def scanAuxFramedFuel : ℕ → List Bool → ℕ → ℕ → List Bool → Option (ℕ × List Bool)
  | 0, _, _, _, _ => none
  | fuel + 1, w, pos, cap, acc =>
    match w[pos]? with
    | some false => some (pos + 1, acc)
    | some true =>
      match w[pos + 1]? with
      | some b =>
        scanAuxFramedFuel fuel w (pos + 2) cap (if acc.length < cap then acc ++ [b] else acc)
      | none => none
    | none => none

/-- Total parser on arbitrary `w : List Bool` extracting `AuxCtx` with `u` and `idx` capped. -/
@[expose] def auxParse (cU cI : ℕ) (w : List Bool) : Option AuxCtx :=
  match scanAuxXFuel (w.length + 1) w 0 0 with
  | none => none
  | some (p1, xLen) =>
    let capU := cU * (Nat.size xLen + 1)
    let capI := cI * (Nat.size xLen + 1)
    match scanAuxFramedFuel (w.length + 1) w p1 capU [] with
    | none => none
    | some (p2, uCap) =>
      match scanAuxFramedFuel (w.length + 1) w p2 capI [] with
      | none => none
      | some (p3, iCap) =>
        match w[p3]? with
        | none => none
        | some bit => some ((xLen, uCap), (decFixed iCap, bit))

/-- Total command extractor built from `auxParse` and `outFn` (returning `encBlockCmd .nop` =
`[false]` on malformed inputs). -/
@[expose] def auxReadFn (cU cI : ℕ) (outFn : AuxCtx → List Bool) (w : List Bool) : List Bool :=
  (auxParse cU cI w).elim [false] outFn

theorem auxReadFn_eq (cU cI : ℕ) (outFn : AuxCtx → List Bool) (w : List Bool) :
    auxReadFn cU cI outFn w = (auxParse cU cI w).elim [false] outFn := rfl

private theorem scanAuxXFuel_xLen_le (fuel : ℕ) (w : List Bool) (pos xLen p1 x1 : ℕ)
    (h : scanAuxXFuel fuel w pos xLen = some (p1, x1)) :
    x1 ≤ xLen + (w.length - pos) := by
  induction fuel generalizing pos xLen with
  | zero => cases h
  | succ fuel ih =>
    unfold scanAuxXFuel at h
    cases hget : w[pos + 1]? with
    | none => rw [hget] at h; cases h
    | some b =>
      rw [hget] at h
      have hlt : pos + 1 < w.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
      cases b with
      | false => cases h; omega
      | true =>
        have hsub := ih (pos + 4) (xLen + 1) h
        omega

private theorem scanAuxFramedFuel_acc_len (fuel : ℕ) (w : List Bool) (pos cap : ℕ)
    (acc : List Bool) (hacc : acc.length ≤ cap) (p1 : ℕ) (res : List Bool)
    (h : scanAuxFramedFuel fuel w pos cap acc = some (p1, res)) :
    res.length ≤ cap := by
  induction fuel generalizing pos acc with
  | zero => cases h
  | succ fuel ih =>
    unfold scanAuxFramedFuel at h
    cases h1 : w[pos]? with
    | none => rw [h1] at h; cases h
    | some b1 =>
      rw [h1] at h
      cases b1 with
      | false => cases h; exact hacc
      | true =>
        cases h2 : w[pos + 1]? with
        | none => rw [h2] at h; cases h
        | some b2 =>
          rw [h2] at h
          have hlen' : (if acc.length < cap then acc ++ [b2] else acc).length ≤ cap := by
            by_cases hlt : acc.length < cap
            · simp [hlt]
            · simp [hlt, hacc]
          exact ih (pos + 2) _ hlen' h

private theorem scanAuxXFuel_prefix (x u suf : List Bool) :
    scanAuxXFuel ((frame (frame x ++ u) ++ suf).length + 1) (frame (frame x ++ u) ++ suf) 0 0 =
      some (4 * x.length + 2, x.length) := by
  set w := frame (frame x ++ u) ++ suf
  have hw_ge : x.length ≤ w.length := by
    simp only [w, List.length_append, length_frame]; omega
  have hrec : ∀ rem fuel (hrem : rem ≤ x.length) (hf : rem < fuel),
      scanAuxXFuel fuel w (4 * (x.length - rem)) (x.length - rem) =
        some (4 * x.length + 2, x.length) := by
    intro rem
    induction rem with
    | zero =>
      intro fuel _ hf
      cases fuel with
      | zero => omega
      | succ fuel =>
        rw [Nat.sub_zero]; unfold scanAuxXFuel
        have hq : w[4 * x.length + 1]? = some false := doubleFrame_append_x_end x u suf
        rw [hq]
    | succ rem ih =>
      intro fuel hrem hf
      cases fuel with
      | zero => omega
      | succ fuel =>
        unfold scanAuxXFuel
        have hk : x.length - (rem + 1) < x.length := by omega
        have hq : w[4 * (x.length - (rem + 1)) + 1]? = some true :=
          doubleFrame_append_x_tag x u suf hk
        rw [hq]
        have h1 : 4 * (x.length - (rem + 1)) + 4 = 4 * (x.length - rem) := by omega
        have h2 : x.length - (rem + 1) + 1 = x.length - rem := by omega
        rw [h1, h2]
        exact ih fuel (by omega) (by omega)
  simpa using hrec x.length (w.length + 1) le_rfl (by omega)

private theorem scanAuxFramedFuel_prefix (w l suf : List Bool) (base cap fuel : ℕ)
    (hdrop : ∀ j, w[base + j]? = (frame l ++ suf)[j]?) (hf : l.length < fuel) :
    scanAuxFramedFuel fuel w base cap [] = some (base + 2 * l.length + 1, l.take cap) := by
  have hrec : ∀ rem f (hrem : rem ≤ l.length) (hff : rem < f),
      let j := l.length - rem
      scanAuxFramedFuel f w (base + 2 * j) cap (l.take (min j cap)) =
        some (base + 2 * l.length + 1, l.take cap) := by
    intro rem
    induction rem with
    | zero =>
      intro f _ hff
      cases f with
      | zero => omega
      | succ f =>
        dsimp only; rw [Nat.sub_zero]; unfold scanAuxFramedFuel
        have hq : w[base + 2 * l.length]? = some false := by
          rw [hdrop, frame_append_getElem?_end]
        rw [hq]
        refine congrArg (fun a => some (base + 2 * l.length + 1, a)) ?_
        by_cases hlc : l.length ≤ cap
        · rw [Nat.min_eq_left hlc, List.take_of_length_le le_rfl, List.take_of_length_le hlc]
        · rw [Nat.min_eq_right (by omega)]
    | succ rem ih =>
      intro f hrem hff
      cases f with
      | zero => omega
      | succ f =>
        dsimp only; unfold scanAuxFramedFuel
        set j := l.length - (rem + 1)
        have hj : j < l.length := by omega
        have hq1 : w[base + 2 * j]? = some true := by
          rw [hdrop, frame_eq_frameBody, List.append_assoc]
          exact frameBody_append_getElem?_even l _ hj
        have hq2 : w[base + 2 * j + 1]? = some (l[j]'hj) := by
          rw [show base + 2 * j + 1 = base + (2 * j + 1) by omega, hdrop, frame_eq_frameBody,
            List.append_assoc]
          exact frameBody_append_getElem?_odd l _ hj
        rw [hq1, hq2]; dsimp only
        have hpos : base + 2 * j + 2 = base + 2 * (l.length - rem) := by omega
        have hacc : (if (l.take (min j cap)).length < cap then l.take (min j cap) ++ [l[j]'hj]
            else l.take (min j cap)) = l.take (min (l.length - rem) cap) := by
          have hlen : (l.take (min j cap)).length = min j cap := by simp [List.length_take]; omega
          rw [hlen]
          have hj1 : l.length - rem = j + 1 := by omega
          rw [hj1]
          by_cases hjc : j < cap
          · have h1 : min j cap < cap := by omega
            have h2 : min j cap = j := by omega
            have h3 : min (j + 1) cap = j + 1 := by omega
            rw [ite_eq_left h1, h2, h3, List.take_succ_eq_append_getElem hj]
          · have h1 : ¬ min j cap < cap := by omega
            have h2 : min j cap = cap := by omega
            have h3 : min (j + 1) cap = cap := by omega
            rw [ite_eq_right h1, h2, h3]
        rw [hpos, hacc]
        exact ih f (by omega) (by omega)
  simpa using hrec l.length fuel le_rfl hf

/-- Exact lossless recovery on valid encoded `aux` inputs whenever `|u| ≤ capU` and
`|(Nat.bits idx)| ≤ capI`. -/
theorem auxParse_encPair (cU cI : ℕ) (x u : List Bool) (idx : ℕ) (bit : Bool) :
    auxParse cU cI (encPair (encPair encBits encBits) (encPair encNat encBool)
      ((x, u), (idx, bit))) =
      some ((x.length, u.take (cU * (Nat.size x.length + 1))),
        (decFixed ((Nat.bits idx).take (cI * (Nat.size x.length + 1))), bit)) := by
  set w := encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, bit))
  have hw_eq : w = frame (frame x ++ u) ++ (frame (Nat.bits idx) ++ [bit]) := rfl
  have hw_len : w.length = 4 * x.length + 2 * u.length + 3 + 2 * (Nat.bits idx).length + 2 :=
    length_auxLayout x u idx bit
  unfold auxParse
  have h1 : scanAuxXFuel (w.length + 1) w 0 0 = some (4 * x.length + 2, x.length) := by
    rw [hw_eq]; exact scanAuxXFuel_prefix x u (frame (Nat.bits idx) ++ [bit])
  rw [h1]; dsimp only
  have h2 : scanAuxFramedFuel (w.length + 1) w (4 * x.length + 2)
      (cU * (Nat.size x.length + 1)) [] =
      some (4 * x.length + 2 * u.length + 3, u.take (cU * (Nat.size x.length + 1))) := by
    have := scanAuxFramedFuel_prefix w u (frame (Nat.bits idx) ++ [bit]) (4 * x.length + 2)
      (cU * (Nat.size x.length + 1)) (w.length + 1)
      (fun j => by rw [hw_eq]; exact doubleFrame_append_u_drop x u _ j) (by omega)
    simpa [show 4 * x.length + 2 + 2 * u.length + 1 = 4 * x.length + 2 * u.length + 3 by omega]
      using this
  rw [h2]; dsimp only
  have h3 : scanAuxFramedFuel (w.length + 1) w (4 * x.length + 2 * u.length + 3)
      (cI * (Nat.size x.length + 1)) [] =
      some (4 * x.length + 2 * u.length + 3 + 2 * (Nat.bits idx).length + 1,
        (Nat.bits idx).take (cI * (Nat.size x.length + 1))) :=
    scanAuxFramedFuel_prefix w (Nat.bits idx) [bit] (4 * x.length + 2 * u.length + 3)
      (cI * (Nat.size x.length + 1)) (w.length + 1) (auxLayout_idx_drop x u idx bit) (by omega)
  rw [h3]; dsimp only
  rw [auxLayout_bit x u idx bit]

/-- Internal state of the `QueryMachine` realizing `auxReadFn` on arbitrary `w : List Bool`. -/
private structure AXState where
  ph : ℕ
  xLen : ℕ
  uCap : List Bool
  iCap : List Bool
  bit : Bool
  valid : Bool
  pos : ℕ

private enc_structure encAXState : AXState where
  ph : encNat, xLen : encNat, uCap : encBits, iCap : encBits, bit : encBool,
  valid : encBool, pos : encNat

private def axMachine (cU cI : ℕ) (outFn : AuxCtx → List Bool) : QueryMachine AXState where
  init := ⟨0, 0, [], [], false, false, 0⟩
  query s :=
    if s.ph = 0 then s.pos + 1
    else if s.ph = 1 then s.pos
    else if s.ph = 2 then s.pos + 1
    else if s.ph = 3 then s.pos
    else if s.ph = 4 then s.pos + 1
    else if s.ph = 5 then s.pos
    else 0
  halted s := decide (s.ph = 6)
  emit _ := []
  finish s := if s.valid then outFn ((s.xLen, s.uCap), (decFixed s.iCap, s.bit)) else [false]
  next p :=
    let s := p.1
    let ob := p.2
    if s.ph = 0 then
      if ob.isSome then
        if ob.getD false then { s with xLen := s.xLen + 1, pos := s.pos + 4 }
        else { s with ph := 1, pos := s.pos + 2 }
      else { s with ph := 6, valid := false }
    else if s.ph = 1 then
      if ob.isSome then
        if ob.getD false then { s with ph := 2 }
        else { s with ph := 3, pos := s.pos + 1 }
      else { s with ph := 6, valid := false }
    else if s.ph = 2 then
      if ob.isSome then
        let cap := cU * (Nat.size s.xLen + 1)
        let u' := if s.uCap.length < cap then s.uCap ++ [ob.getD false] else s.uCap
        { s with ph := 1, uCap := u', pos := s.pos + 2 }
      else { s with ph := 6, valid := false }
    else if s.ph = 3 then
      if ob.isSome then
        if ob.getD false then { s with ph := 4 }
        else { s with ph := 5, pos := s.pos + 1 }
      else { s with ph := 6, valid := false }
    else if s.ph = 4 then
      if ob.isSome then
        let cap := cI * (Nat.size s.xLen + 1)
        let i' := if s.iCap.length < cap then s.iCap ++ [ob.getD false] else s.iCap
        { s with ph := 3, iCap := i', pos := s.pos + 2 }
      else { s with ph := 6, valid := false }
    else if s.ph = 5 then
      if ob.isSome then { s with ph := 6, bit := ob.getD false, valid := true }
      else { s with ph := 6, valid := false }
    else s

private theorem encAXState_length_le (s : AXState) :
    (encAXState s).length ≤
      256 * ((encNat s.ph).length + (encNat s.xLen).length + s.uCap.length + s.iCap.length +
        (encNat s.pos).length + 3) := by
  change (encPair encNat (encPair encNat (encPair encBits (encPair encBits
    (encPair encBool (encPair encBool encNat)))))
    (s.ph, s.xLen, s.uCap, s.iCap, s.bit, s.valid, s.pos)).length ≤ _
  simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
  omega

private theorem ax_hquery {cU cI : ℕ} {outFn : AuxCtx → List Bool} :
    ComputableInSpace (axMachine cU cI outFn).query encAXState encNat
      (fun s => (encAXState s).length) := by
  have hs := budget_id (enc := encAXState) (.refl _)
  have hph := encAXState_ph_budget hs
  have hpos := encAXState_pos_budget hs
  have hpos1 := budget_natSucc hpos
  refine (budget_ite (budget_natEq hph (budget_const 0)) hpos1
    (budget_ite (budget_natEq hph (budget_const 1)) hpos
    (budget_ite (budget_natEq hph (budget_const 2)) hpos1
    (budget_ite (budget_natEq hph (budget_const 3)) hpos
    (budget_ite (budget_natEq hph (budget_const 4)) hpos1
    (budget_ite (budget_natEq hph (budget_const 5)) hpos (budget_const 0))))))).of_enc_eq
      fun s => by simp [axMachine]

private theorem ax_hnext {cU cI : ℕ} {outFn : AuxCtx → List Bool} :
    ComputableInSpace (axMachine cU cI outFn).next (QueryMachine.encStateRead encAXState) encAXState
      (fun p => (QueryMachine.encStateRead encAXState p).length) := by
  have hs := fst encAXState (encOption encBool)
  have hob := snd encAXState (encOption encBool)
  have hph := encAXState_ph_budget hs
  have hx := encAXState_xLen_budget hs
  have hu := encAXState_uCap_budget hs
  have hi := encAXState_iCap_budget hs
  have hbit := encAXState_bit_budget hs
  have hval := encAXState_valid_budget hs
  have hpos := encAXState_pos_budget hs
  have hob_some := budget_optionIsSome hob
  have hob_val := budget_optionGetD false hob
  have hsz1 := budget_natSucc (budget_natSize hx)
  have hfail := encAXState_mk_budget (budget_const 6) hx hu hi hbit (budget_const false) hpos
  have hb0 := budget_ite hob_some
    (budget_ite hob_val
      (encAXState_mk_budget hph (budget_natSucc hx) hu hi hbit hval
        (budget_natAdd hpos (budget_const 4)))
      (encAXState_mk_budget (budget_const 1) hx hu hi hbit hval
        (budget_natAdd hpos (budget_const 2))))
    hfail
  have hb1 := budget_ite hob_some
    (budget_ite hob_val
      (encAXState_mk_budget (budget_const 2) hx hu hi hbit hval hpos)
      (encAXState_mk_budget (budget_const 3) hx hu hi hbit hval (budget_natSucc hpos)))
    hfail
  have hu' := budget_ite
    (budget_natLt (budget_bitsLength hu) (budget_natMul (budget_const cU) hsz1))
    (budget_bitsSnoc hu hob_val) hu
  have hb2 := budget_ite hob_some
    (encAXState_mk_budget (budget_const 1) hx hu' hi hbit hval
      (budget_natAdd hpos (budget_const 2)))
    hfail
  have hb3 := budget_ite hob_some
    (budget_ite hob_val
      (encAXState_mk_budget (budget_const 4) hx hu hi hbit hval hpos)
      (encAXState_mk_budget (budget_const 5) hx hu hi hbit hval (budget_natSucc hpos)))
    hfail
  have hi' := budget_ite
    (budget_natLt (budget_bitsLength hi) (budget_natMul (budget_const cI) hsz1))
    (budget_bitsSnoc hi hob_val) hi
  have hb4 := budget_ite hob_some
    (encAXState_mk_budget (budget_const 3) hx hu hi' hbit hval
      (budget_natAdd hpos (budget_const 2)))
    hfail
  have hb5 := budget_ite hob_some
    (encAXState_mk_budget (budget_const 6) hx hu hi hob_val (budget_const true) hpos)
    hfail
  refine (budget_ite (budget_natEq hph (budget_const 0)) hb0
    (budget_ite (budget_natEq hph (budget_const 1)) hb1
    (budget_ite (budget_natEq hph (budget_const 2)) hb2
    (budget_ite (budget_natEq hph (budget_const 3)) hb3
    (budget_ite (budget_natEq hph (budget_const 4)) hb4
    (budget_ite (budget_natEq hph (budget_const 5)) hb5 hs)))))).of_enc_eq fun p => by
    refine congrArg encAXState ?_
    rcases p with ⟨s, ob⟩
    simp only [axMachine, decide_eq_true_eq]

private theorem ax_hfinish {cU cI : ℕ} {outFn : AuxCtx → List Bool}
    (hout : ComputableInSpace outFn encAuxCtx encBits fun c => (encAuxCtx c).length) :
    ComputableInSpace (axMachine cU cI outFn).finish encAXState encBits
      (fun s => (encAXState s).length) := by
  have hs := budget_id (enc := encAXState) (.refl _)
  have hctx : ComputableInSpace
      (fun s : AXState => ((s.xLen, s.uCap), (decFixed s.iCap, s.bit)))
      encAXState encAuxCtx (fun s => (encAXState s).length) :=
    budget_prod (budget_prod (encAXState_xLen_budget hs) (encAXState_uCap_budget hs))
      (budget_prod (budget_decFixed (encAXState_iCap_budget hs)) (encAXState_bit_budget hs))
  exact (budget_ite (encAXState_valid_budget hs) (budget_comp_linear hout hctx)
    (budget_const [false])).of_enc_eq fun _ => rfl

/-- Phase 0 trace matching `scanAuxXFuel` on arbitrary `w : List Bool`. -/
private theorem ax_run_ph0 (cU cI : ℕ) (outFn : AuxCtx → List Bool) (w : List Bool)
    (PBound : AXState → Prop)
    (hst_bd : ∀ s : AXState, s.ph ≤ 6 → s.xLen ≤ w.length →
      s.uCap.length ≤ cU * (Nat.size s.xLen + 1) →
      s.iCap.length ≤ cI * (Nat.size s.xLen + 1) → s.pos ≤ w.length + 3 → PBound s)
    (fuel pos xLen : ℕ) (hf : w.length - pos < fuel) (hpos : pos ≤ w.length + 2)
    (hx : xLen + (w.length - pos) ≤ w.length) :
    let M := axMachine cU cI outFn
    let s0 : AXState := ⟨0, xLen, [], [], false, false, pos⟩
    match scanAuxXFuel fuel w pos xLen with
    | none =>
      ∃ t : ℕ, M.halted (M.runFrom w s0 t) = true ∧ (M.runFrom w s0 t).valid = false ∧
        (∀ i < t, M.halted (M.runFrom w s0 i) = false) ∧ (∀ i ≤ t, PBound (M.runFrom w s0 i))
    | some (p1, x1) =>
      p1 ≤ w.length + 2 ∧ x1 ≤ w.length ∧
      ∃ t : ℕ, M.runFrom w s0 t = ⟨1, x1, [], [], false, false, p1⟩ ∧
        (∀ i < t, M.halted (M.runFrom w s0 i) = false) ∧ (∀ i ≤ t, PBound (M.runFrom w s0 i)) := by
  intro M
  induction fuel generalizing pos xLen with
  | zero => omega
  | succ fuel ih =>
    dsimp only
    let s0 : AXState := ⟨0, xLen, [], [], false, false, pos⟩
    have hs0_bd : PBound s0 := by apply hst_bd <;> dsimp only [s0] <;> first | omega | simp
    unfold scanAuxXFuel
    cases hget : w[pos + 1]? with
    | none =>
      have h1 : M.runFrom w s0 1 = ⟨6, xLen, [], [], false, false, pos⟩ := by
        rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
        unfold QueryMachine.step QueryMachine.read
        simp [M, axMachine, s0, hget]
      refine ⟨1, by rw [h1]; rfl, by rw [h1], fun i hi => by
        have : i = 0 := by omega
        subst this; rfl, fun i hi => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact hs0_bd
      · rw [h1]; apply hst_bd <;> dsimp only <;> first | omega | simp
    | some b =>
      have hlt : pos + 1 < w.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
      cases b with
      | false =>
        have h1 : M.runFrom w s0 1 = ⟨1, xLen, [], [], false, false, pos + 2⟩ := by
          rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
          unfold QueryMachine.step QueryMachine.read
          simp [M, axMachine, s0, hget]
        refine ⟨by omega, by omega, 1, h1, fun i hi => by
          have : i = 0 := by omega
          subst this; rfl, fun i hi => ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · exact hs0_bd
        · rw [h1]; apply hst_bd <;> dsimp only <;> first | omega | simp
      | true =>
        have h1 : M.runFrom w s0 1 = ⟨0, xLen + 1, [], [], false, false, pos + 4⟩ := by
          rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
          unfold QueryMachine.step QueryMachine.read
          simp [M, axMachine, s0, hget]
        have hsub := ih (pos + 4) (xLen + 1) (by omega) (by omega) (by omega)
        dsimp only at hsub
        cases hres : scanAuxXFuel fuel w (pos + 4) (xLen + 1) with
        | none =>
          rw [hres] at hsub
          obtain ⟨t, hh, hv, hpre, hsz⟩ := hsub
          refine ⟨1 + t, ?_, ?_, ?_, ?_⟩
          · rw [QueryMachine.runFrom_add M w s0 1 t, h1]; exact hh
          · rw [QueryMachine.runFrom_add M w s0 1 t, h1]; exact hv
          · refine qmPre_add M w s0 (fun i hi => by
              have : i = 0 := by omega
              subst this; rfl) (by rw [h1]; exact hpre)
          · refine qmBound_add M w s0 PBound (fun i hi => ?_) (by rw [h1]; exact hsz)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
            · exact hs0_bd
            · rw [h1]; apply hst_bd <;> dsimp only <;> first | omega | simp
        | some px =>
          rw [hres] at hsub
          obtain ⟨hp1, hx1, t, heq, hpre, hsz⟩ := hsub
          refine ⟨hp1, hx1, 1 + t, ?_, ?_, ?_⟩
          · rw [QueryMachine.runFrom_add M w s0 1 t, h1]; exact heq
          · refine qmPre_add M w s0 (fun i hi => by
              have : i = 0 := by omega
              subst this; rfl) (by rw [h1]; exact hpre)
          · refine qmBound_add M w s0 PBound (fun i hi => ?_) (by rw [h1]; exact hsz)
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
            · exact hs0_bd
            · rw [h1]; apply hst_bd <;> dsimp only <;> first | omega | simp

/-- Phases 1-2 trace matching `scanAuxFramedFuel` for `uCap`. -/
private theorem ax_run_ph12 (cU cI : ℕ) (outFn : AuxCtx → List Bool) (w : List Bool)
    (PBound : AXState → Prop)
    (hst_bd : ∀ s : AXState, s.ph ≤ 6 → s.xLen ≤ w.length →
      s.uCap.length ≤ cU * (Nat.size s.xLen + 1) →
      s.iCap.length ≤ cI * (Nat.size s.xLen + 1) → s.pos ≤ w.length + 3 → PBound s)
    (xLen : ℕ) (hx : xLen ≤ w.length) (fuel pos : ℕ) (hf : w.length - pos < fuel)
    (hpos : pos ≤ w.length + 2) (acc : List Bool) (hacc : acc.length ≤ cU * (Nat.size xLen + 1)) :
    let M := axMachine cU cI outFn
    let s0 : AXState := ⟨1, xLen, acc, [], false, false, pos⟩
    match scanAuxFramedFuel fuel w pos (cU * (Nat.size xLen + 1)) acc with
    | none =>
      ∃ t : ℕ, M.halted (M.runFrom w s0 t) = true ∧ (M.runFrom w s0 t).valid = false ∧
        (∀ i < t, M.halted (M.runFrom w s0 i) = false) ∧ (∀ i ≤ t, PBound (M.runFrom w s0 i))
    | some (p2, uCap) =>
      p2 ≤ w.length + 2 ∧ uCap.length ≤ cU * (Nat.size xLen + 1) ∧
      ∃ t : ℕ, M.runFrom w s0 t = ⟨3, xLen, uCap, [], false, false, p2⟩ ∧
        (∀ i < t, M.halted (M.runFrom w s0 i) = false) ∧ (∀ i ≤ t, PBound (M.runFrom w s0 i)) := by
  intro M
  induction fuel generalizing pos acc with
  | zero => omega
  | succ fuel ih =>
    dsimp only
    let s0 : AXState := ⟨1, xLen, acc, [], false, false, pos⟩
    have hs0_bd : PBound s0 := by apply hst_bd <;> dsimp only [s0] <;> first | omega | simp
    unfold scanAuxFramedFuel
    cases h1 : w[pos]? with
    | none =>
      have hs1 : M.runFrom w s0 1 = ⟨6, xLen, acc, [], false, false, pos⟩ := by
        rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
        unfold QueryMachine.step QueryMachine.read
        simp [M, axMachine, s0, h1]
      refine ⟨1, by rw [hs1]; rfl, by rw [hs1], fun i hi => by
        have : i = 0 := by omega
        subst this; rfl, fun i hi => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact hs0_bd
      · rw [hs1]; apply hst_bd <;> dsimp only <;> first | omega | simp
    | some b1 =>
      have hlt : pos < w.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
      cases b1 with
      | false =>
        have hs1 : M.runFrom w s0 1 = ⟨3, xLen, acc, [], false, false, pos + 1⟩ := by
          rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
          unfold QueryMachine.step QueryMachine.read
          simp [M, axMachine, s0, h1]
        refine ⟨by omega, hacc, 1, hs1, fun i hi => by
          have : i = 0 := by omega
          subst this; rfl, fun i hi => ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · exact hs0_bd
        · rw [hs1]; apply hst_bd <;> dsimp only <;> first | omega | simp
      | true =>
        have hs1 : M.runFrom w s0 1 = ⟨2, xLen, acc, [], false, false, pos⟩ := by
          rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
          unfold QueryMachine.step QueryMachine.read
          simp [M, axMachine, s0, h1]
        have hs1_bd : PBound (M.runFrom w s0 1) := by
          rw [hs1]; apply hst_bd <;> dsimp only <;> first | omega | simp
        cases h2 : w[pos + 1]? with
        | none =>
          have hs2 : M.runFrom w s0 2 = ⟨6, xLen, acc, [], false, false, pos⟩ := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, QueryMachine.runFrom_succ, hs1]
            unfold QueryMachine.step QueryMachine.read
            simp [M, axMachine, h2]
          refine ⟨2, by rw [hs2]; rfl, by rw [hs2], fun i hi => ?_, fun i hi => ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
            · have : i = 0 := by omega
              subst this; rfl
            · rw [hs1]; rfl
          · rcases Nat.le_succ_iff.mp hi with hi1 | rfl
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl
              · exact hs0_bd
              · exact hs1_bd
            · rw [hs2]; apply hst_bd <;> dsimp only <;> first | omega | simp
        | some b2 =>
          dsimp only
          let acc' := if acc.length < cU * (Nat.size xLen + 1) then acc ++ [b2] else acc
          have hacc' : acc'.length ≤ cU * (Nat.size xLen + 1) := by
            by_cases hlt : acc.length < cU * (Nat.size xLen + 1)
            · simp [acc', hlt]
            · simp [acc', hlt, hacc]
          have hs2 : M.runFrom w s0 2 = ⟨1, xLen, acc', [], false, false, pos + 2⟩ := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, QueryMachine.runFrom_succ, hs1]
            unfold QueryMachine.step QueryMachine.read
            simp [M, axMachine, h2, acc']
          have hpre2 : ∀ i < 2, M.halted (M.runFrom w s0 i) = false := fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
            · have : i = 0 := by omega
              subst this; rfl
            · rw [hs1]; rfl
          have hsz2 : ∀ i ≤ 2, PBound (M.runFrom w s0 i) := fun i hi => by
            rcases Nat.le_succ_iff.mp hi with hi1 | rfl
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl
              · exact hs0_bd
              · exact hs1_bd
            · rw [hs2]; apply hst_bd <;> dsimp only <;> first | omega | simp
          have hsub := ih (pos + 2) (by omega) (by omega) acc' hacc'
          dsimp only at hsub
          cases hres : scanAuxFramedFuel fuel w (pos + 2) (cU * (Nat.size xLen + 1)) acc' with
          | none =>
            rw [hres] at hsub
            obtain ⟨t, hh, hv, hpre, hsz⟩ := hsub
            refine ⟨2 + t, ?_, ?_, ?_, ?_⟩
            · rw [QueryMachine.runFrom_add M w s0 2 t, hs2]; exact hh
            · rw [QueryMachine.runFrom_add M w s0 2 t, hs2]; exact hv
            · exact qmPre_add M w s0 hpre2 (by rw [hs2]; exact hpre)
            · exact qmBound_add M w s0 PBound hsz2 (by rw [hs2]; exact hsz)
          | some pu =>
            rw [hres] at hsub
            obtain ⟨hp2, hu2, t, heq, hpre, hsz⟩ := hsub
            refine ⟨hp2, hu2, 2 + t, ?_, ?_, ?_⟩
            · rw [QueryMachine.runFrom_add M w s0 2 t, hs2]; exact heq
            · exact qmPre_add M w s0 hpre2 (by rw [hs2]; exact hpre)
            · exact qmBound_add M w s0 PBound hsz2 (by rw [hs2]; exact hsz)

/-- Phases 3-4 trace matching `scanAuxFramedFuel` for `iCap`. -/
private theorem ax_run_ph34 (cU cI : ℕ) (outFn : AuxCtx → List Bool) (w : List Bool)
    (PBound : AXState → Prop)
    (hst_bd : ∀ s : AXState, s.ph ≤ 6 → s.xLen ≤ w.length →
      s.uCap.length ≤ cU * (Nat.size s.xLen + 1) →
      s.iCap.length ≤ cI * (Nat.size s.xLen + 1) → s.pos ≤ w.length + 3 → PBound s)
    (xLen : ℕ) (hx : xLen ≤ w.length) (uCap : List Bool)
    (hu : uCap.length ≤ cU * (Nat.size xLen + 1)) (fuel pos : ℕ) (hf : w.length - pos < fuel)
    (hpos : pos ≤ w.length + 2) (acc : List Bool) (hacc : acc.length ≤ cI * (Nat.size xLen + 1)) :
    let M := axMachine cU cI outFn
    let s0 : AXState := ⟨3, xLen, uCap, acc, false, false, pos⟩
    match scanAuxFramedFuel fuel w pos (cI * (Nat.size xLen + 1)) acc with
    | none =>
      ∃ t : ℕ, M.halted (M.runFrom w s0 t) = true ∧ (M.runFrom w s0 t).valid = false ∧
        (∀ i < t, M.halted (M.runFrom w s0 i) = false) ∧ (∀ i ≤ t, PBound (M.runFrom w s0 i))
    | some (p3, iCap) =>
      p3 ≤ w.length + 2 ∧ iCap.length ≤ cI * (Nat.size xLen + 1) ∧
      ∃ t : ℕ, M.runFrom w s0 t = ⟨5, xLen, uCap, iCap, false, false, p3⟩ ∧
        (∀ i < t, M.halted (M.runFrom w s0 i) = false) ∧ (∀ i ≤ t, PBound (M.runFrom w s0 i)) := by
  intro M
  induction fuel generalizing pos acc with
  | zero => omega
  | succ fuel ih =>
    dsimp only
    let s0 : AXState := ⟨3, xLen, uCap, acc, false, false, pos⟩
    have hs0_bd : PBound s0 := by apply hst_bd <;> dsimp only [s0] <;> omega
    unfold scanAuxFramedFuel
    cases h1 : w[pos]? with
    | none =>
      have hs1 : M.runFrom w s0 1 = ⟨6, xLen, uCap, acc, false, false, pos⟩ := by
        rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
        unfold QueryMachine.step QueryMachine.read
        simp [M, axMachine, s0, h1]
      refine ⟨1, by rw [hs1]; rfl, by rw [hs1], fun i hi => by
        have : i = 0 := by omega
        subst this; rfl, fun i hi => ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · exact hs0_bd
      · rw [hs1]; apply hst_bd <;> dsimp only <;> omega
    | some b1 =>
      have hlt : pos < w.length := by
        by_contra hge; rw [List.getElem?_eq_none (by omega)] at h1; cases h1
      cases b1 with
      | false =>
        have hs1 : M.runFrom w s0 1 = ⟨5, xLen, uCap, acc, false, false, pos + 1⟩ := by
          rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
          unfold QueryMachine.step QueryMachine.read
          simp [M, axMachine, s0, h1]
        refine ⟨by omega, hacc, 1, hs1, fun i hi => by
          have : i = 0 := by omega
          subst this; rfl, fun i hi => ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
        · exact hs0_bd
        · rw [hs1]; apply hst_bd <;> dsimp only <;> omega
      | true =>
        have hs1 : M.runFrom w s0 1 = ⟨4, xLen, uCap, acc, false, false, pos⟩ := by
          rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
          unfold QueryMachine.step QueryMachine.read
          simp [M, axMachine, s0, h1]
        have hs1_bd : PBound (M.runFrom w s0 1) := by
          rw [hs1]; apply hst_bd <;> dsimp only <;> omega
        cases h2 : w[pos + 1]? with
        | none =>
          have hs2 : M.runFrom w s0 2 = ⟨6, xLen, uCap, acc, false, false, pos⟩ := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, QueryMachine.runFrom_succ, hs1]
            unfold QueryMachine.step QueryMachine.read
            simp [M, axMachine, h2]
          refine ⟨2, by rw [hs2]; rfl, by rw [hs2], fun i hi => ?_, fun i hi => ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
            · have : i = 0 := by omega
              subst this; rfl
            · rw [hs1]; rfl
          · rcases Nat.le_succ_iff.mp hi with hi1 | rfl
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl
              · exact hs0_bd
              · exact hs1_bd
            · rw [hs2]; apply hst_bd <;> dsimp only <;> omega
        | some b2 =>
          dsimp only
          let acc' := if acc.length < cI * (Nat.size xLen + 1) then acc ++ [b2] else acc
          have hacc' : acc'.length ≤ cI * (Nat.size xLen + 1) := by
            by_cases hlt : acc.length < cI * (Nat.size xLen + 1)
            · simp [acc', hlt]
            · simp [acc', hlt, hacc]
          have hs2 : M.runFrom w s0 2 = ⟨3, xLen, uCap, acc', false, false, pos + 2⟩ := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, QueryMachine.runFrom_succ, hs1]
            unfold QueryMachine.step QueryMachine.read
            simp [M, axMachine, h2, acc']
          have hpre2 : ∀ i < 2, M.halted (M.runFrom w s0 i) = false := fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
            · have : i = 0 := by omega
              subst this; rfl
            · rw [hs1]; rfl
          have hsz2 : ∀ i ≤ 2, PBound (M.runFrom w s0 i) := fun i hi => by
            rcases Nat.le_succ_iff.mp hi with hi1 | rfl
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi1 with rfl | rfl
              · exact hs0_bd
              · exact hs1_bd
            · rw [hs2]; apply hst_bd <;> dsimp only <;> omega
          have hsub := ih (pos + 2) (by omega) (by omega) acc' hacc'
          dsimp only at hsub
          cases hres : scanAuxFramedFuel fuel w (pos + 2) (cI * (Nat.size xLen + 1)) acc' with
          | none =>
            rw [hres] at hsub
            obtain ⟨t, hh, hv, hpre, hsz⟩ := hsub
            refine ⟨2 + t, ?_, ?_, ?_, ?_⟩
            · rw [QueryMachine.runFrom_add M w s0 2 t, hs2]; exact hh
            · rw [QueryMachine.runFrom_add M w s0 2 t, hs2]; exact hv
            · exact qmPre_add M w s0 hpre2 (by rw [hs2]; exact hpre)
            · exact qmBound_add M w s0 PBound hsz2 (by rw [hs2]; exact hsz)
          | some pi =>
            rw [hres] at hsub
            obtain ⟨hp3, hi3, t, heq, hpre, hsz⟩ := hsub
            refine ⟨hp3, hi3, 2 + t, ?_, ?_, ?_⟩
            · rw [QueryMachine.runFrom_add M w s0 2 t, hs2]; exact heq
            · exact qmPre_add M w s0 hpre2 (by rw [hs2]; exact hpre)
            · exact qmBound_add M w s0 PBound hsz2 (by rw [hs2]; exact hsz)

/-- **Generic `FL` command-extractor theorem**: for any linear-space `outFn : AuxCtx → List Bool`,
`auxReadFn cU cI outFn` is computable in logspace AND has output length `≤ ch * (Nat.log2 |w| + 1)`
on every `w : List Bool`. -/
theorem computableInLogSpace_auxReadFn (cU cI : ℕ) {outFn : AuxCtx → List Bool}
    (hout : ComputableInSpace outFn encAuxCtx encBits fun c => (encAuxCtx c).length) :
    ComputableInLogSpace (auxReadFn cU cI outFn) encBits encBits ∧
    ∃ ch : ℕ, ∀ w : List Bool, (auxReadFn cU cI outFn w).length ≤ ch * (Nat.log2 w.length + 1) := by
  let M := axMachine cU cI outFn
  have hQ := ax_hquery (cU := cU) (cI := cI) (outFn := outFn)
  have hN := ax_hnext (cU := cU) (cI := cI) (outFn := outFn)
  have hE : ComputableInSpace M.emit (QueryMachine.encStateRead encAXState) encBits
      (fun p => (QueryMachine.encStateRead encAXState p).length) := budget_const []
  have hH : ComputableInSpace M.halted encAXState encBool (fun s => (encAXState s).length) := by
    have hs := budget_id (enc := encAXState) (.refl _)
    exact (budget_natEq (encAXState_ph_budget hs) (budget_const 6)).of_enc_eq fun _ => rfl
  have hF := ax_hfinish (cU := cU) (cI := cI) hout
  obtain ⟨cOut, hcOut⟩ := hout.length_le
  have hlen_out : ∀ w : List Bool,
      (auxReadFn cU cI outFn w).length ≤
        (cOut + 1) * (8 * (cU + cI) + 32) * (Nat.log2 w.length + 1) := by
    intro w
    set L := Nat.log2 w.length + 1
    have hL_eq : L = Nat.log2 w.length + 1 := rfl
    have hL_pos : 1 ≤ L := by omega
    have hmul_pos : 1 ≤ (cOut + 1) * (8 * (cU + cI) + 32) :=
      Nat.mul_pos (Nat.succ_pos _) (by omega)
    have h1_le : 1 ≤ (cOut + 1) * (8 * (cU + cI) + 32) * L :=
      Nat.mul_pos hmul_pos hL_pos
    unfold auxReadFn auxParse
    cases hx : scanAuxXFuel (w.length + 1) w 0 0 with
    | none => simpa using h1_le
    | some px =>
      rcases px with ⟨p1, xLen⟩
      have hx_le : xLen ≤ w.length := by
        have := scanAuxXFuel_xLen_le (w.length + 1) w 0 0 p1 xLen hx; omega
      have hszx : Nat.size xLen ≤ L := size_le_log2_succ hx_le
      dsimp only
      cases hu : scanAuxFramedFuel (w.length + 1) w p1 (cU * (Nat.size xLen + 1)) [] with
      | none => simpa using h1_le
      | some pu =>
        rcases pu with ⟨p2, uCap⟩
        have hu_le : uCap.length ≤ cU * (Nat.size xLen + 1) :=
          scanAuxFramedFuel_acc_len (w.length + 1) w p1 _ [] (Nat.zero_le _) p2 uCap hu
        dsimp only
        cases hi : scanAuxFramedFuel (w.length + 1) w p2 (cI * (Nat.size xLen + 1)) [] with
        | none => simpa using h1_le
        | some pi =>
          rcases pi with ⟨p3, iCap⟩
          have hi_le : iCap.length ≤ cI * (Nat.size xLen + 1) :=
            scanAuxFramedFuel_acc_len (w.length + 1) w p2 _ [] (Nat.zero_le _) p3 iCap hi
          dsimp only
          cases hb : w[p3]? with
          | none => simpa using h1_le
          | some bit =>
            dsimp only [Option.elim_some]
            have hctx_le : (encAuxCtx ((xLen, uCap), (decFixed iCap, bit))).length ≤
                (8 * (cU + cI) + 24) * L := by
              change (encPair (encPair encNat encBits) (encPair encNat encBool)
                ((xLen, uCap), (decFixed iCap, bit))).length ≤ _
              simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton]
              have h1 := oc_length_encNat_le_log2_succ hx_le
              have h2 : (encNat (decFixed iCap)).length ≤ iCap.length := by
                rw [encNat_apply, Nat.size_eq_bits_len]
                exact Nat.size_le.mpr (decFixed_lt iCap)
              have hcapU : cU * (Nat.size xLen + 1) ≤ 2 * cU * L := by
                have := Nat.mul_le_mul_left cU (show Nat.size xLen + 1 ≤ L + 1 by omega)
                nlinarith only [this, hL_pos]
              have hcapI : cI * (Nat.size xLen + 1) ≤ 2 * cI * L := by
                have := Nat.mul_le_mul_left cI (show Nat.size xLen + 1 ≤ L + 1 by omega)
                nlinarith only [this, hL_pos]
              nlinarith only [h1, h2, hu_le, hi_le, hcapU, hcapI, hL_pos, hL_eq]
            have h1 : (outFn ((xLen, uCap), (decFixed iCap, bit))).length ≤
                cOut * ((encAuxCtx ((xLen, uCap), (decFixed iCap, bit))).length + 1) :=
              hcOut _
            nlinarith only [h1, hctx_le, hL_pos]
  have htrace : ∀ w : List Bool,
      ∃ t : ℕ,
        M.halted (M.run w t) = true ∧
        (∀ i < t, M.halted (M.run w i) = false) ∧
        encBits (auxReadFn cU cI outFn w) = M.output w t ∧
        (∀ i ≤ t, (encAXState (M.run w i)).length ≤
          256 * (2 * (cU + cI) + 12) * (Nat.log2 w.length + 1)) := by
    intro w
    set L := Nat.log2 w.length + 1
    have hL_eq : L = Nat.log2 w.length + 1 := rfl
    have hL_pos : 1 ≤ L := by omega
    let PBound : AXState → Prop := fun s =>
      (encAXState s).length ≤ 256 * (2 * (cU + cI) + 12) * L
    have hst_bd : ∀ (s : AXState),
        s.ph ≤ 6 → s.xLen ≤ w.length → s.uCap.length ≤ cU * (Nat.size s.xLen + 1) →
        s.iCap.length ≤ cI * (Nat.size s.xLen + 1) → s.pos ≤ w.length + 3 → PBound s := by
      intro s hph hx' hu' hi' hpos
      have hbd := encAXState_length_le s
      have hp0 : (encNat s.ph).length ≤ 3 := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr (by omega)
      have hp1 := oc_length_encNat_le_log2_succ hx'
      have hszx : Nat.size s.xLen ≤ L := size_le_log2_succ hx'
      have hcapU : cU * (Nat.size s.xLen + 1) ≤ 2 * cU * L := by
        have := Nat.mul_le_mul_left cU (show Nat.size s.xLen + 1 ≤ L + 1 by omega)
        nlinarith only [this, hL_pos]
      have hcapI : cI * (Nat.size s.xLen + 1) ≤ 2 * cI * L := by
        have := Nat.mul_le_mul_left cI (show Nat.size s.xLen + 1 ≤ L + 1 by omega)
        nlinarith only [this, hL_pos]
      have hp2 : (encNat s.pos).length ≤ L + 2 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        refine Nat.size_le.mpr ?_
        have hlt : w.length < 2 ^ L := by
          rw [hL_eq, Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) w.length
        have hpow : 2 ^ (L + 2) = 4 * 2 ^ L := by ring
        have hge2 : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2
        omega
      nlinarith only [hbd, hp0, hp1, hu', hi', hcapU, hcapI, hp2, hL_pos, hL_eq]
    have h0 := ax_run_ph0 cU cI outFn w PBound hst_bd (w.length + 1) 0 0 (by omega) (by omega)
      (by omega)
    dsimp only at h0
    cases hx : scanAuxXFuel (w.length + 1) w 0 0 with
    | none =>
      rw [hx] at h0
      obtain ⟨t0, hh0, hv0, hpre0, hsz0⟩ := h0
      refine ⟨t0, hh0, hpre0, ?_, hsz0⟩
      rw [qmOutput_eq, qmEmitSlice_eq_nil_of_emit_nil M w M.init _ (fun _ _ => rfl),
        List.nil_append]
      change auxReadFn cU cI outFn w = M.finish (M.runFrom w M.init t0)
      unfold auxReadFn auxParse; rw [hx]; dsimp only [Option.elim_none]
      change [false] = if (M.runFrom w M.init t0).valid then _ else [false]
      change (M.runFrom w M.init t0).valid = false at hv0
      rw [hv0]; rfl
    | some px =>
      rcases px with ⟨p1, xLen⟩
      rw [hx] at h0
      obtain ⟨hp1, hxLen, t0, heq0, hpre0, hsz0⟩ := h0
      change M.runFrom w M.init t0 = _ at heq0
      have h12 := ax_run_ph12 cU cI outFn w PBound hst_bd xLen hxLen (w.length + 1) p1
        (by omega) hp1 [] (Nat.zero_le _)
      dsimp only at h12
      cases hu : scanAuxFramedFuel (w.length + 1) w p1 (cU * (Nat.size xLen + 1)) [] with
      | none =>
        rw [hu] at h12
        obtain ⟨t1, hh1, hv1, hpre1, hsz1⟩ := h12
        refine ⟨t0 + t1, ?_, ?_, ?_, ?_⟩
        · change M.halted (M.runFrom w M.init (t0 + t1)) = true
          rw [QueryMachine.runFrom_add M w M.init t0 t1, heq0]; exact hh1
        · exact qmPre_add M w M.init hpre0 (by rw [heq0]; exact hpre1)
        · rw [qmOutput_eq, qmEmitSlice_eq_nil_of_emit_nil M w M.init _ (fun _ _ => rfl),
            List.nil_append]
          have hvf : (M.runFrom w M.init (t0 + t1)).valid = false := by
            rw [QueryMachine.runFrom_add M w M.init t0 t1, heq0]; exact hv1
          change auxReadFn cU cI outFn w = M.finish (M.runFrom w M.init (t0 + t1))
          unfold auxReadFn auxParse; rw [hx]; dsimp only; rw [hu]; dsimp only [Option.elim_none]
          change [false] = if (M.runFrom w M.init (t0 + t1)).valid then _ else [false]
          rw [hvf]; rfl
        · exact qmBound_add M w M.init PBound hsz0 (by rw [heq0]; exact hsz1)
      | some pu =>
        rcases pu with ⟨p2, uCap⟩
        rw [hu] at h12
        obtain ⟨hp2, huCap, t1, heq1, hpre1, hsz1⟩ := h12
        have h01 : M.runFrom w M.init (t0 + t1) = ⟨3, xLen, uCap, [], false, false, p2⟩ := by
          rw [QueryMachine.runFrom_add M w M.init t0 t1, heq0]; exact heq1
        have h34 := ax_run_ph34 cU cI outFn w PBound hst_bd xLen hxLen uCap huCap (w.length + 1) p2
          (by omega) hp2 [] (Nat.zero_le _)
        dsimp only at h34
        cases hi : scanAuxFramedFuel (w.length + 1) w p2 (cI * (Nat.size xLen + 1)) [] with
        | none =>
          rw [hi] at h34
          obtain ⟨t2, hh2, hv2, hpre2, hsz2⟩ := h34
          refine ⟨(t0 + t1) + t2, ?_, ?_, ?_, ?_⟩
          · change M.halted (M.runFrom w M.init ((t0 + t1) + t2)) = true
            rw [QueryMachine.runFrom_add M w M.init (t0 + t1) t2, h01]; exact hh2
          · exact qmPre_add M w M.init (qmPre_add M w M.init hpre0 (by rw [heq0]; exact hpre1))
              (by rw [h01]; exact hpre2)
          · rw [qmOutput_eq, qmEmitSlice_eq_nil_of_emit_nil M w M.init _ (fun _ _ => rfl),
              List.nil_append]
            have hvf : (M.runFrom w M.init ((t0 + t1) + t2)).valid = false := by
              rw [QueryMachine.runFrom_add M w M.init (t0 + t1) t2, h01]; exact hv2
            change auxReadFn cU cI outFn w = M.finish (M.runFrom w M.init ((t0 + t1) + t2))
            unfold auxReadFn auxParse; rw [hx]; dsimp only; rw [hu]; dsimp only; rw [hi]
            dsimp only [Option.elim_none]
            change [false] = if (M.runFrom w M.init ((t0 + t1) + t2)).valid then _ else [false]
            rw [hvf]; rfl
          · exact qmBound_add M w M.init PBound
              (qmBound_add M w M.init PBound hsz0 (by rw [heq0]; exact hsz1))
              (by rw [h01]; exact hsz2)
        | some pi =>
          rcases pi with ⟨p3, iCap⟩
          rw [hi] at h34
          obtain ⟨hp3, hiCap, t2, heq2, hpre2, hsz2⟩ := h34
          let s5 : AXState := ⟨5, xLen, uCap, iCap, false, false, p3⟩
          have h02 : M.runFrom w M.init ((t0 + t1) + t2) = s5 := by
            rw [QueryMachine.runFrom_add M w M.init (t0 + t1) t2, h01]; exact heq2
          have hs5_bd : PBound s5 := by
            apply hst_bd <;> dsimp only [s5] <;> omega
          cases hb : w[p3]? with
          | none =>
            have h5_end : M.runFrom w s5 1 = ⟨6, xLen, uCap, iCap, false, false, p3⟩ := by
              rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
              unfold QueryMachine.step QueryMachine.read
              simp [M, axMachine, s5, hb]
            refine ⟨((t0 + t1) + t2) + 1, ?_, ?_, ?_, ?_⟩
            · change M.halted (M.runFrom w M.init (((t0 + t1) + t2) + 1)) = true
              rw [QueryMachine.runFrom_add M w M.init ((t0 + t1) + t2) 1, h02, h5_end]; rfl
            · refine qmPre_add M w M.init
                (qmPre_add M w M.init (qmPre_add M w M.init hpre0 (by rw [heq0]; exact hpre1))
                  (by rw [h01]; exact hpre2)) ?_
              rw [h02]; intro i hi'; have : i = 0 := by omega
              subst this; rfl
            · rw [qmOutput_eq, qmEmitSlice_eq_nil_of_emit_nil M w M.init _ (fun _ _ => rfl),
                List.nil_append]
              change auxReadFn cU cI outFn w =
                M.finish (M.runFrom w M.init (((t0 + t1) + t2) + 1))
              rw [QueryMachine.runFrom_add M w M.init ((t0 + t1) + t2) 1, h02, h5_end]
              simp [auxReadFn, auxParse, hx, hu, hi, hb, M, axMachine]
            · refine qmBound_add M w M.init PBound
                (qmBound_add M w M.init PBound
                  (qmBound_add M w M.init PBound hsz0 (by rw [heq0]; exact hsz1))
                  (by rw [h01]; exact hsz2)) ?_
              rw [h02]; intro i hi'
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi' with rfl | rfl
              · exact hs5_bd
              · rw [h5_end]; apply hst_bd <;> dsimp only <;> omega
          | some bit =>
            have h5_end : M.runFrom w s5 1 = ⟨6, xLen, uCap, iCap, bit, true, p3⟩ := by
              rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero]
              unfold QueryMachine.step QueryMachine.read
              simp [M, axMachine, s5, hb]
            refine ⟨((t0 + t1) + t2) + 1, ?_, ?_, ?_, ?_⟩
            · change M.halted (M.runFrom w M.init (((t0 + t1) + t2) + 1)) = true
              rw [QueryMachine.runFrom_add M w M.init ((t0 + t1) + t2) 1, h02, h5_end]; rfl
            · refine qmPre_add M w M.init
                (qmPre_add M w M.init (qmPre_add M w M.init hpre0 (by rw [heq0]; exact hpre1))
                  (by rw [h01]; exact hpre2)) ?_
              rw [h02]; intro i hi'; have : i = 0 := by omega
              subst this; rfl
            · rw [qmOutput_eq, qmEmitSlice_eq_nil_of_emit_nil M w M.init _ (fun _ _ => rfl),
                List.nil_append]
              change auxReadFn cU cI outFn w =
                M.finish (M.runFrom w M.init (((t0 + t1) + t2) + 1))
              rw [QueryMachine.runFrom_add M w M.init ((t0 + t1) + t2) 1, h02, h5_end]
              simp [auxReadFn, auxParse, hx, hu, hi, hb, M, axMachine]
            · refine qmBound_add M w M.init PBound
                (qmBound_add M w M.init PBound
                  (qmBound_add M w M.init PBound hsz0 (by rw [heq0]; exact hsz1))
                  (by rw [h01]; exact hsz2)) ?_
              rw [h02]; intro i hi'
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi' with rfl | rfl
              · exact hs5_bd
              · rw [h5_end]; apply hst_bd <;> dsimp only <;> omega
  classical
  choose time hhalt hpre hout hsz using htrace
  refine ⟨M.computableInLogSpace hQ hN hE hH hF time hhalt hpre hout
    ⟨256 * (2 * (cU + cI) + 12), hsz⟩,
    (cOut + 1) * (8 * (cU + cI) + 32), hlen_out⟩

/-- **One-line `1way-inplaceFL` step builder**: composes `auxReadFn cU cI outFn` with
`oneWayBlockOpFn` into a `OneWayInPlaceFLWithAux` witness directly. -/
theorem oneWayBlockOp_of_auxFn (cU cI : ℕ) {outFn : AuxCtx → List Bool}
    (hout : ComputableInSpace outFn encAuxCtx encBits fun c => (encAuxCtx c).length) :
    OneWayInPlaceFLWithAux (fun p => oneWayBlockOpFn (auxReadFn cU cI outFn p.1, p.2)) := by
  obtain ⟨hlog, ch, hlen⟩ := computableInLogSpace_auxReadFn cU cI hout
  exact oneWayBlockOp_comp_logSpace hlog hlen

end AuxReadFn

end Papers.arxiv_2512_09374
