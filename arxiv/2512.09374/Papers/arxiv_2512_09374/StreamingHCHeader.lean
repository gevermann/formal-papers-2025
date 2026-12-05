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

public import Papers.arxiv_2512_09374.StreamingReaders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-`List Bool` Streaming `hashCompQuery` Header Parser (`HCHdrReadState`)

Implements the two-level streaming parser for `hashCompQuery isEval x Δ b hs cand` used by both the
reachability catalytic oracle (`A_reach`) and the semi-unbounded circuit catalytic oracle (`A_sac`):

* `hcHdrDone_ptls`, `hcHdrOk_ptls`, `hcHdrAct_ptls`, `hcHdrNext_ptls`: simultaneous polynomial-time
  and linear-space certificates for all parser transitions.
* `hcHdrRead_run_any`: unconditional `O(|input| + log |input|)` time and `O(log |input|)` space
  termination on **every** bitstring `input : List Bool`.
* `hcHdrRead_run_valid`: exact decoding of `(isEval, x.length, Δ, b, hs.length, cand, hlen)` on
  valid `hashCompQuery` inputs.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section HCHdrReader

/-- Outer control registers `(stage, inputLen, logLen, pos, fieldIdx, subStage)`. -/
abbrev HCHdrCtrl := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Bit accumulator and status `(bitIdx, val, pow2, ok)`. -/
abbrev HCHdrAcc := ℕ × ℕ × ℕ × Bool

/-- Parsed header fields `(isEval, n, Δ, b, m, cand, hlen)`. -/
abbrev HCHdrVals := Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Full state of the streaming `hashCompQuery` header parser. -/
abbrev HCHdrReadState := HCHdrCtrl × HCHdrAcc × HCHdrVals

/-- Canonical binary encoding of `HCHdrCtrl`. -/
@[expose] def encHCHdrCtrl : HCHdrCtrl ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

/-- Canonical binary encoding of `HCHdrAcc`. -/
@[expose] def encHCHdrAcc : HCHdrAcc ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat encBool))

/-- Canonical binary encoding of `HCHdrVals`. -/
@[expose] def encHCHdrVals : HCHdrVals ↪ List Bool :=
  encPair encBool (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat encNat)))))

/-- Canonical binary encoding of `HCHdrReadState`. -/
@[expose] def encHCHdrReadState : HCHdrReadState ↪ List Bool :=
  encPair encHCHdrCtrl (encPair encHCHdrAcc encHCHdrVals)

/-- Initial state of the streaming `hashCompQuery` header parser. -/
@[expose] def hcHdrInit : HCHdrReadState :=
  ((0, 0, 1, 0, 0, 0), (0, 0, 1, false), (false, 0, 0, 0, 0, 0, 0))

/-- Termination predicate (`stage ≥ 4`: `4` = parsed ok, `5` = rejected). -/
@[expose] def hcHdrDone (s : HCHdrReadState) : Bool := decide (4 ≤ s.1.1)

/-- Whether header parsing succeeded. -/
@[expose] def hcHdrOk (s : HCHdrReadState) : Bool := s.2.1.2.2.2

/-- Clean scalar accessors on `HCHdrReadState`. -/
@[expose] def hcHdrInputLen (s : HCHdrReadState) : ℕ := s.1.2.1
/-- Extract the logarithmic length bound from a `HCHdrReadState`. -/
@[expose] def hcHdrLogLen (s : HCHdrReadState) : ℕ := s.1.2.2.1
/-- Extract the evaluation-mode flag from a `HCHdrReadState`. -/
@[expose] def hcHdrIsEval (s : HCHdrReadState) : Bool := s.2.2.1
/-- Extract the decoded instance length `n` from a `HCHdrReadState`. -/
@[expose] def hcHdrN (s : HCHdrReadState) : ℕ := s.2.2.2.1
/-- Extract the decoded block step `Δ` from a `HCHdrReadState`. -/
@[expose] def hcHdrDelta (s : HCHdrReadState) : ℕ := s.2.2.2.2.1
/-- Extract the decoded hash-seed width `b` from a `HCHdrReadState`. -/
@[expose] def hcHdrB (s : HCHdrReadState) : ℕ := s.2.2.2.2.2.1
/-- Extract the decoded hash-list length `m` from a `HCHdrReadState`. -/
@[expose] def hcHdrM (s : HCHdrReadState) : ℕ := s.2.2.2.2.2.2.1
/-- Extract the decoded candidate seed `cand` from a `HCHdrReadState`. -/
@[expose] def hcHdrCand (s : HCHdrReadState) : ℕ := s.2.2.2.2.2.2.2.1
/-- Extract the total framed header bit-length from a `HCHdrReadState`. -/
@[expose] def hcHdrHlen (s : HCHdrReadState) : ℕ := s.2.2.2.2.2.2.2.2

/-- Input-reading action of `HCHdrReadState`. -/
@[expose] def hcHdrAct (s : HCHdrReadState) : StackAct :=
  let stage := s.1.1
  if stage = 0 then .readInput s.1.2.1
  else if stage = 2 ∨ stage = 3 then .readInput s.1.2.2.2.1
  else .nop

/-- Store `val` into header field `fieldIdx` (`1 ↦ n, 2 ↦ Δ, 3 ↦ b, 4 ↦ m`). -/
@[expose] def hcHdrSetNat (fieldIdx val : ℕ) (vals : HCHdrVals) : HCHdrVals :=
  let (ie, n, Δ, b, m, cand, hlen) := vals
  if fieldIdx = 1 then (ie, val, Δ, b, m, cand, hlen)
  else if fieldIdx = 2 then (ie, n, val, b, m, cand, hlen)
  else if fieldIdx = 3 then (ie, n, Δ, val, m, cand, hlen)
  else (ie, n, Δ, b, val, cand, hlen)

/-- One deterministic transition of `HCHdrReadState` with field bit-length cap
`cap = cCap * logLen + 20`. -/
@[expose] def hcHdrNext (cCap : ℕ) (p : HCHdrReadState × Option Bool) : HCHdrReadState :=
  let ((stage, inputLen, logLen, pos, fieldIdx, subStage),
    (bitIdx, val, pow2, ok), (ie, n, Δ, b, m, cand, hlen)) := p.1
  let rep := p.2
  let cap := cCap * logLen + 20
  let failSt : HCHdrReadState :=
    ((5, inputLen, logLen, pos, fieldIdx, subStage), (0, 0, 1, false), (ie, n, Δ, b, m, cand, hlen))
  if stage = 0 then
    if rep.isSome then
      ((0, inputLen + 1, 1, 0, 0, 0), (0, 0, 1, false), (ie, n, Δ, b, m, cand, hlen))
    else
      ((1, inputLen, 1, 0, 0, 0), (0, inputLen, 1, false), (ie, n, Δ, b, m, cand, hlen))
  else if stage = 1 then
    if 1 < val then
      ((1, inputLen, logLen + 1, 0, 0, 0), (0, val / 2, 1, false), (ie, n, Δ, b, m, cand, hlen))
    else
      ((2, inputLen, logLen, 0, 0, 0), (0, 0, 1, false), (ie, n, Δ, b, m, cand, hlen))
  else if stage = 2 then
    if 24 * cap + 20 < pos then failSt
    else
      match rep with
      | none => failSt
      | some false =>
        if fieldIdx = 5 then
          ((4, inputLen, logLen, pos + 1, 5, 0), (0, 0, 1, true),
            (ie, n, Δ, b, m, val, pos + 1))
        else failSt
      | some true =>
        ((3, inputLen, logLen, pos + 1, fieldIdx, subStage),
          (bitIdx, val, pow2, ok), (ie, n, Δ, b, m, cand, hlen))
  else if stage = 3 then
    if 24 * cap + 21 < pos then failSt
    else
      match rep with
      | none => failSt
      | some bit =>
        if fieldIdx < 5 then
          if subStage = 0 then
            if bit = false then
              if fieldIdx = 0 then
                if bitIdx = 1 then
                  ((2, inputLen, logLen, pos + 1, 1, 0), (0, 0, 1, false),
                    (decide (val = 1), n, Δ, b, m, cand, hlen))
                else failSt
              else
                ((2, inputLen, logLen, pos + 1, fieldIdx + 1, 0), (0, 0, 1, false),
                  hcHdrSetNat fieldIdx val (ie, n, Δ, b, m, cand, hlen))
            else
              if bitIdx < cap then
                ((2, inputLen, logLen, pos + 1, fieldIdx, 1),
                  (bitIdx, val, pow2, false), (ie, n, Δ, b, m, cand, hlen))
              else failSt
          else
            let val' := if bit then val + pow2 else val
            ((2, inputLen, logLen, pos + 1, fieldIdx, 0),
              (bitIdx + 1, val', pow2 + pow2, false), (ie, n, Δ, b, m, cand, hlen))
        else
          if bitIdx < cap then
            let val' := if bit then val + pow2 else val
            ((2, inputLen, logLen, pos + 1, 5, 0),
              (bitIdx + 1, val', pow2 + pow2, false), (ie, n, Δ, b, m, cand, hlen))
          else failSt
  else p.1

private lemma hcHdrNext_stage2 (cCap inputLen logLen pos fi ss bi val pw : ℕ)
    (ok : Bool) (vals : HCHdrVals) (rep : Option Bool) :
    hcHdrNext cCap (((2, inputLen, logLen, pos, fi, ss), (bi, val, pw, ok), vals), rep) =
      let cap := cCap * logLen + 20
      let failSt : HCHdrReadState :=
        ((5, inputLen, logLen, pos, fi, ss), (0, 0, 1, false), vals)
      if 24 * cap + 20 < pos then failSt
      else
        match rep with
        | none => failSt
        | some false =>
          if fi = 5 then
            ((4, inputLen, logLen, pos + 1, 5, 0), (0, 0, 1, true),
              (vals.1, vals.2.1, vals.2.2.1, vals.2.2.2.1, vals.2.2.2.2.1, val, pos + 1))
          else failSt
        | some true =>
          ((3, inputLen, logLen, pos + 1, fi, ss), (bi, val, pw, ok), vals) := by
  rcases vals with ⟨ie, n, Δ, b, m, cand, hlen⟩
  rfl

private lemma hcHdrNext_stage3 (cCap inputLen logLen pos fi ss bi val pw : ℕ)
    (ok : Bool) (vals : HCHdrVals) (rep : Option Bool) :
    hcHdrNext cCap (((3, inputLen, logLen, pos, fi, ss), (bi, val, pw, ok), vals), rep) =
      let cap := cCap * logLen + 20
      let failSt : HCHdrReadState :=
        ((5, inputLen, logLen, pos, fi, ss), (0, 0, 1, false), vals)
      if 24 * cap + 21 < pos then failSt
      else
        match rep with
        | none => failSt
        | some bit =>
          if fi < 5 then
            if ss = 0 then
              if bit = false then
                if fi = 0 then
                  if bi = 1 then
                    ((2, inputLen, logLen, pos + 1, 1, 0), (0, 0, 1, false),
                      (decide (val = 1), vals.2.1, vals.2.2.1, vals.2.2.2.1,
                        vals.2.2.2.2.1, vals.2.2.2.2.2.1, vals.2.2.2.2.2.2))
                  else failSt
                else
                  ((2, inputLen, logLen, pos + 1, fi + 1, 0), (0, 0, 1, false),
                    hcHdrSetNat fi val vals)
              else
                if bi < cap then
                  ((2, inputLen, logLen, pos + 1, fi, 1), (bi, val, pw, false), vals)
                else failSt
            else
              let val' := if bit then val + pw else val
              ((2, inputLen, logLen, pos + 1, fi, 0), (bi + 1, val', pw + pw, false), vals)
          else
            if bi < cap then
              let val' := if bit then val + pw else val
              ((2, inputLen, logLen, pos + 1, 5, 0), (bi + 1, val', pw + pw, false), vals)
            else failSt := by
  rcases vals with ⟨ie, n, Δ, b, m, cand, hlen⟩
  rfl

theorem hcHdrDone_ptls : PolyTimeLinSpace hcHdrDone encHCHdrReadState encBool := by
  have hStg : PolyTimeLinSpace (fun s : HCHdrReadState => s.1.1) encHCHdrReadState encNat :=
    PolyTimeLinSpace.fst.comp PolyTimeLinSpace.fst
  exact (PolyTimeLinSpace.const 4).natLe hStg

theorem hcHdrOk_ptls : PolyTimeLinSpace hcHdrOk encHCHdrReadState encBool :=
  PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd)))

theorem hcHdrAct_ptls : PolyTimeLinSpace hcHdrAct encHCHdrReadState encStackAct := by
  have hCtrl : PolyTimeLinSpace (fun s : HCHdrReadState => s.1) encHCHdrReadState encHCHdrCtrl :=
    PolyTimeLinSpace.fst
  have hStg := PolyTimeLinSpace.fst.comp hCtrl
  have hLen := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hCtrl
  have hPos := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hCtrl
  exact PolyTimeLinSpace.iteDecide (hStg.eq (.const 0))
    (PolyTimeLinSpace.stackAct_readInput hLen)
    (PolyTimeLinSpace.iteDecide
      (((hStg.eq (.const 2)).boolOr (hStg.eq (.const 3))).of_fun_eq fun s => by
        by_cases h2 : s.1.1 = 2 <;> by_cases h3 : s.1.1 = 3 <;> simp [h2, h3])
      (PolyTimeLinSpace.stackAct_readInput hPos) (.const StackAct.nop))

theorem hcHdrNext_ptls (cCap : ℕ) :
    PolyTimeLinSpace (hcHdrNext cCap) (encPair encHCHdrReadState (encOption encBool))
      encHCHdrReadState := by
  let encIn := encPair encHCHdrReadState (encOption encBool)
  have hS : PolyTimeLinSpace (fun p : HCHdrReadState × Option Bool => p.1) encIn
      encHCHdrReadState := PolyTimeLinSpace.fst
  have hRep : PolyTimeLinSpace (fun p : HCHdrReadState × Option Bool => p.2) encIn
      (encOption encBool) := PolyTimeLinSpace.snd
  have hCtrl := PolyTimeLinSpace.fst.comp hS
  have hAcc := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hS
  have hVals := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp hS
  have hStg := PolyTimeLinSpace.fst.comp hCtrl
  have hIL := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hCtrl
  have hLL := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    hCtrl
  have hPos := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hCtrl
  have hFI := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hCtrl
  have hSS := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hCtrl
  have hBI := PolyTimeLinSpace.fst.comp hAcc
  have hVal := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hAcc
  have hPw := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    hAcc
  have hOk := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    hAcc
  have hIE := PolyTimeLinSpace.fst.comp hVals
  have hN := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp hVals
  have hD := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp
    hVals
  have hB := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))).comp hVals
  have hM := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)))).comp hVals
  have hCand := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))))).comp hVals
  have hHlen := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp
    (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd))))).comp hVals
  let mkCtrl {a b c d e f : HCHdrReadState × Option Bool → ℕ}
      (ha : PolyTimeLinSpace a encIn encNat) (hb : PolyTimeLinSpace b encIn encNat)
      (hc : PolyTimeLinSpace c encIn encNat) (hd : PolyTimeLinSpace d encIn encNat)
      (he : PolyTimeLinSpace e encIn encNat) (hf : PolyTimeLinSpace f encIn encNat) :=
    ha.prod (hb.prod (hc.prod (hd.prod (he.prod hf))))
  let mkAcc {a b c : HCHdrReadState × Option Bool → ℕ} {d : HCHdrReadState × Option Bool → Bool}
      (ha : PolyTimeLinSpace a encIn encNat) (hb : PolyTimeLinSpace b encIn encNat)
      (hc : PolyTimeLinSpace c encIn encNat) (hd : PolyTimeLinSpace d encIn encBool) :=
    ha.prod (hb.prod (hc.prod hd))
  let mkVals {a : HCHdrReadState × Option Bool → Bool}
      {b c d e f g : HCHdrReadState × Option Bool → ℕ}
      (ha : PolyTimeLinSpace a encIn encBool) (hb : PolyTimeLinSpace b encIn encNat)
      (hc : PolyTimeLinSpace c encIn encNat) (hd : PolyTimeLinSpace d encIn encNat)
      (he : PolyTimeLinSpace e encIn encNat) (hf : PolyTimeLinSpace f encIn encNat)
      (hg : PolyTimeLinSpace g encIn encNat) :=
    ha.prod (hb.prod (hc.prod (hd.prod (he.prod (hf.prod hg)))))
  let mkSt {c : HCHdrReadState × Option Bool → HCHdrCtrl}
      {a : HCHdrReadState × Option Bool → HCHdrAcc}
      {v : HCHdrReadState × Option Bool → HCHdrVals}
      (hc : PolyTimeLinSpace c encIn encHCHdrCtrl) (ha : PolyTimeLinSpace a encIn encHCHdrAcc)
      (hv : PolyTimeLinSpace v encIn encHCHdrVals) := hc.prod (ha.prod hv)
  have hCap := ((PolyTimeLinSpace.const (encA := encIn) cCap).natMul hLL).natAdd (.const 20)
  have hFail := mkSt (mkCtrl (.const 5) hIL hLL hPos hFI hSS)
    (mkAcc (.const 0) (.const 0) (.const 1) (.const false)) hVals
  have hIsSome : PolyTimeLinSpace (fun p : HCHdrReadState × Option Bool => p.2.isSome)
      encIn encBool :=
    (hRep.eq (.const none)).boolNot.of_fun_eq fun p => by cases p.2 <;> rfl
  have hSt0 := hIsSome.ite
    (mkSt (mkCtrl (.const 0) hIL.natSucc (.const 1) (.const 0) (.const 0) (.const 0))
      (mkAcc (.const 0) (.const 0) (.const 1) (.const false)) hVals)
    (mkSt (mkCtrl (.const 1) hIL (.const 1) (.const 0) (.const 0) (.const 0))
      (mkAcc (.const 0) hIL (.const 1) (.const false)) hVals)
  have hSt1 := PolyTimeLinSpace.iteDecide ((PolyTimeLinSpace.const (encA := encIn) 1).natLt hVal)
    (mkSt (mkCtrl (.const 1) hIL hLL.natSucc (.const 0) (.const 0) (.const 0))
      (mkAcc (.const 0) (hVal.natDiv (.const 2)) (.const 1) (.const false)) hVals)
    (mkSt (mkCtrl (.const 2) hIL hLL (.const 0) (.const 0) (.const 0))
      (mkAcc (.const 0) (.const 0) (.const 1) (.const false)) hVals)
  have hSt2 := PolyTimeLinSpace.iteDecide
    ((((PolyTimeLinSpace.const (encA := encIn) 24).natMul hCap).natAdd (.const 20)).natLt hPos)
    hFail
    (PolyTimeLinSpace.optionBoolCases hRep hFail
      (PolyTimeLinSpace.iteDecide (hFI.eq (.const 5))
        (mkSt (mkCtrl (.const 4) hIL hLL hPos.natSucc (.const 5) (.const 0))
          (mkAcc (.const 0) (.const 0) (.const 1) (.const true))
          (mkVals hIE hN hD hB hM hVal hPos.natSucc))
        hFail)
      (mkSt (mkCtrl (.const 3) hIL hLL hPos.natSucc hFI hSS)
        (mkAcc hBI hVal hPw hOk) hVals))
  have hSetNat :=
    PolyTimeLinSpace.iteDecide (hFI.eq (.const 1)) (mkVals hIE hVal hD hB hM hCand hHlen)
      (PolyTimeLinSpace.iteDecide (hFI.eq (.const 2)) (mkVals hIE hN hVal hB hM hCand hHlen)
        (PolyTimeLinSpace.iteDecide (hFI.eq (.const 3)) (mkVals hIE hN hD hVal hM hCand hHlen)
          (mkVals hIE hN hD hB hVal hCand hHlen)))
  have hSt3F := PolyTimeLinSpace.iteDecide (hFI.natLt (.const 5))
    (PolyTimeLinSpace.iteDecide (hSS.eq (.const 0))
      (PolyTimeLinSpace.iteDecide (hFI.eq (.const 0))
        (PolyTimeLinSpace.iteDecide (hBI.eq (.const 1))
          (mkSt (mkCtrl (.const 2) hIL hLL hPos.natSucc (.const 1) (.const 0))
            (mkAcc (.const 0) (.const 0) (.const 1) (.const false))
            (mkVals (hVal.eq (.const 1)) hN hD hB hM hCand hHlen))
          hFail)
        (mkSt (mkCtrl (.const 2) hIL hLL hPos.natSucc hFI.natSucc (.const 0))
          (mkAcc (.const 0) (.const 0) (.const 1) (.const false)) hSetNat))
      (mkSt (mkCtrl (.const 2) hIL hLL hPos.natSucc hFI (.const 0))
        (mkAcc hBI.natSucc hVal (hPw.natAdd hPw) (.const false)) hVals))
    (PolyTimeLinSpace.iteDecide (hBI.natLt hCap)
      (mkSt (mkCtrl (.const 2) hIL hLL hPos.natSucc (.const 5) (.const 0))
        (mkAcc hBI.natSucc hVal (hPw.natAdd hPw) (.const false)) hVals)
      hFail)
  have hSt3T := PolyTimeLinSpace.iteDecide (hFI.natLt (.const 5))
    (PolyTimeLinSpace.iteDecide (hSS.eq (.const 0))
      (PolyTimeLinSpace.iteDecide (hBI.natLt hCap)
        (mkSt (mkCtrl (.const 2) hIL hLL hPos.natSucc hFI (.const 1))
          (mkAcc hBI hVal hPw (.const false)) hVals)
        hFail)
      (mkSt (mkCtrl (.const 2) hIL hLL hPos.natSucc hFI (.const 0))
        (mkAcc hBI.natSucc (hVal.natAdd hPw) (hPw.natAdd hPw) (.const false)) hVals))
    (PolyTimeLinSpace.iteDecide (hBI.natLt hCap)
      (mkSt (mkCtrl (.const 2) hIL hLL hPos.natSucc (.const 5) (.const 0))
        (mkAcc hBI.natSucc (hVal.natAdd hPw) (hPw.natAdd hPw) (.const false)) hVals)
      hFail)
  have hSt3 := PolyTimeLinSpace.iteDecide
    ((((PolyTimeLinSpace.const (encA := encIn) 24).natMul hCap).natAdd (.const 21)).natLt hPos)
    hFail (PolyTimeLinSpace.optionBoolCases hRep hFail hSt3F hSt3T)
  have hall := PolyTimeLinSpace.iteDecide (hStg.eq (.const 0)) hSt0
    (PolyTimeLinSpace.iteDecide (hStg.eq (.const 1)) hSt1
      (PolyTimeLinSpace.iteDecide (hStg.eq (.const 2)) hSt2
        (PolyTimeLinSpace.iteDecide (hStg.eq (.const 3)) hSt3 hS)))
  refine hall.of_fun_eq fun p => ?_
  rcases p with ⟨⟨⟨stg, il, ll, pos, fi, ss⟩, ⟨bi, val, pw, ok⟩, ⟨ie, n, Δ, b, m, cand, hlen⟩⟩, rep⟩
  unfold hcHdrNext hcHdrSetNat
  by_cases h0 : stg = 0; · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h1 : stg = 1; · simp [h1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : stg = 2
  · simp only [h2, ↓reduceIte]
    cases rep with
    | none => simp
    | some x => cases x <;> simp
  simp only [h2, ↓reduceIte]
  by_cases h3 : stg = 3
  · simp only [h3, ↓reduceIte]
    cases rep with
    | none => simp
    | some x => cases x <;> simp
  · simp [h3]

private theorem length_encHCHdrReadState_le
    {stg il ll pos fi ss bi val pw n Δ b m cand hlen B1 B2 : ℕ} {ok ie : Bool}
    (hstg : stg ≤ B1) (hil : il ≤ B1) (hll : ll ≤ B1) (hpos : pos ≤ B1)
    (hfi : fi ≤ B1) (hss : ss ≤ B1) (hbi : bi ≤ B1) (hhlen : hlen ≤ B1)
    (hval : val < 2 ^ B2) (hpw : pw ≤ 2 ^ B2)
    (hn : n < 2 ^ B2) (hΔ : Δ < 2 ^ B2) (hb : b < 2 ^ B2) (hm : m < 2 ^ B2)
    (hcand : cand < 2 ^ B2) :
    (encHCHdrReadState ((stg, il, ll, pos, fi, ss), (bi, val, pw, ok),
      (ie, n, Δ, b, m, cand, hlen))).length ≤
      64 * (Nat.log2 B1 + 1) + 64 * (B2 + 1) + 128 := by
  have hL1 : ∀ x ≤ B1, (encNat x).length ≤ Nat.log2 B1 + 1 := fun x hx =>
    (length_encNat_le_of_le hx).trans (length_encNat_le_log2_succ B1)
  have hL2 : ∀ x < 2 ^ B2, (encNat x).length ≤ B2 + 1 := fun x hx =>
    (length_encNat_le_of_lt_pow hx).trans (Nat.le_succ B2)
  have hpwL : (encNat pw).length ≤ B2 + 1 :=
    length_encNat_le_of_lt_pow (by rw [pow_succ']; omega)
  have h1 := hL1 stg hstg; have h2 := hL1 il hil; have h3 := hL1 ll hll
  have h4 := hL1 pos hpos; have h5 := hL1 fi hfi; have h6 := hL1 ss hss
  have h7 := hL1 bi hbi; have h8 := hL1 hlen hhlen
  have h9 := hL2 val hval; have h10 := hL2 n hn; have h11 := hL2 Δ hΔ
  have h12 := hL2 b hb; have h13 := hL2 m hm; have h14 := hL2 cand hcand
  simp only [encHCHdrReadState, encHCHdrCtrl, encHCHdrAcc, encHCHdrVals, length_encPair,
    encBool_apply, List.length_singleton]
  omega

/-- Stage 0: scans `input` until `none`, computing `input.length` in `input.length + 1` steps. -/
private theorem hcHdr_stage0 (cCap : ℕ) (input : List Bool) (subSmax PosMax tRest : ℕ)
    {s1 : HCHdrReadState} (hPos : input.length ≤ PosMax)
    (hSz : ∀ k ≤ input.length,
      (encHCHdrReadState ((0, k, 1, 0, 0, 0), (0, 0, 1, false),
        (false, 0, 0, 0, 0, 0, 0))).length ≤ subSmax)
    (hCont : DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      tRest ((1, input.length, 1, 0, 0, 0), (0, input.length, 1, false),
        (false, 0, 0, 0, 0, 0, 0)) s1) :
    DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      (input.length + 1 + tRest) hcHdrInit s1 := by
  have hloop : ∀ rem ≤ input.length,
      DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
        (rem + 1 + tRest) ((0, input.length - rem, 1, 0, 0, 0), (0, 0, 1, false),
          (false, 0, 0, 0, 0, 0, 0)) s1 := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero, zero_add]
      rw [show 1 + tRest = tRest + 1 by omega]
      refine DetSubRun.of_readInput (hSz input.length le_rfl) rfl rfl hPos ?_
      have hnone : input[input.length]? = none := List.getElem?_eq_none le_rfl
      simpa [hcHdrNext, hnone] using hCont
    | succ rem ih =>
      intro hrem
      set k := input.length - (rem + 1)
      have hk : k < input.length := by omega
      have hk_succ : k + 1 = input.length - rem := by omega
      rw [show rem + 1 + 1 + tRest = (rem + 1 + tRest) + 1 by omega]
      refine DetSubRun.of_readInput (pos := k) (hSz k hk.le) rfl rfl (by omega) ?_
      have hsome : (input[k]?).isSome = true := by rw [List.getElem?_eq_getElem hk]; rfl
      simpa [hcHdrNext, hsome, hk_succ] using ih (by omega)
  simpa [hcHdrInit] using hloop input.length le_rfl

/-- Stage 1: halves `val` until `val ≤ 1`, computing `logLen = Nat.log2 inputLen + 1` in
`Nat.log2 inputLen + 1` steps. -/
private theorem hcHdr_stage1 (cCap : ℕ) (input : List Bool) (subSmax PosMax tRest : ℕ)
    {s1 : HCHdrReadState}
    (hSz : ∀ ll ≤ Nat.log2 input.length + 1, ∀ v ≤ input.length,
      (encHCHdrReadState ((1, input.length, ll, 0, 0, 0), (0, v, 1, false),
        (false, 0, 0, 0, 0, 0, 0))).length ≤ subSmax)
    (hCont : DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      tRest ((2, input.length, Nat.log2 input.length + 1, 0, 0, 0), (0, 0, 1, false),
        (false, 0, 0, 0, 0, 0, 0)) s1) :
    DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      (Nat.log2 input.length + 1 + tRest)
      ((1, input.length, 1, 0, 0, 0), (0, input.length, 1, false),
        (false, 0, 0, 0, 0, 0, 0)) s1 := by
  have hloop : ∀ (k v ll : ℕ), Nat.log2 v = k → v ≤ input.length →
      ll + k = Nat.log2 input.length + 1 →
      DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
        (k + 1 + tRest) ((1, input.length, ll, 0, 0, 0), (0, v, 1, false),
          (false, 0, 0, 0, 0, 0, 0)) s1 := by
    intro k
    induction k with
    | zero =>
      intro v ll hlog hv hsum
      have hv1 : ¬ (1 < v) := by
        by_contra hgt
        have h1 : 1 ≤ Nat.log2 v := by
          rw [Nat.log2_def]; simp only [show 2 ≤ v by omega, ↓reduceIte]; omega
        omega
      have hll : ll = Nat.log2 input.length + 1 := by omega
      subst hll
      rw [show 0 + 1 + tRest = tRest + 1 by omega]
      refine DetSubRun.of_nop (hSz _ le_rfl v hv) rfl (by simp [hcHdrAct]) ?_
      simp only [hcHdrNext, Nat.reduceEqDiff, hv1, ↓reduceIte]
      exact hCont
    | succ k ih =>
      intro v ll hlog hv hsum
      have hv2 : 2 ≤ v := by
        by_contra hlt
        have : Nat.log2 v = 0 := by
          cases v with
          | zero => rfl
          | succ m =>
            have : m = 0 := by omega
            subst this; rfl
        omega
      have hlog2 : Nat.log2 (v / 2) = k := by
        rw [Nat.log2_def] at hlog
        simp only [hv2, ↓reduceIte] at hlog
        omega
      have hv1 : 1 < v := by omega
      rw [show k + 1 + 1 + tRest = (k + 1 + tRest) + 1 by omega]
      refine DetSubRun.of_nop (hSz ll (by omega) v hv) rfl (by simp [hcHdrAct]) ?_
      simp only [hcHdrNext, Nat.reduceEqDiff, hv1, ↓reduceIte]
      exact ih (v / 2) (ll + 1) hlog2 ((Nat.div_le_self v 2).trans hv) (by omega)
  simpa [Nat.add_comm] using hloop (Nat.log2 input.length) input.length 1 rfl le_rfl (by omega)

private theorem hcHdrSetNat_bounds (fi val cap hmax : ℕ) (ie : Bool)
    (n Δ b m cand hlen : ℕ)
    (hval : val < 2 ^ cap) (hn : n < 2 ^ cap) (hΔ : Δ < 2 ^ cap)
    (hb : b < 2 ^ cap) (hm : m < 2 ^ cap) (hcand : cand < 2 ^ cap)
    (hhlen : hlen ≤ hmax) :
    let nv := hcHdrSetNat fi val (ie, n, Δ, b, m, cand, hlen)
    nv.2.1 < 2 ^ cap ∧ nv.2.2.1 < 2 ^ cap ∧ nv.2.2.2.1 < 2 ^ cap ∧
    nv.2.2.2.2.1 < 2 ^ cap ∧ nv.2.2.2.2.2.1 < 2 ^ cap ∧
    nv.2.2.2.2.2.2 ≤ hmax := by
  dsimp only [hcHdrSetNat]
  by_cases h1 : fi = 1
  · simp only [h1, ↓reduceIte]; exact ⟨hval, hΔ, hb, hm, hcand, hhlen⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : fi = 2
    · simp only [h2, ↓reduceIte]; exact ⟨hn, hval, hb, hm, hcand, hhlen⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : fi = 3
      · simp only [h3, ↓reduceIte]; exact ⟨hn, hΔ, hval, hm, hcand, hhlen⟩
      · simp only [h3, ↓reduceIte]; exact ⟨hn, hΔ, hb, hval, hcand, hhlen⟩

/-- Validity postcondition for `hcHdrRead` output states. -/
abbrev HCHdrValidOut (cap subSmax : ℕ) (input : List Bool) (s1 : HCHdrReadState) : Prop :=
  (encHCHdrReadState s1).length ≤ subSmax ∧
  hcHdrInputLen s1 = input.length ∧ hcHdrLogLen s1 = Nat.log2 input.length + 1 ∧
  (hcHdrOk s1 = true →
    hcHdrHlen s1 ≤ 24 * cap + 21 ∧
    hcHdrN s1 < 2 ^ cap ∧ hcHdrDelta s1 < 2 ^ cap ∧ hcHdrB s1 < 2 ^ cap ∧
    hcHdrM s1 < 2 ^ cap ∧ hcHdrCand s1 < 2 ^ cap)

private theorem hcHdr_stage23_any (cCap cap : ℕ) (input : List Bool)
    (hcap : cap = cCap * (Nat.log2 input.length + 1) + 20) :
    let L := Nat.log2 input.length + 1
    let subSmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
    let PosMax := input.length + 24 * cap + 30
    ∀ (rem : ℕ), rem ≤ 24 * cap + 22 →
      ∀ (stg fi ss bi val pw n Δ b m cand hlen : ℕ) (ok ie : Bool),
      let pos := 24 * cap + 22 - rem
      (stg = 2 ∨ stg = 3) → fi ≤ 5 → ss ≤ 1 → bi ≤ cap → (ss = 1 → bi < cap) →
      val < 2 ^ bi → pw = 2 ^ bi →
      n < 2 ^ cap → Δ < 2 ^ cap → b < 2 ^ cap → m < 2 ^ cap → cand < 2 ^ cap →
      hlen ≤ 24 * cap + 21 →
      ∃ s1, DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
          (rem + 1)
          ((stg, input.length, L, pos, fi, ss), (bi, val, pw, ok),
            (ie, n, Δ, b, m, cand, hlen)) s1 ∧
        HCHdrValidOut cap subSmax input s1 := by
  intro L subSmax PosMax
  have hLle : L ≤ input.length + 1 := by
    have := Nat.log2_le_self input.length; dsimp only [L]; omega
  have hB1 : ∀ (stg pos fi ss bi hlen : ℕ) (val pw n Δ b m cand : ℕ) (ok ie : Bool),
      stg ≤ 5 → pos ≤ 24 * cap + 22 → fi ≤ 5 → ss ≤ 1 → bi ≤ cap → hlen ≤ 24 * cap + 21 →
      val < 2 ^ (cap + 1) → pw ≤ 2 ^ (cap + 1) →
      n < 2 ^ cap → Δ < 2 ^ cap → b < 2 ^ cap → m < 2 ^ cap → cand < 2 ^ cap →
      (encHCHdrReadState ((stg, input.length, L, pos, fi, ss), (bi, val, pw, ok),
        (ie, n, Δ, b, m, cand, hlen))).length ≤ subSmax := by
    intro stg pos fi ss bi hlen val pw n Δ b m cand ok ie hstg hpos hfi hss hbi hhlen
      hval hpw hn hΔ hb hm hcand
    have hpow : 2 ^ cap ≤ 2 ^ (cap + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ cap)
    exact length_encHCHdrReadState_le
      (B1 := input.length + 24 * cap + 30) (B2 := cap + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hval hpw (hn.trans_le hpow) (hΔ.trans_le hpow) (hb.trans_le hpow) (hm.trans_le hpow)
      (hcand.trans_le hpow)
  intro rem
  induction rem with
  | zero =>
    dsimp only
    intro _ stg fi ss bi val pw n Δ b m cand hlen ok ie hstg hfi hss hbi _ hval hpw
      hn hΔ hb hm hcand hhlen
    simp only [Nat.sub_zero]
    have hval' : val < 2 ^ (cap + 1) :=
      hval.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hpw' : pw ≤ 2 ^ (cap + 1) := by
      rw [hpw]; exact Nat.pow_le_pow_right two_pos (by omega)
    have hfailSz : (encHCHdrReadState ((5, input.length, L, 24 * cap + 22, fi, ss),
        (0, 0, 1, false), (ie, n, Δ, b, m, cand, hlen))).length ≤ subSmax :=
      hB1 5 (24 * cap + 22) fi ss 0 hlen 0 1 n Δ b m cand false ie
        le_rfl le_rfl hfi hss (Nat.zero_le _) hhlen (by positivity)
        (Nat.one_le_pow _ _ two_pos) hn hΔ hb hm hcand
    have hcurSz := hB1 stg (24 * cap + 22) fi ss bi hlen val pw n Δ b m cand ok ie
      (by omega) le_rfl hfi hss hbi hhlen hval' hpw' hn hΔ hb hm hcand
    refine ⟨((5, input.length, L, 24 * cap + 22, fi, ss), (0, 0, 1, false),
        (ie, n, Δ, b, m, cand, hlen)), ?_, hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩
    rcases hstg with rfl | rfl
    · refine DetSubRun.of_readInput (pos := 24 * cap + 22) hcurSz rfl rfl
        (by dsimp only [PosMax]; omega) ?_
      have hgt : 24 * cap + 20 < 24 * cap + 22 := by omega
      rw [hcHdrNext_stage2]; dsimp only [L]
      simp only [← hcap, hgt, ↓reduceIte]
      exact DetSubRun.of_done rfl hfailSz
    · refine DetSubRun.of_readInput (pos := 24 * cap + 22) hcurSz rfl rfl
        (by dsimp only [PosMax]; omega) ?_
      have hgt : 24 * cap + 21 < 24 * cap + 22 := by omega
      rw [hcHdrNext_stage3]; dsimp only [L]
      simp only [← hcap, hgt, ↓reduceIte]
      exact DetSubRun.of_done rfl hfailSz
  | succ rem ih =>
    dsimp only
    intro hrem stg fi ss bi val pw n Δ b m cand hlen ok ie hstg hfi hss hbi hss1 hval hpw
      hn hΔ hb hm hcand hhlen
    set pos := 24 * cap + 22 - (rem + 1)
    have hpos_le : pos ≤ 24 * cap + 21 := by omega
    have hpos_succ : pos + 1 = 24 * cap + 22 - rem := by omega
    have hval' : val < 2 ^ (cap + 1) :=
      hval.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hpw' : pw ≤ 2 ^ (cap + 1) := by
      rw [hpw]; exact Nat.pow_le_pow_right two_pos (by omega)
    have hcurSz := hB1 stg pos fi ss bi hlen val pw n Δ b m cand ok ie
      (by omega) (by omega) hfi hss hbi hhlen hval' hpw' hn hΔ hb hm hcand
    have hfailSz : (encHCHdrReadState ((5, input.length, L, pos, fi, ss),
        (0, 0, 1, false), (ie, n, Δ, b, m, cand, hlen))).length ≤ subSmax :=
      hB1 5 pos fi ss 0 hlen 0 1 n Δ b m cand false ie
        le_rfl (by omega) hfi hss (Nat.zero_le _) hhlen (by positivity)
        (Nat.one_le_pow _ _ two_pos) hn hΔ hb hm hcand
    have hfailRun : DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap)
        input subSmax PosMax (rem + 1)
        ((5, input.length, L, pos, fi, ss), (0, 0, 1, false),
          (ie, n, Δ, b, m, cand, hlen))
        ((5, input.length, L, pos, fi, ss), (0, 0, 1, false),
          (ie, n, Δ, b, m, cand, hlen)) :=
      (DetSubRun.of_done rfl hfailSz).mono (Nat.zero_le _)
    have hPosLe : pos ≤ PosMax := by dsimp only [PosMax]; omega
    rcases hstg with rfl | rfl
    · by_cases hgt : 24 * cap + 20 < pos
      · refine ⟨_, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
            rw [hcHdrNext_stage2]; dsimp only [L]
            simp only [← hcap, hgt, ↓reduceIte]
            exact hfailRun), hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩
      · cases hrep : input[pos]? with
        | none =>
          refine ⟨_, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
              rw [hcHdrNext_stage2]; dsimp only [L]
              simp only [← hcap, hgt, hrep, ↓reduceIte]
              exact hfailRun), hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩
        | some bit =>
          cases bit with
          | false =>
            by_cases hfi5 : fi = 5
            · subst hfi5
              have hvalC : val < 2 ^ cap := hval.trans_le (Nat.pow_le_pow_right two_pos hbi)
              have hdoneSz : (encHCHdrReadState ((4, input.length, L, pos + 1, 5, 0),
                  (0, 0, 1, true), (ie, n, Δ, b, m, val, pos + 1))).length ≤ subSmax :=
                hB1 4 (pos + 1) 5 0 0 (pos + 1) 0 1 n Δ b m val true ie
                  (by omega) (by omega) le_rfl (Nat.zero_le _) (Nat.zero_le _) (by omega)
                  (by positivity) (Nat.one_le_pow _ _ two_pos) hn hΔ hb hm hvalC
              refine ⟨((4, input.length, L, pos + 1, 5, 0), (0, 0, 1, true),
                  (ie, n, Δ, b, m, val, pos + 1)),
                DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                    rw [hcHdrNext_stage2]; dsimp only [L]
                    simp only [← hcap, hgt, hrep, ↓reduceIte]
                    exact (DetSubRun.of_done rfl hdoneSz).mono (Nat.zero_le _)),
                hdoneSz, rfl, rfl,
                fun _ => ⟨by dsimp only [hcHdrHlen]; omega, hn, hΔ, hb, hm, hvalC⟩⟩
            · refine ⟨_, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                  rw [hcHdrNext_stage2]; dsimp only [L]
                  simp only [← hcap, hgt, hrep, hfi5, ↓reduceIte]
                  exact hfailRun), hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩
          | true =>
            obtain ⟨s1, hrun, hr⟩ := ih (by omega) 3 fi ss bi val pw n Δ b m cand hlen ok ie
              (Or.inr rfl) hfi hss hbi hss1 hval hpw hn hΔ hb hm hcand hhlen
            refine ⟨s1, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                rw [hcHdrNext_stage2]; dsimp only [L]
                simp only [← hcap, hgt, hrep, hpos_succ, ↓reduceIte]
                exact hrun), hr⟩
    · have hnotgt : ¬ (24 * cap + 21 < pos) := by omega
      cases hrep : input[pos]? with
      | none =>
        refine ⟨_, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
            rw [hcHdrNext_stage3]; dsimp only [L]
            simp only [← hcap, hnotgt, hrep, ↓reduceIte]
            exact hfailRun), hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩
      | some bit =>
        by_cases hfi5 : fi < 5
        · by_cases hss0 : ss = 0
          · subst hss0
            cases bit with
            | false =>
              by_cases hfi0 : fi = 0
              · subst hfi0
                by_cases hbi1 : bi = 1
                · obtain ⟨s1, hrun, hr⟩ := ih (by omega) 2 1 0 0 0 1 n Δ b m cand hlen false
                    (decide (val = 1)) (Or.inl rfl) (by omega) (Nat.zero_le _) (Nat.zero_le _)
                    (by omega) (by decide) rfl hn hΔ hb hm hcand hhlen
                  refine ⟨s1, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                      rw [hcHdrNext_stage3]; dsimp only [L]
                      simp only [← hcap, hnotgt, hrep, hbi1, hpos_succ, ↓reduceIte]
                      exact hrun), hr⟩
                · refine ⟨_, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                      rw [hcHdrNext_stage3]; dsimp only [L]
                      simp only [← hcap, hnotgt, hrep, hbi1, ↓reduceIte]
                      exact hfailRun), hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩
              · have hvalC : val < 2 ^ cap := hval.trans_le (Nat.pow_le_pow_right two_pos hbi)
                let nv := hcHdrSetNat fi val (ie, n, Δ, b, m, cand, hlen)
                have hnv := hcHdrSetNat_bounds fi val cap (24 * cap + 21) ie n Δ b m cand hlen
                  hvalC hn hΔ hb hm hcand hhlen
                obtain ⟨s1, hrun, hr⟩ := ih (by omega) 2 (fi + 1) 0 0 0 1
                  nv.2.1 nv.2.2.1 nv.2.2.2.1 nv.2.2.2.2.1 nv.2.2.2.2.2.1 nv.2.2.2.2.2.2
                  false nv.1 (Or.inl rfl) (by omega) (Nat.zero_le _) (Nat.zero_le _)
                  (by omega) (by decide) rfl hnv.1 hnv.2.1 hnv.2.2.1 hnv.2.2.2.1 hnv.2.2.2.2.1
                  hnv.2.2.2.2.2
                refine ⟨s1, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                    rw [hcHdrNext_stage3]; dsimp only [L]
                    simp only [← hcap, hnotgt, hrep, hfi5, hfi0, hpos_succ, ↓reduceIte]
                    exact hrun), hr⟩
            | true =>
              by_cases hbiC : bi < cap
              · obtain ⟨s1, hrun, hr⟩ := ih (by omega) 2 fi 1 bi val pw n Δ b m cand hlen
                  false ie (Or.inl rfl) hfi le_rfl hbi (fun _ => hbiC) hval hpw hn hΔ hb hm
                  hcand hhlen
                refine ⟨s1, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                    rw [hcHdrNext_stage3]; dsimp only [L]
                    simp only [← hcap, hnotgt, hrep, hfi5, hbiC, Bool.true_eq_false, hpos_succ,
                      ↓reduceIte]
                    exact hrun), hr⟩
              · refine ⟨_, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                    rw [hcHdrNext_stage3]; dsimp only [L]
                    simp only [← hcap, hnotgt, hrep, hfi5, hbiC, Bool.true_eq_false, ↓reduceIte]
                    exact hfailRun), hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩
          · have hbiC : bi < cap := hss1 (by omega)
            let val' := if bit then val + pw else val
            have hval1 : val' < 2 ^ (bi + 1) := by
              dsimp only [val']; rw [hpw, pow_succ']; cases bit <;> simp <;> omega
            have hpw1 : pw + pw = 2 ^ (bi + 1) := by rw [hpw, pow_succ']; omega
            obtain ⟨s1, hrun, hr⟩ := ih (by omega) 2 fi 0 (bi + 1) val' (pw + pw) n Δ b m cand
              hlen false ie (Or.inl rfl) hfi (Nat.zero_le _) (by omega) (by omega) hval1 hpw1
              hn hΔ hb hm hcand hhlen
            refine ⟨s1, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                rw [hcHdrNext_stage3]; dsimp only [L]
                simp only [← hcap, hnotgt, hrep, hfi5, hss0, hpos_succ, ↓reduceIte]
                exact hrun), hr⟩
        · by_cases hbiC : bi < cap
          · let val' := if bit then val + pw else val
            have hval1 : val' < 2 ^ (bi + 1) := by
              dsimp only [val']; rw [hpw, pow_succ']; cases bit <;> simp <;> omega
            have hpw1 : pw + pw = 2 ^ (bi + 1) := by rw [hpw, pow_succ']; omega
            obtain ⟨s1, hrun, hr⟩ := ih (by omega) 2 5 0 (bi + 1) val' (pw + pw) n Δ b m cand
              hlen false ie (Or.inl rfl) le_rfl (Nat.zero_le _) (by omega) (by omega) hval1 hpw1
              hn hΔ hb hm hcand hhlen
            refine ⟨s1, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                rw [hcHdrNext_stage3]; dsimp only [L]
                simp only [← hcap, hnotgt, hrep, hfi5, hbiC, hpos_succ, ↓reduceIte]
                exact hrun), hr⟩
          · refine ⟨_, DetSubRun.of_readInput (pos := pos) hcurSz rfl rfl hPosLe (by
                rw [hcHdrNext_stage3]; dsimp only [L]
                simp only [← hcap, hnotgt, hrep, hfi5, hbiC, ↓reduceIte]
                exact hfailRun), hfailSz, rfl, rfl, fun h => by simp [hcHdrOk] at h⟩

private theorem hcHdrRead_run_any_aux (cCap cap : ℕ) (hcCap : 1 ≤ cCap) (input : List Bool)
    (hcap : cap = cCap * (Nat.log2 input.length + 1) + 20) :
    let L := Nat.log2 input.length + 1
    let subSmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
    let PosMax := input.length + 24 * cap + 30
    let fuel := input.length + L + 24 * cap + 30
    ∃ s1, DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
        fuel hcHdrInit s1 ∧
      HCHdrValidOut cap subSmax input s1 := by
  intro L subSmax PosMax fuel
  have hLle : L ≤ input.length + 1 := by
    have := Nat.log2_le_self input.length; dsimp only [L]; omega
  have hL_le_cap : L ≤ cap := by
    have : L ≤ cCap * L := Nat.le_mul_of_pos_left L (by omega)
    dsimp only [L] at this ⊢; omega
  obtain ⟨s1, h23, hres⟩ := hcHdr_stage23_any cCap cap input hcap
    (24 * cap + 22) le_rfl 2 0 0 0 0 1 0 0 0 0 0 0 false false
    (Or.inl rfl) (by omega) (Nat.zero_le _) (Nat.zero_le _) (by omega) (by decide) rfl
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (Nat.zero_le _)
  simp only [Nat.sub_self] at h23
  have hst1 := hcHdr_stage1 cCap input subSmax PosMax (24 * cap + 22 + 1)
    (fun ll hll v hv => by
      have hlv : v < 2 ^ (cap + 1) := by
        have hlt : input.length < 2 ^ L := by
          by_cases h0 : input.length = 0
          · rw [h0]; positivity
          · exact Nat.lt_log2_self
        exact (hv.trans_lt hlt).trans_le (Nat.pow_le_pow_right two_pos (by omega))
      exact length_encHCHdrReadState_le
        (B1 := input.length + 24 * cap + 30) (B2 := cap + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hlv (Nat.one_le_pow _ _ two_pos) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity))
    h23
  have hst0 := hcHdr_stage0 cCap input subSmax PosMax
    (Nat.log2 input.length + 1 + (24 * cap + 22 + 1)) (by dsimp only [PosMax]; omega)
    (fun k hk => length_encHCHdrReadState_le
      (B1 := input.length + 24 * cap + 30) (B2 := cap + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by positivity) (Nat.one_le_pow _ _ two_pos) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity))
    hst1
  exact ⟨s1, hst0.mono (by dsimp only [fuel, L]; omega), hres⟩

/-- Unconditional time/space specification of `HCHdrReadState` on **every** `input : List Bool`. -/
theorem hcHdrRead_run_any (cCap : ℕ) (hcCap : 1 ≤ cCap) (input : List Bool) :
    let L := Nat.log2 input.length + 1
    let cap := cCap * L + 20
    let subSmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
    let PosMax := input.length + 24 * cap + 30
    let fuel := input.length + L + 24 * cap + 30
    ∃ s1, DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
        fuel hcHdrInit s1 ∧
      HCHdrValidOut cap subSmax input s1 :=
  hcHdrRead_run_any_aux cCap (cCap * (Nat.log2 input.length + 1) + 20) hcCap input rfl

/-- Helper: outer-framed bits of `w` without the trailing `false` delimiter. -/
private def outerBits (w : List Bool) : List Bool := w.flatMap (fun b => [true, b])

private theorem frame_append_eq_outerBits (u v : List Bool) :
    frame (u ++ v) = outerBits u ++ frame v := by
  simp [frame, outerBits, List.flatMap_append, List.append_assoc]

private theorem length_outerBits (w : List Bool) : (outerBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b ws ih => simp [outerBits]; omega

private theorem hcHdr_run_outerBits_bits (cCap : ℕ) (input : List Bool) (subSmax PosMax : ℕ)
    (fi : ℕ) (hfi : fi < 5) (vals : HCHdrVals) (w rest : List Bool)
    (pos bi val tRest : ℕ) {s1 : HCHdrReadState}
    (hdrop : input.drop pos = outerBits (w.flatMap (fun b => [true, b])) ++ rest)
    (hbi : bi + w.length ≤ cCap * (Nat.log2 input.length + 1) + 20)
    (hposB : pos + 4 * w.length ≤ 24 * (cCap * (Nat.log2 input.length + 1) + 20) + 20)
    (hPosMax : 24 * (cCap * (Nat.log2 input.length + 1) + 20) + 22 ≤ PosMax)
    (hSz : ∀ stg pos' ss bi' val' pw',
      (stg = 2 ∨ stg = 3) → pos' ≤ pos + 4 * w.length → ss ≤ 1 → bi' ≤ bi + w.length →
      val' < 2 ^ bi' → pw' = 2 ^ bi' →
      (encHCHdrReadState ((stg, input.length, Nat.log2 input.length + 1, pos', fi, ss),
        (bi', val', pw', false), vals)).length ≤ subSmax)
    (hval : val < 2 ^ bi)
    (hCont : DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      tRest ((2, input.length, Nat.log2 input.length + 1, pos + 4 * w.length, fi, 0),
        (bi + w.length, val + 2 ^ bi * decodeHashWord w, 2 ^ (bi + w.length), false), vals) s1) :
    DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      (4 * w.length + tRest)
      ((2, input.length, Nat.log2 input.length + 1, pos, fi, 0),
        (bi, val, 2 ^ bi, false), vals) s1 := by
  induction w generalizing pos bi val with
  | nil =>
    simpa [decodeHashWord_eq] using hCont
  | cons bit ws ih =>
    have h0 : input[pos]? = some true := by
      have h1 : input[pos]? = (input.drop pos)[0]? := by simp
      rw [h1, hdrop]; rfl
    have h1 : input[pos + 1]? = some true := by
      have h1' : input[pos + 1]? = (input.drop pos)[1]? := by simp [List.getElem?_drop]
      rw [h1', hdrop]; rfl
    have h2 : input[pos + 2]? = some true := by
      have h2' : input[pos + 2]? = (input.drop pos)[2]? := by simp [List.getElem?_drop]
      rw [h2', hdrop]; rfl
    have h3 : input[pos + 3]? = some bit := by
      have h3' : input[pos + 3]? = (input.drop pos)[3]? := by simp [List.getElem?_drop]
      rw [h3', hdrop]; rfl
    have hdrop4 : input.drop (pos + 4) = outerBits (ws.flatMap (fun b => [true, b])) ++ rest := by
      have : input.drop (pos + 4) = (input.drop pos).drop 4 := by simp [List.drop_drop]
      rw [this, hdrop]; rfl
    let val' := if bit then val + 2 ^ bi else val
    have hval' : val' < 2 ^ (bi + 1) := by
      dsimp only [val']; rw [pow_succ']; cases bit <;> simp <;> omega
    have hpw2 : 2 ^ bi + 2 ^ bi = 2 ^ (bi + 1) := by rw [pow_succ']; omega
    have hdec : val + 2 ^ bi * decodeHashWord (bit :: ws) =
        val' + 2 ^ (bi + 1) * decodeHashWord ws := by
      rw [decodeHashWord_cons, pow_succ']
      dsimp only [val']; cases bit <;> simp <;> ring
    have hrec := ih (pos + 4) (bi + 1) val' hdrop4
      (by simp only [List.length_cons] at hbi; omega)
      (by simp only [List.length_cons] at hposB; omega)
      (fun stg pos' ss bi' val0 pw0 hstg hpos' hss hbi' hv0 hp0 =>
        hSz stg pos' ss bi' val0 pw0 hstg (by simp only [List.length_cons]; omega) hss
          (by simp only [List.length_cons]; omega) hv0 hp0)
      hval' (by
        have heq1 : pos + 4 + 4 * ws.length = pos + 4 * (bit :: ws).length := by simp; omega
        have heq2 : bi + 1 + ws.length = bi + (bit :: ws).length := by simp; omega
        rw [heq1, heq2, ← hdec]; exact hCont)
    have hfeq : 4 * (bit :: ws).length + tRest = (((4 * ws.length + tRest) + 1) + 1) + 1 + 1 := by
      simp only [List.length_cons]; omega
    rw [hfeq]
    have hnot1 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 20 < pos) := by
      simp only [List.length_cons] at hposB; omega
    have hnot2 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 21 < pos + 1) := by
      simp only [List.length_cons] at hposB; omega
    have hnot3 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 20 < pos + 2) := by
      simp only [List.length_cons] at hposB; omega
    have hnot4 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 21 < pos + 3) := by
      simp only [List.length_cons] at hposB; omega
    have hbiLt : bi < cCap * (Nat.log2 input.length + 1) + 20 := by
      simp only [List.length_cons] at hbi; omega
    refine DetSubRun.of_readInput (pos := pos) (hSz 2 pos 0 bi val (2 ^ bi) (Or.inl rfl) (by omega)
      (Nat.zero_le _) (Nat.le_add_right _ _) hval rfl) rfl rfl (by omega) ?_
    rw [hcHdrNext_stage2]; simp only [hnot1, h0, ↓reduceIte]
    refine DetSubRun.of_readInput (pos := pos + 1) (hSz 3 (pos + 1) 0 bi val (2 ^ bi) (Or.inr rfl)
      (by simp only [List.length_cons]; omega) (Nat.zero_le _) (Nat.le_add_right _ _) hval rfl)
      rfl rfl (by omega) ?_
    rw [hcHdrNext_stage3]; simp only [hnot2, h1, hfi, hbiLt, Bool.true_eq_false, ↓reduceIte]
    refine DetSubRun.of_readInput (pos := pos + 2) (hSz 2 (pos + 2) 1 bi val (2 ^ bi) (Or.inl rfl)
      (by simp only [List.length_cons]; omega) le_rfl (Nat.le_add_right _ _) hval rfl)
      rfl rfl (by omega) ?_
    rw [hcHdrNext_stage2]; simp only [hnot3, h2, ↓reduceIte]
    refine DetSubRun.of_readInput (pos := pos + 3) (hSz 3 (pos + 3) 1 bi val (2 ^ bi) (Or.inr rfl)
      (by simp only [List.length_cons]; omega) le_rfl (Nat.le_add_right _ _) hval rfl)
      rfl rfl (by omega) ?_
    rw [hcHdrNext_stage3]; simp only [hnot4, h3, hfi, Nat.one_ne_zero, hpw2, ↓reduceIte]
    have hpos4 : pos + 1 + 1 + 1 + 1 = pos + 4 := by omega
    simpa only [hpos4, val'] using hrec

private theorem hcHdr_run_outerBits_framed (cCap : ℕ) (input : List Bool) (subSmax PosMax : ℕ)
    (fi : ℕ) (hfi : fi < 5) (vals : HCHdrVals) (w rest : List Bool)
    (pos tRest : ℕ) {s1 : HCHdrReadState}
    (hdrop : input.drop pos = outerBits (frame w) ++ rest)
    (hwLen : w.length ≤ cCap * (Nat.log2 input.length + 1) + 20)
    (hfi0 : fi = 0 → w.length = 1)
    (hposB : pos + 2 * (frame w).length ≤ 24 * (cCap * (Nat.log2 input.length + 1) + 20) + 20)
    (hPosMax : 24 * (cCap * (Nat.log2 input.length + 1) + 20) + 22 ≤ PosMax)
    (hSz : ∀ stg pos' ss bi' val' pw',
      (stg = 2 ∨ stg = 3) → pos' ≤ pos + 2 * (frame w).length → ss ≤ 1 → bi' ≤ w.length →
      val' < 2 ^ bi' → pw' = 2 ^ bi' →
      (encHCHdrReadState ((stg, input.length, Nat.log2 input.length + 1, pos', fi, ss),
        (bi', val', pw', false), vals)).length ≤ subSmax)
    (hCont : DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      tRest ((2, input.length, Nat.log2 input.length + 1, pos + 2 * (frame w).length, fi + 1, 0),
        (0, 0, 1, false),
        if fi = 0 then (decide (decodeHashWord w = 1), vals.2.1, vals.2.2.1, vals.2.2.2.1,
          vals.2.2.2.2.1, vals.2.2.2.2.2.1, vals.2.2.2.2.2.2)
        else hcHdrSetNat fi (decodeHashWord w) vals) s1) :
    DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      (2 * (frame w).length + tRest)
      ((2, input.length, Nat.log2 input.length + 1, pos, fi, 0), (0, 0, 1, false), vals) s1 := by
  have hdrop' : input.drop pos =
      outerBits (w.flatMap (fun b => [true, b])) ++ ([true, false] ++ rest) := by
    rw [hdrop]; simp [frame, outerBits, List.flatMap_append, List.append_assoc]
  have hlenF : 2 * (frame w).length = 4 * w.length + 2 := by rw [length_frame]; omega
  rw [hlenF] at hposB hCont ⊢
  rw [show 4 * w.length + 2 + tRest = 4 * w.length + (tRest + 1 + 1) by omega]
  refine hcHdr_run_outerBits_bits cCap input subSmax PosMax fi hfi vals w ([true, false] ++ rest)
    pos 0 0 (tRest + 1 + 1) hdrop' (by omega) (by omega) hPosMax
    (fun stg pos' ss bi' val' pw' hstg hpos' hss hbi' hv hp =>
      hSz stg pos' ss bi' val' pw' hstg (by rw [length_frame]; omega) hss (by omega) hv hp)
    (by decide) ?_
  simp only [zero_add, pow_zero, one_mul]
  have hlen4 : (outerBits (w.flatMap (fun b => [true, b]))).length = 4 * w.length := by
    rw [length_outerBits]
    have hfm : ∀ l : List Bool, (l.flatMap (fun b => [true, b])).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]; omega
    rw [hfm]; omega
  have hdrop4 : input.drop (pos + 4 * w.length) = [true, false] ++ rest := by
    have : input.drop (pos + 4 * w.length) = (input.drop pos).drop (4 * w.length) := by
      simp [List.drop_drop]
    rw [this, hdrop', List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append]
  have h0 : input[pos + 4 * w.length]? = some true := by
    have h1 : input[pos + 4 * w.length]? = (input.drop (pos + 4 * w.length))[0]? := by simp
    rw [h1, hdrop4]; rfl
  have h1 : input[pos + 4 * w.length + 1]? = some false := by
    have h1' : input[pos + 4 * w.length + 1]? = (input.drop (pos + 4 * w.length))[1]? := by
      simp [List.getElem?_drop]
    rw [h1', hdrop4]; rfl
  have hnot1 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 20 < pos + 4 * w.length) := by
    omega
  have hnot2 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 21 <
      pos + 4 * w.length + 1) := by
    omega
  refine DetSubRun.of_readInput (pos := pos + 4 * w.length)
    (hSz 2 (pos + 4 * w.length) 0 w.length (decodeHashWord w) (2 ^ w.length) (Or.inl rfl)
      (by rw [length_frame]; omega) (Nat.zero_le _) le_rfl (decodeHashWord_lt_two_pow w) rfl)
    rfl rfl (by omega) ?_
  rw [hcHdrNext_stage2]; simp only [hnot1, h0, ↓reduceIte]
  refine DetSubRun.of_readInput (pos := pos + 4 * w.length + 1)
    (hSz 3 (pos + 4 * w.length + 1) 0 w.length (decodeHashWord w) (2 ^ w.length) (Or.inr rfl)
      (by rw [length_frame]; omega) (Nat.zero_le _) le_rfl (decodeHashWord_lt_two_pow w) rfl)
    rfl rfl (by omega) ?_
  rw [hcHdrNext_stage3]; simp only [hnot2, h1, hfi, ↓reduceIte]
  have hpos2 : pos + 4 * w.length + 1 + 1 = pos + (4 * w.length + 2) := by omega
  by_cases h0f : fi = 0
  · subst h0f
    simp only [hfi0 rfl, ↓reduceIte] at hCont ⊢
    simpa only [hpos2] using hCont
  · simp only [h0f, ↓reduceIte] at hCont ⊢
    simpa only [hpos2] using hCont

private theorem hcHdr_run_frame_cand (cCap : ℕ) (input : List Bool) (subSmax PosMax : ℕ)
    (vals : HCHdrVals) (w rest : List Bool) (pos bi val : ℕ)
    (hdrop : input.drop pos = frame w ++ rest)
    (hbi : bi + w.length ≤ cCap * (Nat.log2 input.length + 1) + 20)
    (hposB : pos + (frame w).length ≤ 24 * (cCap * (Nat.log2 input.length + 1) + 20) + 21)
    (hPosMax : 24 * (cCap * (Nat.log2 input.length + 1) + 20) + 22 ≤ PosMax)
    (hSz : ∀ stg pos' bi' val' pw',
      (stg = 2 ∨ stg = 3) → pos' ≤ pos + (frame w).length → bi' ≤ bi + w.length →
      val' < 2 ^ bi' → pw' = 2 ^ bi' →
      (encHCHdrReadState ((stg, input.length, Nat.log2 input.length + 1, pos', 5, 0),
        (bi', val', pw', false), vals)).length ≤ subSmax)
    (hDoneSz : (encHCHdrReadState
        ((4, input.length, Nat.log2 input.length + 1, pos + (frame w).length, 5, 0),
          (0, 0, 1, true),
          (vals.1, vals.2.1, vals.2.2.1, vals.2.2.2.1, vals.2.2.2.2.1,
            val + 2 ^ bi * decodeHashWord w, pos + (frame w).length))).length ≤ subSmax)
    (hval : val < 2 ^ bi) :
    DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax
      (frame w).length
      ((2, input.length, Nat.log2 input.length + 1, pos, 5, 0), (bi, val, 2 ^ bi, false), vals)
      ((4, input.length, Nat.log2 input.length + 1, pos + (frame w).length, 5, 0), (0, 0, 1, true),
        (vals.1, vals.2.1, vals.2.2.1, vals.2.2.2.1, vals.2.2.2.2.1,
          val + 2 ^ bi * decodeHashWord w, pos + (frame w).length)) := by
  induction w generalizing pos bi val with
  | nil =>
    have h0 : input[pos]? = some false := by
      have h1 : input[pos]? = (input.drop pos)[0]? := by simp
      rw [h1, hdrop]; rfl
    have hnot : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 20 < pos) := by
      simp only [frame_nil, List.length_singleton] at hposB; omega
    simp only [frame_nil, List.length_singleton, decodeHashWord_eq, List.zipIdx_nil, List.foldl_nil,
      mul_zero, add_zero] at hDoneSz ⊢
    refine DetSubRun.of_readInput (pos := pos)
      (hSz 2 pos bi val (2 ^ bi) (Or.inl rfl) (by simp) (by simp) hval rfl)
      rfl rfl (by omega) ?_
    rw [hcHdrNext_stage2]; simp only [hnot, h0, ↓reduceIte]
    exact DetSubRun.of_done rfl hDoneSz
  | cons bit ws ih =>
    have h0 : input[pos]? = some true := by
      have h1 : input[pos]? = (input.drop pos)[0]? := by simp
      rw [h1, hdrop]; rfl
    have h1 : input[pos + 1]? = some bit := by
      have h1' : input[pos + 1]? = (input.drop pos)[1]? := by simp [List.getElem?_drop]
      rw [h1', hdrop]; rfl
    have hdrop2 : input.drop (pos + 2) = frame ws ++ rest := by
      have : input.drop (pos + 2) = (input.drop pos).drop 2 := by simp [List.drop_drop]
      rw [this, hdrop]; rfl
    let val' := if bit then val + 2 ^ bi else val
    have hval' : val' < 2 ^ (bi + 1) := by
      dsimp only [val']; rw [pow_succ']; cases bit <;> simp <;> omega
    have hpw2 : 2 ^ bi + 2 ^ bi = 2 ^ (bi + 1) := by rw [pow_succ']; omega
    have hdec : val + 2 ^ bi * decodeHashWord (bit :: ws) =
        val' + 2 ^ (bi + 1) * decodeHashWord ws := by
      rw [decodeHashWord_cons, pow_succ']
      dsimp only [val']; cases bit <;> simp <;> ring
    have hlenF : (frame (bit :: ws)).length = (frame ws).length + 2 := by
      simp only [length_frame, List.length_cons]; omega
    have hrec := ih (pos + 2) (bi + 1) val' hdrop2
      (by simp only [List.length_cons] at hbi; omega)
      (by rw [hlenF] at hposB; omega)
      (fun stg pos' bi' val0 pw0 hstg hpos' hbi' hv0 hp0 =>
        hSz stg pos' bi' val0 pw0 hstg (by rw [hlenF]; omega)
          (by simp only [List.length_cons]; omega) hv0 hp0)
      (by
        have heq : pos + 2 + (frame ws).length = pos + (frame (bit :: ws)).length := by
          rw [hlenF]; omega
        rw [heq, ← hdec]; exact hDoneSz)
      hval'
    have hnot1 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 20 < pos) := by
      rw [hlenF, length_frame] at hposB; omega
    have hnot2 : ¬ (24 * (cCap * (Nat.log2 input.length + 1) + 20) + 21 < pos + 1) := by
      rw [hlenF, length_frame] at hposB; omega
    have hbiLt : bi < cCap * (Nat.log2 input.length + 1) + 20 := by
      simp only [List.length_cons] at hbi; omega
    rw [hlenF]
    refine DetSubRun.of_readInput (pos := pos) (hSz 2 pos bi val (2 ^ bi) (Or.inl rfl)
      (by rw [hlenF]; omega) (Nat.le_add_right _ _) hval rfl) rfl rfl (by omega) ?_
    rw [hcHdrNext_stage2]; simp only [hnot1, h0, ↓reduceIte]
    refine DetSubRun.of_readInput (pos := pos + 1)
      (hSz 3 (pos + 1) bi val (2 ^ bi) (Or.inr rfl) (by rw [hlenF]; omega)
        (Nat.le_add_right _ _) hval rfl) rfl rfl (by omega) ?_
    rw [hcHdrNext_stage3]; simp only [hnot2, h1, lt_self_iff_false, hbiLt, hpw2, ↓reduceIte]
    have hpos2 : pos + 1 + 1 = pos + 2 := by omega
    have htot : pos + 2 + (frame ws).length = pos + ((frame ws).length + 2) := by omega
    simpa only [hpos2, htot, ← hdec, val'] using hrec

private theorem hcHdrRead_run_valid_aux (cCap cap : ℕ) (hcCap : 1 ≤ cCap) (isEval : Bool)
    (x : List Bool) (Δ b : ℕ) (hs : List ℕ) (cand : ℕ)
    (hcap : cap = cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenN : (encNat x.length).length ≤ cap)
    (hLenΔ : (encNat Δ).length ≤ cap)
    (hLenB : (encNat b).length ≤ cap)
    (hLenM : (encNat hs.length).length ≤ cap)
    (hLenC : (encNat cand).length ≤ cap) :
    let input := hashCompQuery isEval x Δ b hs cand
    let L := Nat.log2 input.length + 1
    let subSmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
    let PosMax := input.length + 24 * cap + 30
    let fuel := input.length + L + 24 * cap + 30
    let hlen := (frame (encHCHdr (isEval, x.length, Δ, b, hs.length, cand))).length
    DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax fuel
      hcHdrInit
      ((4, input.length, L, hlen, 5, 0), (0, 0, 1, true),
        (isEval, x.length, Δ, b, hs.length, cand, hlen)) := by
  intro input L subSmax PosMax fuel hlen
  let payload := x ++ encodeHashList b hs
  have hLle : L ≤ input.length + 1 := by
    have := Nat.log2_le_self input.length; dsimp only [L]; omega
  have hL_le_cap : L ≤ cap := by
    have : L ≤ cCap * L := Nat.le_mul_of_pos_left L (by omega)
    dsimp only [L, input] at this ⊢; omega
  have hlt : ∀ u : ℕ, (encNat u).length ≤ cap → u < 2 ^ cap := fun u hu => by
    have h1 : u < 2 ^ u.size := Nat.lt_size_self u
    have h2 : u.size ≤ cap := by simpa [encNat_apply, Nat.size_eq_bits_len] using hu
    exact h1.trans_le (Nat.pow_le_pow_right two_pos h2)
  have hNlt := hlt x.length hLenN; have hΔlt := hlt Δ hLenΔ
  have hBlt := hlt b hLenB; have hMlt := hlt hs.length hLenM; have hClt := hlt cand hLenC
  have hSzGen : ∀ (stg pos fi ss bi val pw n0 Δ0 b0 m0 cand0 hlen0 : ℕ) (ok ie : Bool),
      stg ≤ 5 → pos ≤ 24 * cap + 21 → fi ≤ 5 → ss ≤ 1 → bi ≤ cap → hlen0 ≤ 24 * cap + 21 →
      val < 2 ^ (cap + 1) → pw ≤ 2 ^ (cap + 1) →
      n0 < 2 ^ cap → Δ0 < 2 ^ cap → b0 < 2 ^ cap → m0 < 2 ^ cap → cand0 < 2 ^ cap →
      (encHCHdrReadState ((stg, input.length, L, pos, fi, ss), (bi, val, pw, ok),
        (ie, n0, Δ0, b0, m0, cand0, hlen0))).length ≤ subSmax := by
    intro stg pos fi ss bi val pw n0 Δ0 b0 m0 cand0 hlen0 ok ie hstg hpos hfi hss hbi hhlen
      hval hpw hn0 hΔ0 hb0 hm0 hc0
    have hpow : 2 ^ cap ≤ 2 ^ (cap + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ cap)
    exact length_encHCHdrReadState_le
      (B1 := input.length + 24 * cap + 30) (B2 := cap + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hval hpw (hn0.trans_le hpow) (hΔ0.trans_le hpow) (hb0.trans_le hpow) (hm0.trans_le hpow)
      (hc0.trans_le hpow)
  let w0 := frame [isEval]
  let w1 := frame (encNat x.length)
  let w2 := frame (encNat Δ)
  let w3 := frame (encNat b)
  let w4 := frame (encNat hs.length)
  let w5 := encNat cand
  have hdecomp : input =
      outerBits w0 ++ outerBits w1 ++ outerBits w2 ++ outerBits w3 ++ outerBits w4 ++
        frame w5 ++ payload := by
    dsimp only [input, hashCompQuery_eq, encPair_apply, encHCHdr_eq, encBool_apply, encBits_apply,
      w0, w1, w2, w3, w4, w5, payload]
    simp only [frame_append_eq_outerBits, List.append_assoc]
  have hp0 : 2 * w0.length = 6 := by simp [w0]
  have hp1 : 2 * w1.length ≤ 4 * cap + 2 := by dsimp only [w1]; rw [length_frame]; omega
  have hp2 : 2 * w2.length ≤ 4 * cap + 2 := by dsimp only [w2]; rw [length_frame]; omega
  have hp3 : 2 * w3.length ≤ 4 * cap + 2 := by dsimp only [w3]; rw [length_frame]; omega
  have hp4 : 2 * w4.length ≤ 4 * cap + 2 := by dsimp only [w4]; rw [length_frame]; omega
  have hp5 : (frame w5).length ≤ 2 * cap + 1 := by dsimp only [w5]; rw [length_frame]; omega
  have hhlenEq : hlen = 2 * w0.length + 2 * w1.length + 2 * w2.length + 2 * w3.length +
      2 * w4.length + (frame w5).length := by
    have h1 : frame (encHCHdr (isEval, x.length, Δ, b, hs.length, cand)) =
        outerBits w0 ++ outerBits w1 ++ outerBits w2 ++ outerBits w3 ++ outerBits w4 ++
          frame w5 := by
      dsimp only [encHCHdr_eq, encPair_apply, encBool_apply, w0, w1, w2, w3, w4, w5]
      simp only [frame_append_eq_outerBits, List.append_assoc]
    dsimp only [hlen]
    rw [h1]
    simp only [List.length_append, length_outerBits]
  have hhlenLe : hlen ≤ 24 * cap + 21 := by rw [hhlenEq]; omega
  let p1 := 2 * w0.length
  let p2 := p1 + 2 * w1.length
  let p3 := p2 + 2 * w2.length
  let p4 := p3 + 2 * w3.length
  let p5 := p4 + 2 * w4.length
  have hdrop0 : input.drop 0 =
      outerBits w0 ++ (outerBits w1 ++ outerBits w2 ++ outerBits w3 ++ outerBits w4 ++
        frame w5 ++ payload) := by
    rw [List.drop_zero, hdecomp]; simp only [List.append_assoc]
  have hdrop1 : input.drop p1 =
      outerBits w1 ++ (outerBits w2 ++ outerBits w3 ++ outerBits w4 ++ frame w5 ++ payload) := by
    have hdec1 : input = outerBits w0 ++ (outerBits w1 ++
        (outerBits w2 ++ outerBits w3 ++ outerBits w4 ++ frame w5 ++ payload)) := by
      rw [hdecomp]; simp only [List.append_assoc]
    rw [hdec1, List.drop_append_of_le_length (by dsimp only [p1]; rw [length_outerBits]),
      List.drop_of_length_le (by dsimp only [p1]; rw [length_outerBits]), List.nil_append]
  have hdrop2 : input.drop p2 =
      outerBits w2 ++ (outerBits w3 ++ outerBits w4 ++ frame w5 ++ payload) := by
    have : input.drop p2 = (input.drop p1).drop (2 * w1.length) := by simp [p2, List.drop_drop]
    rw [this, hdrop1, List.drop_append_of_le_length (by rw [length_outerBits]),
      List.drop_of_length_le (by rw [length_outerBits]), List.nil_append]
    simp only [List.append_assoc]
  have hdrop3 : input.drop p3 = outerBits w3 ++ (outerBits w4 ++ frame w5 ++ payload) := by
    have : input.drop p3 = (input.drop p2).drop (2 * w2.length) := by simp [p3, List.drop_drop]
    rw [this, hdrop2, List.drop_append_of_le_length (by rw [length_outerBits]),
      List.drop_of_length_le (by rw [length_outerBits]), List.nil_append]
    simp only [List.append_assoc]
  have hdrop4 : input.drop p4 = outerBits w4 ++ (frame w5 ++ payload) := by
    have : input.drop p4 = (input.drop p3).drop (2 * w3.length) := by simp [p4, List.drop_drop]
    rw [this, hdrop3, List.drop_append_of_le_length (by rw [length_outerBits]),
      List.drop_of_length_le (by rw [length_outerBits]), List.nil_append]
    simp only [List.append_assoc]
  have hdrop5 : input.drop p5 = frame w5 ++ payload := by
    have : input.drop p5 = (input.drop p4).drop (2 * w4.length) := by simp [p5, List.drop_drop]
    rw [this, hdrop4, List.drop_append_of_le_length (by rw [length_outerBits]),
      List.drop_of_length_le (by rw [length_outerBits]), List.nil_append]
  have hp5eq : p5 + (frame w5).length = hlen := by dsimp only [p5, p4, p3, p2, p1]; omega
  have hR5 := hcHdr_run_frame_cand cCap input subSmax PosMax
    (isEval, x.length, Δ, b, hs.length, 0, 0) w5 payload p5 0 0 hdrop5
    (by dsimp only [w5]; rw [← hcap]; omega)
    (by dsimp only [p5, p4, p3, p2, p1]; rw [← hcap]; omega)
    (by dsimp only [PosMax]; rw [← hcap]; omega)
    (fun stg pos' bi' val' pw' hstg hpos' hbi' hv hp =>
      hSzGen stg pos' 5 0 bi' val' pw' x.length Δ b hs.length 0 0 false isEval (by omega)
        (by dsimp only [p5, p4, p3, p2, p1] at hpos'; omega) le_rfl (Nat.zero_le _)
        (by dsimp only [w5] at hbi'; omega) (Nat.zero_le _)
        (hv.trans_le (Nat.pow_le_pow_right two_pos (by dsimp only [w5] at hbi'; omega)))
        (by rw [hp]; exact Nat.pow_le_pow_right two_pos (by dsimp only [w5] at hbi'; omega))
        hNlt hΔlt hBlt hMlt (by positivity))
    (by
      simp only [zero_add, pow_zero, one_mul, w5, decodeHashWord_encNat, hp5eq]
      exact hSzGen 4 hlen 5 0 0 0 1 x.length Δ b hs.length cand hlen true isEval
        (by omega) hhlenLe le_rfl (Nat.zero_le _) (Nat.zero_le _) hhlenLe (by positivity)
        (Nat.one_le_pow _ _ two_pos) hNlt hΔlt hBlt hMlt hClt)
    (by decide)
  simp only [zero_add, pow_zero, one_mul, w5, decodeHashWord_encNat, hp5eq] at hR5
  have hR4 := hcHdr_run_outerBits_framed cCap input subSmax PosMax 4 (by omega)
    (isEval, x.length, Δ, b, 0, 0, 0) (encNat hs.length) (frame w5 ++ payload) p4
    (frame w5).length hdrop4 (by rw [← hcap]; exact hLenM) (by omega)
    (by
      change p4 + 2 * w4.length ≤ _
      dsimp only [p4, p3, p2, p1]; rw [← hcap]; omega)
    (by dsimp only [PosMax]; rw [← hcap]; omega)
    (fun stg pos' ss bi' val' pw' hstg hpos' hss hbi' hv hp =>
      hSzGen stg pos' 4 ss bi' val' pw' x.length Δ b 0 0 0 false isEval (by omega)
        (by
          have hpos'' : pos' ≤ p4 + 2 * w4.length := hpos'
          dsimp only [p4, p3, p2, p1] at hpos''; omega) (by omega) hss
        (hbi'.trans hLenM) (Nat.zero_le _)
        (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
        (by rw [hp]; exact Nat.pow_le_pow_right two_pos (by omega))
        hNlt hΔlt hBlt (by positivity) (by positivity))
    (by
      simp only [decodeHashWord_encNat, hcHdrSetNat, OfNat.ofNat_ne_zero,
        Nat.reduceEqDiff, ↓reduceIte]
      exact hR5)
  have hR3 := hcHdr_run_outerBits_framed cCap input subSmax PosMax 3 (by omega)
    (isEval, x.length, Δ, 0, 0, 0, 0) (encNat b) (outerBits w4 ++ frame w5 ++ payload) p3
    (2 * w4.length + (frame w5).length) hdrop3 (by rw [← hcap]; exact hLenB) (by omega)
    (by
      change p3 + 2 * w3.length ≤ _
      dsimp only [p3, p2, p1]; rw [← hcap]; omega)
    (by dsimp only [PosMax]; rw [← hcap]; omega)
    (fun stg pos' ss bi' val' pw' hstg hpos' hss hbi' hv hp =>
      hSzGen stg pos' 3 ss bi' val' pw' x.length Δ 0 0 0 0 false isEval (by omega)
        (by
          have hpos'' : pos' ≤ p3 + 2 * w3.length := hpos'
          dsimp only [p3, p2, p1] at hpos''; omega) (by omega) hss
        (hbi'.trans hLenB) (Nat.zero_le _)
        (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
        (by rw [hp]; exact Nat.pow_le_pow_right two_pos (by omega))
        hNlt hΔlt (by positivity) (by positivity) (by positivity))
    (by
      simp only [decodeHashWord_encNat, hcHdrSetNat, OfNat.ofNat_ne_zero,
        Nat.reduceEqDiff, ↓reduceIte]
      exact hR4)
  have hR2 := hcHdr_run_outerBits_framed cCap input subSmax PosMax 2 (by omega)
    (isEval, x.length, 0, 0, 0, 0, 0) (encNat Δ)
    (outerBits w3 ++ outerBits w4 ++ frame w5 ++ payload) p2
    (2 * w3.length + (2 * w4.length + (frame w5).length)) hdrop2 (by rw [← hcap]; exact hLenΔ)
    (by omega)
    (by
      change p2 + 2 * w2.length ≤ _
      dsimp only [p2, p1]; rw [← hcap]; omega)
    (by dsimp only [PosMax]; rw [← hcap]; omega)
    (fun stg pos' ss bi' val' pw' hstg hpos' hss hbi' hv hp =>
      hSzGen stg pos' 2 ss bi' val' pw' x.length 0 0 0 0 0 false isEval (by omega)
        (by
          have hpos'' : pos' ≤ p2 + 2 * w2.length := hpos'
          dsimp only [p2, p1] at hpos''; omega) (by omega) hss
        (hbi'.trans hLenΔ) (Nat.zero_le _)
        (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
        (by rw [hp]; exact Nat.pow_le_pow_right two_pos (by omega))
        hNlt (by positivity) (by positivity) (by positivity) (by positivity))
    (by
      simp only [decodeHashWord_encNat, hcHdrSetNat, OfNat.ofNat_ne_zero,
        Nat.reduceEqDiff, ↓reduceIte]
      exact hR3)
  have hR1 := hcHdr_run_outerBits_framed cCap input subSmax PosMax 1 (by omega)
    (isEval, 0, 0, 0, 0, 0, 0) (encNat x.length)
    (outerBits w2 ++ outerBits w3 ++ outerBits w4 ++ frame w5 ++ payload) p1
    (2 * w2.length + (2 * w3.length + (2 * w4.length + (frame w5).length))) hdrop1
    (by rw [← hcap]; exact hLenN) (by omega)
    (by
      change p1 + 2 * w1.length ≤ _
      dsimp only [p1]; rw [← hcap]; omega)
    (by dsimp only [PosMax]; rw [← hcap]; omega)
    (fun stg pos' ss bi' val' pw' hstg hpos' hss hbi' hv hp =>
      hSzGen stg pos' 1 ss bi' val' pw' 0 0 0 0 0 0 false isEval (by omega)
        (by
          have hpos'' : pos' ≤ p1 + 2 * w1.length := hpos'
          dsimp only [p1] at hpos''; omega) (by omega) hss
        (hbi'.trans hLenN) (Nat.zero_le _)
        (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
        (by rw [hp]; exact Nat.pow_le_pow_right two_pos (by omega))
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
    (by
      simp only [decodeHashWord_encNat, hcHdrSetNat, Nat.reduceEqDiff, ↓reduceIte]
      exact hR2)
  have hR0 := hcHdr_run_outerBits_framed cCap input subSmax PosMax 0 (by omega)
    (false, 0, 0, 0, 0, 0, 0) [isEval]
    (outerBits w1 ++ outerBits w2 ++ outerBits w3 ++ outerBits w4 ++ frame w5 ++ payload) 0
    (2 * w1.length + (2 * w2.length + (2 * w3.length + (2 * w4.length + (frame w5).length))))
    hdrop0 (by simp) (fun _ => rfl) (by simp only [length_frame, List.length_singleton]; omega)
    (by dsimp only [PosMax]; rw [← hcap]; omega)
    (fun stg pos' ss bi' val' pw' hstg hpos' hss hbi' hv hp => by
      have hbi1 : bi' ≤ 1 := by simpa using hbi'
      exact hSzGen stg pos' 0 ss bi' val' pw' 0 0 0 0 0 0 false false (by omega)
        (by simp only [length_frame, List.length_singleton] at hpos'; omega) (by omega) hss
        (by omega) (Nat.zero_le _)
        (hv.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
        (by rw [hp]; exact Nat.pow_le_pow_right two_pos (by omega))
        (by positivity) (by positivity) (by positivity) (by positivity) (by positivity))
    (by
      have hie : decide (decodeHashWord [isEval] = 1) = isEval := by cases isEval <;> decide
      simp only [hie, zero_add, ↓reduceIte]
      exact hR1)
  have hst1 := hcHdr_stage1 cCap input subSmax PosMax
    (2 * w0.length + (2 * w1.length + (2 * w2.length + (2 * w3.length +
      (2 * w4.length + (frame w5).length)))))
    (fun ll hll v hv => by
      have hlv : v < 2 ^ (cap + 1) := by
        have hlt0 : input.length < 2 ^ L := by
          by_cases h0 : input.length = 0
          · rw [h0]; positivity
          · exact Nat.lt_log2_self
        exact (hv.trans_lt hlt0).trans_le (Nat.pow_le_pow_right two_pos (by omega))
      exact length_encHCHdrReadState_le
        (B1 := input.length + 24 * cap + 30) (B2 := cap + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hlv (Nat.one_le_pow _ _ two_pos) (by positivity) (by positivity) (by positivity)
        (by positivity) (by positivity))
    hR0
  have hst0 := hcHdr_stage0 cCap input subSmax PosMax
    (Nat.log2 input.length + 1 + (2 * w0.length + (2 * w1.length + (2 * w2.length +
      (2 * w3.length + (2 * w4.length + (frame w5).length))))))
    (by dsimp only [PosMax]; omega)
    (fun k hk => length_encHCHdrReadState_le
      (B1 := input.length + 24 * cap + 30) (B2 := cap + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by positivity) (Nat.one_le_pow _ _ two_pos) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity))
    hst1
  exact hst0.mono (by dsimp only [fuel, L]; omega)

/-- Exact decoding specification of `HCHdrReadState` on any valid `hashCompQuery` whose six header
fields fit within `cap = cCap * (Nat.log2 input.length + 1) + 20` bits. -/
theorem hcHdrRead_run_valid (cCap : ℕ) (hcCap : 1 ≤ cCap) (isEval : Bool) (x : List Bool)
    (Δ b : ℕ) (hs : List ℕ) (cand : ℕ)
    (hLenN : (encNat x.length).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenΔ : (encNat Δ).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenB : (encNat b).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenM : (encNat hs.length).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenC : (encNat cand).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20) :
    let input := hashCompQuery isEval x Δ b hs cand
    let L := Nat.log2 input.length + 1
    let cap := cCap * L + 20
    let subSmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
    let PosMax := input.length + 24 * cap + 30
    let fuel := input.length + L + 24 * cap + 30
    let hlen := (frame (encHCHdr (isEval, x.length, Δ, b, hs.length, cand))).length
    DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input subSmax PosMax fuel
      hcHdrInit
      ((4, input.length, L, hlen, 5, 0), (0, 0, 1, true),
        (isEval, x.length, Δ, b, hs.length, cand, hlen)) :=
  hcHdrRead_run_valid_aux cCap _ hcCap isEval x Δ b hs cand rfl hLenN hLenΔ hLenB hLenM hLenC

end HCHdrReader

/-! ### Semantic API Lemmas -/

theorem encHCHdrCtrl_eq :
    encHCHdrCtrl =
      encPair encNat (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))) :=
  rfl

theorem encHCHdrAcc_eq :
    encHCHdrAcc = encPair encNat (encPair encNat (encPair encNat encBool)) := rfl

theorem encHCHdrVals_eq :
    encHCHdrVals =
      encPair encBool (encPair encNat (encPair encNat (encPair encNat
        (encPair encNat (encPair encNat encNat))))) := rfl

theorem encHCHdrReadState_eq :
    encHCHdrReadState = encPair encHCHdrCtrl (encPair encHCHdrAcc encHCHdrVals) := rfl

theorem hcHdrDone_eq (s : HCHdrReadState) : hcHdrDone s = decide (4 ≤ s.1.1) := rfl

theorem hcHdrAct_eq (s : HCHdrReadState) :
    hcHdrAct s =
      let stage := s.1.1
      if stage = 0 then .readInput s.1.2.1
      else if stage = 2 ∨ stage = 3 then .readInput s.1.2.2.2.1
      else .nop := rfl

end Papers.arxiv_2512_09374
