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

public import Papers.arxiv_2512_09374.CircuitAuxPDASurface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Table `PolyTimeLinSpace` Bounded Surface Transition Evaluators

Provides computable boolean evaluators `acceptSurfaceBool`, `applyTapeBool`, `matchSurfaceBool`,
`stayStepBool`, and `pushPopStepBool` for `AuxPDA.withEmptyStackHalt` bounded surface transitions
under `surfaceEquivFin`, together with exact `_iff` correctness and `PolyTimeLinSpace` proofs.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean

/-! ### 4. Constant-Table `PolyTimeLinSpace` Bounded Surface Transition Evaluators -/

section SurfaceTransitions

/-- Boolean test for `b.IsAcceptingEmpty` on a surface code `u`. -/
@[expose] def acceptSurfaceBool (mStack mState u : ℕ) : Bool :=
  decide (surfOut u = 1) && decide (surfTop mStack u = 0) && decide (surfSt mStack mState u = 0)

theorem acceptSurfaceBool_iff {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ) (u : Fin (surfCard mStack mState k input.length s)) :
    acceptSurfaceBool mStack mState u.val = true ↔
      ((surfaceEquivFin eStack eState input s).symm u).IsAcceptingEmpty := by
  have hf := surfaceEquivFin_symm_fields eStack eState input s u
  set b := (surfaceEquivFin eStack eState input s).symm u
  simp only [acceptSurfaceBool, Bool.and_eq_true, decide_eq_true_eq,
    BoundedSurfaceCfg.IsAcceptingEmpty, BoundedSurfaceCfg.IsAccepting]
  rw [← hf.1, ← hf.2.1, ← hf.2.2.1]
  cases ho : b.outputSummary <;> cases ht : b.topSym <;> cases hs : b.state <;>
    simp [outSummaryEquivFin_empty, outSummaryEquivFin_accept, outSummaryEquivFin_other,
      optEquivFin_none, optEquivFin_some]

theorem acceptSurfaceBool_ptls (mStack mState : ℕ) :
    PolyTimeLinSpace (acceptSurfaceBool mStack mState) encNat encBool := by
  have hu := PolyTimeLinSpace.id (encA := encNat)
  have h1 := (hu.natMod (.const 3)).eq (.const 1)
  have h2 := ((hu.natDiv (.const 3)).natMod (.const (mStack + 1))).eq (.const 0)
  have h3 := (((hu.natDiv (.const 3)).natDiv (.const (mStack + 1))).natMod
    (.const (mState + 2))).eq (.const 0)
  exact ((h1.boolAnd h2).boolAnd h3).of_fun_eq fun _ => rfl

/-- Pure `ℕ` arithmetic test matching `applyBoundedTapes? act u newTop = some v` given
`P3 = 3 ^ (2 * s + 1)` and `pCodeU = pow3VecCode k (2 * s + 1) P3 wpU`. -/
@[expose] def applyTapeBool {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (act : Turing.Action k Bool (Option State)) (newTop : Option StackSym)
    (n s P3 u v pCodeU : ℕ) : Bool :=
  let W := 2 * s + 1
  let outU := surfOut u; let outV := surfOut v
  let outExp :=
    if outU = 0 then (outSummaryEquivFin (OutputSummary.empty.append act.output)).val
    else if outU = 1 then (outSummaryEquivFin (OutputSummary.accept.append act.output)).val
    else (outSummaryEquivFin (OutputSummary.other.append act.output)).val
  let topExp := (optEquivFin eStack newTop).val
  let stExp := (optEquivFin (optEquivFin eState) act.state).val
  let ipU := surfIP mStack mState n u
  let ipExp := match act.inputTape with
    | .zero => ipU
    | .pos => if ipU < n + 1 then ipU + 1 else ipU
    | .neg => ipU - 1
  let wpU := surfWp mStack mState k n s u; let wpV := surfWp mStack mState k n s v
  let wtU := surfWt mStack mState k n s u; let wtV := surfWt mStack mState k n s v
  decide (outV = outExp) && decide (surfTop mStack v = topExp) &&
  decide (surfSt mStack mState v = stExp) && decide (surfIP mStack mState n v = ipExp) &&
  ((List.finRange k).map fun i : Fin k =>
    let wiU := (wpU / W ^ i.val) % W
    let wiV := (wpV / W ^ i.val) % W
    let hPos := match (act.workTapes i).2 with
      | .zero => decide (wiV = wiU)
      | .pos => decide (wiU < 2 * s) && decide (wiV = wiU + 1)
      | .neg => decide (0 < wiU) && decide (wiV + 1 = wiU)
    let tiU := (wtU / P3 ^ i.val) % P3
    let tiV := (wtV / P3 ^ i.val) % P3
    let piU := (pCodeU / P3 ^ i.val) % P3
    let hTape := match (act.workTapes i).1 with
      | none => decide (tiV = tiU)
      | some sym => decide (tiV = updateBase3 tiU piU (optBoolEquivFin sym).val)
    hPos && hTape).all _root_.id

/-- Test whether surface code `u` matches `(q, inSym, workSyms, topSym)` given `P3`, `pCodeU`, and
the already-read `inSymU : Option Bool`. -/
@[expose] def matchSurfaceBool {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (q : Option State) (inS : Option Bool) (wS : Fin k → Option Bool) (topS : Option StackSym)
    (n s P3 u pCodeU : ℕ) (inSymU : Option Bool) : Bool :=
  let wtU := surfWt mStack mState k n s u
  decide (surfSt mStack mState u = (optEquivFin (optEquivFin eState) (some q)).val) &&
  decide (inSymU = inS) &&
  decide (surfTop mStack u = (optEquivFin eStack topS).val) &&
  ((List.finRange k).map fun i : Fin k =>
    let tiU := (wtU / P3 ^ i.val) % P3
    let piU := (pCodeU / P3 ^ i.val) % P3
    decide ((tiU / piU) % 3 = (optBoolEquivFin (wS i)).val)).all _root_.id

theorem applyTapeBool_iff {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ)
    (act : Turing.Action k Bool (Option State)) (newTop : Option StackSym)
    (u v : Fin (surfCard mStack mState k input.length s)) :
    let e := surfaceEquivFin (k := k) eStack eState input s
    let P3 := 3 ^ (2 * s + 1)
    let pCodeU := pow3VecCode k (2 * s + 1) P3 (surfWp mStack mState k input.length s u.val)
    applyTapeBool eStack eState act newTop input.length s P3 u.val v.val pCodeU = true ↔
      applyBoundedTapes? act (e.symm u) newTop = some (e.symm v) := by
  intro e P3 pCodeU
  set bu := e.symm u
  set bv := e.symm v
  have hfu := surfaceEquivFin_symm_fields eStack eState input s u
  have hfv := surfaceEquivFin_symm_fields eStack eState input s v
  have houtEq : (surfOut v.val =
      if surfOut u.val = 0 then (outSummaryEquivFin (OutputSummary.empty.append act.output)).val
      else if surfOut u.val = 1 then
        (outSummaryEquivFin (OutputSummary.accept.append act.output)).val
      else (outSummaryEquivFin (OutputSummary.other.append act.output)).val) ↔
      bv.outputSummary = bu.outputSummary.append act.output := by
    rw [← hfu.1, ← hfv.1]
    cases bu.outputSummary <;> cases bv.outputSummary <;> rcases act.output with _ | _ | _ <;>
      simp [outSummaryEquivFin_empty, outSummaryEquivFin_accept, outSummaryEquivFin_other,
        OutputSummary.append]
  have htopEq : (surfTop mStack v.val = (optEquivFin eStack newTop).val) ↔ bv.topSym = newTop := by
    rw [← hfv.2.1, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have hstEq : (surfSt mStack mState v.val = (optEquivFin (optEquivFin eState) act.state).val) ↔
      bv.state = act.state := by
    rw [← hfv.2.2.1, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have hipEq : (surfIP mStack mState input.length v.val =
      match act.inputTape with
      | .zero => surfIP mStack mState input.length u.val
      | .pos => if surfIP mStack mState input.length u.val < input.length + 1 then
          surfIP mStack mState input.length u.val + 1 else surfIP mStack mState input.length u.val
      | .neg => surfIP mStack mState input.length u.val - 1) ↔
      bv.inputPos = moveInputPos bu.inputPos act.inputTape := by
    rw [← hfu.2.2.2.1, ← hfv.2.2.2.1, Fin.ext_iff]
    have hle : bu.inputPos.val ≤ input.length + 1 := Nat.lt_succ_iff.mp bu.inputPos.isLt
    cases act.inputTape with
    | zero =>
      change (bv.inputPos.val = bu.inputPos.val) ↔
        bv.inputPos.val = (moveInputPos bu.inputPos 0).val
      rw [Turing.moveInputPos_zero]
    | pos =>
      change (bv.inputPos.val = if bu.inputPos.val < input.length + 1 then bu.inputPos.val + 1
          else bu.inputPos.val) ↔ bv.inputPos.val = (moveInputPos bu.inputPos 1).val
      have hpos := Turing.val_moveInputPos_eq bu.inputPos 1
      have hval : (moveInputPos bu.inputPos 1).val =
          if bu.inputPos.val < input.length + 1 then bu.inputPos.val + 1 else bu.inputPos.val := by
        simp only [SignType.coe_one] at hpos; split_ifs <;> omega
      rw [hval]
    | neg =>
      change (bv.inputPos.val = bu.inputPos.val - 1) ↔
        bv.inputPos.val = (moveInputPos bu.inputPos (-1)).val
      have hneg := Turing.val_moveInputPos_eq bu.inputPos (-1)
      have hval : (moveInputPos bu.inputPos (-1)).val = bu.inputPos.val - 1 := by
        simp only [SignType.coe_neg, SignType.coe_one] at hneg; omega
      rw [hval]
  have hWpos : 0 < 2 * s + 1 := by omega
  have hAllEq : (∀ i : Fin k,
      (match (act.workTapes i).2 with
        | .zero => (surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) =
            (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) % (2 * s + 1)
        | .pos => (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) < 2 * s ∧
          (surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) % (2 * s + 1) =
            (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) % (2 * s + 1) + 1
        | .neg => 0 < (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) ∧
          (surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) % (2 * s + 1) + 1 =
            (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) % (2 * s + 1)) ∧
      (match (act.workTapes i).1 with
        | none => (surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
            (surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3
        | some sym => (surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
            updateBase3 ((surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3)
              ((pCodeU / P3 ^ i.val) % P3) (optBoolEquivFin sym).val)) ↔
      ∃ hwin : ∀ i : Fin k, (bu.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s,
        bv.workTapePos = (fun i => ⟨(bu.workTapePos i).val + (act.workTapes i).2, hwin i⟩) ∧
        bv.workTapes = (fun i z =>
          if z = bu.workTapePos i then
            match (act.workTapes i).1 with | none => bu.workTapes i z | some sym => sym
          else bu.workTapes i z) := by
    have hTapeCode : ∀ (x : Fin (surfCard mStack mState k input.length s)) (i : Fin k),
        (surfWt mStack mState k input.length s x.val / P3 ^ i.val) % P3 =
          (finFunLittleEquivFin (2 * s + 1) 3 (by decide)
            (fun j => optBoolEquivFin ((e.symm x).workTapes i ((winEquivFin s).symm j)))).val := by
      intro x i
      have hfx := surfaceEquivFin_symm_fields eStack eState input s x
      have hlt : (surfWt mStack mState k input.length s x.val / P3 ^ i.val) % P3 <
          3 ^ (2 * s + 1) := Nat.mod_lt _ (by positivity)
      exact congrArg Fin.val ((finFunLittleEquivFin (2 * s + 1) 3 (by decide)).symm.injective
        (a₁ := ⟨_, hlt⟩) (by
          rw [Equiv.symm_apply_apply]
          funext j; apply Fin.ext
          rw [finFunLittleEquivFin_symm_val (by decide)]
          exact (hfx.2.2.2.2.2 i j).symm))
    have hPos1 : ∀ i : Fin k,
        (match (act.workTapes i).2 with
          | .zero => (winEquivFin s (bv.workTapePos i)).val = (winEquivFin s (bu.workTapePos i)).val
          | .pos => (winEquivFin s (bu.workTapePos i)).val < 2 * s ∧
              (winEquivFin s (bv.workTapePos i)).val = (winEquivFin s (bu.workTapePos i)).val + 1
          | .neg => 0 < (winEquivFin s (bu.workTapePos i)).val ∧
              (winEquivFin s (bv.workTapePos i)).val + 1 = (winEquivFin s (bu.workTapePos i)).val) ↔
        ((bu.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s ∧
          (bv.workTapePos i).val = (bu.workTapePos i).val + (act.workTapes i).2) := by
      intro i
      have huW := Turing.mem_window.mp (bu.workTapePos i).2
      have hvW := Turing.mem_window.mp (bv.workTapePos i).2
      cases (act.workTapes i).2 with
      | zero =>
        change (winEquivFin s (bv.workTapePos i)).val = (winEquivFin s (bu.workTapePos i)).val ↔
          (bu.workTapePos i).val + 0 ∈ Turing.window s ∧
            (bv.workTapePos i).val = (bu.workTapePos i).val + 0
        simp only [winEquivFin_val, Turing.mem_window, add_zero]
        constructor <;> intro h <;> omega
      | pos =>
        change ((winEquivFin s (bu.workTapePos i)).val < 2 * s ∧
            (winEquivFin s (bv.workTapePos i)).val = (winEquivFin s (bu.workTapePos i)).val + 1) ↔
          (bu.workTapePos i).val + 1 ∈ Turing.window s ∧
            (bv.workTapePos i).val = (bu.workTapePos i).val + 1
        simp only [winEquivFin_val, Turing.mem_window]
        constructor <;> intro h <;> omega
      | neg =>
        change (0 < (winEquivFin s (bu.workTapePos i)).val ∧
            (winEquivFin s (bv.workTapePos i)).val + 1 = (winEquivFin s (bu.workTapePos i)).val) ↔
          (bu.workTapePos i).val + (-1) ∈ Turing.window s ∧
            (bv.workTapePos i).val = (bu.workTapePos i).val + (-1)
        simp only [winEquivFin_val, Turing.mem_window]
        constructor <;> intro h <;> omega
    have hTape1 : ∀ i : Fin k,
        (match (act.workTapes i).1 with
          | none => (surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
              (surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3
          | some sym => (surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
              updateBase3 ((surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3)
                ((pCodeU / P3 ^ i.val) % P3) (optBoolEquivFin sym).val) ↔
        (bv.workTapes i = fun z =>
          if z = bu.workTapePos i then
            match (act.workTapes i).1 with | none => bu.workTapes i z | some sym => sym
          else bu.workTapes i z) := by
      intro i
      rw [hTapeCode v i, hTapeCode u i]
      cases hw : (act.workTapes i).1 with
      | none =>
        dsimp only
        rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
        constructor
        · intro h; funext z
          have hz := congrFun h (winEquivFin s z)
          simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] at hz
          simp only [ite_self]; exact hz
        · intro h; funext j; dsimp only [bv, bu] at h; rw [h]; simp only [ite_self]
      | some sym =>
        dsimp only
        have hpDigit : (pCodeU / P3 ^ i.val) % P3 =
            3 ^ (winEquivFin s (bu.workTapePos i)).val := by
          rw [pow3VecCode_digit hWpos rfl i, ← hfu.2.2.2.2.1 i]
        rw [hpDigit, ← finFunLittleEquivFin_update_base3, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
        constructor
        · intro h; funext z
          have hz := congrFun h (winEquivFin s z)
          by_cases hEq : z = bu.workTapePos i
          · subst hEq
            simp only [Equiv.symm_apply_apply, Function.update_self, Equiv.apply_eq_iff_eq] at hz
            simp only [↓reduceIte]; exact hz
          · have hne : winEquivFin s z ≠ winEquivFin s (bu.workTapePos i) :=
              fun hc => hEq ((winEquivFin s).injective hc)
            simp only [hEq, ↓reduceIte]
            simpa only [Function.update_of_ne hne, Equiv.symm_apply_apply,
              Equiv.apply_eq_iff_eq] using hz
        · intro h; funext j
          dsimp only [bv, bu] at h ⊢
          by_cases hj : j = winEquivFin s ((e.symm u).workTapePos i)
          · subst hj; rw [h]; simp only [Equiv.symm_apply_apply, ↓reduceIte, Function.update_self]
          · have hne : (winEquivFin s).symm j ≠ (e.symm u).workTapePos i :=
              fun hc => hj (by rw [← hc, Equiv.apply_symm_apply])
            rw [h]; simp only [hne, ↓reduceIte, Function.update_of_ne hj]
    constructor
    · intro hall
      have hP : ∀ i, (bu.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s ∧
          (bv.workTapePos i).val = (bu.workTapePos i).val + (act.workTapes i).2 := fun i => by
        have h1 := (hall i).1
        rw [← hfu.2.2.2.2.1 i, ← hfv.2.2.2.2.1 i] at h1
        exact (hPos1 i).mp h1
      refine ⟨fun i => (hP i).1, funext fun i => Subtype.ext (hP i).2,
        funext fun i => (hTape1 i).mp (hall i).2⟩
    · rintro ⟨hwin, hwpEq, hwtEq⟩ i
      have h1 := (hPos1 i).mpr ⟨hwin i, congrArg Subtype.val (congrFun hwpEq i)⟩
      rw [hfu.2.2.2.2.1 i, hfv.2.2.2.2.1 i] at h1
      exact ⟨h1, (hTape1 i).mpr (congrFun hwtEq i)⟩
  unfold applyTapeBool applyBoundedTapes?
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, id_eq]
  have hConv : ∀ i : Fin k,
      ((match (act.workTapes i).2 with
        | .zero => decide ((surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) = (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
              (2 * s + 1))
        | .pos => decide ((surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) < 2 * s) &&
          decide ((surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) = (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
              (2 * s + 1) + 1)
        | .neg => decide (0 < (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1)) &&
          decide ((surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) + 1 = (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
              (2 * s + 1))) = true ∧
      (match (act.workTapes i).1 with
        | none => decide ((surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
            (surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3)
        | some sym => decide ((surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
            updateBase3 ((surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3)
              ((pCodeU / P3 ^ i.val) % P3) (optBoolEquivFin sym).val)) = true) ↔
      ((match (act.workTapes i).2 with
        | .zero => (surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) = (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
              (2 * s + 1)
        | .pos => (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) < 2 * s ∧
          (surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) % (2 * s + 1) =
            (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) % (2 * s + 1) + 1
        | .neg => 0 < (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) %
            (2 * s + 1) ∧
          (surfWp mStack mState k input.length s v.val / (2 * s + 1) ^ i.val) % (2 * s + 1) + 1 =
            (surfWp mStack mState k input.length s u.val / (2 * s + 1) ^ i.val) % (2 * s + 1)) ∧
      (match (act.workTapes i).1 with
        | none => (surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
            (surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3
        | some sym => (surfWt mStack mState k input.length s v.val / P3 ^ i.val) % P3 =
            updateBase3 ((surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3)
              ((pCodeU / P3 ^ i.val) % P3) (optBoolEquivFin sym).val)) := by
    intro i; cases (act.workTapes i).2 <;> cases (act.workTapes i).1 <;> simp
  simp_rw [hConv, houtEq, htopEq, hstEq, hipEq, hAllEq]
  split_ifs with hwin
  · simp only [Option.some.injEq, BoundedSurfaceCfg.ext_iff]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _, h5, h6⟩
      exact ⟨h4.symm, h3.symm, h6.symm, h5.symm, h2.symm, h1.symm⟩
    · rintro ⟨h4, h3, h6, h5, h2, h1⟩
      exact ⟨⟨⟨⟨h1.symm, h2.symm⟩, h3.symm⟩, h4.symm⟩, hwin, h5.symm, h6.symm⟩
  · constructor
    · rintro ⟨_, hwin', _, _⟩; exact absurd hwin' hwin
    · intro h; cases h

theorem matchSurfaceBool_iff {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (input : List Bool) (s : ℕ)
    (q : Option State) (inS : Option Bool) (wS : Fin k → Option Bool) (topS : Option StackSym)
    (u : Fin (surfCard mStack mState k input.length s)) :
    let e := surfaceEquivFin (k := k) eStack eState input s
    let P3 := 3 ^ (2 * s + 1)
    let pCodeU := pow3VecCode k (2 * s + 1) P3 (surfWp mStack mState k input.length s u.val)
    matchSurfaceBool eStack eState q inS wS topS input.length s P3 u.val pCodeU
      (e.symm u).inputSymbol = true ↔
      (e.symm u).state = some q ∧ (e.symm u).inputSymbol = inS ∧
      (e.symm u).topSym = topS ∧ (e.symm u).workTapeSymbols = wS := by
  intro e P3 pCodeU
  set bu := e.symm u
  have hfu := surfaceEquivFin_symm_fields eStack eState input s u
  have hWpos : 0 < 2 * s + 1 := by omega
  unfold matchSurfaceBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, id_eq]
  have hst : (surfSt mStack mState u.val = (optEquivFin (optEquivFin eState) (some q)).val) ↔
      bu.state = some q := by rw [← hfu.2.2.1, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have htop : (surfTop mStack u.val = (optEquivFin eStack topS).val) ↔ bu.topSym = topS := by
    rw [← hfu.2.1, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  have hws : (∀ i : Fin k,
      (((surfWt mStack mState k input.length s u.val / P3 ^ i.val) % P3) /
        ((pCodeU / P3 ^ i.val) % P3)) % 3 = (optBoolEquivFin (wS i)).val) ↔
      bu.workTapeSymbols = wS := by
    rw [funext_iff]
    refine forall_congr' fun i => ?_
    rw [pow3VecCode_digit hWpos rfl i, ← hfu.2.2.2.2.1 i]
    have hcell := hfu.2.2.2.2.2 i (winEquivFin s (bu.workTapePos i))
    rw [Equiv.symm_apply_apply] at hcell
    rw [← hcell, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
    rfl
  rw [hst, htop, hws]
  tauto

/-- Constant finite list of all `.stay` transitions of `M.withEmptyStackHalt`. -/
noncomputable def stayTrList {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) :
    List (Option State × Option Bool × (Fin k → Option Bool) × Option StackSym ×
      Turing.Action k Bool (Option State)) := by
  classical
  let _ : Fintype StackSym := Fintype.ofEquiv _ eStack.symm
  let _ : Fintype State := Fintype.ofEquiv _ eState.symm
  exact (Finset.univ.filter fun t : Option State × Option Bool × (Fin k → Option Bool) ×
      Option StackSym × Turing.Action k Bool (Option State) =>
    M.withEmptyStackHalt.Tr t.1 t.2.1 t.2.2.1 t.2.2.2.1 ⟨t.2.2.2.2, .stay⟩).toList

/-- Constant finite list of all matched `.push γ` / `.pop` transition pairs of
`M.withEmptyStackHalt`. -/
noncomputable def pushPopTrList {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) :
    List (StackSym ×
      (Option State × Option Bool × (Fin k → Option Bool) × Option StackSym ×
        Turing.Action k Bool (Option State)) ×
      (Option State × Option Bool × (Fin k → Option Bool) ×
        Turing.Action k Bool (Option State))) := by
  classical
  let _ : Fintype StackSym := Fintype.ofEquiv _ eStack.symm
  let _ : Fintype State := Fintype.ofEquiv _ eState.symm
  exact (Finset.univ.filter fun t : StackSym ×
      (Option State × Option Bool × (Fin k → Option Bool) × Option StackSym ×
        Turing.Action k Bool (Option State)) ×
      (Option State × Option Bool × (Fin k → Option Bool) ×
        Turing.Action k Bool (Option State)) =>
    M.withEmptyStackHalt.Tr t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1
        ⟨t.2.1.2.2.2.2, .push t.1⟩ ∧
    M.withEmptyStackHalt.Tr t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 (some t.1)
        ⟨t.2.2.2.2.2, .pop⟩).toList

/-- Constant-table `PolyTimeLinSpace` evaluator for `u = v ∨ BoundedStayStep u v`. -/
@[expose] noncomputable def stayStepBool {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState)
    (n s P3 u v pCodeU : ℕ) (inSymU : Option Bool) : Bool :=
  decide (u = v) ||
  (stayTrList M eStack eState).any fun t =>
    matchSurfaceBool eStack eState t.1 t.2.1 t.2.2.1 t.2.2.2.1 n s P3 u pCodeU inSymU &&
    applyTapeBool eStack eState t.2.2.2.2 t.2.2.2.1 n s P3 u v pCodeU

/-- Constant-table `PolyTimeLinSpace` evaluator for
`(u = x ∧ v = y) ∨ BoundedPushPopStep u x y v`. -/
@[expose] noncomputable def pushPopStepBool {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState)
    (n s P3 u v x y pCodeU pCodeY : ℕ) (inSymU inSymY : Option Bool) : Bool :=
  (decide (u = x) && decide (v = y)) ||
  (pushPopTrList M eStack eState).any fun t =>
    matchSurfaceBool eStack eState t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1
      n s P3 u pCodeU inSymU &&
    applyTapeBool eStack eState t.2.1.2.2.2.2 (some t.1) n s P3 u x pCodeU &&
    matchSurfaceBool eStack eState t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 (some t.1)
      n s P3 y pCodeY inSymY &&
    applyTapeBool eStack eState t.2.2.2.2.2 t.2.1.2.2.2.1 n s P3 y v pCodeY

theorem stayStepBool_iff {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s : ℕ)
    (u v : Fin (surfCard mStack mState k input.length s)) :
    let e := surfaceEquivFin (k := k) eStack eState input s
    let P3 := 3 ^ (2 * s + 1)
    let pCodeU := pow3VecCode k (2 * s + 1) P3 (surfWp mStack mState k input.length s u.val)
    stayStepBool M eStack eState input.length s P3 u.val v.val pCodeU
      (e.symm u).inputSymbol = true ↔
      u = v ∨ M.withEmptyStackHalt.BoundedStayStep (e.symm u) (e.symm v) := by
  intro e P3 pCodeU
  unfold stayStepBool
  rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, boundedStayStep_iff]
  simp only [Bool.and_eq_true, Fin.ext_iff]
  constructor
  · rintro (heq | ⟨t, htMem, hMatch, hApp⟩)
    · exact Or.inl heq
    · right; right
      have htTr : M.withEmptyStackHalt.Tr t.1 t.2.1 t.2.2.1 t.2.2.2.1 ⟨t.2.2.2.2, .stay⟩ := by
        unfold stayTrList at htMem; simpa using htMem
      obtain ⟨h1, h2, h3, h4⟩ := (matchSurfaceBool_iff eStack eState input s _ _ _ _ u).mp hMatch
      have h5 := (applyTapeBool_iff eStack eState input s _ _ u v).mp hApp
      exact ⟨t.1, ⟨t.2.2.2.2, .stay⟩, h1, by rwa [h2, h3, h4], rfl, by rwa [h3]⟩
  · rintro (heq | (⟨_, hEq⟩ | ⟨q, act, hq, htr, hop, happ⟩))
    · exact Or.inl heq
    · left; exact congrArg Fin.val (e.symm.injective hEq.symm)
    · right
      refine ⟨(q, (e.symm u).inputSymbol, (e.symm u).workTapeSymbols, (e.symm u).topSym, act.tape),
        ?_, ?_, ?_⟩
      · unfold stayTrList
        simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        have hact : (⟨act.tape, .stay⟩ : AuxPDA.Action k Bool StackSym (Option State)) = act := by
          cases act; cases hop; rfl
        rw [hact]; exact htr
      · exact (matchSurfaceBool_iff eStack eState input s _ _ _ _ u).mpr ⟨hq, rfl, rfl, rfl⟩
      · exact (applyTapeBool_iff eStack eState input s _ _ u v).mpr happ

theorem pushPopStepBool_iff {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (input : List Bool) (s : ℕ)
    (u v x y : Fin (surfCard mStack mState k input.length s)) :
    let e := surfaceEquivFin (k := k) eStack eState input s
    let P3 := 3 ^ (2 * s + 1)
    let pCodeU := pow3VecCode k (2 * s + 1) P3 (surfWp mStack mState k input.length s u.val)
    let pCodeY := pow3VecCode k (2 * s + 1) P3 (surfWp mStack mState k input.length s y.val)
    pushPopStepBool M eStack eState input.length s P3 u.val v.val x.val y.val pCodeU pCodeY
      (e.symm u).inputSymbol (e.symm y).inputSymbol = true ↔
      (u = x ∧ v = y) ∨
        M.withEmptyStackHalt.BoundedPushPopStep (e.symm u) (e.symm x) (e.symm y) (e.symm v) := by
  intro e P3 pCodeU pCodeY
  unfold pushPopStepBool BoundedPushPopStep
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, List.any_eq_true]
  simp only [Bool.and_eq_true, Fin.ext_iff, boundedPushStep_iff, boundedPopStep_iff]
  constructor
  · rintro (heq | ⟨t, htMem, ⟨⟨⟨hMu, hAx⟩, hMy⟩, hAv⟩⟩)
    · exact Or.inl heq
    · right
      have htTr : M.withEmptyStackHalt.Tr t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1
            ⟨t.2.1.2.2.2.2, .push t.1⟩ ∧
          M.withEmptyStackHalt.Tr t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 (some t.1)
            ⟨t.2.2.2.2.2, .pop⟩ := by
        unfold pushPopTrList at htMem; simpa using htMem
      obtain ⟨hu1, hu2, hu3, hu4⟩ := (matchSurfaceBool_iff eStack eState input s _ _ _ _ u).mp hMu
      have hx5 := (applyTapeBool_iff eStack eState input s _ _ u x).mp hAx
      obtain ⟨hy1, hy2, hy3, hy4⟩ := (matchSurfaceBool_iff eStack eState input s _ _ _ _ y).mp hMy
      have hv5 := (applyTapeBool_iff eStack eState input s _ _ y v).mp hAv
      exact ⟨t.1, ⟨t.2.1.1, ⟨t.2.1.2.2.2.2, .push t.1⟩, hu1, by rw [hu2, hu3, hu4]; exact htTr.1,
        rfl, hx5⟩, hy3, ⟨t.2.2.1, ⟨t.2.2.2.2.2, .pop⟩, hy1, by rw [hy2, hy4]; exact htTr.2,
        rfl, by rwa [hu3]⟩⟩
  · rintro (heq | ⟨γ, ⟨q1, act1, hq1, htr1, hop1, hap1⟩, hyTop, ⟨q2, act2, hq2, htr2, hop2, hap2⟩⟩)
    · exact Or.inl heq
    · right
      refine ⟨(γ, (q1, (e.symm u).inputSymbol, (e.symm u).workTapeSymbols, (e.symm u).topSym,
          act1.tape), (q2, (e.symm y).inputSymbol, (e.symm y).workTapeSymbols, act2.tape)),
        ?_, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · unfold pushPopTrList
        simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        have ha1 :
            (⟨act1.tape, .push γ⟩ : AuxPDA.Action k Bool StackSym (Option State)) = act1 := by
          cases act1; cases hop1; rfl
        have ha2 : (⟨act2.tape, .pop⟩ : AuxPDA.Action k Bool StackSym (Option State)) = act2 := by
          cases act2; cases hop2; rfl
        rw [ha1, ha2]; exact ⟨htr1, htr2⟩
      · exact (matchSurfaceBool_iff eStack eState input s _ _ _ _ u).mpr ⟨hq1, rfl, rfl, rfl⟩
      · exact (applyTapeBool_iff eStack eState input s _ _ u x).mpr hap1
      · exact (matchSurfaceBool_iff eStack eState input s _ _ _ _ y).mpr ⟨hq2, rfl, hyTop, rfl⟩
      · exact (applyTapeBool_iff eStack eState input s _ _ y v).mpr hap2

/-- `applyTapeBool` is `PolyTimeLinSpace` in `((n, s, P3), (u, v, pCodeU))`. -/
theorem applyTapeBool_ptls {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (act : Turing.Action k Bool (Option State)) (newTop : Option StackSym) :
    PolyTimeLinSpace (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        applyTapeBool eStack eState act newTop p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encNat (encPair encNat encNat)) (encPair encNat (encPair encNat encNat)))
      encBool := by
  let encIn := encPair (encPair encNat (encPair encNat encNat))
    (encPair encNat (encPair encNat encNat))
  have h1 := PolyTimeLinSpace.fst (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair encNat (encPair encNat encNat))
  have h2 := PolyTimeLinSpace.snd (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair encNat (encPair encNat encNat))
  have hn := PolyTimeLinSpace.fst.comp h1
  have hs := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp h1
  have hP3 := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp h1
  have hu := PolyTimeLinSpace.fst.comp h2
  have hv := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp h2
  have hpC := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp h2
  let c (x : ℕ) : PolyTimeLinSpace (fun _ : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => x) encIn encNat := .const x
  have hW := ((c 2).natMul hs).natAdd (c 1)
  have hWk := hW.natPow k
  let sOut {f : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ → ℕ} (x : PolyTimeLinSpace f encIn encNat) :=
    x.natMod (c 3)
  let sTop {f : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ → ℕ} (x : PolyTimeLinSpace f encIn encNat) :=
    (x.natDiv (c 3)).natMod (c (mStack + 1))
  let sSt {f : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ → ℕ} (x : PolyTimeLinSpace f encIn encNat) :=
    ((x.natDiv (c 3)).natDiv (c (mStack + 1))).natMod (c (mState + 2))
  let sIP {f : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ → ℕ} (x : PolyTimeLinSpace f encIn encNat) :=
    (((x.natDiv (c 3)).natDiv (c (mStack + 1))).natDiv (c (mState + 2))).natMod (hn.natAdd (c 2))
  let sWp {f : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ → ℕ} (x : PolyTimeLinSpace f encIn encNat) :=
    ((((x.natDiv (c 3)).natDiv (c (mStack + 1))).natDiv (c (mState + 2))).natDiv
      (hn.natAdd (c 2))).natMod hWk
  let sWt {f : (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ → ℕ} (x : PolyTimeLinSpace f encIn encNat) :=
    ((((x.natDiv (c 3)).natDiv (c (mStack + 1))).natDiv (c (mState + 2))).natDiv
      (hn.natAdd (c 2))).natDiv hWk
  have houtExp := PolyTimeLinSpace.iteDecide ((sOut hu).eq (c 0))
    (c (outSummaryEquivFin (OutputSummary.empty.append act.output)).val)
    (PolyTimeLinSpace.iteDecide ((sOut hu).eq (c 1))
      (c (outSummaryEquivFin (OutputSummary.accept.append act.output)).val)
      (c (outSummaryEquivFin (OutputSummary.other.append act.output)).val))
  have hipU := sIP hu
  have hipExp : PolyTimeLinSpace (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      match act.inputTape with
      | .zero => surfIP mStack mState p.1.1 p.2.1
      | .pos => if surfIP mStack mState p.1.1 p.2.1 < p.1.1 + 1 then
          surfIP mStack mState p.1.1 p.2.1 + 1 else surfIP mStack mState p.1.1 p.2.1
      | .neg => surfIP mStack mState p.1.1 p.2.1 - 1) encIn encNat := by
    cases act.inputTape with
    | zero => exact hipU
    | pos => exact PolyTimeLinSpace.iteDecide (hipU.natLt hn.natSucc) hipU.natSucc hipU
    | neg => exact hipU.natPred
  have hHead := ((((sOut hv).eq houtExp).boolAnd
    ((sTop hv).eq (c (optEquivFin eStack newTop).val))).boolAnd
    ((sSt hv).eq (c (optEquivFin (optEquivFin eState) act.state).val))).boolAnd
    ((sIP hv).eq hipExp)
  have hTapes : PolyTimeLinSpace (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      ((List.finRange k).map fun i : Fin k =>
        let W := 2 * p.1.2.1 + 1
        let wiU := (surfWp mStack mState k p.1.1 p.1.2.1 p.2.1 / W ^ i.val) % W
        let wiV := (surfWp mStack mState k p.1.1 p.1.2.1 p.2.2.1 / W ^ i.val) % W
        let hPos := match (act.workTapes i).2 with
          | .zero => decide (wiV = wiU)
          | .pos => decide (wiU < 2 * p.1.2.1) && decide (wiV = wiU + 1)
          | .neg => decide (0 < wiU) && decide (wiV + 1 = wiU)
        let tiU := (surfWt mStack mState k p.1.1 p.1.2.1 p.2.1 / p.1.2.2 ^ i.val) % p.1.2.2
        let tiV := (surfWt mStack mState k p.1.1 p.1.2.1 p.2.2.1 / p.1.2.2 ^ i.val) % p.1.2.2
        let piU := (p.2.2.2 / p.1.2.2 ^ i.val) % p.1.2.2
        let hTape := match (act.workTapes i).1 with
          | none => decide (tiV = tiU)
          | some sym => decide (tiV = updateBase3 tiU piU (optBoolEquivFin sym).val)
        hPos && hTape).all _root_.id) encIn encBool := by
    refine PolyTimeLinSpace.all (List.finRange k) fun i => ?_
    have hwiU := ((sWp hu).natDiv (hW.natPow i.val)).natMod hW
    have hwiV := ((sWp hv).natDiv (hW.natPow i.val)).natMod hW
    have htiU := ((sWt hu).natDiv (hP3.natPow i.val)).natMod hP3
    have htiV := ((sWt hv).natDiv (hP3.natPow i.val)).natMod hP3
    have hpiU := (hpC.natDiv (hP3.natPow i.val)).natMod hP3
    have hPos : PolyTimeLinSpace (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        match (act.workTapes i).2 with
        | .zero => decide ((surfWp mStack mState k p.1.1 p.1.2.1 p.2.2.1 /
            (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1) =
            (surfWp mStack mState k p.1.1 p.1.2.1 p.2.1 /
              (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1))
        | .pos => decide ((surfWp mStack mState k p.1.1 p.1.2.1 p.2.1 /
            (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1) < 2 * p.1.2.1) &&
          decide ((surfWp mStack mState k p.1.1 p.1.2.1 p.2.2.1 /
            (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1) =
            (surfWp mStack mState k p.1.1 p.1.2.1 p.2.1 /
              (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1) + 1)
        | .neg => decide (0 < (surfWp mStack mState k p.1.1 p.1.2.1 p.2.1 /
            (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1)) &&
          decide ((surfWp mStack mState k p.1.1 p.1.2.1 p.2.2.1 /
            (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1) + 1 =
            (surfWp mStack mState k p.1.1 p.1.2.1 p.2.1 /
              (2 * p.1.2.1 + 1) ^ i.val) % (2 * p.1.2.1 + 1))) encIn encBool := by
      cases (act.workTapes i).2 with
      | zero => exact hwiV.eq hwiU
      | pos => exact (hwiU.natLt ((c 2).natMul hs)).boolAnd (hwiV.eq hwiU.natSucc)
      | neg => exact ((c 0).natLt hwiU).boolAnd (hwiV.natSucc.eq hwiU)
    have hTape : PolyTimeLinSpace (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        match (act.workTapes i).1 with
        | none => decide ((surfWt mStack mState k p.1.1 p.1.2.1 p.2.2.1 / p.1.2.2 ^ i.val) %
            p.1.2.2 = (surfWt mStack mState k p.1.1 p.1.2.1 p.2.1 / p.1.2.2 ^ i.val) % p.1.2.2)
        | some sym => decide ((surfWt mStack mState k p.1.1 p.1.2.1 p.2.2.1 / p.1.2.2 ^ i.val) %
            p.1.2.2 = updateBase3
              ((surfWt mStack mState k p.1.1 p.1.2.1 p.2.1 / p.1.2.2 ^ i.val) % p.1.2.2)
              ((p.2.2.2 / p.1.2.2 ^ i.val) % p.1.2.2) (optBoolEquivFin sym).val))
          encIn encBool := by
      cases (act.workTapes i).1 with
      | none => exact htiV.eq htiU
      | some sym =>
        exact htiV.eq (updateBase3_ptls.comp ((htiU.prod hpiU).prod (c (optBoolEquivFin sym).val)))
    exact hPos.boolAnd hTape
  exact (hHead.boolAnd hTapes).of_fun_eq fun _ => rfl

/-- `matchSurfaceBool` is `PolyTimeLinSpace` in `((n, s, P3), (u, pCodeU, inSymU))`. -/
theorem matchSurfaceBool_ptls {k mStack mState : ℕ} {StackSym State : Type*}
    (eStack : StackSym ≃ Fin mStack) (eState : State ≃ Fin mState)
    (q : Option State) (inS : Option Bool) (wS : Fin k → Option Bool) (topS : Option StackSym) :
    PolyTimeLinSpace (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × Option Bool) =>
        matchSurfaceBool eStack eState q inS wS topS p.1.1 p.1.2.1 p.1.2.2
          p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encNat (encPair encNat encNat))
        (encPair encNat (encPair encNat (encOption encBool)))) encBool := by
  let encIn := encPair (encPair encNat (encPair encNat encNat))
    (encPair encNat (encPair encNat (encOption encBool)))
  have h1 := PolyTimeLinSpace.fst (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair encNat (encPair encNat (encOption encBool)))
  have h2 := PolyTimeLinSpace.snd (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair encNat (encPair encNat (encOption encBool)))
  have hn := PolyTimeLinSpace.fst.comp h1
  have hs := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp h1
  have hP3 := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp h1
  have hu := PolyTimeLinSpace.fst.comp h2
  have hpC := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp h2
  have hIn := (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd).comp h2
  let c (x : ℕ) : PolyTimeLinSpace (fun _ : (ℕ × ℕ × ℕ) × (ℕ × ℕ × Option Bool) => x)
      encIn encNat := .const x
  have hWk := (((c 2).natMul hs).natAdd (c 1)).natPow k
  have hSt := ((hu.natDiv (c 3)).natDiv (c (mStack + 1))).natMod (c (mState + 2))
  have hTop := (hu.natDiv (c 3)).natMod (c (mStack + 1))
  have hWt := ((((hu.natDiv (c 3)).natDiv (c (mStack + 1))).natDiv (c (mState + 2))).natDiv
    (hn.natAdd (c 2))).natDiv hWk
  have hHead := ((hSt.eq (c (optEquivFin (optEquivFin eState) (some q)).val)).boolAnd
    (hIn.eq (.const inS))).boolAnd (hTop.eq (c (optEquivFin eStack topS).val))
  have hTapes := PolyTimeLinSpace.all (List.finRange k) fun i : Fin k =>
    let hti := (hWt.natDiv (hP3.natPow i.val)).natMod hP3
    let hpi := (hpC.natDiv (hP3.natPow i.val)).natMod hP3
    ((hti.natDiv hpi).natMod (c 3)).eq (c (optBoolEquivFin (wS i)).val)
  exact (hHead.boolAnd hTapes).of_fun_eq fun _ => rfl

/-- `stayStepBool` is `PolyTimeLinSpace` in `((n, s, P3), (u, v, pCodeU, inSymU))`. -/
theorem stayStepBool_ptls {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) :
    PolyTimeLinSpace (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × Option Bool) =>
        stayStepBool M eStack eState p.1.1 p.1.2.1 p.1.2.2
          p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair encNat (encPair encNat encNat))
        (encPair encNat (encPair encNat (encPair encNat (encOption encBool))))) encBool := by
  have h1 := PolyTimeLinSpace.fst (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair encNat (encPair encNat (encPair encNat (encOption encBool))))
  have h2 := PolyTimeLinSpace.snd (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair encNat (encPair encNat (encPair encNat (encOption encBool))))
  have hu := PolyTimeLinSpace.fst.comp h2
  have hv := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp h2
  have hpC := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp h2
  have hIn := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp h2
  have hAny := PolyTimeLinSpace.any (stayTrList M eStack eState) fun t =>
    ((matchSurfaceBool_ptls eStack eState t.1 t.2.1 t.2.2.1 t.2.2.2.1).comp
      (h1.prod (hu.prod (hpC.prod hIn)))).boolAnd
    ((applyTapeBool_ptls eStack eState t.2.2.2.2 t.2.2.2.1).comp
      (h1.prod (hu.prod (hv.prod hpC))))
  exact ((hu.eq hv).boolOr hAny).of_fun_eq fun _ => rfl

/-- `pushPopStepBool` is `PolyTimeLinSpace` in
`((n, s, P3), (u, v, x, y), (pCodeU, pCodeY, inSymU, inSymY))`. -/
theorem pushPopStepBool_ptls {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) :
    PolyTimeLinSpace
      (fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × Option Bool × Option Bool) =>
        pushPopStepBool M eStack eState p.1.1 p.1.2.1 p.1.2.2
          p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2
          p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encPair (encPair encNat (encPair encNat encNat))
        (encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
          (encPair encNat (encPair encNat (encPair (encOption encBool) (encOption encBool))))))
      encBool := by
  have h1 := PolyTimeLinSpace.fst (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
      (encPair encNat (encPair encNat (encPair (encOption encBool) (encOption encBool)))))
  have h23 := PolyTimeLinSpace.snd (encA := encPair encNat (encPair encNat encNat))
    (encB := encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
      (encPair encNat (encPair encNat (encPair (encOption encBool) (encOption encBool)))))
  have h2 := PolyTimeLinSpace.fst.comp h23
  have h3 := PolyTimeLinSpace.snd.comp h23
  have hu := PolyTimeLinSpace.fst.comp h2
  have hv := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp h2
  have hx := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp h2
  have hy := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp h2
  have hpU := PolyTimeLinSpace.fst.comp h3
  have hpY := (PolyTimeLinSpace.fst.comp PolyTimeLinSpace.snd).comp h3
  have hInU := (PolyTimeLinSpace.fst.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp h3
  have hInY := (PolyTimeLinSpace.snd.comp (PolyTimeLinSpace.snd.comp PolyTimeLinSpace.snd)).comp h3
  have hAny := PolyTimeLinSpace.any (pushPopTrList M eStack eState) fun t =>
    ((((matchSurfaceBool_ptls eStack eState t.2.1.1 t.2.1.2.1 t.2.1.2.2.1 t.2.1.2.2.2.1).comp
        (h1.prod (hu.prod (hpU.prod hInU)))).boolAnd
      ((applyTapeBool_ptls eStack eState t.2.1.2.2.2.2 (some t.1)).comp
        (h1.prod (hu.prod (hx.prod hpU))))).boolAnd
      ((matchSurfaceBool_ptls eStack eState t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 (some t.1)).comp
        (h1.prod (hy.prod (hpY.prod hInY))))).boolAnd
      ((applyTapeBool_ptls eStack eState t.2.2.2.2.2 t.2.1.2.2.2.1).comp
        (h1.prod (hy.prod (hv.prod hpY))))
  exact (((hu.eq hx).boolAnd (hv.eq hy)).boolOr hAny).of_fun_eq fun _ => rfl

end SurfaceTransitions

end Papers.arxiv_2512_09374
