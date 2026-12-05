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

public import Papers.arxiv_2501_01599.AlgorithmsTM2Specs
public import Papers.arxiv_2501_01599.AlgorithmsRecon
import Mathlib.Tactic.Ring

/-!
# Explicit `Turing.FinTM2` Decision Machine for `Recon(D)` (`Proposition 4.3`)

This module constructs the streaming-plus-microcode `Turing.FinTM2` machine `reconTM2 n y`
(via `reconSpec n y : StreamSpec (ReconInputSym n) (2 * primitivePeriod y + 8)`) for fixed
target cycle `D = reflexiveCycle n y`, and proves the full streaming-scan invariant
`evalScanPrefix_reconSpec`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-! ### Input Alphabet and Streaming State -/

/-- Finite per-vertex input symbol encoding `(x i, φ i, φ (i + 1), ψ i, ψ (i + 1))` for fixed
target cycle length `n`. -/
structure ReconInputSym (n : ℕ) : Type where
  /-- Orientation symbol `x i` at vertex `i`. -/
  symX : OrientationSym
  /-- Value `φ i` of the first homomorphism. -/
  phiCurr : ZMod n
  /-- Value `φ (i + 1)` of the first homomorphism. -/
  phiNext : ZMod n
  /-- Value `ψ i` of the second homomorphism. -/
  psiCurr : ZMod n
  /-- Value `ψ (i + 1)` of the second homomorphism. -/
  psiNext : ZMod n
  deriving DecidableEq

/-- Equivalence between `ReconInputSym n` and a 5-tuple for `Fintype`. -/
def reconInputSymEquiv (n : ℕ) :
    ReconInputSym n ≃ OrientationSym × ZMod n × ZMod n × ZMod n × ZMod n where
  toFun s := (s.symX, s.phiCurr, s.phiNext, s.psiCurr, s.psiNext)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

instance instFintypeReconInputSym (n : ℕ) [NeZero n] : Fintype (ReconInputSym n) :=
  Fintype.ofEquiv _ (reconInputSymEquiv n).symm

/-- Length-`m` streaming input list representing `(C, φ, ψ)` over the fixed alphabet
`ReconInputSym n`. -/
def reconInputList {m n : ℕ} {y : ZMod n → OrientationSym}
    (x : ZMod m → OrientationSym) (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    List (ReconInputSym n) :=
  List.ofFn fun k : Fin m ↦
    ⟨x (k.val : ZMod m), φ (k.val : ZMod m), φ ((k.val + 1 : ℕ) : ZMod m),
      ψ (k.val : ZMod m), ψ ((k.val + 1 : ℕ) : ZMod m)⟩

theorem reconInputList_def {m n : ℕ} {y : ZMod n → OrientationSym}
    (x : ZMod m → OrientationSym) (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    reconInputList x φ ψ =
      List.ofFn fun k : Fin m ↦
        ⟨x (k.val : ZMod m), φ (k.val : ZMod m), φ ((k.val + 1 : ℕ) : ZMod m),
          ψ (k.val : ZMod m), ψ ((k.val + 1 : ℕ) : ZMod m)⟩ := rfl

@[simp] theorem length_reconInputList {m n : ℕ} {y : ZMod n → OrientationSym}
    (x : ZMod m → OrientationSym) (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    (reconInputList x φ ψ).length = m := by
  simp [reconInputList]

/-- Finite control state maintained by `reconSpec n y`. -/
structure ReconState (n s : ℕ) : Type where
  /-- Current streaming match positions for forward shifts of `√D`. -/
  fwdIdx : Fin s → ZMod s
  /-- Current streaming match positions for reversed shifts of `√D⁻¹`. -/
  revIdx : Fin s → ZMod s
  /-- Per-shift `w * n + 1 ≤ greedyRepeatCount` flags for forward shifts. -/
  fwdGamma : Fin s → Bool
  /-- Per-shift `w * n + s ≤ greedyRepeatCount` flags for forward shifts. -/
  fwdStrict : Fin s → Bool
  /-- Per-shift `w * n + 1 ≤ greedyRepeatCount` flags for reversed shifts. -/
  revGamma : Fin s → Bool
  /-- Per-shift `w * n + s ≤ greedyRepeatCount` flags for reversed shifts. -/
  revStrict : Fin s → Bool
  /-- Whether at least one input symbol has been scanned. -/
  seenFirst : Bool
  /-- Base value `φ 0`. -/
  phi0 : ZMod n
  /-- Base value `ψ 0`. -/
  psi0 : ZMod n
  /-- Flag recording whether `x i = .fwd` for all vertices `i`. -/
  xAllFwd : Bool
  /-- Flag recording whether `x i = .bwd` for all vertices `i`. -/
  xAllBwd : Bool
  /-- Sign comparison of `pPos` vs `pNeg` (`homWind φ` sign). -/
  phiCmp : Ordering
  /-- Sign comparison of `qPos` vs `qNeg` (`homWind ψ` sign). -/
  psiCmp : Ordering
  /-- Flag recording `homWind φ = homWind ψ`. -/
  sameWind : Bool
  /-- Flag recording `m = |homWind ψ| * n`. -/
  mulEq : Bool
  deriving DecidableEq

/-- Equivalence between `ReconState n s` and a nested product type for `Fintype`. -/
def reconStateEquiv (n s : ℕ) :
    ReconState n s ≃
      ((Fin s → ZMod s) × (Fin s → ZMod s) × (Fin s → Bool) × (Fin s → Bool) ×
        (Fin s → Bool) × (Fin s → Bool)) ×
      (Bool × ZMod n × ZMod n × Bool × Bool × Fin 3 × Fin 3 × Bool × Bool) where
  toFun st :=
    ((st.fwdIdx, st.revIdx, st.fwdGamma, st.fwdStrict, st.revGamma, st.revStrict),
     (st.seenFirst, st.phi0, st.psi0, st.xAllFwd, st.xAllBwd,
      ordToFin3 st.phiCmp, ordToFin3 st.psiCmp, st.sameWind, st.mulEq))
  invFun t :=
    ⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2.1, t.1.2.2.2.2.2,
     t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
     fin3ToOrd t.2.2.2.2.2.2.1, fin3ToOrd t.2.2.2.2.2.2.2.1,
     t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2⟩
  left_inv st := by
    rcases st with ⟨_, _, _, _, _, _, _, _, _, _, _, c₁, c₂, _, _⟩
    cases c₁ <;> cases c₂ <;> rfl
  right_inv t := by
    rcases t with ⟨⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, ⟨a, ha⟩, ⟨b, hb⟩, _, _⟩⟩
    interval_cases a <;> interval_cases b <;> rfl

instance instFintypeReconState (n s : ℕ) [NeZero n] [NeZero s] : Fintype (ReconState n s) :=
  Fintype.ofEquiv _ (reconStateEquiv n s).symm

/-! ### `reconSpec` and `reconTM2` -/

/-- Micro-program step checking `i ∈ Γ` (`A + 1 ≤ cnt`) and strict `i` (`A + s ≤ cnt`) on
register `r`. -/
def reconShiftCheckInstr {n s : ℕ} (r rT2 rConst : Fin (2 * s + 8))
    (hr1 : r ≠ rT2) (hr2 : r ≠ rConst) (isRev : Bool) (i : Fin s) :
    List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
  [.subAbs r rT2 hr1 (fun st cmp _ ↦
      if isRev then { st with revGamma := Function.update st.revGamma i (cmp != .lt) }
      else { st with fwdGamma := Function.update st.fwdGamma i (cmp != .lt) }),
   .subAbs r rConst hr2 (fun st cmp _ ↦
      if isRev then
        { st with revStrict := Function.update st.revStrict i (st.revGamma i && (cmp != .lt)) }
      else
        { st with fwdStrict := Function.update st.fwdStrict i (st.fwdGamma i && (cmp != .lt)) })]

theorem reconShiftCheckInstr_def {n s : ℕ} (r rT2 rConst : Fin (2 * s + 8))
    (hr1 : r ≠ rT2) (hr2 : r ≠ rConst) (isRev : Bool) (i : Fin s) :
    reconShiftCheckInstr (n := n) r rT2 rConst hr1 hr2 isRev i =
      [.subAbs r rT2 hr1 (fun st cmp _ ↦
          if isRev then { st with revGamma := Function.update st.revGamma i (cmp != .lt) }
          else { st with fwdGamma := Function.update st.fwdGamma i (cmp != .lt) }),
       .subAbs r rConst hr2 (fun st cmp _ ↦
          if isRev then
            { st with revStrict := Function.update st.revStrict i (st.revGamma i && (cmp != .lt)) }
          else
            { st with fwdStrict :=
              Function.update st.fwdStrict i (st.fwdGamma i && (cmp != .lt)) })] :=
  rfl

/-- Explicit `StreamSpec` deciding `Recon(D)` for fixed `D = reflexiveCycle n y` in a single pass
plus constant-count register arithmetic. -/
def reconSpec (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym) :
    StreamSpec (ReconInputSym n) (2 * primitivePeriod y + 8) :=
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  let revRootY : ZMod s → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
  let yAllSym : Bool := decide (∀ j : ZMod n, y j = .sym)
  let rPhiPos : Fin (2 * s + 8) := ⟨2 * s, by omega⟩
  let rPhiNeg : Fin (2 * s + 8) := ⟨2 * s + 1, by omega⟩
  let rPsiPos : Fin (2 * s + 8) := ⟨2 * s + 2, by omega⟩
  let rPsiNeg : Fin (2 * s + 8) := ⟨2 * s + 3, by omega⟩
  let rM : Fin (2 * s + 8) := ⟨2 * s + 4, by omega⟩
  let rT1 : Fin (2 * s + 8) := ⟨2 * s + 5, by omega⟩
  let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
  let rConst : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
  { S := ReconState n s
    initS :=
      { fwdIdx := fun i ↦ (i.val : ZMod s)
        revIdx := fun i ↦ (i.val : ZMod s)
        fwdGamma := fun _ ↦ false
        fwdStrict := fun _ ↦ false
        revGamma := fun _ ↦ false
        revStrict := fun _ ↦ false
        seenFirst := false
        phi0 := 0
        psi0 := 0
        xAllFwd := true
        xAllBwd := true
        phiCmp := .eq
        psiCmp := .eq
        sameWind := false
        mulEq := false }
    maxRem := 2
    maxOut := 1
    onSym := fun st sym ↦
      let fwd' : Fin s → ZMod s := fun i ↦
        if (rootY (st.fwdIdx i)).leStar sym.symX then st.fwdIdx i + 1 else st.fwdIdx i
      let rev' : Fin s → ZMod s := fun i ↦
        if (revRootY (st.revIdx i)).leStar sym.symX then st.revIdx i + 1 else st.revIdx i
      let st' : ReconState n s :=
        { st with
          fwdIdx := fwd'
          revIdx := rev'
          seenFirst := true
          phi0 := if st.seenFirst then st.phi0 else sym.phiCurr
          psi0 := if st.seenFirst then st.psi0 else sym.psiCurr
          xAllFwd := st.xAllFwd && (sym.symX == .fwd)
          xAllBwd := st.xAllBwd && (sym.symX == .bwd) }
      let phiSign := cycleStepSign sym.phiCurr sym.phiNext
      let psiSign := cycleStepSign sym.psiCurr sym.psiNext
      let incs : Fin (2 * s + 8) → Bool := fun reg ↦
        if h1 : reg.val < s then
          (rootY (st.fwdIdx ⟨reg.val, h1⟩)).leStar sym.symX
        else if h2 : reg.val < 2 * s then
          (revRootY (st.revIdx ⟨reg.val - s, by omega⟩)).leStar sym.symX
        else if reg.val = 2 * s then decide (phiSign = 1)
        else if reg.val = 2 * s + 1 then decide (phiSign = -1)
        else if reg.val = 2 * s + 2 then decide (psiSign = 1)
        else if reg.val = 2 * s + 3 then decide (psiSign = -1)
        else if reg.val = 2 * s + 4 then true
        else if reg.val = 2 * s + 5 then true
        else if reg.val = 2 * s + 6 then true
        else false
      (st', incs)
    onEOF := fun st ↦
      (st, fun reg ↦ decide (reg.val = 2 * s + 5 ∨ reg.val = 2 * s + 6))
    prog :=
      [ .subAbs rPhiPos rPhiNeg (fin_ne_add (by omega)) (fun st cmp _ ↦ { st with phiCmp := cmp }),
        .subAbs rPsiPos rPsiNeg (fin_ne_add (by omega)) (fun st cmp _ ↦ { st with psiCmp := cmp }),
        .subAbs rPhiPos rPsiPos (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
        .subAbs rM rPsiPos (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }),
        .mulConst rT1 2 le_rfl,
        .mulConst rT2 2 le_rfl,
        .loadConst rConst (encodeBinaryNat 1) (stripTrailingFalse_encodeBinaryNat 1),
        .subAbs rT1 rConst (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT1 rPsiPos (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT2 rT1 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .loadConst rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _) ] ++
      ((List.finRange s).flatMap fun i : Fin s ↦
        reconShiftCheckInstr ⟨i.val, by omega⟩ rT2 rConst
          (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega))
          false i) ++
      ((List.finRange s).flatMap fun i : Fin s ↦
        reconShiftCheckInstr ⟨s + i.val, by omega⟩ rT2 rConst
          (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega))
          true i) ++
      [ .emitOut (fun st ↦
          [evalReconFromSummary n s yAllSym st.xAllFwd st.xAllBwd st.sameWind
            (st.phiCmp == .eq) (st.phiCmp == .gt) st.mulEq st.phi0 st.psi0
            (fun j ↦ st.fwdStrict ⟨j.val, ZMod.val_lt j⟩)
            (fun j ↦ st.fwdGamma ⟨j.val, ZMod.val_lt j⟩)
            (fun j ↦ st.revStrict ⟨j.val, ZMod.val_lt j⟩)
            (fun j ↦ st.revGamma ⟨j.val, ZMod.val_lt j⟩)])
          (fun _ ↦ by simp) ] }

theorem reconSpec_def (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym) :
    reconSpec n y =
      let s := primitivePeriod y
      have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
      let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
      let revRootY : ZMod s → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
      let yAllSym : Bool := decide (∀ j : ZMod n, y j = .sym)
      let rPhiPos : Fin (2 * s + 8) := ⟨2 * s, by omega⟩
      let rPhiNeg : Fin (2 * s + 8) := ⟨2 * s + 1, by omega⟩
      let rPsiPos : Fin (2 * s + 8) := ⟨2 * s + 2, by omega⟩
      let rPsiNeg : Fin (2 * s + 8) := ⟨2 * s + 3, by omega⟩
      let rM : Fin (2 * s + 8) := ⟨2 * s + 4, by omega⟩
      let rT1 : Fin (2 * s + 8) := ⟨2 * s + 5, by omega⟩
      let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
      let rConst : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
      { S := ReconState n s
        initS :=
          { fwdIdx := fun i ↦ (i.val : ZMod s)
            revIdx := fun i ↦ (i.val : ZMod s)
            fwdGamma := fun _ ↦ false
            fwdStrict := fun _ ↦ false
            revGamma := fun _ ↦ false
            revStrict := fun _ ↦ false
            seenFirst := false
            phi0 := 0
            psi0 := 0
            xAllFwd := true
            xAllBwd := true
            phiCmp := .eq
            psiCmp := .eq
            sameWind := false
            mulEq := false }
        maxRem := 2
        maxOut := 1
        onSym := fun st sym ↦
          let fwd' : Fin s → ZMod s := fun i ↦
            if (rootY (st.fwdIdx i)).leStar sym.symX then st.fwdIdx i + 1 else st.fwdIdx i
          let rev' : Fin s → ZMod s := fun i ↦
            if (revRootY (st.revIdx i)).leStar sym.symX then st.revIdx i + 1 else st.revIdx i
          let st' : ReconState n s :=
            { st with
              fwdIdx := fwd'
              revIdx := rev'
              seenFirst := true
              phi0 := if st.seenFirst then st.phi0 else sym.phiCurr
              psi0 := if st.seenFirst then st.psi0 else sym.psiCurr
              xAllFwd := st.xAllFwd && (sym.symX == .fwd)
              xAllBwd := st.xAllBwd && (sym.symX == .bwd) }
          let phiSign := cycleStepSign sym.phiCurr sym.phiNext
          let psiSign := cycleStepSign sym.psiCurr sym.psiNext
          let incs : Fin (2 * s + 8) → Bool := fun reg ↦
            if h1 : reg.val < s then
              (rootY (st.fwdIdx ⟨reg.val, h1⟩)).leStar sym.symX
            else if h2 : reg.val < 2 * s then
              (revRootY (st.revIdx ⟨reg.val - s, by omega⟩)).leStar sym.symX
            else if reg.val = 2 * s then decide (phiSign = 1)
            else if reg.val = 2 * s + 1 then decide (phiSign = -1)
            else if reg.val = 2 * s + 2 then decide (psiSign = 1)
            else if reg.val = 2 * s + 3 then decide (psiSign = -1)
            else if reg.val = 2 * s + 4 then true
            else if reg.val = 2 * s + 5 then true
            else if reg.val = 2 * s + 6 then true
            else false
          (st', incs)
        onEOF := fun st ↦
          (st, fun reg ↦ decide (reg.val = 2 * s + 5 ∨ reg.val = 2 * s + 6))
        prog :=
          [ .subAbs rPhiPos rPhiNeg (fin_ne_add (by omega))
              (fun st cmp _ ↦ { st with phiCmp := cmp }),
            .subAbs rPsiPos rPsiNeg (fin_ne_add (by omega))
              (fun st cmp _ ↦ { st with psiCmp := cmp }),
            .subAbs rPhiPos rPsiPos (fin_ne_add (by omega))
              (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
            .subAbs rM rPsiPos (fin_ne_add (by omega))
              (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }),
            .mulConst rT1 2 le_rfl,
            .mulConst rT2 2 le_rfl,
            .loadConst rConst (encodeBinaryNat 1) (stripTrailingFalse_encodeBinaryNat 1),
            .subAbs rT1 rConst (fin_ne_add (by omega)) (fun st _ _ ↦ st),
            .subAbs rT1 rPsiPos (fin_ne_add (by omega)) (fun st _ _ ↦ st),
            .subAbs rT2 rT1 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
            .loadConst rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _) ] ++
          ((List.finRange s).flatMap fun i : Fin s ↦
            reconShiftCheckInstr ⟨i.val, by omega⟩ rT2 rConst
              (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega))
              false i) ++
          ((List.finRange s).flatMap fun i : Fin s ↦
            reconShiftCheckInstr ⟨s + i.val, by omega⟩ rT2 rConst
              (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega))
              true i) ++
          [ .emitOut (fun st ↦
              [evalReconFromSummary n s yAllSym st.xAllFwd st.xAllBwd st.sameWind
                (st.phiCmp == .eq) (st.phiCmp == .gt) st.mulEq st.phi0 st.psi0
                (fun j ↦ st.fwdStrict ⟨j.val, ZMod.val_lt j⟩)
                (fun j ↦ st.fwdGamma ⟨j.val, ZMod.val_lt j⟩)
                (fun j ↦ st.revStrict ⟨j.val, ZMod.val_lt j⟩)
                (fun j ↦ st.revGamma ⟨j.val, ZMod.val_lt j⟩)])
              (fun _ ↦ by simp) ] } := rfl

theorem reconSpec_prog_def (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym) :
    (reconSpec n y).prog =
      let s := primitivePeriod y
      have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
      let yAllSym : Bool := decide (∀ j : ZMod n, y j = .sym)
      let rPhiPos : Fin (2 * s + 8) := ⟨2 * s, by omega⟩
      let rPhiNeg : Fin (2 * s + 8) := ⟨2 * s + 1, by omega⟩
      let rPsiPos : Fin (2 * s + 8) := ⟨2 * s + 2, by omega⟩
      let rPsiNeg : Fin (2 * s + 8) := ⟨2 * s + 3, by omega⟩
      let rM : Fin (2 * s + 8) := ⟨2 * s + 4, by omega⟩
      let rT1 : Fin (2 * s + 8) := ⟨2 * s + 5, by omega⟩
      let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
      let rConst : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
      [ .subAbs rPhiPos rPhiNeg (fin_ne_add (by omega)) (fun st cmp _ ↦ { st with phiCmp := cmp }),
        .subAbs rPsiPos rPsiNeg (fin_ne_add (by omega)) (fun st cmp _ ↦ { st with psiCmp := cmp }),
        .subAbs rPhiPos rPsiPos (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with sameWind := (st.phiCmp == st.psiCmp) && (cmp == .eq) }),
        .subAbs rM rPsiPos (fin_ne_add (by omega))
          (fun st cmp _ ↦ { st with mulEq := (cmp == .eq) }),
        .mulConst rT1 2 le_rfl,
        .mulConst rT2 2 le_rfl,
        .loadConst rConst (encodeBinaryNat 1) (stripTrailingFalse_encodeBinaryNat 1),
        .subAbs rT1 rConst (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT1 rPsiPos (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .subAbs rT2 rT1 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
        .loadConst rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _) ] ++
      ((List.finRange s).flatMap fun i : Fin s ↦
        reconShiftCheckInstr ⟨i.val, by omega⟩ rT2 rConst
          (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega))
          false i) ++
      ((List.finRange s).flatMap fun i : Fin s ↦
        reconShiftCheckInstr ⟨s + i.val, by omega⟩ rT2 rConst
          (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega))
          true i) ++
      [ .emitOut (fun st ↦
          [evalReconFromSummary n s yAllSym st.xAllFwd st.xAllBwd st.sameWind
            (st.phiCmp == .eq) (st.phiCmp == .gt) st.mulEq st.phi0 st.psi0
            (fun j ↦ st.fwdStrict ⟨j.val, ZMod.val_lt j⟩)
            (fun j ↦ st.fwdGamma ⟨j.val, ZMod.val_lt j⟩)
            (fun j ↦ st.revStrict ⟨j.val, ZMod.val_lt j⟩)
            (fun j ↦ st.revGamma ⟨j.val, ZMod.val_lt j⟩)])
          (fun _ ↦ by simp) ] := rfl

theorem reconSpec_initS_fwdIdx (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym)
    (i : Fin (primitivePeriod y)) :
    (reconSpec n y).initS.fwdIdx i = (i.val : ZMod (primitivePeriod y)) := rfl

theorem reconSpec_initS_revIdx (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym)
    (i : Fin (primitivePeriod y)) :
    (reconSpec n y).initS.revIdx i = (i.val : ZMod (primitivePeriod y)) := rfl

theorem reconSpec_onEOF_fst (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym)
    (st : (reconSpec n y).S) :
    ((reconSpec n y).onEOF st).1 = st := rfl

theorem reconSpec_onEOF_snd (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym)
    (st : (reconSpec n y).S) :
    ((reconSpec n y).onEOF st).2 = fun reg : Fin (2 * primitivePeriod y + 8) ↦
      decide (reg.val = 2 * primitivePeriod y + 5 ∨
        reg.val = 2 * primitivePeriod y + 6) := rfl

/-- Explicit `Turing.FinTM2` machine deciding `Recon(D)` for fixed `D = reflexiveCycle n y`. -/
def reconTM2 (n : ℕ) [NeZero n] (y : ZMod n → OrientationSym) : FinTM2 :=
  (reconSpec n y).toFinTM2

/-! ### Streaming Scan Phase Verification -/

lemma evalScanPrefix_reconSpec {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    (xs : List (ReconInputSym n)) (st0 : ReconState n (primitivePeriod y))
    (cFwd cRev : Fin (primitivePeriod y) → ℕ)
    (pPos pNeg qPos qNeg mAcc t1Acc t2Acc cAcc : ℕ)
    (hf : ∀ i : Fin (primitivePeriod y), st0.fwdIdx i = (i.val : ZMod (primitivePeriod y)) +
      (cFwd i : ZMod (primitivePeriod y)))
    (hr : ∀ i : Fin (primitivePeriod y), st0.revIdx i = (i.val : ZMod (primitivePeriod y)) +
      (cRev i : ZMod (primitivePeriod y))) :
    let : NeZero (primitivePeriod y) := ⟨(primitivePeriod_pos y).ne'⟩
    let res := evalScanPrefix (reconSpec n y) xs st0 (fun reg : Fin (2 * primitivePeriod y + 8) ↦
      if h1 : reg.val < primitivePeriod y then cFwd ⟨reg.val, h1⟩
      else if h2 : reg.val < 2 * primitivePeriod y then cRev ⟨reg.val - primitivePeriod y, by omega⟩
      else if reg.val = 2 * primitivePeriod y then pPos
      else if reg.val = 2 * primitivePeriod y + 1 then pNeg
      else if reg.val = 2 * primitivePeriod y + 2 then qPos
      else if reg.val = 2 * primitivePeriod y + 3 then qNeg
      else if reg.val = 2 * primitivePeriod y + 4 then mAcc
      else if reg.val = 2 * primitivePeriod y + 5 then t1Acc
      else if reg.val = 2 * primitivePeriod y + 6 then t2Acc
      else cAcc)
    res.1.fwdGamma = st0.fwdGamma ∧ res.1.fwdStrict = st0.fwdStrict ∧
    res.1.revGamma = st0.revGamma ∧ res.1.revStrict = st0.revStrict ∧
    res.1.phiCmp = st0.phiCmp ∧ res.1.psiCmp = st0.psiCmp ∧
    res.1.sameWind = st0.sameWind ∧ res.1.mulEq = st0.mulEq ∧
    res.1.seenFirst = (st0.seenFirst || !xs.isEmpty) ∧
    res.1.phi0 = (if st0.seenFirst then st0.phi0 else
      match xs with | [] => st0.phi0 | sym :: _ => sym.phiCurr) ∧
    res.1.psi0 = (if st0.seenFirst then st0.psi0 else
      match xs with | [] => st0.psi0 | sym :: _ => sym.psiCurr) ∧
    res.1.xAllFwd = (st0.xAllFwd && xs.all fun sym ↦ sym.symX == .fwd) ∧
    res.1.xAllBwd = (st0.xAllBwd && xs.all fun sym ↦ sym.symX == .bwd) ∧
    (∀ reg : Fin (2 * primitivePeriod y + 8), res.2 reg =
      if h1 : reg.val < primitivePeriod y then
        (xs.map (·.symX)).foldl (greedyRepeatStep
          (shiftStr (reg.val : ZMod (primitivePeriod y)) (fun j ↦ y (j.val : ZMod n))))
          (cFwd ⟨reg.val, h1⟩)
      else if h2 : reg.val < 2 * primitivePeriod y then
        (xs.map (·.symX)).foldl (greedyRepeatStep
          (shiftStr ((reg.val - primitivePeriod y : ℕ) : ZMod (primitivePeriod y))
            (fun j ↦ revStr y (j.val : ZMod n))))
          (cRev ⟨reg.val - primitivePeriod y, by omega⟩)
      else if reg.val = 2 * primitivePeriod y then
        pPos + xs.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = 1)
      else if reg.val = 2 * primitivePeriod y + 1 then
        pNeg + xs.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = -1)
      else if reg.val = 2 * primitivePeriod y + 2 then
        qPos + xs.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = 1)
      else if reg.val = 2 * primitivePeriod y + 3 then
        qNeg + xs.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = -1)
      else if reg.val = 2 * primitivePeriod y + 4 then mAcc + xs.length
      else if reg.val = 2 * primitivePeriod y + 5 then t1Acc + xs.length
      else if reg.val = 2 * primitivePeriod y + 6 then t2Acc + xs.length
      else cAcc) := by
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  let revRootY : ZMod s → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
  induction xs generalizing st0 cFwd cRev pPos pNeg qPos qNeg mAcc t1Acc t2Acc cAcc with
  | nil =>
    dsimp only
    erw [evalScanPrefix_nil_def]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.or_false, List.all_nil,
      Bool.and_true, List.map_nil, List.foldl_nil, List.countP_nil, add_zero, List.length_nil]
    refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      ?_, ?_, trivial, trivial, fun _ ↦ trivial⟩ <;> split_ifs <;> rfl
  | cons a xs ih =>
    let regs0 : Fin (2 * s + 8) → ℕ := fun reg ↦
      if h1 : reg.val < s then cFwd ⟨reg.val, h1⟩
      else if h2 : reg.val < 2 * s then cRev ⟨reg.val - s, by omega⟩
      else if reg.val = 2 * s then pPos
      else if reg.val = 2 * s + 1 then pNeg
      else if reg.val = 2 * s + 2 then qPos
      else if reg.val = 2 * s + 3 then qNeg
      else if reg.val = 2 * s + 4 then mAcc
      else if reg.val = 2 * s + 5 then t1Acc
      else if reg.val = 2 * s + 6 then t2Acc
      else cAcc
    let st1 := ((reconSpec n y).onSym st0 a).1
    let cFwd1 : Fin s → ℕ :=
      fun i ↦ greedyRepeatStep (shiftStr (i.val : ZMod s) rootY) (cFwd i) a.symX
    let cRev1 : Fin s → ℕ :=
      fun i ↦ greedyRepeatStep (shiftStr (i.val : ZMod s) revRootY) (cRev i) a.symX
    have hf1 : ∀ i : Fin s, st1.fwdIdx i = (i.val : ZMod s) + (cFwd1 i : ZMod s) := by
      intro i; dsimp only [st1, reconSpec, cFwd1, rootY]
      simp only [greedyRepeatStep_def, shiftStr_apply]
      rw [hf i]
      by_cases hm : (y ((i.val : ZMod s) + (cFwd i : ZMod s)).val).leStar a.symX
      · simp only [hm, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · simp only [hm, ↓reduceIte]
    have hr1 : ∀ i : Fin s, st1.revIdx i = (i.val : ZMod s) + (cRev1 i : ZMod s) := by
      intro i; dsimp only [st1, reconSpec, cRev1, rootY]
      simp only [greedyRepeatStep_def, shiftStr_apply, revRootY]
      rw [hr i]
      by_cases hm : (revStr y ((i.val : ZMod s) + (cRev i : ZMod s)).val).leStar a.symX
      · simp only [hm, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · simp only [hm, ↓reduceIte]
    let pPos1 := pPos + if decide (cycleStepSign a.phiCurr a.phiNext = 1) then 1 else 0
    let pNeg1 := pNeg + if decide (cycleStepSign a.phiCurr a.phiNext = -1) then 1 else 0
    let qPos1 := qPos + if decide (cycleStepSign a.psiCurr a.psiNext = 1) then 1 else 0
    let qNeg1 := qNeg + if decide (cycleStepSign a.psiCurr a.psiNext = -1) then 1 else 0
    have hregs : (fun reg : Fin (2 * s + 8) ↦
          if ((reconSpec n y).onSym st0 a).2 reg = true then regs0 reg + 1 else regs0 reg) =
        (fun reg : Fin (2 * s + 8) ↦
          if h1 : reg.val < s then cFwd1 ⟨reg.val, h1⟩
          else if h2 : reg.val < 2 * s then cRev1 ⟨reg.val - s, by omega⟩
          else if reg.val = 2 * s then pPos1
          else if reg.val = 2 * s + 1 then pNeg1
          else if reg.val = 2 * s + 2 then qPos1
          else if reg.val = 2 * s + 3 then qNeg1
          else if reg.val = 2 * s + 4 then mAcc + 1
          else if reg.val = 2 * s + 5 then t1Acc + 1
          else if reg.val = 2 * s + 6 then t2Acc + 1
          else cAcc) := by
      funext reg
      rcases lt_or_ge reg.val s with h1 | h1
      · have h1' : reg.val < primitivePeriod y := h1
        dsimp only [reconSpec, regs0, s]
        simp only [h1', ↓reduceDIte]
        rw [hf ⟨reg.val, h1'⟩]
        dsimp only [cFwd1, rootY]
        simp only [greedyRepeatStep_def, shiftStr_apply]
        by_cases hm : (y ((reg.val : ZMod (primitivePeriod y)) +
            (cFwd ⟨reg.val, h1'⟩ : ZMod (primitivePeriod y))).val).leStar a.symX
        · simp only [hm, decide_true, ↓reduceIte]
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      · have h1n : ¬ reg.val < primitivePeriod y := Nat.not_lt.mpr h1
        dsimp only [reconSpec, regs0, s]
        simp only [h1n, ↓reduceDIte]
        rcases lt_or_ge reg.val (2 * primitivePeriod y) with h2 | h2
        · simp only [h2, ↓reduceDIte]
          rw [hr ⟨reg.val - primitivePeriod y, by omega⟩]
          dsimp only [cRev1, revRootY]
          simp only [greedyRepeatStep_def, shiftStr_apply]
          by_cases hm : (revStr y (((reg.val - primitivePeriod y : ℕ) : ZMod (primitivePeriod y)) +
              (cRev ⟨reg.val - primitivePeriod y, by omega⟩ :
                ZMod (primitivePeriod y))).val).leStar a.symX
          · simp only [hm, decide_true, ↓reduceIte]
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
        · have h2n : ¬ reg.val < 2 * primitivePeriod y := Nat.not_lt.mpr h2
          simp only [h2n, ↓reduceDIte]
          dsimp only [pPos1, pNeg1, qPos1, qNeg1]
          have hcas : reg.val = 2 * primitivePeriod y ∨ reg.val = 2 * primitivePeriod y + 1 ∨
              reg.val = 2 * primitivePeriod y + 2 ∨ reg.val = 2 * primitivePeriod y + 3 ∨
              reg.val = 2 * primitivePeriod y + 4 ∨ reg.val = 2 * primitivePeriod y + 5 ∨
              reg.val = 2 * primitivePeriod y + 6 ∨ reg.val = 2 * primitivePeriod y + 7 := by
            have := reg.isLt; omega
          rcases hcas with hc | hc | hc | hc | hc | hc | hc | hc
          · simp [hc]; split_ifs <;> rfl
          · simp [hc]; split_ifs <;> rfl
          · simp [hc]; split_ifs <;> rfl
          · simp [hc]; split_ifs <;> rfl
          · simp [hc]
          · simp [hc]
          · simp [hc]
          · simp [hc]
    have hrec := ih st1 cFwd1 cRev1 pPos1 pNeg1 qPos1 qNeg1 (mAcc + 1) (t1Acc + 1) (t2Acc + 1) cAcc
      hf1 hr1
    dsimp only
    erw [evalScanPrefix_cons_def]
    dsimp only
    rw [hregs]
    rcases hrec with ⟨g1, g2, g3, g4, c1, c2, sw, me, sf, p0, q0, xf, xb, hrg⟩
    refine ⟨g1, g2, g3, g4, c1, c2, sw, me, ?_, ?_, ?_, ?_, ?_, fun reg ↦ ?_⟩
    · rw [sf]; simp [st1, reconSpec]
    · rw [p0]; dsimp only [st1, reconSpec]; cases st0.seenFirst <;> simp
    · rw [q0]; dsimp only [st1, reconSpec]; cases st0.seenFirst <;> simp
    · rw [xf]; simp [st1, reconSpec, Bool.and_assoc]
    · rw [xb]; simp [st1, reconSpec, Bool.and_assoc]
    · rw [hrg reg]
      rcases lt_or_ge reg.val (primitivePeriod y) with h1 | h1
      · simp only [h1, ↓reduceDIte, List.map_cons, List.foldl_cons]; rfl
      · have h1n : ¬ reg.val < primitivePeriod y := Nat.not_lt.mpr h1
        simp only [h1n, ↓reduceDIte]
        rcases lt_or_ge reg.val (2 * primitivePeriod y) with h2 | h2
        · simp only [h2, ↓reduceDIte, List.map_cons, List.foldl_cons]; rfl
        · have h2n : ¬ reg.val < 2 * primitivePeriod y := Nat.not_lt.mpr h2
          simp only [h2n, ↓reduceDIte]
          dsimp only [pPos1, pNeg1, qPos1, qNeg1]
          have hcas : reg.val = 2 * primitivePeriod y ∨ reg.val = 2 * primitivePeriod y + 1 ∨
              reg.val = 2 * primitivePeriod y + 2 ∨ reg.val = 2 * primitivePeriod y + 3 ∨
              reg.val = 2 * primitivePeriod y + 4 ∨ reg.val = 2 * primitivePeriod y + 5 ∨
              reg.val = 2 * primitivePeriod y + 6 ∨ reg.val = 2 * primitivePeriod y + 7 := by
            have := reg.isLt; omega
          rcases hcas with hc | hc | hc | hc | hc | hc | hc | hc
          · simp [hc, List.countP_cons]; split_ifs <;> omega
          · simp [hc, List.countP_cons]; split_ifs <;> omega
          · simp [hc, List.countP_cons]; split_ifs <;> omega
          · simp [hc, List.countP_cons]; split_ifs <;> omega
          · simp [hc, List.length_cons]; omega
          · simp [hc, List.length_cons]; omega
          · simp [hc, List.length_cons]; omega
          · simp [hc]

end Papers.arxiv_2501_01599
