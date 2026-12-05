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

public import Papers.arxiv_2501_01599.AlgorithmsReconTM2Aux
import Mathlib.Tactic.Ring

/-!
# Full `evalSpec` Correctness for `reconSpec` / `reconTM2`

This module proves `evalSpec_reconSpec`: on `reconInputList x φ ψ` (length `m`), `reconSpec n y`
evaluates to `[decideRecon x y φ ψ]` whenever `1 ≤ m` and `3 ≤ n`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

private lemma evalScan_reconSpec_eq {m n : ℕ} [NeZero n] (hm : 1 ≤ m)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    let s := primitivePeriod y
    let : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    let revRootY : ZMod s → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
    let L := reconInputList x φ ψ
    let pPos := L.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = 1)
    let pNeg := L.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = -1)
    let qPos := L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = 1)
    let qNeg := L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = -1)
    let scan := evalScan (reconSpec n y) L (reconSpec n y).initS (fun _ ↦ 0)
    scan.1.phi0 = φ 0 ∧ scan.1.psi0 = ψ 0 ∧
    scan.1.xAllFwd = (reconInputList x φ ψ).all (fun sym ↦ sym.symX == .fwd) ∧
    scan.1.xAllBwd = (reconInputList x φ ψ).all (fun sym ↦ sym.symX == .bwd) ∧
    (∀ reg : Fin (2 * s + 8), scan.2 reg =
      if _h1 : reg.val < s then
        greedyRepeatCount (shiftStr (reg.val : ZMod s) rootY) (cycleStringList x)
      else if _h2 : reg.val < 2 * s then
        greedyRepeatCount (shiftStr ((reg.val - s : ℕ) : ZMod s) revRootY) (cycleStringList x)
      else if reg.val = 2 * s then pPos
      else if reg.val = 2 * s + 1 then pNeg
      else if reg.val = 2 * s + 2 then qPos
      else if reg.val = 2 * s + 3 then qNeg
      else if reg.val = 2 * s + 4 then m
      else if reg.val = 2 * s + 5 then m + 1
      else if reg.val = 2 * s + 6 then m + 1
      else 0) := by
  let s := primitivePeriod y
  have hs_pos : 0 < s := primitivePeriod_pos y
  have : NeZero s := ⟨hs_pos.ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  let revRootY : ZMod s → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
  let L := reconInputList x φ ψ
  have hm_ne : L ≠ [] := by intro h; have := congrArg List.length h; simp [L] at this; omega
  obtain ⟨sym0, Ltail, hL_cons⟩ := List.exists_cons_of_ne_nil hm_ne
  have hsym0 : sym0.phiCurr = φ 0 ∧ sym0.psiCurr = ψ 0 := by
    have hget := congrArg (fun l ↦ l[0]?) hL_cons
    have h0m : 0 < m := hm
    simp only [L, reconInputList_def, List.getElem?_cons_zero, List.getElem?_ofFn,
      dite_eq_left h0m, Nat.cast_zero, Option.some.injEq] at hget
    rw [← hget]
    exact ⟨rfl, rfl⟩
  have hmap : L.map (·.symX) = cycleStringList x := by
    refine List.ext_getElem (by simp [L, length_reconInputList, length_cycleStringList])
      fun i h₁ h₂ ↦ ?_
    simp only [L, List.getElem_map, reconInputList_def, cycleStringList_def, List.getElem_ofFn]
  have h0st : ∀ i : Fin s, (reconSpec n y).initS.fwdIdx i = (i.val : ZMod s) + ((0 : ℕ) : ZMod s) :=
    fun i ↦ by dsimp only [s]; rw [reconSpec_initS_fwdIdx]; simp
  have h0rev : ∀ i : Fin s, (reconSpec n y).initS.revIdx i =
    (i.val : ZMod s) + ((0 : ℕ) : ZMod s) :=
    fun i ↦ by dsimp only [s]; rw [reconSpec_initS_revIdx]; simp
  have h0r : (fun _ : Fin (2 * s + 8) ↦ 0) =
      fun reg : Fin (2 * s + 8) ↦
        if h1 : reg.val < s then 0
        else if h2 : reg.val < 2 * s then 0
        else if reg.val = 2 * s then 0
        else if reg.val = 2 * s + 1 then 0
        else if reg.val = 2 * s + 2 then 0
        else if reg.val = 2 * s + 3 then 0
        else if reg.val = 2 * s + 4 then 0
        else if reg.val = 2 * s + 5 then 0
        else if reg.val = 2 * s + 6 then 0
        else 0 := funext fun reg ↦ by split_ifs <;> rfl
  have hpre := evalScanPrefix_reconSpec y L (reconSpec n y).initS (fun _ ↦ 0) (fun _ ↦ 0)
    0 0 0 0 0 0 0 0 h0st h0rev
  rw [← h0r] at hpre
  let scan := evalScan (reconSpec n y) L (reconSpec n y).initS (fun _ ↦ 0)
  have hL_app : scan =
      let mid := evalScanPrefix (reconSpec n y) L (reconSpec n y).initS (fun _ ↦ 0)
      evalScan (reconSpec n y) [] mid.1 mid.2 := by
    dsimp only [scan]
    simpa only [List.append_nil] using
      evalScanPrefix_append (reconSpec n y) (xs := L) (ys := [])
        (st := (reconSpec n y).initS) (regs := fun _ ↦ 0)
  have hscan_st : scan.1 =
    (evalScanPrefix (reconSpec n y) L (reconSpec n y).initS (fun _ ↦ 0)).1 := by
    rw [hL_app, evalScan_nil_def]
    dsimp only
    rw [reconSpec_onEOF_fst]
  have hp0 : scan.1.phi0 = φ 0 := by
    rw [hscan_st, hpre.2.2.2.2.2.2.2.2.2.1]
    have hsf0 : (reconSpec n y).initS.seenFirst = false := rfl
    rw [hsf0, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), hL_cons]; exact hsym0.1
  have hq0 : scan.1.psi0 = ψ 0 := by
    rw [hscan_st, hpre.2.2.2.2.2.2.2.2.2.2.1]
    have hsf0 : (reconSpec n y).initS.seenFirst = false := rfl
    rw [hsf0, ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true), hL_cons]; exact hsym0.2
  have hxf_eq : scan.1.xAllFwd = (reconInputList x φ ψ).all (fun sym ↦ sym.symX == .fwd) := by
    rw [hscan_st, hpre.2.2.2.2.2.2.2.2.2.2.2.1]
    have hxf0 : (reconSpec n y).initS.xAllFwd = true := rfl
    rw [hxf0, Bool.true_and]
  have hxb_eq : scan.1.xAllBwd = (reconInputList x φ ψ).all (fun sym ↦ sym.symX == .bwd) := by
    rw [hscan_st, hpre.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hxb0 : (reconSpec n y).initS.xAllBwd = true := rfl
    rw [hxb0, Bool.true_and]
  refine ⟨hp0, hq0, hxf_eq, hxb_eq, fun reg ↦ ?_⟩
  have heq : scan.2 reg =
      let p := evalScanPrefix (reconSpec n y) L (reconSpec n y).initS (fun _ ↦ 0)
      if ((reconSpec n y).onEOF p.1).2 reg then p.2 reg + 1 else p.2 reg := by
    rw [hL_app, evalScan_nil_def]
  rw [heq]
  dsimp only
  rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2 reg, hmap, reconSpec_onEOF_snd]
  dsimp only [s]
  have hLen : L.length = m := length_reconInputList x φ ψ
  by_cases h1 : reg.val < primitivePeriod y
  · have hne : ¬ (reg.val = 2 * primitivePeriod y + 5 ∨
        reg.val = 2 * primitivePeriod y + 6) := by omega
    simp only [h1, ↓reduceDIte, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : reg.val < 2 * primitivePeriod y
    · have hne : ¬ (reg.val = 2 * primitivePeriod y + 5 ∨
          reg.val = 2 * primitivePeriod y + 6) := by omega
      simp only [h2, ↓reduceDIte, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [h2, ↓reduceDIte]
      by_cases h3 : reg.val = 2 * primitivePeriod y
      · simp only [h3, ↓reduceIte, zero_add]; simp; rfl
      · simp only [h3, ↓reduceIte]
        by_cases h4 : reg.val = 2 * primitivePeriod y + 1
        · simp only [h4, ↓reduceIte, zero_add]; simp; rfl
        · simp only [h4, ↓reduceIte]
          by_cases h5 : reg.val = 2 * primitivePeriod y + 2
          · simp only [h5, ↓reduceIte, zero_add]; simp; rfl
          · simp only [h5, ↓reduceIte]
            by_cases h6 : reg.val = 2 * primitivePeriod y + 3
            · simp only [h6, ↓reduceIte, zero_add]; simp; rfl
            · simp only [h6, ↓reduceIte]
              by_cases h7 : reg.val = 2 * primitivePeriod y + 4
              · simp only [h7, ↓reduceIte, zero_add, hLen]; simp
              · simp only [h7, ↓reduceIte]
                by_cases h8 : reg.val = 2 * primitivePeriod y + 5
                · simp only [h8, ↓reduceIte, zero_add, hLen]; simp
                · simp only [h8, ↓reduceIte]
                  by_cases h9 : reg.val = 2 * primitivePeriod y + 6
                  · simp only [h9, ↓reduceIte, zero_add, hLen]; simp
                  · simp only [h9, ↓reduceIte]; simp

theorem evalSpec_reconSpec {m n : ℕ} [NeZero m] [NeZero n] (hm : 1 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) :
    evalSpec (reconSpec n y) (reconInputList x φ ψ) = [decideRecon x y φ ψ] := by
  let s := primitivePeriod y
  have hs_pos : 0 < s := primitivePeriod_pos y
  have : NeZero s := ⟨hs_pos.ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  let revRootY : ZMod s → OrientationSym := fun j ↦ revStr y (j.val : ZMod n)
  let L := reconInputList x φ ψ
  obtain ⟨_, hxf, hxb, hphi_inc, hpsi_inc, hpsi_le⟩ := reconInputList_summary hn x y φ ψ
  let pPos := L.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = 1)
  let pNeg := L.countP fun sym ↦ decide (cycleStepSign sym.phiCurr sym.phiNext = -1)
  let qPos := L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = 1)
  let qNeg := L.countP fun sym ↦ decide (cycleStepSign sym.psiCurr sym.psiNext = -1)
  have hphi_mul : (pPos : ℤ) - (pNeg : ℤ) = homWind φ * (n : ℤ) :=
    hphi_inc.trans (homIncrease_eq_homWind_mul hn φ)
  have hpsi_mul : (qPos : ℤ) - (qNeg : ℤ) = homWind ψ * (n : ℤ) :=
    hpsi_inc.trans (homIncrease_eq_homWind_mul hn ψ)
  let wPhi := (homWind φ).natAbs * n
  let wPsi := (homWind ψ).natAbs * n
  have hdiff_abs : ∀ a b : ℕ, ((max a b - min a b : ℕ) : ℤ) = |(a : ℤ) - (b : ℤ)| := by
    intro a b
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (Int.ofNat_le.mpr h))]
      omega
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr h))]
      omega
  have hwPhi_eq : max pPos pNeg - min pPos pNeg = wPhi := by
    have h := hdiff_abs pPos pNeg
    rw [hphi_mul, abs_mul] at h
    have h2 : |(homWind φ : ℤ)| * |(n : ℤ)| = ((wPhi : ℕ) : ℤ) := by
      simp [wPhi, abs_of_nonneg (Int.natCast_nonneg n)]
    omega
  have hwPsi_eq : max qPos qNeg - min qPos qNeg = wPsi := by
    have h := hdiff_abs qPos qNeg
    rw [hpsi_mul, abs_mul] at h
    have h2 : |(homWind ψ : ℤ)| * |(n : ℤ)| = ((wPsi : ℕ) : ℤ) := by
      simp [wPsi, abs_of_nonneg (Int.natCast_nonneg n)]
    omega
  have hwPsi_le_m : wPsi ≤ m := by
    have h1 : qPos + qNeg ≤ m := hpsi_le
    have h2 : max qPos qNeg - min qPos qNeg ≤ qPos + qNeg := by omega
    omega
  rw [evalSpec_def]
  let scan := evalScan (reconSpec n y) L (reconSpec n y).initS (fun _ ↦ 0)
  obtain ⟨hscan_p0, hscan_q0, hscan_xf, hscan_xb, hscan_regs⟩ :=
    evalScan_reconSpec_eq hm x y φ ψ
  let es0 : ExecState (ReconState n s) (2 * s + 8) := ⟨scan.1, scan.2, []⟩
  have hsc := evalProg_reconScalar es0 pPos pNeg qPos qNeg m wPhi wPsi
    (by
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_left rfl])
    (by
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl])
    (by
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
    (by
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl])
    (by
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left rfl])
    (by
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl])
    (by
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left rfl])
    hwPhi_eq hwPsi_eq hwPsi_le_m
  let yAllSym : Bool := decide (∀ j : ZMod n, y j = .sym)
  let rPhiPos : Fin (2 * s + 8) := ⟨2 * s, by omega⟩
  let rPhiNeg : Fin (2 * s + 8) := ⟨2 * s + 1, by omega⟩
  let rPsiPos : Fin (2 * s + 8) := ⟨2 * s + 2, by omega⟩
  let rPsiNeg : Fin (2 * s + 8) := ⟨2 * s + 3, by omega⟩
  let rM : Fin (2 * s + 8) := ⟨2 * s + 4, by omega⟩
  let rT1 : Fin (2 * s + 8) := ⟨2 * s + 5, by omega⟩
  let rT2 : Fin (2 * s + 8) := ⟨2 * s + 6, by omega⟩
  let rConst : Fin (2 * s + 8) := ⟨2 * s + 7, by omega⟩
  let progScalar : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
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
      .loadConst rConst (encodeBinaryNat (s - 1)) (stripTrailingFalse_encodeBinaryNat _) ]
  let es1 := evalProg progScalar es0
  have hfwd := evalProg_reconShift_flatMap false (List.finRange s) (List.nodup_finRange s) es1
    (wPsi + 1) (s - 1) hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  let progFwd : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
    (List.finRange s).flatMap fun i : Fin s ↦
      reconShiftCheckInstr ⟨i.val, by omega⟩ rT2 rConst
        (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega)) false i
  have haux : ∀ (r₁ r₂ : Fin (2 * s + 8)) (hr : r₁ = r₂)
      (h1a : r₁ ≠ ⟨2 * s + 6, by omega⟩) (h1b : r₁ ≠ ⟨2 * s + 7, by omega⟩)
      (h2a : r₂ ≠ ⟨2 * s + 6, by omega⟩) (h2b : r₂ ≠ ⟨2 * s + 7, by omega⟩)
      (isRev : Bool) (i : Fin s),
      reconShiftCheckInstr (n := n) r₁ ⟨2 * s + 6, by omega⟩ ⟨2 * s + 7, by omega⟩
        h1a h1b isRev i =
      reconShiftCheckInstr (n := n) r₂ ⟨2 * s + 6, by omega⟩ ⟨2 * s + 7, by omega⟩
        h2a h2b isRev i := by
    intro r₁ r₂ hr; subst hr; intro _ _ _ _ _ _; rfl
  have hprogFwd_eq :
      (List.finRange s).flatMap (fun i : Fin s ↦
        reconShiftCheckInstr (n := n)
          ⟨(if false = true then s + i.val else i.val),
            by split_ifs <;> have := i.isLt <;> omega⟩
          ⟨2 * s + 6, by omega⟩ ⟨2 * s + 7, by omega⟩
          (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
          (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
          false i) = progFwd := by
    dsimp only [progFwd, rT2, rConst]
    refine congrArg (fun f ↦ List.flatMap f (List.finRange s)) (funext fun i ↦ ?_)
    exact haux _ _ (Fin.ext (by simp)) _ _ _ _ false i
  rw [hprogFwd_eq] at hfwd
  let es2 := evalProg progFwd es1
  have hrev := evalProg_reconShift_flatMap true (List.finRange s) (List.nodup_finRange s) es2
    (wPsi + 1) (s - 1) hfwd.2.2.2.2.2.2.2.2.2.2.1 hfwd.2.2.2.2.2.2.2.2.2.2.2.1 rfl
  let progRev : List (MicroInstr (ReconState n s) (2 * s + 8) 2 1) :=
    (List.finRange s).flatMap fun i : Fin s ↦
      reconShiftCheckInstr ⟨s + i.val, by omega⟩ rT2 rConst
        (fin_ne_add (by have := i.isLt; omega)) (fin_ne_add (by have := i.isLt; omega)) true i
  have hprogRev_eq :
      (List.finRange s).flatMap (fun i : Fin s ↦
        reconShiftCheckInstr (n := n)
          ⟨(if true = true then s + i.val else i.val),
            by split_ifs <;> have := i.isLt <;> omega⟩
          ⟨2 * s + 6, by omega⟩ ⟨2 * s + 7, by omega⟩
          (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
          (fin_ne_add (by split_ifs <;> have := i.isLt <;> omega))
          true i) = progRev := by
    dsimp only [progRev, rT2, rConst]
    refine congrArg (fun f ↦ List.flatMap f (List.finRange s)) (funext fun i ↦ ?_)
    exact haux _ _ (Fin.ext (by simp)) _ _ _ _ true i
  rw [hprogRev_eq] at hrev
  let es3 := evalProg progRev es2
  let emitInstr : MicroInstr (ReconState n s) (2 * s + 8) 2 1 :=
    .emitOut (fun st ↦
      [evalReconFromSummary n s yAllSym st.xAllFwd st.xAllBwd st.sameWind
        (st.phiCmp == .eq) (st.phiCmp == .gt) st.mulEq st.phi0 st.psi0
        (fun j ↦ st.fwdStrict ⟨j.val, ZMod.val_lt j⟩)
        (fun j ↦ st.fwdGamma ⟨j.val, ZMod.val_lt j⟩)
        (fun j ↦ st.revStrict ⟨j.val, ZMod.val_lt j⟩)
        (fun j ↦ st.revGamma ⟨j.val, ZMod.val_lt j⟩)])
      (fun _ ↦ by simp)
  have hprog_eq : evalProg (reconSpec n y).prog es0 =
      evalMicroInstr emitInstr es3 := by
    rw [reconSpec_prog_def]
    dsimp only
    change evalProg (progScalar ++ progFwd ++ progRev ++ [emitInstr]) es0 = _
    rw [evalProg_append_def, evalProg_append_def, evalProg_append_def,
      evalProg_cons_def, evalProg_nil_def]
  change (evalProg (reconSpec n y).prog es0).out = [decideRecon x y φ ψ]
  rw [hprog_eq, evalMicroInstr_emitOut_def]
  have hout3 : es3.out = [] := hrev.1.trans (hfwd.1.trans hsc.1)
  rw [hout3, List.append_nil]
  refine congrArg (fun b ↦ [b]) ?_
  have hphiCmp : es3.st.phiCmp = compare pPos pNeg :=
    hrev.2.2.2.2.2.2.1.trans (hfwd.2.2.2.2.2.2.1.trans hsc.2.2.2.2.2.2.2.2.2.2.1)
  have hsame : es3.st.sameWind =
      ((compare pPos pNeg == compare qPos qNeg) && (compare wPhi wPsi == .eq)) :=
    hrev.2.2.2.2.2.2.2.2.1.trans (hfwd.2.2.2.2.2.2.2.2.1.trans hsc.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hmul : es3.st.mulEq = (compare m wPsi == .eq) :=
    hrev.2.2.2.2.2.2.2.2.2.1.trans (hfwd.2.2.2.2.2.2.2.2.2.1.trans hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hp0 : es3.st.phi0 = φ 0 :=
    (hrev.2.2.1.trans (hfwd.2.2.1.trans hsc.2.2.1)).trans hscan_p0
  have hq0 : es3.st.psi0 = ψ 0 :=
    (hrev.2.2.2.1.trans (hfwd.2.2.2.1.trans hsc.2.2.2.1)).trans hscan_q0
  have hxf_eq : es3.st.xAllFwd = decide (∀ i : ZMod m, x i = .fwd) :=
    (hrev.2.2.2.2.1.trans (hfwd.2.2.2.2.1.trans hsc.2.2.2.2.1)).trans (hscan_xf.trans hxf)
  have hxb_eq : es3.st.xAllBwd = decide (∀ i : ZMod m, x i = .bwd) :=
    (hrev.2.2.2.2.2.1.trans (hfwd.2.2.2.2.2.1.trans hsc.2.2.2.2.2.1)).trans (hscan_xb.trans hxb)
  have hfg : es3.st.fwdGamma = fun j : Fin s ↦
      decide (wPsi + 1 ≤ greedyRepeatCount (shiftStr (j.val : ZMod s) rootY)
        (cycleStringList x)) := by
    rw [(hrev.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl).1, (hfwd.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2.2.2.1]
    ext j; simp only [List.mem_finRange, ↓reduceIte]
    have hj : j.val < primitivePeriod y := j.isLt
    have hreg : es1.regs ⟨j.val, by omega⟩ =
        greedyRepeatCount (shiftStr (j.val : ZMod s) rootY) (cycleStringList x) := by
      rw [hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨j.val, by omega⟩
          (by dsimp only; have := j.isLt; omega)]
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_left hj]
    simp only [hreg]
  have hfs : es3.st.fwdStrict = fun j : Fin s ↦
      decide (wPsi + s ≤ greedyRepeatCount (shiftStr (j.val : ZMod s) rootY)
        (cycleStringList x)) := by
    rw [(hrev.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl).2.1,
      (hfwd.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2.2.2.2]
    ext j; simp only [List.mem_finRange, ↓reduceIte]
    have hj : j.val < primitivePeriod y := j.isLt
    have hreg : es1.regs ⟨j.val, by omega⟩ =
        greedyRepeatCount (shiftStr (j.val : ZMod s) rootY) (cycleStringList x) := by
      rw [hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨j.val, by omega⟩
          (by dsimp only; have := j.isLt; omega)]
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_left hj]
    have hadd : wPsi + 1 + (s - 1) = wPsi + s := by omega
    simp only [hreg, hadd]
  have hrg : es3.st.revGamma = fun j : Fin s ↦
      decide (wPsi + 1 ≤ greedyRepeatCount (shiftStr (j.val : ZMod s) revRootY)
        (cycleStringList x)) := by
    rw [(hrev.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl).2.2.1]
    ext j; simp only [List.mem_finRange, ↓reduceIte]
    have hj : j.val < primitivePeriod y := j.isLt
    have hreg : es2.regs ⟨s + j.val, by omega⟩ =
        greedyRepeatCount (shiftStr (j.val : ZMod s) revRootY) (cycleStringList x) := by
      rw [(hfwd.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2.2.1 j,
        hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨s + j.val, by omega⟩
          (by dsimp only; have := j.isLt; omega)]
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    simp only [hreg]
  have hrs : es3.st.revStrict = fun j : Fin s ↦
      decide (wPsi + s ≤ greedyRepeatCount (shiftStr (j.val : ZMod s) revRootY)
        (cycleStringList x)) := by
    rw [(hrev.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl).2.2.2]
    ext j; simp only [List.mem_finRange, ↓reduceIte]
    have hj : j.val < primitivePeriod y := j.isLt
    have hreg : es2.regs ⟨s + j.val, by omega⟩ =
        greedyRepeatCount (shiftStr (j.val : ZMod s) revRootY) (cycleStringList x) := by
      rw [(hfwd.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl).2.2.1 j,
        hsc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨s + j.val, by omega⟩
          (by dsimp only; have := j.isLt; omega)]
      dsimp only [es0, s]
      rw [hscan_regs, Fin.val_mk, dite_eq_right (by omega), dite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    have hadd : wPsi + 1 + (s - 1) = wPsi + s := by omega
    simp only [hreg, hadd]
  have hcmp_phi : compare pPos pNeg = compare (homWind φ) 0 := by
    rcases lt_trichotomy pPos pNeg with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, compare_lt_iff_lt.mpr (by nlinarith)]
    · rw [h, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr (by nlinarith)]
    · rw [Nat.compare_eq_gt.mpr h, compare_gt_iff_gt.mpr (by nlinarith)]
  have hcmp_psi : compare qPos qNeg = compare (homWind ψ) 0 := by
    rcases lt_trichotomy qPos qNeg with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, compare_lt_iff_lt.mpr (by nlinarith)]
    · rw [h, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr (by nlinarith)]
    · rw [Nat.compare_eq_gt.mpr h, compare_gt_iff_gt.mpr (by nlinarith)]
  have hsame_eq : es3.st.sameWind = decide (homWind φ = homWind ψ) := by
    rw [hsame, hcmp_phi, hcmp_psi]
    by_cases hweq : homWind φ = homWind ψ
    · have hw_eq : wPhi = wPsi := by simp [wPhi, wPsi, hweq]
      simp [hweq, hw_eq]
    · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false hweq]
      by_cases hc : compare (homWind φ) 0 = compare (homWind ψ) 0
      · right; intro hcmp
        have hweq_abs : wPhi = wPsi := Nat.compare_eq_eq.mp hcmp
        have hnat : (homWind φ).natAbs = (homWind ψ).natAbs :=
          Nat.eq_of_mul_eq_mul_right (NeZero.pos n) hweq_abs
        rcases lt_trichotomy (homWind φ) 0 with h1 | h1 | h1 <;>
          rcases lt_trichotomy (homWind ψ) 0 with h2 | h2 | h2
        · omega
        · rw [compare_lt_iff_lt.mpr h1, compare_eq_iff_eq.mpr h2] at hc; cases hc
        · rw [compare_lt_iff_lt.mpr h1, compare_gt_iff_gt.mpr h2] at hc; cases hc
        · rw [compare_eq_iff_eq.mpr h1, compare_lt_iff_lt.mpr h2] at hc; cases hc
        · omega
        · rw [compare_eq_iff_eq.mpr h1, compare_gt_iff_gt.mpr h2] at hc; cases hc
        · rw [compare_gt_iff_gt.mpr h1, compare_lt_iff_lt.mpr h2] at hc; cases hc
        · rw [compare_gt_iff_gt.mpr h1, compare_eq_iff_eq.mpr h2] at hc; cases hc
        · omega
      · left; exact hc
  have hzero_eq : (es3.st.phiCmp == .eq) = decide (homWind φ = 0) := by
    rw [hphiCmp, hcmp_phi]; cases h : compare (homWind φ) 0 with
    | lt => simp [(compare_lt_iff_lt.mp h).ne]
    | eq => simp [compare_eq_iff_eq.mp h]
    | gt => simp [(compare_gt_iff_gt.mp h).ne']
  have hpos_eq : (es3.st.phiCmp == .gt) = decide (0 < homWind φ) := by
    rw [hphiCmp, hcmp_phi]; cases h : compare (homWind φ) 0 with
    | lt => simp [not_lt.mpr (compare_lt_iff_lt.mp h).le]
    | eq => simp [compare_eq_iff_eq.mp h]
    | gt => simp [compare_gt_iff_gt.mp h]
  rw [hsame_eq, hzero_eq, hpos_eq, hp0, hq0, hxf_eq, hxb_eq]
  rw [decideRecon_def]
  by_cases hweq : homWind φ = homWind ψ
  · have hw_eq : wPsi = (homWind φ).natAbs * n := by simp [wPsi, hweq]
    have hmul_eq : es3.st.mulEq = decide (m = (homWind φ).natAbs * n) := by
      rw [hmul, hw_eq]
      rcases eq_or_ne m ((homWind φ).natAbs * n) with h | h
      · simp [h]
      · simp [h]
    rw [hmul_eq, evalReconFromSummary_def]
    have hsame_t : decide (homWind φ = homWind ψ) = true := decide_eq_true hweq
    have hne_f : ¬ (homWind φ ≠ homWind ψ) := not_not.mpr hweq
    rw [hsame_t, Bool.not_true, ite_eq_right Bool.false_ne_true, ite_eq_right hne_f]
    by_cases hw0 : homWind φ = 0
    · rw [ite_eq_left (decide_eq_true hw0), ite_eq_left hw0]
    · rw [ite_eq_right (by simp [hw0]), ite_eq_right hw0]
      by_cases hwpos : 0 < homWind φ
      · rw [ite_eq_left (decide_eq_true hwpos), ite_eq_left hwpos]
        rw [hfg, hfs, hw_eq, decideReconPos_def]
        dsimp only [yAllSym, s]
        simp only [ZMod.natCast_zmod_val, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        split_ifs <;> rfl
      · rw [ite_eq_right (by simp [hwpos]), ite_eq_right hwpos]
        simp only [hrg, hrs, hw_eq, ZMod.natCast_zmod_val]
        symm
        rw [decideReconPos_def]
        exact decideReconPos_rev_eq_with (primitivePeriod_revStr y) x y
          (homWind φ).natAbs (-(φ 0)) (-(ψ 0))
  · simp [hweq, evalReconFromSummary_def]

end Papers.arxiv_2501_01599
