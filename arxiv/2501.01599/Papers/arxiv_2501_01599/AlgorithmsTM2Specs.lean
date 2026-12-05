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

public import Papers.arxiv_2501_01599.AlgorithmsExecProofs
public import Papers.arxiv_2501_01599.AlgorithmsGreedy
import Mathlib.Tactic.Ring

/-!
# Explicit `Turing.FinTM2` Streaming Specifications for `Lemma 4.2` Parts (1)-(3)

This module constructs the `StreamSpec` / `Turing.FinTM2` machines for `Lemma 4.2`
(`\label{lem:Complexity}`, `main.tex:682-707`) and proves exact `evalSpec` correctness:
- `part1Spec` / `part1TM2`: `greedyRepeatCount u L / s` in `O(m)` time and `O(log m)` space,
- `part2Spec` / `part2TM2`: `sup_{i : ZMod s} greedyRepeatCount (shiftStr i rootY) L / s` in
  `O(s * m)` time and `O(log m)` auxiliary space (using an in-register `max` gadget),
- `part3Spec` / `part3TM2`: `{i : ZMod s | r * s + 1 ≤ greedyRepeatCount (shiftStr i rootY) L}`
  encoded as `encodeShiftSet` in `O(s * m)` time and `O(s * log s + log m)` auxiliary space.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-! ### Part (1): `part1Spec` and `part1TM2` -/

/-- `StreamSpec` computing `greedyRepeatCount u L / s` in one register and state `ZMod s`. -/
def part1Spec {s : ℕ} [NeZero s] (u : ZMod s → OrientationSym) : StreamSpec OrientationSym 1 where
  S := ZMod s
  initS := 0
  maxRem := s
  maxOut := 0
  onSym i a := if (u i).leStar a then (i + 1, fun _ ↦ true) else (i, fun _ ↦ false)
  onEOF i := (i, fun _ ↦ false)
  prog := [.divConst 0 s (NeZero.pos s) le_rfl (fun i _ ↦ i), .copyToOut 0]

theorem part1Spec_def {s : ℕ} [NeZero s] (u : ZMod s → OrientationSym) :
    part1Spec u =
      { S := ZMod s
        initS := 0
        maxRem := s
        maxOut := 0
        onSym := fun i a ↦
          if (u i).leStar a then (i + 1, fun _ ↦ true) else (i, fun _ ↦ false)
        onEOF := fun i ↦ (i, fun _ ↦ false)
        prog := [.divConst 0 s (NeZero.pos s) le_rfl (fun i _ ↦ i), .copyToOut 0] } := rfl

theorem part1Spec_prog_def {s : ℕ} [NeZero s] (u : ZMod s → OrientationSym) :
    (part1Spec u).prog =
      [.divConst 0 s (NeZero.pos s) le_rfl (fun i _ ↦ i), .copyToOut 0] := rfl

/-- Explicit `Turing.FinTM2` for `Lemma 4.2` Part (1). -/
def part1TM2 {s : ℕ} [NeZero s] (u : ZMod s → OrientationSym) : FinTM2 :=
  (part1Spec u).toFinTM2

private lemma evalScanPrefix_part1Spec {s : ℕ} [NeZero s] (u : ZMod s → OrientationSym)
    (xs : List OrientationSym) (c : ℕ) :
    evalScanPrefix (part1Spec u) xs (c : ZMod s) (fun _ ↦ c) =
      (((xs.foldl (greedyRepeatStep u) c : ℕ) : ZMod s),
        fun _ ↦ xs.foldl (greedyRepeatStep u) c) := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    erw [evalScanPrefix_cons_def]
    dsimp only [part1Spec]
    by_cases hm : (u (c : ZMod s)).leStar a
    · simp only [hm, ↓reduceIte, List.foldl_cons, greedyRepeatStep_def]
      have hcast : (c : ZMod s) + 1 = ((c + 1 : ℕ) : ZMod s) := by push_cast; ring
      rw [hcast]
      exact ih (c + 1)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, greedyRepeatStep_def]
      exact ih c

theorem evalSpec_part1Spec {s : ℕ} [NeZero s] (u : ZMod s → OrientationSym)
    (L : List OrientationSym) :
    evalSpec (part1Spec u) L = encodeBinaryNat (greedyRepeatCount u L / s) := by
  rw [evalSpec_def]
  have hscan : evalScan (part1Spec u) L (part1Spec u).initS (fun _ ↦ 0) =
      (((greedyRepeatCount u L : ℕ) : ZMod s), fun _ ↦ greedyRepeatCount u L) := by
    conv_lhs => rw [← List.append_nil L]
    rw [evalScanPrefix_append]
    have h0 : (part1Spec u).initS = ((0 : ℕ) : ZMod s) := by simp [part1Spec]
    change evalScan (part1Spec u) [] (evalScanPrefix (part1Spec u) L (part1Spec u).initS
      (fun _ ↦ 0)).1 (evalScanPrefix (part1Spec u) L (part1Spec u).initS (fun _ ↦ 0)).2 = _
    rw [h0, evalScanPrefix_part1Spec u L 0, evalScan_nil_def]
    dsimp only [part1Spec]
    refine Prod.ext rfl ?_
    funext _; rfl
  rw [hscan]
  dsimp only [part1Spec]
  rw [evalProg_cons_def, evalMicroInstr_divConst_def, evalProg_cons_def,
    evalMicroInstr_copyToOut_def, evalProg_nil_def]
  dsimp only
  simp only [Function.update_self, List.append_nil]

/-! ### Part (2): `part2Spec` and `part2TM2` -/

/-- Micro-program gadget copying register `src` into register `dst`. -/
def copyReg {S : Type} {numRegs : ℕ} (maxRem maxOut : ℕ)
    (dst src : Fin numRegs) (hne : dst ≠ src) :
    List (MicroInstr S numRegs maxRem maxOut) :=
  [.loadConst dst [] rfl, .subAbs dst src hne (fun st _ _ ↦ st)]

theorem copyReg_def {S : Type} {numRegs : ℕ} (maxRem maxOut : ℕ)
    (dst src : Fin numRegs) (hne : dst ≠ src) :
    copyReg (S := S) maxRem maxOut dst src hne =
      [.loadConst dst [] rfl, .subAbs dst src hne (fun st _ _ ↦ st)] := rfl

private lemma evalProg_copyReg {S : Type} {numRegs maxRem maxOut : ℕ}
    (dst src : Fin numRegs) (hne : dst ≠ src) (es : ExecState S numRegs) :
    evalProg (copyReg maxRem maxOut dst src hne) es =
      { es with regs := Function.update es.regs dst (es.regs src) } := by
  dsimp only [copyReg]
  rw [evalProg_cons_def]
  erw [evalMicroInstr_loadConst_def]
  simp only [evalProg_cons_def, evalMicroInstr_subAbs_def, evalProg_nil_def, natOfBits_nil,
    Function.update_of_ne hne.symm, Function.update_self, Function.update_idem,
    Nat.zero_max, Nat.zero_min, Nat.sub_zero]

lemma fin_ne_add {m a b : ℕ} {ha : a < m} {hb : b < m} (hne : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun h ↦ hne (congrArg Fin.val h)

/-- Micro-program step updating accumulator register `s` to `max (reg s) (reg i)`. -/
def part2MaxStep (s : ℕ) (i : Fin s) :
    List (MicroInstr (Fin s → ZMod s) (s + 4) (max s 2) 0) :=
  let rCnt : Fin (s + 4) := ⟨i.val, by omega⟩
  let rAcc : Fin (s + 4) := ⟨s, by omega⟩
  let rM   : Fin (s + 4) := ⟨s + 1, by omega⟩
  let rS1  : Fin (s + 4) := ⟨s + 2, by omega⟩
  let rS2  : Fin (s + 4) := ⟨s + 3, by omega⟩
  copyReg (max s 2) 0 rS1 rAcc (fin_ne_add (by omega)) ++
  [.subAbs rS1 rCnt (fin_ne_add (by have := i.isLt; omega)) (fun st _ _ ↦ st)] ++
  copyReg (max s 2) 0 rS2 rM (fin_ne_add (by omega)) ++
  [.subAbs rS2 rAcc (fin_ne_add (by omega)) (fun st _ _ ↦ st),
   .subAbs rS2 rCnt (fin_ne_add (by have := i.isLt; omega)) (fun st _ _ ↦ st),
   .subAbs rS2 rS1 (fin_ne_add (by omega)) (fun st _ _ ↦ st)] ++
  copyReg (max s 2) 0 rAcc rM (fin_ne_add (by omega)) ++
  [.subAbs rAcc rS2 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
   .divConst rAcc 2 (by decide) (le_max_right s 2) (fun st _ ↦ st)]

theorem part2MaxStep_def (s : ℕ) (i : Fin s) :
    part2MaxStep s i =
      let rCnt : Fin (s + 4) := ⟨i.val, by omega⟩
      let rAcc : Fin (s + 4) := ⟨s, by omega⟩
      let rM   : Fin (s + 4) := ⟨s + 1, by omega⟩
      let rS1  : Fin (s + 4) := ⟨s + 2, by omega⟩
      let rS2  : Fin (s + 4) := ⟨s + 3, by omega⟩
      copyReg (max s 2) 0 rS1 rAcc (fin_ne_add (by omega)) ++
      [.subAbs rS1 rCnt (fin_ne_add (by have := i.isLt; omega)) (fun st _ _ ↦ st)] ++
      copyReg (max s 2) 0 rS2 rM (fin_ne_add (by omega)) ++
      [.subAbs rS2 rAcc (fin_ne_add (by omega)) (fun st _ _ ↦ st),
       .subAbs rS2 rCnt (fin_ne_add (by have := i.isLt; omega)) (fun st _ _ ↦ st),
       .subAbs rS2 rS1 (fin_ne_add (by omega)) (fun st _ _ ↦ st)] ++
      copyReg (max s 2) 0 rAcc rM (fin_ne_add (by omega)) ++
      [.subAbs rAcc rS2 (fin_ne_add (by omega)) (fun st _ _ ↦ st),
       .divConst rAcc 2 (by decide) (le_max_right s 2) (fun st _ ↦ st)] := rfl

private lemma evalProg_append_spec {S : Type} {numRegs maxRem maxOut : ℕ}
    (p₁ p₂ : List (MicroInstr S numRegs maxRem maxOut)) (es : ExecState S numRegs) :
    evalProg (p₁ ++ p₂) es = evalProg p₂ (evalProg p₁ es) :=
  evalProg_append_def p₁ p₂ es

private lemma evalProg_part2MaxStep (s m : ℕ) (i : Fin s)
    (es : ExecState (Fin s → ZMod s) (s + 4))
    (hm : es.regs ⟨s + 1, by omega⟩ = 2 * (m + 1))
    (ha : es.regs ⟨s, by omega⟩ ≤ m)
    (hb : es.regs ⟨i.val, by omega⟩ ≤ m) :
    let es' := evalProg (part2MaxStep s i) es
    es'.st = es.st ∧ es'.out = es.out ∧
    es'.regs ⟨s + 1, by omega⟩ = 2 * (m + 1) ∧
    (∀ j : Fin s, es'.regs ⟨j.val, by omega⟩ = es.regs ⟨j.val, by omega⟩) ∧
    es'.regs ⟨s, by omega⟩ = max (es.regs ⟨s, by omega⟩) (es.regs ⟨i.val, by omega⟩) := by
  let a := es.regs ⟨s, by omega⟩
  let b := es.regs ⟨i.val, by omega⟩
  have ha' : a ≤ m := ha
  have hb' : b ≤ m := hb
  have h1 : ∀ x y : ℕ, max x y - min x y + x + y = 2 * max x y := by
    intro x y; rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h]; omega
    · rw [max_eq_left h, min_eq_right h]; omega
  have h2 : max a b - min a b + a + b = 2 * max a b := h1 a b
  have hne : ∀ {x y : ℕ} (hx : x < s + 4) (hy : y < s + 4), x ≠ y →
      (⟨x, hx⟩ : Fin (s + 4)) ≠ ⟨y, hy⟩ := fun hx hy hxy h ↦ hxy (congrArg Fin.val h)
  let p1 : List (MicroInstr (Fin s → ZMod s) (s + 4) (max s 2) 0) :=
    copyReg (max s 2) 0 ⟨s + 2, by omega⟩ ⟨s, by omega⟩ (hne _ _ (by omega)) ++
    [.subAbs ⟨s + 2, by omega⟩ ⟨i.val, by omega⟩ (hne _ _ (by have := i.isLt; omega))
      (fun st _ _ ↦ st)]
  let p2 : List (MicroInstr (Fin s → ZMod s) (s + 4) (max s 2) 0) :=
    copyReg (max s 2) 0 ⟨s + 3, by omega⟩ ⟨s + 1, by omega⟩ (hne _ _ (by omega)) ++
    [.subAbs ⟨s + 3, by omega⟩ ⟨s, by omega⟩ (hne _ _ (by omega)) (fun st _ _ ↦ st),
     .subAbs ⟨s + 3, by omega⟩ ⟨i.val, by omega⟩ (hne _ _ (by have := i.isLt; omega))
       (fun st _ _ ↦ st),
     .subAbs ⟨s + 3, by omega⟩ ⟨s + 2, by omega⟩ (hne _ _ (by omega)) (fun st _ _ ↦ st)]
  let p3 : List (MicroInstr (Fin s → ZMod s) (s + 4) (max s 2) 0) :=
    copyReg (max s 2) 0 ⟨s, by omega⟩ ⟨s + 1, by omega⟩ (hne _ _ (by omega)) ++
    [.subAbs ⟨s, by omega⟩ ⟨s + 3, by omega⟩ (hne _ _ (by omega)) (fun st _ _ ↦ st),
     .divConst ⟨s, by omega⟩ 2 (by decide) (le_max_right s 2) (fun st _ ↦ st)]
  have hp : part2MaxStep s i = p1 ++ p2 ++ p3 := by
    dsimp only [part2MaxStep, p1, p2, p3]; simp only [List.append_assoc]
  let es1 := evalProg p1 es
  have hes1_st : es1.st = es.st := rfl
  have hes1_out : es1.out = es.out := rfl
  have hes1_reg : ∀ r : Fin (s + 4), es1.regs r =
      if r.val = s + 2 then max a b - min a b else es.regs r := fun r ↦ by
    dsimp only [es1, p1]
    rw [evalProg_append_spec, evalProg_copyReg, evalProg_cons_def,
      evalMicroInstr_subAbs_def, evalProg_nil_def]
    dsimp only
    have hns : (⟨s + 2, by omega⟩ : Fin (s + 4)) ≠ ⟨i.val, by omega⟩ :=
      hne _ _ (by have := i.isLt; omega)
    by_cases hr : r = ⟨s + 2, by omega⟩
    · subst hr; simp only [Function.update_self, Function.update_of_ne hns.symm, ↓reduceIte]; rfl
    · have hr' : r.val ≠ s + 2 := fun h ↦ hr (Fin.ext h)
      simp only [Function.update_of_ne hr, hr', ↓reduceIte]
  let es2 := evalProg p2 es1
  have hes2_st : es2.st = es.st := hes1_st
  have hes2_out : es2.out = es.out := hes1_out
  have hes2_reg : ∀ r : Fin (s + 4), es2.regs r =
      if r.val = s + 3 then max (2 * (m + 1) - a - b) (max a b - min a b) -
        min (2 * (m + 1) - a - b) (max a b - min a b)
      else es1.regs r := fun r ↦ by
    dsimp only [es2, p2]
    rw [evalProg_append_spec, evalProg_copyReg, evalProg_cons_def, evalMicroInstr_subAbs_def,
      evalProg_cons_def, evalMicroInstr_subAbs_def, evalProg_cons_def, evalMicroInstr_subAbs_def,
      evalProg_nil_def]
    dsimp only
    have hM1 : es1.regs ⟨s + 1, by omega⟩ = 2 * (m + 1) := by
      rw [hes1_reg]; simp [hm]
    have hA1 : es1.regs ⟨s, by omega⟩ = a := by
      rw [hes1_reg]; simp; rfl
    have hB1 : es1.regs ⟨i.val, by omega⟩ = b := by
      rw [hes1_reg]; simp [show i.val ≠ s + 2 by have := i.isLt; omega]; rfl
    have hS1 : es1.regs ⟨s + 2, by omega⟩ = max a b - min a b := by rw [hes1_reg]; simp
    have h30 : (⟨s + 3, by omega⟩ : Fin (s + 4)) ≠ ⟨s, by omega⟩ := hne _ _ (by omega)
    have h3i : (⟨s + 3, by omega⟩ : Fin (s + 4)) ≠ ⟨i.val, by omega⟩ :=
      hne _ _ (by have := i.isLt; omega)
    have h32 : (⟨s + 3, by omega⟩ : Fin (s + 4)) ≠ ⟨s + 2, by omega⟩ := hne _ _ (by omega)
    by_cases hr : r = ⟨s + 3, by omega⟩
    · subst hr
      simp only [Function.update_self, Function.update_of_ne h32.symm,
        Function.update_of_ne h3i.symm, Function.update_of_ne h30.symm,
        hM1, hA1, hB1, hS1, ↓reduceIte]
      have hd1 : max (2 * (m + 1)) a - min (2 * (m + 1)) a = 2 * (m + 1) - a := by omega
      have hd2 : max (2 * (m + 1) - a) b - min (2 * (m + 1) - a) b = 2 * (m + 1) - a - b := by
        omega
      rw [hd1, hd2]
    · have hr' : r.val ≠ s + 3 := fun h ↦ hr (Fin.ext h)
      simp only [hr', ↓reduceIte, Function.update_of_ne hr]
  let es3 := evalProg p3 es2
  have hes3_st : es3.st = es.st := hes2_st
  have hes3_out : es3.out = es.out := hes2_out
  have hes3_reg : ∀ r : Fin (s + 4), es3.regs r =
      if r.val = s then max a b else es2.regs r := fun r ↦ by
    dsimp only [es3, p3]
    rw [evalProg_append_spec, evalProg_copyReg, evalProg_cons_def, evalMicroInstr_subAbs_def,
      evalProg_cons_def, evalMicroInstr_divConst_def, evalProg_nil_def]
    dsimp only
    have hM2 : es2.regs ⟨s + 1, by omega⟩ = 2 * (m + 1) := by
      rw [hes2_reg, hes1_reg]; simp [hm]
    have hS2 : es2.regs ⟨s + 3, by omega⟩ = max (2 * (m + 1) - a - b) (max a b - min a b) -
        min (2 * (m + 1) - a - b) (max a b - min a b) := by
      rw [hes2_reg]; simp
    have h03 : (⟨s, by omega⟩ : Fin (s + 4)) ≠ ⟨s + 3, by omega⟩ := hne _ _ (by omega)
    by_cases hr : r = ⟨s, by omega⟩
    · subst hr
      simp only [Function.update_self, Function.update_of_ne h03.symm,
        hM2, hS2, ↓reduceIte]
      omega
    · have hr' : r.val ≠ s := fun h ↦ hr (Fin.ext h)
      simp only [hr', ↓reduceIte, Function.update_of_ne hr]
  have hfold : evalProg (part2MaxStep s i) es = es3 := by
    rw [hp, evalProg_append_spec (p1 ++ p2) p3, evalProg_append_spec p1 p2]
  rw [hfold]
  refine ⟨hes3_st, hes3_out, ?_, fun j ↦ ?_, ?_⟩
  · rw [hes3_reg, hes2_reg, hes1_reg]; simp [hm]
  · rw [hes3_reg, hes2_reg, hes1_reg]
    have hj0 : j.val ≠ s := by have := j.isLt; omega
    have hj2 : j.val ≠ s + 2 := by have := j.isLt; omega
    have hj3 : j.val ≠ s + 3 := by have := j.isLt; omega
    simp [hj0, hj2, hj3]
  · rw [hes3_reg]; simp; rfl

/-- `StreamSpec` computing `maxRepeatR` over all `s` cyclic shifts of `√D` in `s + 4` registers. -/
def part2Spec {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    StreamSpec OrientationSym (primitivePeriod y + 4) :=
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  { S := Fin s → ZMod s
    initS := fun i ↦ (i.val : ZMod s)
    maxRem := max s 2
    maxRemPos := ⟨by omega⟩
    maxOut := 0
    onSym := fun st a ↦
      (fun i ↦ if (rootY (st i)).leStar a then st i + 1 else st i,
       fun r ↦ if h : r.val < s then (rootY (st ⟨r.val, h⟩)).leStar a else decide (r.val = s + 1))
    onEOF := fun st ↦ (st, fun r ↦ decide (r.val = s + 1))
    prog :=
      [.mulConst ⟨s + 1, by omega⟩ 2 (le_max_right s 2)] ++
      ((List.finRange s).flatMap (part2MaxStep s)) ++
      [.divConst ⟨s, by omega⟩ s (primitivePeriod_pos y) (le_max_left s 2) (fun st _ ↦ st),
       .copyToOut ⟨s, by omega⟩] }

theorem part2Spec_def {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    part2Spec y =
      let s := primitivePeriod y
      have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
      let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
      { S := Fin s → ZMod s
        initS := fun i ↦ (i.val : ZMod s)
        maxRem := max s 2
        maxRemPos := ⟨by omega⟩
        maxOut := 0
        onSym := fun st a ↦
          (fun i ↦ if (rootY (st i)).leStar a then st i + 1 else st i,
           fun r ↦ if h : r.val < s then (rootY (st ⟨r.val, h⟩)).leStar a
             else decide (r.val = s + 1))
        onEOF := fun st ↦ (st, fun r ↦ decide (r.val = s + 1))
        prog :=
          [.mulConst ⟨s + 1, by omega⟩ 2 (le_max_right s 2)] ++
          ((List.finRange s).flatMap (part2MaxStep s)) ++
          [.divConst ⟨s, by omega⟩ s (primitivePeriod_pos y) (le_max_left s 2) (fun st _ ↦ st),
           .copyToOut ⟨s, by omega⟩] } := rfl

theorem part2Spec_prog_def {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) :
    (part2Spec y).prog =
      let s := primitivePeriod y
      [.mulConst ⟨s + 1, by omega⟩ 2 (le_max_right s 2)] ++
        ((List.finRange s).flatMap (part2MaxStep s)) ++
        [.divConst ⟨s, by omega⟩ s (primitivePeriod_pos y) (le_max_left s 2) (fun st _ ↦ st),
         .copyToOut ⟨s, by omega⟩] := rfl

/-- Explicit `Turing.FinTM2` for `Lemma 4.2` Part (2). -/
def part2TM2 {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) : FinTM2 :=
  (part2Spec y).toFinTM2

private lemma evalScanPrefix_part2Spec {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    (L : List OrientationSym) (c : Fin (primitivePeriod y) → ℕ) (m0 : ℕ) :
    let s := primitivePeriod y
    let : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    let st0 : Fin s → ZMod s := fun i ↦ (i.val : ZMod s) + (c i : ZMod s)
    let regs0 : Fin (s + 4) → ℕ := fun r ↦
      if h : r.val < s then c ⟨r.val, h⟩ else if r.val = s + 1 then m0 else 0
    evalScanPrefix (part2Spec y) L st0 regs0 =
      (fun i ↦ (i.val : ZMod s) +
          ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) (c i) : ℕ) : ZMod s),
        fun r ↦ if h : r.val < s then
            L.foldl (greedyRepeatStep (shiftStr (r.val : ZMod s) rootY)) (c ⟨r.val, h⟩)
          else if r.val = s + 1 then m0 + L.length else 0) := by
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  induction L generalizing c m0 with
  | nil =>
    dsimp only
    erw [evalScanPrefix_nil_def]
    simp only [List.foldl_nil, List.length_nil, add_zero]
    exact Prod.ext rfl rfl
  | cons a xs ih =>
    dsimp only
    erw [evalScanPrefix_cons_def]
    simp only [List.foldl_cons, List.length_cons]
    let st0 : Fin s → ZMod s := fun i ↦ (i.val : ZMod s) + (c i : ZMod s)
    let regs0 : Fin (s + 4) → ℕ := fun r ↦
      if h : r.val < s then c ⟨r.val, h⟩ else if r.val = s + 1 then m0 else 0
    let c' : Fin s → ℕ := fun i ↦ greedyRepeatStep (shiftStr (i.val : ZMod s) rootY) (c i) a
    have hst : ((part2Spec y).onSym st0 a).1 = fun i ↦ (i.val : ZMod s) + (c' i : ZMod s) := by
      dsimp only [part2Spec, st0, c', rootY]
      simp only [greedyRepeatStep_def, shiftStr_apply]
      funext i
      by_cases hmatch : (y (((i.val : ZMod s) + (c i : ZMod s)).val : ZMod n)).leStar a
      · simp only [hmatch, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · simp only [hmatch, ↓reduceIte]
    have hregs : (fun r : Fin (s + 4) ↦
          if ((part2Spec y).onSym st0 a).2 r = true then regs0 r + 1 else regs0 r) =
        fun r : Fin (s + 4) ↦
          if h : r.val < s then c' ⟨r.val, h⟩ else if r.val = s + 1 then m0 + 1 else 0 := by
      funext r; dsimp only [part2Spec, st0, regs0, s]
      by_cases hr : r.val < primitivePeriod y
      · dsimp only [c', rootY]
        simp only [greedyRepeatStep_def, shiftStr_apply, hr, ↓reduceDIte, decide_eq_true_eq]
        rfl
      · by_cases hm : r.val = primitivePeriod y + 1 <;> simp [hr, hm]
    change evalScanPrefix (part2Spec y) xs ((part2Spec y).onSym st0 a).1
      (fun r ↦ if ((part2Spec y).onSym st0 a).2 r = true then regs0 r + 1 else regs0 r) = _
    rw [hst, hregs]
    refine (ih c' (m0 + 1)).trans (Prod.ext rfl (funext fun r ↦ ?_))
    dsimp only [s]
    by_cases hr : r.val < primitivePeriod y
    · simp only [hr, ↓reduceDIte]; rfl
    · by_cases hm : r.val = primitivePeriod y + 1
      · have hne : ¬ primitivePeriod y + 1 < primitivePeriod y := by omega
        simp only [hm, hne, ↓reduceDIte, ↓reduceIte]; omega
      · simp only [hr, hm, ↓reduceDIte, ↓reduceIte]

private lemma evalProg_part2_flatMap (s m : ℕ) (l : List (Fin s))
    (es : ExecState (Fin s → ZMod s) (s + 4))
    (hm : es.regs ⟨s + 1, by omega⟩ = 2 * (m + 1))
    (ha : es.regs ⟨s, by omega⟩ ≤ m)
    (hb : ∀ i : Fin s, es.regs ⟨i.val, by omega⟩ ≤ m) :
    let es' := evalProg (l.flatMap (part2MaxStep s)) es
    es'.st = es.st ∧ es'.out = es.out ∧
    es'.regs ⟨s + 1, by omega⟩ = 2 * (m + 1) ∧
    (∀ j : Fin s, es'.regs ⟨j.val, by omega⟩ = es.regs ⟨j.val, by omega⟩) ∧
    es'.regs ⟨s, by omega⟩ = l.foldl (fun acc i ↦ max acc (es.regs ⟨i.val, by omega⟩))
      (es.regs ⟨s, by omega⟩) := by
  induction l generalizing es with
  | nil => exact ⟨rfl, rfl, hm, fun _ ↦ rfl, rfl⟩
  | cons i is ih =>
    rw [List.flatMap_cons, evalProg_append_spec]
    have hstep := evalProg_part2MaxStep s m i es hm ha (hb i)
    have ha1 : (evalProg (part2MaxStep s i) es).regs ⟨s, by omega⟩ ≤ m := by
      rw [hstep.2.2.2.2]; exact max_le ha (hb i)
    have hb1 : ∀ j : Fin s, (evalProg (part2MaxStep s i) es).regs ⟨j.val, by omega⟩ ≤ m :=
      fun j ↦ by rw [hstep.2.2.2.1 j]; exact hb j
    obtain ⟨hst, hout, hm1, hcnt, hacc⟩ := ih (evalProg (part2MaxStep s i) es) hstep.2.2.1 ha1 hb1
    refine ⟨hst.trans hstep.1, hout.trans hstep.2.1, hm1,
      fun j ↦ (hcnt j).trans (hstep.2.2.2.1 j), ?_⟩
    rw [hacc, List.foldl_cons, hstep.2.2.2.2]
    congr 1; funext acc j; rw [hstep.2.2.2.1 j]

private lemma foldl_max_finRange {s : ℕ} [NeZero s] (f : ZMod s → ℕ) :
    (List.finRange s).foldl (fun acc (i : Fin s) ↦ max acc (f (i.val : ZMod s))) 0 =
      Finset.sup Finset.univ f := by
  have hgen : ∀ (l : List (Fin s)) (init : ℕ),
      l.foldl (fun acc (i : Fin s) ↦ max acc (f (i.val : ZMod s))) init =
        max init (l.toFinset.sup fun i : Fin s ↦ f (i.val : ZMod s)) := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      intro init
      rw [List.foldl_cons, ih, List.toFinset_cons, Finset.sup_insert]
      omega
  rw [hgen (List.finRange s) 0, Nat.zero_max]
  have htoF : (List.finRange s).toFinset = Finset.univ := by ext i; simp
  rw [htoF]
  apply le_antisymm
  · refine Finset.sup_le fun i _ ↦ Finset.le_sup (Finset.mem_univ (i.val : ZMod s))
  · refine Finset.sup_le fun i _ ↦ ?_
    have hle := Finset.le_sup (f := fun j : Fin s ↦ f (j.val : ZMod s))
      (Finset.mem_univ (⟨i.val, ZMod.val_lt i⟩ : Fin s))
    simpa [ZMod.natCast_zmod_val] using hle

private lemma finset_sup_div_eq_sup {α : Type*} [Fintype α] [Nonempty α] (f : α → ℕ) (s : ℕ) :
    (Finset.sup Finset.univ f) / s = Finset.sup Finset.univ (fun i ↦ f i / s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Finset.sup_const Finset.univ_nonempty]
  · apply le_antisymm
    · rw [Nat.div_le_iff_le_mul_add_pred hs]
      refine Finset.sup_le fun i _ ↦ ?_
      have hle : f i / s ≤ Finset.sup Finset.univ (fun j ↦ f j / s) :=
        Finset.le_sup (f := fun j ↦ f j / s) (Finset.mem_univ i)
      have hdiv := Nat.div_add_mod (f i) s
      have hmod : f i % s ≤ s - 1 := Nat.lt_succ_iff.mp (by have := Nat.mod_lt (f i) hs; omega)
      have hmul : s * (f i / s) ≤ s * Finset.sup Finset.univ (fun j ↦ f j / s) :=
        Nat.mul_le_mul_left s hle
      nlinarith
    · refine Finset.sup_le fun i _ ↦ Nat.div_le_div_right (Finset.le_sup (Finset.mem_univ i))

theorem evalSpec_part2Spec {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    (L : List OrientationSym) :
    let s := primitivePeriod y
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
    evalSpec (part2Spec y) L = encodeBinaryNat
      (Finset.sup Finset.univ fun i : ZMod s ↦ greedyRepeatCount (shiftStr i rootY) L / s) := by
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  rw [evalSpec_def]
  have hscan : evalScan (part2Spec y) L (part2Spec y).initS (fun _ ↦ 0) =
      (fun i ↦ (i.val : ZMod s) +
          ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) 0 : ℕ) : ZMod s),
        fun r ↦ if h : r.val < s then
            greedyRepeatCount (shiftStr (r.val : ZMod s) rootY) L
          else if r.val = s + 1 then L.length + 1 else 0) := by
    conv_lhs => rw [← List.append_nil L]
    rw [evalScanPrefix_append]
    have h0st : (part2Spec y).initS =
        (fun i : Fin s ↦ (i.val : ZMod s) + ((0 : ℕ) : ZMod s) : (part2Spec y).S) := by
      dsimp only [part2Spec]; funext i; simp
    have h0r : (fun _ : Fin (s + 4) ↦ 0) = fun r : Fin (s + 4) ↦
        if h : r.val < s then 0 else if r.val = s + 1 then 0 else 0 :=
      funext fun r ↦ by split_ifs <;> rfl
    rw [h0st, h0r, evalScanPrefix_part2Spec y L (fun _ ↦ 0) 0, evalScan_nil_def]
    dsimp only [part2Spec]
    refine Prod.ext rfl (funext fun r ↦ ?_)
    dsimp only [s]
    by_cases hr : r.val < primitivePeriod y
    · have hne : r.val ≠ primitivePeriod y + 1 := by omega
      simp only [hr, hne, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rfl
    · by_cases hm : r.val = primitivePeriod y + 1
      · have hlt : ¬ primitivePeriod y + 1 < primitivePeriod y := by omega
        simp only [hm, hlt, decide_true, ↓reduceDIte, ite_true, zero_add]
      · simp only [hr, hm, decide_false, Bool.false_eq_true, ↓reduceIte, dite_false]
  rw [hscan]
  let es0 : ExecState (Fin s → ZMod s) (s + 4) :=
    { st := fun i ↦ (i.val : ZMod s) +
        ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) 0 : ℕ) : ZMod s)
      regs := fun r ↦ if h : r.val < s then
          greedyRepeatCount (shiftStr (r.val : ZMod s) rootY) L
        else if r.val = s + 1 then L.length + 1 else 0
      out := [] }
  let es1 : ExecState (Fin s → ZMod s) (s + 4) :=
    evalProg [.mulConst (maxOut := 0) (maxRem := max s 2) ⟨s + 1, by omega⟩ 2
      (le_max_right s 2)] es0
  have hes1_eq : es1 = { es0 with
      regs := Function.update es0.regs ⟨s + 1, by omega⟩ (es0.regs ⟨s + 1, by omega⟩ * 2) } := by
    dsimp only [es1]
    rw [evalProg_cons_def, evalMicroInstr_mulConst_def, evalProg_nil_def]
  change (evalProg (part2Spec y).prog es0).out = _
  dsimp only [part2Spec]
  simp only [evalProg_append_spec]
  let es2 : ExecState (Fin s → ZMod s) (s + 4) :=
    evalProg ((List.finRange s).flatMap (part2MaxStep s)) es1
  have hm0 : es1.regs ⟨s + 1, by omega⟩ = 2 * (L.length + 1) := by
    rw [hes1_eq]; simp [es0, s, Nat.mul_comm]
  have ha0 : es1.regs ⟨s, by omega⟩ ≤ L.length := by
    rw [hes1_eq]; simp [es0,
      show (⟨s, by omega⟩ : Fin (s + 4)) ≠ ⟨s + 1, by omega⟩ from fin_ne_add (by omega)]
  have hb0 : ∀ i : Fin s, es1.regs ⟨i.val, by omega⟩ ≤ L.length := fun i ↦ by
    have hne : (⟨i.val, by omega⟩ : Fin (s + 4)) ≠ ⟨s + 1, by omega⟩ :=
      fin_ne_add (by have := i.isLt; omega)
    rw [hes1_eq]; simp only [es0, Function.update_of_ne hne, i.isLt, ↓reduceDIte]
    exact greedyRepeatCount_le_length _ L
  have hflat := evalProg_part2_flatMap s L.length (List.finRange s) es1 hm0 ha0 hb0
  have hout0 : es1.out = [] := rfl
  have hacc0 : es1.regs ⟨s, by omega⟩ = 0 := by
    rw [hes1_eq]; simp [es0,
      show (⟨s, by omega⟩ : Fin (s + 4)) ≠ ⟨s + 1, by omega⟩ from fin_ne_add (by omega)]
  have hcnt0 : ∀ i : Fin s, es1.regs ⟨i.val, by omega⟩ =
      greedyRepeatCount (shiftStr (i.val : ZMod s) rootY) L := fun i ↦ by
    have hne : (⟨i.val, by omega⟩ : Fin (s + 4)) ≠ ⟨s + 1, by omega⟩ :=
      fin_ne_add (by have := i.isLt; omega)
    rw [hes1_eq]; simp [es0, Function.update_of_ne hne, i.isLt]
  rw [evalProg_cons_def, evalMicroInstr_divConst_def, evalProg_cons_def,
    evalMicroInstr_copyToOut_def, evalProg_nil_def]
  dsimp only
  change encodeBinaryNat
      (Function.update es2.regs ⟨s, by omega⟩ (es2.regs ⟨s, by omega⟩ / s) ⟨s, by omega⟩) ++
    es2.out = _
  rw [Function.update_self, hflat.2.1, hout0, List.append_nil, hflat.2.2.2.2, hacc0]
  have hcongr : (List.finRange s).foldl (fun acc i ↦ max acc (es1.regs ⟨i.val, by omega⟩)) 0 =
      (List.finRange s).foldl (fun acc (i : Fin s) ↦
        max acc (greedyRepeatCount (shiftStr (i.val : ZMod s) rootY) L)) 0 := by
    congr 1; funext acc i; rw [hcnt0 i]
  rw [hcongr, foldl_max_finRange (fun i : ZMod s ↦ greedyRepeatCount (shiftStr i rootY) L),
    finset_sup_div_eq_sup]

end Papers.arxiv_2501_01599
