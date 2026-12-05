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
import Mathlib.Tactic.Ring

/-!
# Explicit `Turing.FinTM2` Streaming Specification for `Lemma 4.2` Part (3)

This module constructs `part3Spec` and `part3TM2` for `Lemma 4.2` Part (3)
(`\label{lem:Complexity}`, `main.tex:682-707`) and proves exact `evalSpec` correctness
(`evalSpec_part3Spec`) outputting the fixed-width binary encoding `encodeShiftSet` of
`{i : ZMod s | r * s + 1 ≤ greedyRepeatCount (shiftStr i rootY) L}`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-- Fixed-width `w`-bit LSB-first encoding of `k : ℕ`. -/
def encodeFixedNat (w k : ℕ) : List Bool :=
  List.ofFn fun b : Fin w ↦ Nat.testBit k b.val

@[simp] theorem length_encodeFixedNat (w k : ℕ) : (encodeFixedNat w k).length = w := by
  simp [encodeFixedNat]

/-- Canonical bit-list encoding of a predicate `P : ZMod s → Bool` as the sorted concatenation
of `(Nat.log2 s + 1)`-bit indices in `Γ`. -/
def encodeShiftSet {s : ℕ} (P : ZMod s → Bool) : List Bool :=
  (List.finRange s).flatMap fun i : Fin s ↦
    if P (i.val : ZMod s) then encodeFixedNat (Nat.log2 s + 1) i.val else []

theorem length_encodeShiftSet_le {s : ℕ} (P : ZMod s → Bool) :
    (encodeShiftSet P).length ≤ s * (Nat.log2 s + 1) := by
  dsimp only [encodeShiftSet]
  have hsum : ∀ l : List (Fin s), (l.flatMap fun i : Fin s ↦
      if P (i.val : ZMod s) then encodeFixedNat (Nat.log2 s + 1) i.val else []).length ≤
      l.length * (Nat.log2 s + 1) := by
    intro l; induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (if P (a.val : ZMod s) then encodeFixedNat (Nat.log2 s + 1) a.val else []).length ≤
          Nat.log2 s + 1 := by split_ifs <;> simp
      have hmul : (as.length + 1) * (Nat.log2 s + 1) =
          as.length * (Nat.log2 s + 1) + (Nat.log2 s + 1) := by ring
      omega
  simpa [List.length_finRange] using hsum (List.finRange s)

/-- `StreamSpec` deciding `i ∈ shiftExtendSet` (`r * s + 1 ≤ greedyRepeatCount`) for all
`i : ZMod s` in `O(s * m)` time and `O(s * log s + log m)` auxiliary space. -/
def part3Spec {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (r : ℕ) :
    StreamSpec OrientationSym (primitivePeriod y + 1) :=
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  { S := (Fin s → ZMod s) × (Fin s → Bool)
    initS := (fun i ↦ (i.val : ZMod s), fun _ ↦ false)
    maxRem := 1
    maxOut := s * (Nat.log2 s + 1)
    onSym := fun st a ↦
      ((fun i ↦ if (rootY (st.1 i)).leStar a then st.1 i + 1 else st.1 i, st.2),
       fun reg ↦ if h : reg.val < s then (rootY (st.1 ⟨reg.val, h⟩)).leStar a else false)
    onEOF := fun st ↦ (st, fun _ ↦ false)
    prog :=
      [.loadConst ⟨s, by omega⟩ (encodeBinaryNat (r * s + 1))
        (stripTrailingFalse_encodeBinaryNat _)] ++
      ((List.finRange s).map fun i : Fin s ↦
        .subAbs ⟨i.val, by omega⟩ ⟨s, by omega⟩
          (fin_ne_add (by have := i.isLt; omega))
          (fun st cmp _ ↦ (st.1, Function.update st.2 i (decide (cmp != .lt))))) ++
      [.emitOut (fun st ↦ encodeShiftSet (s := s) fun i ↦ st.2 ⟨i.val, ZMod.val_lt i⟩)
        (fun _ ↦ length_encodeShiftSet_le _)] }

theorem part3Spec_def {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (r : ℕ) :
    part3Spec y r =
      let s := primitivePeriod y
      have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
      let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
      { S := (Fin s → ZMod s) × (Fin s → Bool)
        initS := (fun i ↦ (i.val : ZMod s), fun _ ↦ false)
        maxRem := 1
        maxOut := s * (Nat.log2 s + 1)
        onSym := fun st a ↦
          ((fun i ↦ if (rootY (st.1 i)).leStar a then st.1 i + 1 else st.1 i, st.2),
           fun reg ↦ if h : reg.val < s then (rootY (st.1 ⟨reg.val, h⟩)).leStar a else false)
        onEOF := fun st ↦ (st, fun _ ↦ false)
        prog :=
          [.loadConst ⟨s, by omega⟩ (encodeBinaryNat (r * s + 1))
            (stripTrailingFalse_encodeBinaryNat _)] ++
          ((List.finRange s).map fun i : Fin s ↦
            .subAbs ⟨i.val, by omega⟩ ⟨s, by omega⟩
              (fin_ne_add (by have := i.isLt; omega))
              (fun st cmp _ ↦ (st.1, Function.update st.2 i (decide (cmp != .lt))))) ++
          [.emitOut (fun st ↦ encodeShiftSet (s := s) fun i ↦ st.2 ⟨i.val, ZMod.val_lt i⟩)
            (fun _ ↦ length_encodeShiftSet_le _)] } := rfl

theorem part3Spec_prog_def {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (r : ℕ) :
    (part3Spec y r).prog =
      let s := primitivePeriod y
      [.loadConst ⟨s, by omega⟩ (encodeBinaryNat (r * s + 1))
        (stripTrailingFalse_encodeBinaryNat _)] ++
      ((List.finRange s).map fun i : Fin s ↦
        .subAbs ⟨i.val, by omega⟩ ⟨s, by omega⟩
          (fin_ne_add (by have := i.isLt; omega))
          (fun st cmp _ ↦ (st.1, Function.update st.2 i (decide (cmp != .lt))))) ++
      [.emitOut (fun st ↦ encodeShiftSet (s := s) fun i ↦ st.2 ⟨i.val, ZMod.val_lt i⟩)
        (fun _ ↦ length_encodeShiftSet_le _)] := rfl

/-- Explicit `Turing.FinTM2` for `Lemma 4.2` Part (3). -/
def part3TM2 {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (r : ℕ) : FinTM2 :=
  (part3Spec y r).toFinTM2

private lemma evalScanPrefix_part3Spec {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    (r : ℕ) (L : List OrientationSym) (c : Fin (primitivePeriod y) → ℕ)
    (flags : Fin (primitivePeriod y) → Bool) (tVal : ℕ) :
    let s := primitivePeriod y
    let : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    let st0 : (Fin s → ZMod s) × (Fin s → Bool) :=
      (fun i ↦ (i.val : ZMod s) + (c i : ZMod s), flags)
    let regs0 : Fin (s + 1) → ℕ := fun reg ↦ if h : reg.val < s then c ⟨reg.val, h⟩ else tVal
    evalScanPrefix (part3Spec y r) L st0 regs0 =
      ((fun i ↦ (i.val : ZMod s) +
          ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) (c i) : ℕ) : ZMod s),
          flags),
        fun reg ↦ if h : reg.val < s then
            L.foldl (greedyRepeatStep (shiftStr (reg.val : ZMod s) rootY)) (c ⟨reg.val, h⟩)
          else tVal) := by
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  induction L generalizing c with
  | nil =>
    dsimp only
    erw [evalScanPrefix_nil_def]
    simp only [List.foldl_nil]
    exact Prod.ext rfl rfl
  | cons a xs ih =>
    dsimp only
    erw [evalScanPrefix_cons_def]
    simp only [List.foldl_cons]
    let st0 : (Fin s → ZMod s) × (Fin s → Bool) :=
      (fun i ↦ (i.val : ZMod s) + (c i : ZMod s), flags)
    let regs0 : Fin (s + 1) → ℕ := fun reg ↦ if h : reg.val < s then c ⟨reg.val, h⟩ else tVal
    let c' : Fin s → ℕ := fun i ↦ greedyRepeatStep (shiftStr (i.val : ZMod s) rootY) (c i) a
    have hst : ((part3Spec y r).onSym st0 a).1 =
        (fun i ↦ (i.val : ZMod s) + (c' i : ZMod s), flags) := by
      dsimp only [part3Spec, st0, c', rootY]
      simp only [greedyRepeatStep_def, shiftStr_apply]
      refine Prod.ext (funext fun i ↦ ?_) rfl
      by_cases hmatch : (y (((i.val : ZMod s) + (c i : ZMod s)).val : ZMod n)).leStar a
      · simp only [hmatch, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
      · simp only [hmatch, ↓reduceIte]
    have hregs : (fun reg : Fin (s + 1) ↦
          if ((part3Spec y r).onSym st0 a).2 reg = true then regs0 reg + 1 else regs0 reg) =
        fun reg : Fin (s + 1) ↦ if h : reg.val < s then c' ⟨reg.val, h⟩ else tVal := by
      funext reg; dsimp only [part3Spec, st0, regs0, s]
      by_cases hr : reg.val < primitivePeriod y
      · dsimp only [c', rootY]
        simp only [greedyRepeatStep_def, shiftStr_apply, hr, ↓reduceDIte, decide_eq_true_eq]
        rfl
      · simp [hr]
    change evalScanPrefix (part3Spec y r) xs ((part3Spec y r).onSym st0 a).1
      (fun reg ↦ if ((part3Spec y r).onSym st0 a).2 reg = true then regs0 reg + 1 else regs0 reg) =
        _
    rw [hst, hregs]
    exact ih c'

private lemma evalProg_part3_map {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym)
    (maxRem maxOut : ℕ)
    (l : List (Fin (primitivePeriod y))) (hl : l.Nodup)
    (es : ExecState ((Fin (primitivePeriod y) → ZMod (primitivePeriod y)) ×
      (Fin (primitivePeriod y) → Bool)) (primitivePeriod y + 1))
    (thresh : ℕ) (ht : es.regs ⟨primitivePeriod y, by omega⟩ = thresh) :
    let s := primitivePeriod y
    let es' := evalProg (l.map fun i : Fin s ↦
      .subAbs (maxRem := maxRem) (maxOut := maxOut)
        ⟨i.val, by omega⟩ ⟨s, by omega⟩ (fin_ne_add (by have := i.isLt; omega))
        (fun st cmp _ ↦ (st.1, Function.update st.2 i (decide (cmp != .lt))))) es
    es'.out = es.out ∧
    es'.st.2 = fun j ↦ if j ∈ l then decide (thresh ≤
      es.regs ⟨j.val, by omega⟩) else es.st.2 j := by
  let s := primitivePeriod y
  induction l generalizing es with
  | nil => simp [evalProg_nil_def]
  | cons i is ih =>
    simp only [List.map_cons, evalProg_cons_def] at *
    have hni : i ∉ is := (List.nodup_cons.mp hl).1
    have hnd : is.Nodup := (List.nodup_cons.mp hl).2
    have hne : (⟨i.val, by omega⟩ : Fin (s + 1)) ≠ ⟨s, by omega⟩ :=
      fin_ne_add (by have := i.isLt; omega)
    let st1 := (evalMicroInstr (.subAbs (maxRem := maxRem) (maxOut := maxOut)
      ⟨i.val, by omega⟩ ⟨s, by omega⟩ hne
      (fun st cmp _ ↦ (st.1, Function.update st.2 i (decide (cmp != .lt))))) es).st
    let regs1 := (evalMicroInstr (.subAbs (maxRem := maxRem) (maxOut := maxOut)
      ⟨i.val, by omega⟩ ⟨s, by omega⟩ hne
      (fun st cmp _ ↦ (st.1, Function.update st.2 i (decide (cmp != .lt))))) es).regs
    have ht1 : regs1 ⟨s, by omega⟩ = thresh := by
      simp only [regs1, evalMicroInstr_subAbs_def]
      rw [Function.update_of_ne hne.symm]; exact ht
    obtain ⟨hout, hst⟩ := ih hnd _ ht1
    refine ⟨hout, ?_⟩
    ext j
    have hcongr := congrFun hst j
    rw [hcongr]
    by_cases hj : j ∈ is
    · have hij : j ≠ i := fun h ↦ hni (h ▸ hj)
      have hne_ji : (⟨j.val, by omega⟩ : Fin (s + 1)) ≠ ⟨i.val, by omega⟩ :=
        fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (s + 1) → ℕ) h))
      have hreg_j : regs1 ⟨j.val, by omega⟩ = es.regs ⟨j.val, by omega⟩ := by
        simp only [regs1, evalMicroInstr_subAbs_def]; rw [Function.update_of_ne hne_ji]
      dsimp only [regs1] at hreg_j
      simp only [hj, List.mem_cons, or_true, ↓reduceIte, hreg_j]
    · by_cases hij : j = i
      · subst hij
        have hcmp : decide (compare (es.regs ⟨j.val, by omega⟩) (es.regs ⟨s, by omega⟩) != .lt) =
            decide (thresh ≤ es.regs ⟨j.val, by omega⟩) := by
          rw [ht]
          rcases Nat.lt_or_ge (es.regs ⟨j.val, by omega⟩) thresh with hlt | hge
          · rw [Nat.compare_eq_lt.mpr hlt]
            symm
            exact decide_eq_false (by omega)
          · rw [decide_eq_true hge]
            cases h : compare (es.regs ⟨j.val, by omega⟩) thresh
            · exact absurd (Nat.compare_eq_lt.mp h) (by omega)
            · rfl
            · rfl
        have hst1 : st1.2 j = decide (thresh ≤ es.regs ⟨j.val, by omega⟩) := by
          simp only [st1, evalMicroInstr_subAbs_def]; rw [Function.update_self, hcmp]
        dsimp only [st1] at hst1
        simp only [hj, List.mem_cons, true_or, ↓reduceIte, hst1]
      · have hst1 : st1.2 j = es.st.2 j := by
          simp only [st1, evalMicroInstr_subAbs_def]; simp [Function.update_of_ne hij]
        dsimp only [st1] at hst1
        simp only [hj, hij, List.mem_cons, or_self, ↓reduceIte, hst1]

private lemma evalProg_append_part3 {S : Type} {numRegs maxRem maxOut : ℕ}
    (p₁ p₂ : List (MicroInstr S numRegs maxRem maxOut)) (es : ExecState S numRegs) :
    evalProg (p₁ ++ p₂) es = evalProg p₂ (evalProg p₁ es) :=
  evalProg_append_def p₁ p₂ es

theorem evalSpec_part3Spec {n : ℕ} [NeZero n] (y : ZMod n → OrientationSym) (r : ℕ)
    (L : List OrientationSym) :
    let s := primitivePeriod y
    let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
    have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
    evalSpec (part3Spec y r) L = encodeShiftSet (s := s) fun i ↦
      decide (r * s + 1 ≤ greedyRepeatCount (shiftStr i rootY) L) := by
  let s := primitivePeriod y
  have : NeZero s := ⟨(primitivePeriod_pos y).ne'⟩
  let rootY : ZMod s → OrientationSym := fun j ↦ y (j.val : ZMod n)
  rw [evalSpec_def]
  have hscan : evalScan (part3Spec y r) L (part3Spec y r).initS (fun _ ↦ 0) =
      ((fun i ↦ (i.val : ZMod s) +
          ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) 0 : ℕ) : ZMod s),
        (fun _ : Fin s ↦ false)),
        fun reg ↦ if h : reg.val < s then
            greedyRepeatCount (shiftStr (reg.val : ZMod s) rootY) L
          else 0) := by
    conv_lhs => rw [← List.append_nil L]
    rw [evalScanPrefix_append]
    have h0st : (part3Spec y r).initS =
        ((fun i : Fin s ↦ (i.val : ZMod s) + ((0 : ℕ) : ZMod s), (fun _ : Fin s ↦ false)) :
          (part3Spec y r).S) := by
      dsimp only [part3Spec]; refine Prod.ext (funext fun i ↦ by simp) rfl
    have h0r : (fun _ : Fin (s + 1) ↦ 0) =
        fun reg : Fin (s + 1) ↦ if h : reg.val < s then 0 else 0 :=
      funext fun reg ↦ by split_ifs <;> rfl
    rw [h0st, h0r, evalScanPrefix_part3Spec y r L (fun _ ↦ 0) (fun _ ↦ false) 0,
      evalScan_nil_def]
    dsimp only [part3Spec]
    refine Prod.ext rfl (funext fun reg ↦ ?_)
    dsimp only [s]
    by_cases hr : reg.val < primitivePeriod y
    · simp only [hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [hr, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  rw [hscan]
  dsimp only [part3Spec]
  simp only [evalProg_append_part3]
  have hload : evalProg [.loadConst (maxRem := 1) (maxOut := s * (Nat.log2 s + 1))
      ⟨s, by omega⟩ (encodeBinaryNat (r * s + 1)) (stripTrailingFalse_encodeBinaryNat _)]
      { st := (fun i : Fin s ↦ (i.val : ZMod s) +
          ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) 0 : ℕ) : ZMod s),
          (fun _ : Fin s ↦ false))
        regs := fun reg : Fin (s + 1) ↦ if h : reg.val < s then
          greedyRepeatCount (shiftStr (reg.val : ZMod s) rootY) L else 0
        out := [] } =
      { st := (fun i : Fin s ↦ (i.val : ZMod s) +
          ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) 0 : ℕ) : ZMod s),
          (fun _ : Fin s ↦ false))
        regs := Function.update (fun reg : Fin (s + 1) ↦ if h : reg.val < s then
          greedyRepeatCount (shiftStr (reg.val : ZMod s) rootY) L else 0)
          ⟨s, by omega⟩ (r * s + 1)
        out := [] } := by
    simp only [evalProg_cons_def, evalMicroInstr_loadConst_def, evalProg_nil_def,
      natOfBits_encodeBinaryNat]
  rw [hload]
  have ht : Function.update (fun reg : Fin (s + 1) ↦ if h : reg.val < s then
      greedyRepeatCount (shiftStr (reg.val : ZMod s) rootY) L else 0)
      ⟨s, by omega⟩ (r * s + 1) ⟨s, by omega⟩ = r * s + 1 := Function.update_self _ _ _
  have hmap := evalProg_part3_map y 1 (s * (Nat.log2 s + 1))
    (List.finRange s) (List.nodup_finRange s)
    { st := (fun i : Fin s ↦ (i.val : ZMod s) +
        ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) 0 : ℕ) : ZMod s),
        (fun _ : Fin s ↦ false))
      regs := Function.update (fun reg : Fin (s + 1) ↦ if h : reg.val < s then
        greedyRepeatCount (shiftStr (reg.val : ZMod s) rootY) L else 0)
        ⟨s, by omega⟩ (r * s + 1)
      out := [] } (r * s + 1) ht
  let esMap := evalProg ((List.finRange s).map fun i : Fin s ↦
    .subAbs (S := (Fin s → ZMod s) × (Fin s → Bool)) (maxRem := 1)
      (maxOut := s * (Nat.log2 s + 1))
      ⟨i.val, by omega⟩ ⟨s, by omega⟩ (fin_ne_add (by have := i.isLt; omega))
      (fun st cmp _ ↦ (st.1, Function.update st.2 i (decide (cmp != .lt)))))
    { st := (fun i : Fin s ↦ (i.val : ZMod s) +
        ((L.foldl (greedyRepeatStep (shiftStr (i.val : ZMod s) rootY)) 0 : ℕ) : ZMod s),
        (fun _ : Fin s ↦ false))
      regs := Function.update (fun reg : Fin (s + 1) ↦ if h : reg.val < s then
        greedyRepeatCount (shiftStr (reg.val : ZMod s) rootY) L else 0)
        ⟨s, by omega⟩ (r * s + 1)
      out := [] }
  change encodeShiftSet (s := s) (fun i ↦ esMap.st.2 ⟨i.val, ZMod.val_lt i⟩) ++ esMap.out = _
  rw [hmap.1, List.append_nil]
  refine congrArg (encodeShiftSet (s := s)) (funext fun i ↦ ?_)
  have hmem : (⟨i.val, ZMod.val_lt i⟩ : Fin s) ∈ List.finRange s := List.mem_finRange _
  dsimp only [esMap]
  rw [hmap.2]
  simp only [hmem, ↓reduceIte]
  dsimp only [s]
  have hi_lt : i.val < primitivePeriod y := ZMod.val_lt i
  have hne : (⟨i.val, by omega⟩ : Fin (primitivePeriod y + 1)) ≠
      ⟨primitivePeriod y, by omega⟩ :=
    fin_ne_add (by omega)
  have hval : Function.update (fun reg : Fin (primitivePeriod y + 1) ↦
      if h : reg.val < primitivePeriod y then
        greedyRepeatCount (shiftStr (reg.val : ZMod (primitivePeriod y)) rootY) L else 0)
      ⟨primitivePeriod y, by omega⟩ (r * primitivePeriod y + 1) ⟨i.val, by omega⟩ =
      greedyRepeatCount (shiftStr i rootY) L := by
    rw [Function.update_of_ne hne, dite_eq_left_iff.mpr (fun hn ↦ absurd hi_lt hn),
      ZMod.natCast_zmod_val]
  simp only [hval]; rfl

end Papers.arxiv_2501_01599
