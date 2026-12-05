module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.SatKripke
public import CslibFrontier.Computability.Complexity.Classes.EXP

import CslibFrontier.Computability.Complexity.Classes.Alternation.SpaceGame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Unconditional EXPTIME-Hardness of `K^U_2` and `S5^C_2` (Section 4.2)

This module proves unconditionally (under standard Lean axioms) that both classical modal
satisfiability problems referenced as EXPTIME-hard bases in Section 4.2 of Liang and Wáng
(`arXiv:2504.01733`, `main.tex:1821, 1997`) are EXPTIME-hard:
* `ku2Sat_expHard : PolyTimeHard @EXP encFormula KU2Sat`,
* `s5c2Sat_expHard : PolyTimeHard @EXP encFormula S5C2Sat`.

We proceed in three steps:
1. Direct polynomial-time reduction from any `APSPACE` alternating Turing machine (`APSPACE = EXP`
   via `Cslib.Complexity.APSPACE_eq_EXP`) to single-agent modal logic with the universal modality
   `KU1Sat` (`ku1Sat_expHard`).
2. Direct inclusion `KU1Sat ⊆ KU2Sat` yielding `ku2Sat_expHard`.
3. A 3-tag equivalence-relation reduction `KU1Sat ≤p S5C2Sat` yielding `s5c2Sat_expHard`.
-/

public section

namespace Papers.arxiv_2504_01733

open Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeATM

/-! ### Single-agent modal logic with universal modality `K^U_1` -/

/-- Satisfiability in single-agent Kripke logic with the universal modality `K^U_1` (agent `0`). -/
@[expose] def KU1Sat : Set Formula :=
  {φ | φ.inLang LangMask.LU = true ∧ φ.usesOnlyAgents [0] = true ∧
    ∃ (W : Type) (M : KripkeModel W) (w : W), KripkeModels M w φ}

/-! ### Fresh atomic proposition helper (reused in `KU1 ≤p S5C2` and `KU2 ≤p LU`) -/

/-- List of all atomic proposition IDs occurring in `φ`. -/
@[expose] def Formula.atomsList (φ : Formula) : List ℕ :=
  φ.tokens.flatMap fun t => if t.1 == .atom then [t.2.1] else []

/-- A fresh atomic proposition strictly greater than every atom occurring in `φ`. -/
@[expose] def Formula.freshAtom (φ : Formula) : ℕ :=
  φ.atomsList.foldl max 0 + 1

private theorem foldl_max_ge (init : ℕ) (l : List ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left init x).trans (ih (max init x))

private theorem le_foldl_max_of_mem {a : ℕ} {l : List ℕ} (ha : a ∈ l) (init : ℕ) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact (le_max_right init a).trans (foldl_max_ge (max init a) xs)
    · exact ih hmem (max init x)

/-- Every atom appearing in `φ` is strictly smaller than `φ.freshAtom`. -/
theorem atom_lt_freshAtom_of_mem_tokens {φ : Formula} {q : ℕ}
    (h : (FormulaKind.atom, q, []) ∈ φ.tokens) : q < φ.freshAtom := by
  have hmem : q ∈ φ.atomsList := by
    unfold Formula.atomsList
    exact List.mem_flatMap.mpr ⟨(.atom, q, []), h, by simp⟩
  have hle := le_foldl_max_of_mem hmem 0
  unfold Formula.freshAtom; omega

private theorem mem_tokens_of_subformula_atom {φ : Formula} {q : ℕ} :
    (FormulaKind.atom, q, []) ∈ φ.tokens → q < φ.freshAtom :=
  atom_lt_freshAtom_of_mem_tokens

private theorem length_encNat_mem_le' {a : ℕ} {l : List ℕ} (ha : a ∈ l) :
    (encNat a).length ≤ (encList encNat l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp ha with rfl | hxs
    · omega
    · have := ih hxs; omega

private theorem foldl_max_le_or_mem (l : List ℕ) (init : ℕ) :
    l.foldl max init = init ∨ l.foldl max init ∈ l := by
  induction l generalizing init with
  | nil => left; rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max init x) with h | h
    · rw [h]
      by_cases hle : init ≤ x
      · right; rw [max_eq_right hle]; exact List.mem_cons_self ..
      · left; exact max_eq_left (Nat.le_of_not_le hle)
    · right; exact List.mem_cons_of_mem _ h

private theorem computableInPolyTime_atomsList :
    ComputableInPolyTime Formula.atomsList encFormula (encList encNat) := by
  have hstep : ComputableInPolyTime
      (fun p : Formula × FormulaToken => if p.2.1 == .atom then [p.2.2.1] else [])
      (encPair encFormula encFormulaToken) (encList encNat) := by
    have hk := (ComputableInPolyTime.fst encFormulaKind (encPair encNat (encList encNat))).comp
      (ComputableInPolyTime.snd encFormula encFormulaToken)
    have hq := (ComputableInPolyTime.fst encNat (encList encNat)).comp
      ((ComputableInPolyTime.snd encFormulaKind (encPair encNat (encList encNat))).comp
        (ComputableInPolyTime.snd encFormula encFormulaToken))
    have hpred : ComputableInPolyTime (fun k : FormulaKind => k == .atom) encFormulaKind encBool :=
      ComputableInPolyTime.of_finite (encIn := encFormulaKind) (encOut := encBool) _
    exact (ComputableInPolyTime.ite (hpred.comp hk)
      ((ComputableInPolyTime.cons encNat).comp (hq.prod (ComputableInPolyTime.const [])))
      (ComputableInPolyTime.const [])).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun (_ : Formula) (t : FormulaToken) => if t.1 == .atom then [t.2.1] else [])
    computableInPolyTime_formulaTokens hstep

/-- `Formula.freshAtom` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_freshAtom :
    ComputableInPolyTime Formula.freshAtom encFormula encNat := by
  unfold Formula.freshAtom
  have hmax : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => max p.1.2 p.2)
      (encPair (encPair encBool encNat) encNat) encNat := by
    have hle : ComputableInPolyTime (fun p : (Bool × ℕ) × ℕ => decide (p.1.2 ≤ p.2))
        (encPair (encPair encBool encNat) encNat) encBool := by polytime
    refine (ComputableInPolyTime.ite hle (ComputableInPolyTime.snd _ encNat)
      ((ComputableInPolyTime.snd encBool encNat).comp
        (ComputableInPolyTime.fst _ encNat))).of_enc_eq fun p => congrArg encNat ?_
    simp only [decide_eq_true_eq]
    by_cases h : p.1.2 ≤ p.2
    · simp [h]
    · simp [h, Nat.le_of_not_le h]
  have hfold : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (par := fun _ : List ℕ => false) (list := id) (init := fun _ => (0 : ℕ))
      (step := fun _ acc x => max acc x)
      (ComputableInPolyTime.const false) ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) hmax
      (growth := fun l => (encList encNat l).length) PolyBounded.self ?_
    intro l acc x hx
    simp only [id] at hx
    by_cases h : acc ≤ x
    · rw [max_eq_right h]; have := length_encNat_mem_le' hx; omega
    · rw [max_eq_left (Nat.le_of_not_le h)]; omega
  have hsucc : ComputableInPolyTime (fun n : ℕ => n + 1) encNat encNat := by polytime
  exact hsucc.comp (hfold.comp computableInPolyTime_atomsList)

/-! ### Part 1: Direct reduction `APSPACE ≤p KU1Sat` -/

section APSPACEReduction

/-- Injective quadratic pairing `cantor2 a b = (a + b) * (a + b + 1) + 2 * a`. -/
@[expose] def cantor2 (a b : ℕ) : ℕ := (a + b) * (a + b + 1) + 2 * a

private theorem cantor2_inj {a b a' b' : ℕ} (h : cantor2 a b = cantor2 a' b') :
    a = a' ∧ b = b' := by
  unfold cantor2 at h
  have hsum : a + b = a' + b' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a + b + 1 ≤ a' + b' := hlt
      nlinarith
    · have : a' + b' + 1 ≤ a + b := hgt
      nlinarith
  have ha : a = a' := by nlinarith
  exact ⟨ha, by omega⟩

/-- Atom recording the branch tag bit of a transition step. -/
@[expose] def atTag : ℕ := 0
/-- Atom encoding ATM control state `q`. -/
@[expose] def atState (q : ℕ) : ℕ := 8 * q + 1
/-- Atom encoding ATM input head position `j`. -/
@[expose] def atInPos (j : ℕ) : ℕ := 8 * j + 2
/-- Atom encoding ATM output word status `o`. -/
@[expose] def atOut (o : ℕ) : ℕ := 8 * o + 3
/-- Atom encoding head position `p` on work tape `i`. -/
@[expose] def atHead (i p : ℕ) : ℕ := 8 * cantor2 i p + 4
/-- Atom encoding symbol code `s` at cell `p` of work tape `i`. -/
@[expose] def atCell (i p s : ℕ) : ℕ := 8 * cantor2 i (cantor2 p s) + 5
/-- Atom encoding the currently scanned input symbol code `s`. -/
@[expose] def atInSym (s : ℕ) : ℕ := 8 * s + 6
/-- Atom encoding the currently scanned symbol code `s` on work tape `i`. -/
@[expose] def atWorkSym (i s : ℕ) : ℕ := 8 * cantor2 i s + 7

/-- Numeric code (`0`, `1`, `2`) for an optional Boolean tape symbol. -/
@[expose] def symCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Inverse decoding from `Fin 3` to `Option Bool`. -/
@[expose] def decodeSym : Fin 3 → Option Bool
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some false
  | ⟨2, _⟩ => some true

private theorem symCode_decodeSym (s : Fin 3) : symCode (decodeSym s) = s.val := by
  fin_cases s <;> rfl

private theorem symCode_lt (s : Option Bool) : symCode s < 3 := by
  cases s with | none => simp [symCode] | some b => cases b <;> simp [symCode]

private theorem decodeSym_symCode (s : Option Bool) :
    decodeSym ⟨symCode s, symCode_lt s⟩ = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

/-- Three-state code tracking whether the output tape is `[]`, `[true]`, or other. -/
@[expose] def outCode (word : List Bool) : ℕ :=
  if word = [] then 0 else if word = [true] then 1 else 2

/-- Transition function on `outCode` when appending an optional output symbol. -/
@[expose] def nextOutCode (o : ℕ) (sym : Option Bool) : ℕ :=
  match sym with
  | none => o
  | some true => if o = 0 then 1 else 2
  | some false => 2

private theorem outCode_append (word : List Bool) (sym : Option Bool) :
    outCode (word ++ sym.toList) = nextOutCode (outCode word) sym := by
  cases sym with
  | none => simp [nextOutCode]
  | some b =>
    cases b <;> cases word with
    | nil => rfl
    | cons a as => cases as <;> cases a <;> rfl

/-- Code of the symbol on input tape `x` at head position `j`. -/
@[expose] def inSymCode (x : List Bool) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j ≤ x.length then if x.getD (j - 1) false then 2 else 1
  else 0

private theorem inSymCode_eq_inputSymbol {k : ℕ} {State : Type} {x : List Bool}
    (c : Cfg k Bool State x) : inSymCode x c.inputPos.val = symCode c.inputSymbol := by
  unfold inSymCode Cfg.inputSymbol
  by_cases h0 : c.inputPos.val = 0
  · have : c.inputPos = 0 := Fin.ext h0
    simp [this, symCode]
  · have hne0 : c.inputPos ≠ 0 := fun h => h0 (congrArg Fin.val h)
    by_cases hle : c.inputPos.val ≤ x.length
    · have hlt : c.inputPos.val - 1 < x.length := by omega
      have hget : x.getD (c.inputPos.val - 1) false = x[c.inputPos.val - 1] := by
        simp [List.getD_eq_getElem?_getD, hlt]
      have hne1 : ¬ c.inputPos.val = x.length + 1 := by omega
      simp only [h0, ↓reduceIte, hle, hne0, ↓reduceDIte, hne1, hget]
      cases x[c.inputPos.val - 1] <;> rfl
    · have heq : c.inputPos.val = x.length + 1 := by have := c.inputPos.isLt; omega
      simp [hne0, heq, symCode]

/-- Updated input head position after moving by `m` within `[0, n + 1]`. -/
@[expose] def moveInPosVal (n j : ℕ) (m : SignType) : ℕ :=
  match m with
  | .neg => if j = 0 then 0 else j - 1
  | .zero => j
  | .pos => if j < n + 1 then j + 1 else n + 1

private theorem moveInPosVal_eq {n : ℕ} (pos : Fin (n + 2)) (m : SignType) :
    moveInPosVal n pos.val m = (moveInputPos pos m).val := by
  have hv := val_moveInputPos_eq pos m
  have hlt := pos.isLt
  cases m <;> simp only [moveInPosVal, SignType.cast, min_def, max_def] at hv ⊢ <;>
    split_ifs at hv ⊢ <;> omega

/-- Updated work-tape head position after moving by `m` within `[0, 2 * S]`. -/
@[expose] def moveWorkVal (S p : ℕ) (m : SignType) : ℕ :=
  match m with
  | .neg => if p = 0 then 0 else p - 1
  | .zero => p
  | .pos => if p < 2 * S then p + 1 else 2 * S

/-- Positive or negative branch-tag literal for bit `b`. -/
@[expose] def tagLit (b : Bool) : Formula :=
  if b then .atom atTag else .neg (.atom atTag)

/-- Complete list of all `k`-tuples of symbol codes in `Fin 3`. -/
@[expose] def allTuple3 : (k : ℕ) → List (Fin k → Fin 3)
  | 0 => [Fin.elim0]
  | k + 1 =>
    ([0, 1, 2] : List (Fin 3)).flatMap fun v =>
      (allTuple3 k).map fun f => Fin.cons v f

private theorem mem_allTuple3 {k : ℕ} (f : Fin k → Fin 3) : f ∈ allTuple3 k := by
  induction k with
  | zero =>
    simp only [allTuple3, List.mem_singleton]
    funext i; exact i.elim0
  | succ k ih =>
    simp only [allTuple3, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, ?_, fun i => f i.succ, ih _, ?_⟩
    · generalize f 0 = v; fin_cases v <;> simp
    · funext i; refine Fin.cases rfl (fun j => rfl) i

/-- Conjunction of `f i` over all `i : Fin n`. -/
@[expose] def bigAndFin {n : ℕ} (f : Fin n → Formula) : Formula :=
  Formula.bigAnd ((List.finRange n).map f)

/-- Numeric code of an optional ATM state (`none` maps to `numStates`). -/
@[expose] def stateCode {numStates : ℕ} {State : Type} (e : State ≃ Fin numStates) :
    Option State → ℕ
  | none => numStates
  | some q => (e q).val

/-- Formula encoding an alternating Turing machine `atm` on input `x` with space bound
`S = c * (x.length + 1) ^ d + 1`. -/
@[expose] def atmInitF {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) (S : ℕ) : Formula :=
  let fState := Formula.atom (atState (e atm.toPTM.initial).val)
  let fIn := Formula.atom (atInPos 1)
  let fOut := Formula.atom (atOut 0)
  let fHeads := bigAndFin (n := k) fun i => Formula.atom (atHead i.val S)
  let fCells := bigAndFin (n := k) fun i =>
    Formula.bigAnd ((List.range (2 * S + 1)).map fun p => Formula.atom (atCell i.val p 0))
  Formula.bigAnd [fState, fIn, fOut, fHeads, fCells]

/-- Modal formula enforcing one ATM transition branch `(q, inS, ws, b)`. -/
@[expose] def atmTransOne {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) (n S : ℕ)
    (q : Fin numStates) (inS : Fin 3) (ws : Fin k → Fin 3) (b : Bool) : Formula :=
  let act := atm.action (e.symm q) (decodeSym inS) (fun i => decodeSym (ws i)) b
  let guard := Formula.bigAnd
    [Formula.atom (atState q.val), Formula.atom (atInSym inS.val),
      bigAndFin (n := k) fun i => Formula.atom (atWorkSym i.val (ws i).val)]
  let fState := Formula.imp guard (Formula.know 0 (Formula.imp (tagLit b)
    (Formula.atom (atState (stateCode e act.state)))))
  let fOut := Formula.bigAnd (([0, 1, 2] : List ℕ).map fun o =>
    Formula.imp (Formula.and guard (Formula.atom (atOut o)))
      (Formula.know 0 (Formula.imp (tagLit b) (Formula.atom (atOut (nextOutCode o act.output))))))
  let fIn := Formula.bigAnd ((List.range (n + 2)).map fun j =>
    Formula.imp (Formula.and guard (Formula.atom (atInPos j)))
      (Formula.know 0 (Formula.imp (tagLit b)
        (Formula.atom (atInPos (moveInPosVal n j act.inputTape))))))
  let fWork := bigAndFin (n := k) fun i =>
    let wact := act.workTapes i
    let fHead := Formula.bigAnd ((List.range (2 * S + 1)).map fun p =>
      Formula.imp (Formula.and guard (Formula.atom (atHead i.val p)))
        (Formula.know 0 (Formula.imp (tagLit b)
          (Formula.atom (atHead i.val (moveWorkVal S p wact.2))))))
    let fWrite := match wact.1 with
      | some newSym =>
        Formula.bigAnd ((List.range (2 * S + 1)).map fun p =>
          Formula.imp (Formula.and guard (Formula.atom (atHead i.val p)))
            (Formula.know 0 (Formula.imp (tagLit b)
              (Formula.atom (atCell i.val p (symCode newSym))))))
      | none =>
        Formula.bigAnd (([0, 1, 2] : List ℕ).map fun s =>
          Formula.bigAnd ((List.range (2 * S + 1)).map fun p =>
            Formula.imp (Formula.and guard
                (Formula.and (Formula.atom (atHead i.val p)) (Formula.atom (atCell i.val p s))))
              (Formula.know 0 (Formula.imp (tagLit b) (Formula.atom (atCell i.val p s))))))
    Formula.and fHead fWrite
  Formula.bigAnd [fState, fOut, fIn, fWork]

/-- Global invariant formula encoding ATM halting, tape consistency, branching, and transitions. -/
@[expose] def atmInvF {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) (x : List Bool) (S : ℕ) : Formula :=
  let n := x.length
  let fHalt := Formula.bigAnd
    [Formula.imp (Formula.atom (atState numStates)) (Formula.atom (atOut 1)),
     Formula.imp (Formula.atom (atOut 0)) (Formula.neg (Formula.atom (atOut 1))),
     Formula.imp (Formula.atom (atOut 2)) (Formula.neg (Formula.atom (atOut 1)))]
  let fReadIn := Formula.bigAnd ((List.range (n + 2)).map fun j =>
    Formula.imp (Formula.atom (atInPos j)) (Formula.atom (atInSym (inSymCode x j))))
  let fReadWork := bigAndFin (n := k) fun i =>
    Formula.bigAnd (([0, 1, 2] : List ℕ).map fun s =>
      Formula.bigAnd ((List.range (2 * S + 1)).map fun p =>
        Formula.imp (Formula.and (Formula.atom (atHead i.val p)) (Formula.atom (atCell i.val p s)))
          (Formula.atom (atWorkSym i.val s))))
  let fUniqHead := bigAndFin (n := k) fun i =>
    Formula.bigAnd ((List.range (2 * S + 1)).flatMap fun p =>
      ((List.range (2 * S + 1)).filter fun p' => decide (p' ≠ p)).map fun p' =>
        Formula.imp (Formula.atom (atHead i.val p)) (Formula.neg (Formula.atom (atHead i.val p'))))
  let fFrame := bigAndFin (n := k) fun i =>
    Formula.bigAnd (([0, 1, 2] : List ℕ).map fun s =>
      Formula.bigAnd ((List.range (2 * S + 1)).map fun p =>
        Formula.imp
          (Formula.and (Formula.neg (Formula.atom (atHead i.val p)))
            (Formula.atom (atCell i.val p s)))
          (Formula.know 0 (Formula.atom (atCell i.val p s)))))
  let fBranch := bigAndFin (n := numStates) fun q =>
    if atm.universal (e.symm q) then
      Formula.imp (Formula.atom (atState q.val))
        (Formula.and (Formula.hatK 0 (tagLit false)) (Formula.hatK 0 (tagLit true)))
    else
      Formula.imp (Formula.atom (atState q.val))
        (Formula.or (Formula.hatK 0 (tagLit false)) (Formula.hatK 0 (tagLit true)))
  let fTrans := bigAndFin (n := numStates) fun q =>
    Formula.bigAnd (([0, 1, 2] : List (Fin 3)).map fun inS =>
      Formula.bigAnd ((allTuple3 k).map fun ws =>
        Formula.and (atmTransOne e atm n S q inS ws false)
          (atmTransOne e atm n S q inS ws true)))
  Formula.bigAnd [fHalt, fReadIn, fReadWork, fUniqHead, fFrame, fBranch, fTrans]

/-- Polynomial-time reduction from an `APSPACE` ATM on input `x` to a `K^U_1` formula. -/
@[expose] def atmToKU1 {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) (c d : ℕ) (x : List Bool) : Formula :=
  let S := c * (x.length + 1) ^ d + 1
  Formula.and (atmInitF e atm S) (Formula.univ (atmInvF e atm x S))

private theorem inLang_LU_and {φ ψ : Formula} :
    (φ.and ψ).inLang LangMask.LU = (φ.inLang LangMask.LU && ψ.inLang LangMask.LU) := by
  simp [Formula.and_def]

private theorem inLang_LU_or {φ ψ : Formula} :
    (φ.or ψ).inLang LangMask.LU = (φ.inLang LangMask.LU && ψ.inLang LangMask.LU) := by
  simp [Formula.or_def]

private theorem inLang_LU_hatK {a : ℕ} {φ : Formula} :
    (Formula.hatK a φ).inLang LangMask.LU = φ.inLang LangMask.LU := by
  simp [Formula.hatK_def]

private theorem inLang_LU_bigAnd {fs : List Formula}
    (h : ∀ f ∈ fs, f.inLang LangMask.LU = true) :
    (Formula.bigAnd fs).inLang LangMask.LU = true := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases fs with
    | nil => exact h f (List.mem_cons_self ..)
    | cons g rest =>
      simp only [Formula.bigAnd_cons_cons, inLang_LU_and, Bool.and_eq_true]
      exact ⟨h f (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem usesOnlyAgents_bigAnd_true {S : List ℕ} {fs : List Formula}
    (h : ∀ f ∈ fs, f.usesOnlyAgents S = true) :
    (Formula.bigAnd fs).usesOnlyAgents S = true := by
  rw [usesOnlyAgents_bigAnd, List.all_eq_true]; exact h

theorem atmToKU1_inLang {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) (c d : ℕ) (x : List Bool) :
    (atmToKU1 e atm c d x).inLang LangMask.LU = true := by
  have htag : ∀ b, (tagLit b).inLang LangMask.LU = true := fun b => by
    cases b <;> rfl
  have hba : ∀ {α : Type} (L : List α) (f : α → Formula),
      (∀ a ∈ L, (f a).inLang LangMask.LU = true) →
      (Formula.bigAnd (L.map f)).inLang LangMask.LU = true := fun L f hf =>
    inLang_LU_bigAnd fun φ hφ => by
      rcases List.mem_map.mp hφ with ⟨a, ha, rfl⟩; exact hf a ha
  unfold atmToKU1 atmInitF atmInvF bigAndFin
  rw [inLang_LU_and, Bool.and_eq_true]
  refine ⟨inLang_LU_bigAnd fun φ hφ => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact hba _ _ fun _ _ => rfl
    · exact hba _ _ fun _ _ => hba _ _ fun _ _ => rfl
  · change (LangMask.LU.hasU && (Formula.bigAnd _).inLang LangMask.LU) = true
    rw [show LangMask.LU.hasU = true from rfl, Bool.true_and]
    refine inLang_LU_bigAnd fun φ hφ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inLang_LU_bigAnd fun ψ hψ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl <;> rfl
    · exact hba _ _ fun _ _ => rfl
    · exact hba _ _ fun _ _ => hba _ _ fun _ _ => hba _ _ fun _ _ => rfl
    · exact hba _ _ fun _ _ => inLang_LU_bigAnd fun ψ hψ => by
        rcases List.mem_flatMap.mp hψ with ⟨_, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; rfl
    · exact hba _ _ fun _ _ => hba _ _ fun _ _ => hba _ _ fun _ _ => rfl
    · exact hba _ _ fun q _ => by split_ifs <;> simp [inLang_LU_and,
        inLang_LU_or, inLang_LU_hatK, htag]
    · exact hba _ _ fun q _ => hba _ _ fun inS _ => hba _ _ fun ws _ => by
        have h1 : ∀ b,
            (atmTransOne e atm x.length (c * (x.length + 1) ^ d + 1) q inS ws b).inLang
              LangMask.LU = true := fun b => by
          unfold atmTransOne bigAndFin
          have hg : (Formula.bigAnd ((List.finRange k).map fun i =>
              Formula.atom (atWorkSym i.val (ws i).val))).inLang LangMask.LU = true :=
            hba _ _ fun _ _ => rfl
          refine inLang_LU_bigAnd fun χ hχ => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl | rfl
          · simp [inLang_LU_and, hg, htag]
          · exact hba _ _ fun _ _ => by simp [inLang_LU_and, hg, htag]
          · exact hba _ _ fun _ _ => by simp [inLang_LU_and, hg, htag]
          · refine hba _ _ fun i _ => ?_
            simp only [inLang_LU_and, Bool.and_eq_true]
            refine ⟨hba _ _ fun _ _ => by simp [inLang_LU_and, hg, htag], ?_⟩
            let act := atm.action (e.symm q) (decodeSym inS) (fun j => decodeSym (ws j)) b
            cases (act.workTapes i).1 with
            | some _ =>
              exact hba _ _ fun _ _ => by simp [inLang_LU_and, hg, htag]
            | none =>
              exact hba _ _ fun _ _ => hba _ _ fun _ _ => by
                simp [inLang_LU_and, hg, htag]
        simp only [inLang_LU_and, Bool.and_eq_true]
        exact ⟨h1 false, h1 true⟩

theorem atmToKU1_usesOnlyAgents {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) (c d : ℕ) (x : List Bool) :
    (atmToKU1 e atm c d x).usesOnlyAgents [0] = true := by
  have htag : ∀ b, (tagLit b).usesOnlyAgents [0] = true := fun b => by cases b <;> rfl
  have hba : ∀ {α : Type} (L : List α) (f : α → Formula),
      (∀ a ∈ L, (f a).usesOnlyAgents [0] = true) →
      (Formula.bigAnd (L.map f)).usesOnlyAgents [0] = true := fun L f hf =>
    usesOnlyAgents_bigAnd_true fun φ hφ => by
      rcases List.mem_map.mp hφ with ⟨a, ha, rfl⟩; exact hf a ha
  unfold atmToKU1 atmInitF atmInvF bigAndFin
  simp only [usesOnlyAgents_and, Formula.usesOnlyAgents_univ, Bool.and_eq_true]
  refine ⟨usesOnlyAgents_bigAnd_true fun φ hφ => ?_, usesOnlyAgents_bigAnd_true fun φ hφ => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact hba _ _ fun _ _ => rfl
    · exact hba _ _ fun _ _ => hba _ _ fun _ _ => rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact usesOnlyAgents_bigAnd_true fun ψ hψ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
        rcases hψ with rfl | rfl | rfl <;> rfl
    · exact hba _ _ fun _ _ => rfl
    · exact hba _ _ fun _ _ => hba _ _ fun _ _ => hba _ _ fun _ _ => rfl
    · exact hba _ _ fun _ _ => usesOnlyAgents_bigAnd_true fun ψ hψ => by
        rcases List.mem_flatMap.mp hψ with ⟨_, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨_, _, rfl⟩; rfl
    · exact hba _ _ fun _ _ => hba _ _ fun _ _ => hba _ _ fun _ _ => rfl
    · exact hba _ _ fun q _ => by split_ifs <;> simp [usesOnlyAgents_and,
        usesOnlyAgents_or, usesOnlyAgents_hatK, htag]
    · exact hba _ _ fun q _ => hba _ _ fun inS _ => hba _ _ fun ws _ => by
        have h1 : ∀ b,
            (atmTransOne e atm x.length (c * (x.length + 1) ^ d + 1) q inS ws b).usesOnlyAgents
              [0] = true := fun b => by
          unfold atmTransOne bigAndFin
          have hg : (Formula.bigAnd ((List.finRange k).map fun i =>
              Formula.atom (atWorkSym i.val (ws i).val))).usesOnlyAgents [0] = true :=
            hba _ _ fun _ _ => rfl
          refine usesOnlyAgents_bigAnd_true fun χ hχ => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
          rcases hχ with rfl | rfl | rfl | rfl
          · simp [usesOnlyAgents_and, hg, htag]
          · exact hba _ _ fun _ _ => by simp [usesOnlyAgents_and, hg, htag]
          · exact hba _ _ fun _ _ => by simp [usesOnlyAgents_and, hg, htag]
          · refine hba _ _ fun i _ => ?_
            simp only [usesOnlyAgents_and, Bool.and_eq_true]
            refine ⟨hba _ _ fun _ _ => by
              simp [usesOnlyAgents_and, hg, htag], ?_⟩
            let act := atm.action (e.symm q) (decodeSym inS) (fun j => decodeSym (ws j)) b
            cases (act.workTapes i).1 with
            | some _ =>
              exact hba _ _ fun _ _ => by
                simp [usesOnlyAgents_and, hg, htag]
            | none =>
              exact hba _ _ fun _ _ => hba _ _ fun _ _ => by
                simp [usesOnlyAgents_and, hg, htag]
        simp only [usesOnlyAgents_and, Bool.and_eq_true]
        exact ⟨h1 false, h1 true⟩

/-! #### Space bound helper for coin-reachable configurations -/

private theorem reachable_workBounds {k : ℕ} {State : Type} {atm : MultiTapeATM k Bool State}
    {x : List Bool} {S : ℕ} (hsp : atm.toPTM.toNTM.RunsInSpace x S)
    (coins : List Bool) (i : Fin k) :
    let c := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg x)
    (c.workTapePos i).natAbs < S ∧ ∀ z, c.workTapes i z ≠ none → z.natAbs < S := by
  intro c
  obtain ⟨p, hhead, _, hlast⟩ :=
    (atm.toPTM.exists_runPath_toNTM_iff (c := atm.toPTM.toNTM.initCfg x)).mpr
      ⟨coins, rfl, rfl⟩
  have hcomp : p.space ≤ S := hsp ⟨p, hhead⟩
  have hltS : p.spaceUsedByTape i ≤ S :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hcomp
  have hhb : ∀ j z, p.head.workTapes j z = none := by
    rw [hhead]; intro j z; rfl
  have hhp : ∀ j, p.head.workTapePos j = 0 := by
    rw [hhead]; intro j; rfl
  obtain ⟨h1, h2⟩ := p.natAbs_lt_spaceUsedByTape hhb hhp i
  rw [hlast] at h1 h2
  exact ⟨lt_of_lt_of_le h1 hltS, fun z hz => lt_of_lt_of_le (h2 z hz) hltS⟩

private theorem workPos_roundtrip {S : ℕ} {z : ℤ} (h : z.natAbs < S) :
    (z + S).toNat ≤ 2 * S ∧ ((z + S).toNat : ℤ) - S = z := by
  have h1 : -(S : ℤ) < z ∧ z < S := by omega
  omega

private theorem moveWorkVal_eq_of_lt {S : ℕ} {z : ℤ} (h : z.natAbs < S) (m : SignType) :
    moveWorkVal S (z + S).toNat m = (z + (m.cast : ℤ) + S).toNat := by
  have h1 : -(S : ℤ) < z ∧ z < S := by omega
  cases m with
  | neg => simp only [moveWorkVal, SignType.cast]; split_ifs <;> omega
  | zero => simp [moveWorkVal, SignType.cast]
  | pos => simp only [moveWorkVal, SignType.cast]; split_ifs <;> omega

/-! #### Forward soundness: `atm.Accepts x → atmToKU1 ... ∈ KU1Sat` -/

theorem atmToKU1_forward {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) {c d : ℕ} {x : List Bool}
    (hsp : atm.toPTM.toNTM.RunsInSpace x (c * (x.length + 1) ^ d + 1))
    (hacc : atm.Accepts x) :
    ∃ (W : Type) (M : KripkeModel W) (w : W), KripkeModels M w (atmToKU1 e atm c d x) := by
  set S := c * (x.length + 1) ^ d + 1
  let W := { p : Cfg k Bool State x × Bool //
    (∃ coins, atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg x) = p.1) ∧
    (∃ m, atm.AcceptsWithin m p.1) }
  let M : KripkeModel W :=
    { R := fun a u v => a = 0 ∧ ∃ q, u.1.1.state = some q ∧ v.1.1 = atm.next v.1.2 u.1.1
      V := fun u atom =>
        (atom = atTag ∧ u.1.2 = true) ∨
        (atom = atState (stateCode e u.1.1.state)) ∨
        (atom = atInPos u.1.1.inputPos.val) ∨
        (atom = atOut (outCode u.1.1.output)) ∨
        (∃ i : Fin k, atom = atHead i.val (u.1.1.workTapePos i + S).toNat) ∨
        (∃ (i : Fin k) (p : ℕ), p ≤ 2 * S ∧
          atom = atCell i.val p (symCode (u.1.1.workTapes i ((p : ℤ) - S)))) ∨
        (atom = atInSym (symCode u.1.1.inputSymbol)) ∨
        (∃ i : Fin k, atom = atWorkSym i.val (symCode (u.1.1.workTapeSymbols i))) }
  have hVTag : ∀ u : W, M.V u atTag ↔ u.1.2 = true := fun u => by
    constructor
    · rintro (⟨_, h⟩ | h | h | h | ⟨i, h⟩ | ⟨i, p, _, h⟩ | h | ⟨i, h⟩)
      · exact h
      all_goals
        exfalso; simp [atTag, atState, atInPos, atOut, atHead, atCell, atInSym, atWorkSym] at h
    · intro h; left; exact ⟨rfl, h⟩
  have hVState : ∀ u q, M.V u (atState q) ↔ q = stateCode e u.1.1.state := fun u q => by
    constructor
    · rintro (⟨h, _⟩ | h | h | h | ⟨i, h⟩ | ⟨i, p, _, h⟩ | h | ⟨i, h⟩)
      · simp [atTag, atState] at h
      · simp only [atState] at h; omega
      all_goals
        exfalso; simp [atState, atInPos, atOut, atHead, atCell, atInSym, atWorkSym] at h; omega
    · intro h; right; left; rw [h]
  have hVInPos : ∀ u j, M.V u (atInPos j) ↔ j = u.1.1.inputPos.val := fun u j => by
    constructor
    · rintro (⟨h, _⟩ | h | h | h | ⟨i, h⟩ | ⟨i, p, _, h⟩ | h | ⟨i, h⟩)
      · simp [atTag, atInPos] at h
      · simp [atState, atInPos] at h; omega
      · simp only [atInPos] at h; omega
      all_goals exfalso; simp [atInPos, atOut, atHead, atCell, atInSym, atWorkSym] at h; omega
    · intro h; right; right; left; rw [h]
  have hVOut : ∀ u o, M.V u (atOut o) ↔ o = outCode u.1.1.output := fun u o => by
    constructor
    · rintro (⟨h, _⟩ | h | h | h | ⟨i, h⟩ | ⟨i, p, _, h⟩ | h | ⟨i, h⟩)
      · simp [atTag, atOut] at h
      · simp [atState, atOut] at h; omega
      · simp [atInPos, atOut] at h; omega
      · simp only [atOut] at h; omega
      all_goals exfalso; simp [atOut, atHead, atCell, atInSym, atWorkSym] at h; omega
    · intro h; right; right; right; left; rw [h]
  have hVHead : ∀ u (i : Fin k) p,
      M.V u (atHead i.val p) ↔ p = (u.1.1.workTapePos i + S).toNat := fun u i p => by
    constructor
    · rintro (⟨h, _⟩ | h | h | h | ⟨i', h⟩ | ⟨i', p', _, h⟩ | h | ⟨i', h⟩)
      · simp [atTag, atHead] at h
      · simp [atState, atHead] at h; omega
      · simp [atInPos, atHead] at h; omega
      · simp [atOut, atHead] at h; omega
      · simp only [atHead] at h
        have hc : cantor2 i.val p = cantor2 i'.val (u.1.1.workTapePos i' + S).toNat := by omega
        obtain ⟨hi, hp⟩ := cantor2_inj hc
        have hii : i = i' := Fin.ext hi
        subst hii; exact hp
      all_goals exfalso; simp [atHead, atCell, atInSym, atWorkSym] at h; omega
    · intro h; right; right; right; right; left; exact ⟨i, by rw [h]⟩
  have hVCell : ∀ u (i : Fin k) p s,
      M.V u (atCell i.val p s) ↔
        p ≤ 2 * S ∧ s = symCode (u.1.1.workTapes i ((p : ℤ) - S)) := fun u i p s => by
    constructor
    · rintro (⟨h, _⟩ | h | h | h | ⟨i', h⟩ | ⟨i', p', hp', h⟩ | h | ⟨i', h⟩)
      · simp [atTag, atCell] at h
      · simp [atState, atCell] at h; omega
      · simp [atInPos, atCell] at h; omega
      · simp [atOut, atCell] at h; omega
      · simp [atHead, atCell] at h; omega
      · simp only [atCell] at h
        have hc : cantor2 i.val (cantor2 p s) =
            cantor2 i'.val (cantor2 p' (symCode (u.1.1.workTapes i' ((p' : ℤ) - S)))) := by omega
        obtain ⟨hi, hps⟩ := cantor2_inj hc
        obtain ⟨hp, hs⟩ := cantor2_inj hps
        have hii : i = i' := Fin.ext hi
        subst hii; subst hp; exact ⟨hp', hs⟩
      all_goals exfalso; simp [atCell, atInSym, atWorkSym] at h; omega
    · rintro ⟨hp, hs⟩; right; right; right; right; right; left; exact ⟨i, p, hp, by rw [hs]⟩
  have hVInSym : ∀ u s, M.V u (atInSym s) ↔ s = symCode u.1.1.inputSymbol := fun u s => by
    constructor
    · rintro (⟨h, _⟩ | h | h | h | ⟨i', h⟩ | ⟨i', p', _, h⟩ | h | ⟨i', h⟩)
      · simp [atTag, atInSym] at h
      · simp [atState, atInSym] at h; omega
      · simp [atInPos, atInSym] at h; omega
      · simp [atOut, atInSym] at h; omega
      · simp [atHead, atInSym] at h; omega
      · simp [atCell, atInSym] at h; omega
      · simp only [atInSym] at h; omega
      · simp [atWorkSym, atInSym] at h; omega
    · intro h; right; right; right; right; right; right; left; rw [h]
  have hVWorkSym : ∀ u (i : Fin k) s,
      M.V u (atWorkSym i.val s) ↔ s = symCode (u.1.1.workTapeSymbols i) := fun u i s => by
    constructor
    · rintro (⟨h, _⟩ | h | h | h | ⟨i', h⟩ | ⟨i', p', _, h⟩ | h | ⟨i', h⟩)
      · simp [atTag, atWorkSym] at h
      · simp [atState, atWorkSym] at h; omega
      · simp [atInPos, atWorkSym] at h; omega
      · simp [atOut, atWorkSym] at h; omega
      · simp [atHead, atWorkSym] at h; omega
      · simp [atCell, atWorkSym] at h; omega
      · simp [atInSym, atWorkSym] at h; omega
      · simp only [atWorkSym] at h
        have hc : cantor2 i.val s = cantor2 i'.val (symCode (u.1.1.workTapeSymbols i')) := by omega
        obtain ⟨hi, hs⟩ := cantor2_inj hc
        have hii : i = i' := Fin.ext hi
        subst hii; exact hs
    · intro h; right; right; right; right; right; right; right; exact ⟨i, by rw [h]⟩
  have hTagLit : ∀ u b, KripkeModels M u (tagLit b) ↔ u.1.2 = b := fun u b => by
    cases b <;> simp [tagLit, KripkeModels_atom, KripkeModels_neg, hVTag]
  let w0 : W := ⟨(atm.toPTM.toNTM.initCfg x, false), ⟨[], rfl⟩, hacc⟩
  refine ⟨W, M, w0, ?_⟩
  rw [atmToKU1, kripkeModels_and]
  constructor
  · -- Init formula at `w0`
    unfold atmInitF bigAndFin
    rw [kripkeModels_bigAnd]
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · exact (hVState w0 _).mpr rfl
    · exact (hVInPos w0 _).mpr rfl
    · exact (hVOut w0 _).mpr rfl
    · rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      exact (hVHead w0 i S).mpr (by simp [w0])
    · rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro χ hχ
      rcases List.mem_map.mp hχ with ⟨p, hp, rfl⟩
      rw [List.mem_range] at hp
      exact (hVCell w0 i p 0).mpr ⟨by omega, rfl⟩
  · -- Universal invariant at every `u : W`
    intro u
    obtain ⟨⟨coins, hcoins⟩, ⟨m, hm⟩⟩ := u.2
    have hwb : ∀ i : Fin k, (u.1.1.workTapePos i).natAbs < S := fun i => by
      have := (reachable_workBounds hsp coins i).1; rwa [hcoins] at this
    unfold atmInvF bigAndFin
    rw [kripkeModels_bigAnd]
    intro φ hφ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- fHalt
      rw [kripkeModels_bigAnd]; intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · intro hs
        have hsc := (hVState u numStates).mp hs
        have hnone : u.1.1.state = none := by
          cases hst : u.1.1.state with
          | none => rfl
          | some q => simp [stateCode, hst] at hsc; omega
        have hout : u.1.1.output = [true] := (atm.acceptsWithin_of_halted hnone).mp hm
        exact (hVOut u 1).mpr (by simp [outCode, hout])
      · intro h0 h1
        have e0 := (hVOut u 0).mp h0; have e1 := (hVOut u 1).mp h1; omega
      · intro h2 h1
        have e2 := (hVOut u 2).mp h2; have e1 := (hVOut u 1).mp h1; omega
    · -- fReadIn
      rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨j, _, rfl⟩
      intro hj
      have hj' := (hVInPos u j).mp hj
      rw [KripkeModels_atom, hVInSym, hj']
      exact inSymCode_eq_inputSymbol u.1.1
    · -- fReadWork
      rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro χ hχ
      rcases List.mem_map.mp hχ with ⟨s, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro θ hθ
      rcases List.mem_map.mp hθ with ⟨p, _, rfl⟩
      intro hhc
      rw [kripkeModels_and, KripkeModels_atom, KripkeModels_atom, hVHead, hVCell] at hhc
      rcases hhc with ⟨hp, _, hs⟩
      rw [KripkeModels_atom, hVWorkSym, hs, hp]
      have hrt := (workPos_roundtrip (hwb i)).2
      rw [hrt]; rfl
    · -- fUniqHead
      rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro χ hχ
      rcases List.mem_flatMap.mp hχ with ⟨p, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨p', hp', rfl⟩
      rw [List.mem_filter] at hp'
      intro h1 h2'
      have e1 := (hVHead u i p).mp h1
      have e2 := (hVHead u i p').mp h2'
      have hne : p' ≠ p := of_decide_eq_true hp'.2
      exact hne (e2.trans e1.symm)
    · -- fFrame
      rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨i, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro χ hχ
      rcases List.mem_map.mp hχ with ⟨s, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro θ hθ
      rcases List.mem_map.mp hθ with ⟨p, _, rfl⟩
      intro hpre v hR
      rw [kripkeModels_and, kripkeModels_neg, KripkeModels_atom, KripkeModels_atom,
        hVHead, hVCell] at hpre
      rcases hpre with ⟨hne, hp, hs⟩
      rcases hR with ⟨_, q, hq, hv⟩
      rw [KripkeModels_atom, hVCell]
      refine ⟨hp, ?_⟩
      rw [hv, atm.next_of_state hq]
      have hz : ((p : ℤ) - S) ≠ u.1.1.workTapePos i := by
        intro heq
        apply hne
        have := (workPos_roundtrip (hwb i)).2
        omega
      simp only [Action.apply]
      cases hwa : ((atm.action q u.1.1.inputSymbol u.1.1.workTapeSymbols v.1.2).workTapes i).1 with
      | none => exact hs
      | some newSym =>
        simp only [Function.update_of_ne hz]
        exact hs
    · -- fBranch
      rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨q, _, rfl⟩
      have hmk : ∀ b, atm.AcceptsWithin (m - 1) (atm.next b u.1.1) →
          u.1.1.state = some (e.symm q) →
          KripkeModels M u (Formula.hatK 0 (tagLit b)) := fun b hb hst => by
        have hreach : ∃ cs, atm.toPTM.stepCoins cs (atm.toPTM.toNTM.initCfg x) = atm.next b u.1.1 :=
          ⟨coins ++ [b], by
            rw [MultiTapePTM.stepCoins_append, hcoins, MultiTapePTM.stepCoins_cons,
              MultiTapePTM.stepCoins_nil]; rfl⟩
        let v : W := ⟨(atm.next b u.1.1, b), hreach, ⟨m - 1, hb⟩⟩
        rw [kripkeModels_hatK]
        exact ⟨v, ⟨rfl, e.symm q, hst, rfl⟩, (hTagLit v b).mpr rfl⟩
      by_cases huniv : atm.universal (e.symm q) = true
      · simp only [huniv, ↓reduceIte]
        intro hq
        have hsc := (hVState u q.val).mp hq
        have hst : u.1.1.state = some (e.symm q) := by
          cases h : u.1.1.state with
          | none => simp [stateCode, h] at hsc; omega
          | some q' =>
            simp only [stateCode, h] at hsc
            have : q' = e.symm q := by
              apply e.injective; rw [e.apply_symm_apply]; exact Fin.ext hsc.symm
            rw [this]
        cases m with
        | zero => exact absurd hm (atm.not_acceptsWithin_zero hst)
        | succ m' =>
          have hall := (atm.acceptsWithin_succ_of_universal hst huniv).mp hm
          rw [kripkeModels_and]
          exact ⟨hmk false (hall false) hst, hmk true (hall true) hst⟩
      · have hunivF : atm.universal (e.symm q) = false := by
          cases h : atm.universal (e.symm q) <;> simp_all
        simp only [hunivF, Bool.false_eq_true, ↓reduceIte]
        intro hq
        have hsc := (hVState u q.val).mp hq
        have hst : u.1.1.state = some (e.symm q) := by
          cases h : u.1.1.state with
          | none => simp [stateCode, h] at hsc; omega
          | some q' =>
            simp only [stateCode, h] at hsc
            have : q' = e.symm q := by
              apply e.injective; rw [e.apply_symm_apply]; exact Fin.ext hsc.symm
            rw [this]
        cases m with
        | zero => exact absurd hm (atm.not_acceptsWithin_zero hst)
        | succ m' =>
          obtain ⟨b, hb⟩ := (atm.acceptsWithin_succ_of_existential hst hunivF).mp hm
          rw [kripkeModels_or]
          cases b
          · left; exact hmk false hb hst
          · right; exact hmk true hb hst
    · -- fTrans
      rw [kripkeModels_bigAnd]; intro ψ hψ
      rcases List.mem_map.mp hψ with ⟨q, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro χ hχ
      rcases List.mem_map.mp hχ with ⟨inS, _, rfl⟩
      rw [kripkeModels_bigAnd]; intro θ hθ
      rcases List.mem_map.mp hθ with ⟨ws, _, rfl⟩
      have htrans : ∀ b, KripkeModels M u (atmTransOne e atm x.length S q inS ws b) := fun b => by
        unfold atmTransOne bigAndFin
        have hguard : KripkeModels M u (Formula.bigAnd [Formula.atom (atState q.val),
            Formula.atom (atInSym inS.val),
            Formula.bigAnd ((List.finRange k).map fun i =>
              Formula.atom (atWorkSym i.val (ws i).val))]) →
            u.1.1.state = some (e.symm q) ∧ u.1.1.inputSymbol = decodeSym inS ∧
            ∀ i : Fin k, u.1.1.workTapeSymbols i = decodeSym (ws i) := fun hg => by
          simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq] at hg
          rcases hg with ⟨hq', hin', hws⟩
          have hq := (hVState u q.val).mp hq'
          have hin := (hVInSym u inS.val).mp hin'
          refine ⟨?_, ?_, fun i => ?_⟩
          · cases h : u.1.1.state with
            | none => simp [stateCode, h] at hq; omega
            | some q' =>
              simp only [stateCode, h] at hq
              have : q' = e.symm q := by
                apply e.injective; rw [e.apply_symm_apply]; exact Fin.ext hq.symm
              rw [this]
          · rw [← decodeSym_symCode u.1.1.inputSymbol]
            congr 1; exact Fin.ext hin.symm
          · have hi := (hVWorkSym u i (ws i).val).mp
              (hws _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
            rw [← decodeSym_symCode (u.1.1.workTapeSymbols i)]
            congr 1; exact Fin.ext hi.symm
        rw [kripkeModels_bigAnd]; intro η hη
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hη
        rcases hη with rfl | rfl | rfl | rfl
        · intro hg v hR htag
          obtain ⟨hst, hin, hws⟩ := hguard hg
          rcases hR with ⟨_, q', hq', hv⟩
          have hqq : q' = e.symm q := Option.some.inj (hq'.symm.trans hst)
          have hb : v.1.2 = b := (hTagLit v b).mp htag
          rw [KripkeModels_atom, hVState, hv, hb, atm.next_of_state hst, hin, funext hws]; rfl
        · rw [kripkeModels_bigAnd]; intro ξ hξ
          rcases List.mem_map.mp hξ with ⟨o, _, rfl⟩
          intro hgo v hR htag
          rw [kripkeModels_and] at hgo
          obtain ⟨hst, hin, hws⟩ := hguard hgo.1
          have ho := (hVOut u o).mp hgo.2
          rcases hR with ⟨_, _, _, hv⟩
          have hb : v.1.2 = b := (hTagLit v b).mp htag
          rw [KripkeModels_atom, hVOut, hv, hb, atm.next_of_state hst, hin, funext hws, ho]
          exact (outCode_append ..).symm
        · rw [kripkeModels_bigAnd]; intro ξ hξ
          rcases List.mem_map.mp hξ with ⟨j, _, rfl⟩
          intro hgj v hR htag
          rw [kripkeModels_and] at hgj
          obtain ⟨hst, hin, hws⟩ := hguard hgj.1
          have hj := (hVInPos u j).mp hgj.2
          rcases hR with ⟨_, _, _, hv⟩
          have hb : v.1.2 = b := (hTagLit v b).mp htag
          rw [KripkeModels_atom, hVInPos, hv, hb, atm.next_of_state hst, hin, funext hws, hj]
          exact moveInPosVal_eq ..
        · rw [kripkeModels_bigAnd]; intro ξ hξ
          rcases List.mem_map.mp hξ with ⟨i, _, rfl⟩
          rw [kripkeModels_and]
          constructor
          · rw [kripkeModels_bigAnd]; intro ζ hζ
            rcases List.mem_map.mp hζ with ⟨p, _, rfl⟩
            intro hgp v hR htag
            rw [kripkeModels_and] at hgp
            obtain ⟨hst, hin, hws⟩ := hguard hgp.1
            have hp := (hVHead u i p).mp hgp.2
            rcases hR with ⟨_, _, _, hv⟩
            have hb : v.1.2 = b := (hTagLit v b).mp htag
            rw [KripkeModels_atom, hVHead, hv, hb, atm.next_of_state hst, hin, funext hws, hp]
            exact moveWorkVal_eq_of_lt (hwb i) _
          · cases hwa : ((atm.action (e.symm q) (decodeSym inS)
                (fun j => decodeSym (ws j)) b).workTapes i).1 with
            | some newSym =>
              rw [kripkeModels_bigAnd]; intro ζ hζ
              rcases List.mem_map.mp hζ with ⟨p, hpRange, rfl⟩
              rw [List.mem_range] at hpRange
              intro hgp v hR htag
              rw [kripkeModels_and] at hgp
              obtain ⟨hst, hin, hws⟩ := hguard hgp.1
              have hp := (hVHead u i p).mp hgp.2
              rcases hR with ⟨_, _, _, hv⟩
              have hb : v.1.2 = b := (hTagLit v b).mp htag
              rw [KripkeModels_atom, hVCell]
              refine ⟨by omega, ?_⟩
              rw [hv, hb, atm.next_of_state hst, hin, funext hws]
              simp only [Action.apply, hwa]
              have hrt : ((p : ℤ) - S) = u.1.1.workTapePos i := by
                rw [hp]; exact (workPos_roundtrip (hwb i)).2
              rw [hrt, Function.update_self]
            | none =>
              rw [kripkeModels_bigAnd]; intro ζ hζ
              rcases List.mem_map.mp hζ with ⟨s, _, rfl⟩
              rw [kripkeModels_bigAnd]; intro τ hτ
              rcases List.mem_map.mp hτ with ⟨p, hpRange, rfl⟩
              rw [List.mem_range] at hpRange
              intro hgpc v hR htag
              rw [kripkeModels_and, kripkeModels_and] at hgpc
              obtain ⟨hst, hin, hws⟩ := hguard hgpc.1
              have hs := ((hVCell u i p s).mp hgpc.2.2).2
              rcases hR with ⟨_, _, _, hv⟩
              have hb : v.1.2 = b := (hTagLit v b).mp htag
              rw [KripkeModels_atom, hVCell]
              refine ⟨by omega, ?_⟩
              rw [hv, hb, atm.next_of_state hst, hin, funext hws]
              simp only [Action.apply, hwa]; exact hs
      rw [kripkeModels_and]
      exact ⟨htrans false, htrans true⟩

/-! #### Backward soundness: `atmToKU1 ... ∈ KU1Sat → atm.Accepts x` -/

private structure EncodesCfg {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    {W : Type} (M : KripkeModel W) (S : ℕ) {x : List Bool}
    (w : W) (cfg : Cfg k Bool State x) : Prop where
  st : M.V w (atState (stateCode e cfg.state))
  inPos : M.V w (atInPos cfg.inputPos.val)
  out : M.V w (atOut (outCode cfg.output))
  head : ∀ i : Fin k, M.V w (atHead i.val (cfg.workTapePos i + S).toNat)
  cell : ∀ (i : Fin k) (p : ℕ), p ≤ 2 * S →
    M.V w (atCell i.val p (symCode (cfg.workTapes i ((p : ℤ) - S))))

theorem atmToKU1_backward {k numStates : ℕ} {State : Type} (e : State ≃ Fin numStates)
    (atm : MultiTapeATM k Bool State) {c d t : ℕ} {x : List Bool}
    (hsp : atm.toPTM.toNTM.RunsInSpace x (c * (x.length + 1) ^ d + 1))
    (htm : atm.toPTM.toNTM.RunsInTime x t)
    {W : Type} {M : KripkeModel W} {w0 : W}
    (hsat : KripkeModels M w0 (atmToKU1 e atm c d x)) :
    atm.Accepts x := by
  set S := c * (x.length + 1) ^ d + 1
  rw [atmToKU1, kripkeModels_and] at hsat
  obtain ⟨hinit, hinv⟩ := hsat
  have hInvAt : ∀ w : W, KripkeModels M w (atmInvF e atm x S) := hinv
  have hStep : ∀ (coins : List Bool) (w w' : W) (q : State) (b : Bool),
      let cfg := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg x)
      cfg.state = some q → EncodesCfg e M S w cfg →
      M.R 0 w w' → KripkeModels M w' (tagLit b) →
      EncodesCfg e M S w' (atm.next b cfg) := by
    intro coins w w' q b cfg hq henc hR htag
    have hwb : ∀ i : Fin k, (cfg.workTapePos i).natAbs < S := fun i =>
      (reachable_workBounds hsp coins i).1
    have hI := hInvAt w
    unfold atmInvF bigAndFin at hI
    simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hI
    rcases hI with ⟨_, hReadIn, hReadWork, hUniqHead, hFrame, _, hTrans⟩
    -- Derive input symbol and work symbols at `w`
    have hinSym : M.V w (atInSym (symCode cfg.inputSymbol)) := by
      have hj := hReadIn _ (List.mem_map.mpr ⟨cfg.inputPos.val,
        List.mem_range.mpr cfg.inputPos.isLt, rfl⟩)
      have h := hj henc.inPos
      rwa [inSymCode_eq_inputSymbol cfg] at h
    have hworkSym : ∀ i : Fin k, M.V w (atWorkSym i.val (symCode (cfg.workTapeSymbols i))) := by
      intro i
      have h1 := hReadWork _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      rw [kripkeModels_bigAnd] at h1
      have hsMem : symCode (cfg.workTapeSymbols i) ∈ ([0, 1, 2] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have := symCode_lt (cfg.workTapeSymbols i); omega
      have h2 := h1 _ (List.mem_map.mpr ⟨symCode (cfg.workTapeSymbols i), hsMem, rfl⟩)
      rw [kripkeModels_bigAnd] at h2
      have hrt := workPos_roundtrip (hwb i)
      have h3 := h2 _ (List.mem_map.mpr ⟨(cfg.workTapePos i + S).toNat,
        List.mem_range.mpr (by omega), rfl⟩)
      refine h3 ?_
      rw [kripkeModels_and]
      have hc := henc.cell i (cfg.workTapePos i + S).toNat hrt.1
      rw [hrt.2] at hc
      exact ⟨henc.head i, hc⟩
    -- Extract the specific transition block for `(e q, inS, ws, b)`
    let qF : Fin numStates := e q
    let inS : Fin 3 := ⟨symCode cfg.inputSymbol, symCode_lt _⟩
    let ws : Fin k → Fin 3 := fun i => ⟨symCode (cfg.workTapeSymbols i), symCode_lt _⟩
    have ht1 := hTrans _ (List.mem_map.mpr ⟨qF, List.mem_finRange qF, rfl⟩)
    rw [kripkeModels_bigAnd] at ht1
    have ht2 := ht1 _ (List.mem_map.mpr ⟨inS, by generalize inS = v; fin_cases v <;> simp, rfl⟩)
    rw [kripkeModels_bigAnd] at ht2
    have ht3 := ht2 _ (List.mem_map.mpr ⟨ws, mem_allTuple3 ws, rfl⟩)
    rw [kripkeModels_and] at ht3
    have htb : KripkeModels M w (atmTransOne e atm x.length S qF inS ws b) := by
      cases b with | false => exact ht3.1 | true => exact ht3.2
    have hactEq : atm.action (e.symm qF) (decodeSym inS) (fun i => decodeSym (ws i)) b =
        atm.action q cfg.inputSymbol cfg.workTapeSymbols b := by
      simp only [qF, inS, ws, Equiv.symm_apply_apply, decodeSym_symCode]
    have hguard : KripkeModels M w (Formula.bigAnd
        [Formula.atom (atState qF.val), Formula.atom (atInSym inS.val),
          bigAndFin (n := k) fun i => Formula.atom (atWorkSym i.val (ws i).val)]) := by
      rw [kripkeModels_bigAnd]; intro ψ hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
      rcases hψ with rfl | rfl | rfl
      · have hst := henc.st; rwa [hq, stateCode] at hst
      · exact hinSym
      · unfold bigAndFin; rw [kripkeModels_bigAnd]; intro χ hχ
        rcases List.mem_map.mp hχ with ⟨i, _, rfl⟩; exact hworkSym i
    unfold atmTransOne bigAndFin at htb
    simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at htb
    rcases htb with ⟨hStF, hOutF, hInF, hWorkF⟩
    rw [atm.next_of_state hq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- state
      have h := hStF hguard w' hR htag
      rwa [hactEq] at h
    · -- inputPos
      have hj := hInF _ (List.mem_map.mpr ⟨cfg.inputPos.val,
        List.mem_range.mpr cfg.inputPos.isLt, rfl⟩)
      have h := hj (kripkeModels_and.mpr ⟨hguard, henc.inPos⟩) w' hR htag
      rwa [hactEq, moveInPosVal_eq] at h
    · -- output
      have hoMem : outCode cfg.output ∈ ([0, 1, 2] : List ℕ) := by
        unfold outCode; split_ifs <;> simp
      have ho := hOutF _ (List.mem_map.mpr ⟨outCode cfg.output, hoMem, rfl⟩)
      have h := ho (kripkeModels_and.mpr ⟨hguard, henc.out⟩) w' hR htag
      rwa [hactEq, ← outCode_append] at h
    · -- workTapePos
      intro i
      have hwi := (kripkeModels_and.mp
        (hWorkF _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))).1
      rw [kripkeModels_bigAnd] at hwi
      have hrt := workPos_roundtrip (hwb i)
      have hp := hwi _ (List.mem_map.mpr ⟨(cfg.workTapePos i + S).toNat,
        List.mem_range.mpr (by omega), rfl⟩)
      have h := hp (kripkeModels_and.mpr ⟨hguard, henc.head i⟩) w' hR htag
      rw [hactEq, moveWorkVal_eq_of_lt (hwb i)] at h
      simpa [KripkeModels_atom, Action.apply, add_assoc, add_comm, add_left_comm] using h
    · -- workTapes
      intro i p hp
      have hrt := workPos_roundtrip (hwb i)
      by_cases hpeq : p = (cfg.workTapePos i + S).toNat
      · -- At head position `p`: use `fWrite`
        subst hpeq
        have hwi := (kripkeModels_and.mp
          (hWorkF _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))).2
        cases hwa : ((atm.action (e.symm qF) (decodeSym inS)
            (fun j => decodeSym (ws j)) b).workTapes i).1 with
        | some newSym =>
          simp only [hwa] at hwi
          rw [kripkeModels_bigAnd] at hwi
          have hp' := hwi _ (List.mem_map.mpr ⟨(cfg.workTapePos i + S).toNat,
            List.mem_range.mpr (by omega), rfl⟩)
          have h := hp' (kripkeModels_and.mpr ⟨hguard, henc.head i⟩) w' hR htag
          rw [hactEq] at hwa
          simp only [Action.apply, hwa, hrt.2, Function.update_self]
          exact h
        | none =>
          simp only [hwa] at hwi
          rw [kripkeModels_bigAnd] at hwi
          let curS := symCode (cfg.workTapes i (((cfg.workTapePos i + S).toNat : ℤ) - S))
          have hsMem : curS ∈ ([0, 1, 2] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            have := symCode_lt (cfg.workTapes i (((cfg.workTapePos i + S).toNat : ℤ) - S)); omega
          have h1 := hwi _ (List.mem_map.mpr ⟨curS, hsMem, rfl⟩)
          rw [kripkeModels_bigAnd] at h1
          have h2 := h1 _ (List.mem_map.mpr ⟨(cfg.workTapePos i + S).toNat,
            List.mem_range.mpr (by omega), rfl⟩)
          have h := h2 (kripkeModels_and.mpr ⟨hguard, kripkeModels_and.mpr
            ⟨henc.head i, henc.cell i _ hp⟩⟩) w' hR htag
          rw [hactEq] at hwa
          simp only [Action.apply, hwa]; exact h
      · -- Away from head position `p`: use `fUniqHead` + `fFrame`
        have hnotHead : ¬ M.V w (atHead i.val p) := by
          have h1 := hUniqHead _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
          rw [kripkeModels_bigAnd] at h1
          have hmem : Formula.imp (Formula.atom (atHead i.val (cfg.workTapePos i + S).toNat))
              (Formula.neg (Formula.atom (atHead i.val p))) ∈
              (List.range (2 * S + 1)).flatMap fun p0 =>
                ((List.range (2 * S + 1)).filter fun p' => decide (p' ≠ p0)).map fun p' =>
                  Formula.imp (Formula.atom (atHead i.val p0))
                    (Formula.neg (Formula.atom (atHead i.val p'))) := by
            refine List.mem_flatMap.mpr ⟨(cfg.workTapePos i + S).toNat,
              List.mem_range.mpr (by omega), List.mem_map.mpr ⟨p, ?_, rfl⟩⟩
            exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hpeq⟩
          exact h1 _ hmem (henc.head i)
        have h1 := hFrame _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        rw [kripkeModels_bigAnd] at h1
        let curS := symCode (cfg.workTapes i ((p : ℤ) - S))
        have hsMem : curS ∈ ([0, 1, 2] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          have := symCode_lt (cfg.workTapes i ((p : ℤ) - S)); omega
        have h2 := h1 _ (List.mem_map.mpr ⟨curS, hsMem, rfl⟩)
        rw [kripkeModels_bigAnd] at h2
        have h3 := h2 _ (List.mem_map.mpr ⟨p, List.mem_range.mpr (by omega), rfl⟩)
        have hcell' := h3 (kripkeModels_and.mpr ⟨hnotHead, henc.cell i p hp⟩) w' hR
        have hz : ((p : ℤ) - S) ≠ cfg.workTapePos i := by intro heq; apply hpeq; omega
        simp only [Action.apply]
        cases hwa : ((atm.action q cfg.inputSymbol cfg.workTapeSymbols b).workTapes i).1 with
        | none => exact hcell'
        | some newSym => simp only [Function.update_of_ne hz]; exact hcell'
  -- Helper: halted encoded world must have output `[true]`
  have hHaltOut : ∀ (w : W) (cfg : Cfg k Bool State x),
      cfg.state = none → EncodesCfg e M S w cfg → cfg.output = [true] := by
    intro w cfg hnone henc
    have hI := hInvAt w
    unfold atmInvF at hI
    simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hI
    rcases hI.1 with ⟨hH1, hH0, hH2⟩
    have hst := henc.st; rw [hnone, stateCode] at hst
    have h1 : M.V w (atOut 1) := hH1 hst
    have hnot0 : ¬ M.V w (atOut 0) := fun h0 => hH0 h0 h1
    have hnot2 : ¬ M.V w (atOut 2) := fun h2 => hH2 h2 h1
    have ho := henc.out
    unfold outCode at ho
    split_ifs at ho with h0 h1'
    · exact absurd ho hnot0
    · exact h1'
    · exact absurd ho hnot2
  -- Main induction on `m`
  have hInd : ∀ (m : ℕ) (coins : List Bool) (w : W),
      let cfg := atm.toPTM.stepCoins coins (atm.toPTM.toNTM.initCfg x)
      EncodesCfg e M S w cfg →
      (∀ cs : List Bool, cs.length = m → (atm.toPTM.stepCoins cs cfg).state = none) →
      atm.AcceptsWithin m cfg := by
    intro m
    induction m with
    | zero =>
      intro coins w cfg henc hhalt
      have hnone : cfg.state = none := hhalt [] rfl
      exact ⟨hnone, hHaltOut w cfg hnone henc⟩
    | succ m ih =>
      intro coins w cfg henc hhalt
      cases hst : cfg.state with
      | none => exact (atm.acceptsWithin_of_halted hst).mpr (hHaltOut w cfg hst henc)
      | some q =>
        have hI := hInvAt w
        unfold atmInvF bigAndFin at hI
        simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hI
        have hBr := hI.2.2.2.2.2.1
        have hBq := hBr _ (List.mem_map.mpr ⟨e q, List.mem_finRange (e q), rfl⟩)
        have hstV := henc.st; rw [hst, stateCode] at hstV
        have hnext : ∀ b, atm.next b cfg =
            atm.toPTM.stepCoins (coins ++ [b]) (atm.toPTM.toNTM.initCfg x) := fun b => by
          rw [MultiTapePTM.stepCoins_append, MultiTapePTM.stepCoins_cons,
            MultiTapePTM.stepCoins_nil]; rfl
        have hhalt' : ∀ b cs, cs.length = m →
            (atm.toPTM.stepCoins cs (atm.next b cfg)).state = none := fun b cs hlen => by
          have := hhalt (b :: cs) (by simp [hlen])
          rwa [MultiTapePTM.stepCoins_cons] at this
        cases huniv : atm.universal q with
        | true =>
          rw [atm.acceptsWithin_succ_of_universal hst huniv]
          simp only [Equiv.symm_apply_apply, huniv, ↓reduceIte] at hBq
          have hpair := kripkeModels_and.mp (hBq hstV)
          intro b
          have hdia : KripkeModels M w (Formula.hatK 0 (tagLit b)) := by
            cases b with | false => exact hpair.1 | true => exact hpair.2
          obtain ⟨w', hR, htag⟩ := kripkeModels_hatK.mp hdia
          have henc' := hStep coins w w' q b hst henc hR htag
          rw [hnext b] at henc' ⊢
          exact ih (coins ++ [b]) w' henc'
            (fun cs hlen => by rw [← hnext b]; exact hhalt' b cs hlen)
        | false =>
          rw [atm.acceptsWithin_succ_of_existential hst huniv]
          simp only [Equiv.symm_apply_apply, huniv, Bool.false_eq_true, ↓reduceIte] at hBq
          have hor := kripkeModels_or.mp (hBq hstV)
          rcases hor with hF | hT
          · obtain ⟨w', hR, htag⟩ := kripkeModels_hatK.mp hF
            have henc' := hStep coins w w' q false hst henc hR htag
            refine ⟨false, ?_⟩
            rw [hnext false] at henc' ⊢
            exact ih (coins ++ [false]) w' henc'
              (fun cs hlen => by rw [← hnext false]; exact hhalt' false cs hlen)
          · obtain ⟨w', hR, htag⟩ := kripkeModels_hatK.mp hT
            have henc' := hStep coins w w' q true hst henc hR htag
            refine ⟨true, ?_⟩
            rw [hnext true] at henc' ⊢
            exact ih (coins ++ [true]) w' henc'
              (fun cs hlen => by rw [← hnext true]; exact hhalt' true cs hlen)
  -- Initial configuration is encoded at `w0`
  have henc0 : EncodesCfg e M S w0 (atm.toPTM.toNTM.initCfg x) := by
    unfold atmInitF bigAndFin at hinit
    simp only [kripkeModels_bigAnd, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hinit
    rcases hinit with ⟨h0St, h0In, h0Out, h0Head, h0Cell⟩
    refine ⟨h0St, h0In, h0Out, ?_, ?_⟩
    · intro i
      have := h0Head _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      simpa [KripkeModels_atom] using this
    · intro i p hp
      have h1 := h0Cell _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      rw [kripkeModels_bigAnd] at h1
      have := h1 _ (List.mem_map.mpr ⟨p, List.mem_range.mpr (by omega), rfl⟩)
      simpa [KripkeModels_atom, symCode] using this
  exact ⟨t, hInd t [] w0 henc0 (fun cs hlen => atm.state_stepCoins_eq_none htm hlen)⟩


end APSPACEReduction

/-! ### Public equation API -/

section SatKU1HardAPI

theorem cantor2_def (a b : ℕ) : cantor2 a b = (a + b) * (a + b + 1) + 2 * a := rfl
theorem inSymCode_def (x : List Bool) (j : ℕ) :
    inSymCode x j =
      if j = 0 then 0
      else if j ≤ x.length then if x.getD (j - 1) false then 2 else 1
      else 0 := rfl
theorem moveWorkVal_def (S p : ℕ) (m : SignType) :
    moveWorkVal S p m = match m with
      | .neg => if p = 0 then 0 else p - 1
      | .zero => p
      | .pos => if p < 2 * S then p + 1 else 2 * S := rfl
theorem bigAndFin_def {n : ℕ} (f : Fin n → Formula) :
    bigAndFin f = Formula.bigAnd ((List.finRange n).map f) := rfl

end SatKU1HardAPI

end Papers.arxiv_2504_01733
