module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.BinaryNTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Fin

/-!
# Binary Block Compiler for General-Alphabet Nondeterministic Turing Machines

This module compiles any general-alphabet right-infinite single-tape nondeterministic Turing
machine (`BigNTM`) into a binary-alphabet machine (`BinNTM`) via fixed-width one-hot block
encoding (`BigNTM.toBinNTM`), preserving immortality and infinite runs with quadratic input
expansion, constant step overhead per simulated transition, and polynomial-time run extraction.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM Cslib.Complexity

section BinaryCompiler

variable (B : BigNTM)

/-- Fixed one-hot block width `b = |Sym| + 1 ≥ 2`. -/
@[expose] def BigNTM.blockWidth : ℕ := Fintype.card B.Sym + 1

private theorem blockWidth_ge_two : 2 ≤ B.blockWidth := by
  dsimp only [BigNTM.blockWidth]
  have hpos : 0 < Fintype.card B.Sym := Fintype.card_pos_iff.mpr ⟨B.blank⟩
  omega

/-- One-hot bit `i` of `a : B.Sym` in width `B.blockWidth`. -/
private noncomputable def encSymBit (a : B.Sym) (i : Fin B.blockWidth) : Bool :=
  decide (i.val = (Fintype.equivFin B.Sym a).val)

/-- State space of the binary-alphabet machine simulating `B`. -/
private inductive BinSimState where
  | expInit
  | expShift (bit : Bool) (rem : Fin (B.blockWidth + 2))
  | expCarry (bit : Bool) (rem : Fin (B.blockWidth + 2)) (carry : Bool)
  | expShiftRew (bit : Bool) (rem : Fin (B.blockWidth + 2))
  | expPreWrite1 (bit : Bool)
  | expPreWrite2 (bit : Bool)
  | expWriteLeft (bit : Bool) (off : Fin B.blockWidth)
  | expGoRight (rem : Fin (B.blockWidth + 1))
  | expCheck
  | expDoneStep
  | expDoneRew
  | execRead (q : B.Q) (off : Fin B.blockWidth) (found : Option B.Sym)
  | execReadRew (q : B.Q) (rem : Fin (B.blockWidth + 1)) (a : B.Sym)
  | execBounce (q : B.Q) (a : B.Sym)
  | execApply (q : B.Q) (a : B.Sym)
  | execWrite (off : Fin B.blockWidth) (q' : B.Q) (a' : B.Sym) (mv : OneMove)
  | execMoveStay (rem : Fin (B.blockWidth + 1)) (q' : B.Q)
  | execMoveLeft (rem : Fin (B.blockWidth + 2)) (q' : B.Q)
  | execCheckLeft (q' : B.Q)
  | execStepLeftBlock (rem : Fin B.blockWidth) (q' : B.Q)
  | qAcc
  | qRej
  deriving DecidableEq

private noncomputable instance : Fintype (BinSimState B) := by
  let b := B.blockWidth
  let A1 := (Unit ⊕ Bool × Fin (b + 2)) ⊕ (Bool × Fin (b + 2) × Bool ⊕ Bool × Fin (b + 2))
  let A2 := (Bool ⊕ Bool) ⊕ (Bool × Fin b ⊕ Fin (b + 1))
  let A3 := (Unit ⊕ Unit) ⊕ (Unit ⊕ (Unit ⊕ Unit))
  let B1 := (B.Q × Fin b × Option B.Sym ⊕ B.Q × Fin (b + 1) × B.Sym) ⊕ (B.Q × B.Sym ⊕ B.Q × B.Sym)
  let B2 := (Fin b × B.Q × B.Sym × OneMove ⊕ Fin (b + 1) × B.Q) ⊕
    (Fin (b + 2) × B.Q ⊕ (B.Q ⊕ Fin b × B.Q))
  let e : BinSimState B ≃ ((A1 ⊕ A2) ⊕ A3) ⊕ (B1 ⊕ B2) :=
    { toFun
        | .expInit => .inl (.inl (.inl (.inl (.inl ()))))
        | .expShift x y => .inl (.inl (.inl (.inl (.inr (x, y)))))
        | .expCarry x y z => .inl (.inl (.inl (.inr (.inl (x, y, z)))))
        | .expShiftRew x y => .inl (.inl (.inl (.inr (.inr (x, y)))))
        | .expPreWrite1 x => .inl (.inl (.inr (.inl (.inl x))))
        | .expPreWrite2 x => .inl (.inl (.inr (.inl (.inr x))))
        | .expWriteLeft x y => .inl (.inl (.inr (.inr (.inl (x, y)))))
        | .expGoRight x => .inl (.inl (.inr (.inr (.inr x))))
        | .expCheck => .inl (.inr (.inl (.inl ())))
        | .expDoneStep => .inl (.inr (.inl (.inr ())))
        | .expDoneRew => .inl (.inr (.inr (.inl ())))
        | .qAcc => .inl (.inr (.inr (.inr (.inl ()))))
        | .qRej => .inl (.inr (.inr (.inr (.inr ()))))
        | .execRead x y z => .inr (.inl (.inl (.inl (x, y, z))))
        | .execReadRew x y z => .inr (.inl (.inl (.inr (x, y, z))))
        | .execBounce x y => .inr (.inl (.inr (.inl (x, y))))
        | .execApply x y => .inr (.inl (.inr (.inr (x, y))))
        | .execWrite w x y z => .inr (.inr (.inl (.inl (w, x, y, z))))
        | .execMoveStay x y => .inr (.inr (.inl (.inr (x, y))))
        | .execMoveLeft x y => .inr (.inr (.inr (.inl (x, y))))
        | .execCheckLeft x => .inr (.inr (.inr (.inr (.inl x))))
        | .execStepLeftBlock x y => .inr (.inr (.inr (.inr (.inr (x, y)))))
      invFun
        | .inl (.inl (.inl (.inl (.inl ())))) => .expInit
        | .inl (.inl (.inl (.inl (.inr (x, y))))) => .expShift x y
        | .inl (.inl (.inl (.inr (.inl (x, y, z))))) => .expCarry x y z
        | .inl (.inl (.inl (.inr (.inr (x, y))))) => .expShiftRew x y
        | .inl (.inl (.inr (.inl (.inl x)))) => .expPreWrite1 x
        | .inl (.inl (.inr (.inl (.inr x)))) => .expPreWrite2 x
        | .inl (.inl (.inr (.inr (.inl (x, y))))) => .expWriteLeft x y
        | .inl (.inl (.inr (.inr (.inr x)))) => .expGoRight x
        | .inl (.inr (.inl (.inl ()))) => .expCheck
        | .inl (.inr (.inl (.inr ()))) => .expDoneStep
        | .inl (.inr (.inr (.inl ()))) => .expDoneRew
        | .inl (.inr (.inr (.inr (.inl ())))) => .qAcc
        | .inl (.inr (.inr (.inr (.inr ())))) => .qRej
        | .inr (.inl (.inl (.inl (x, y, z)))) => .execRead x y z
        | .inr (.inl (.inl (.inr (x, y, z)))) => .execReadRew x y z
        | .inr (.inl (.inr (.inl (x, y)))) => .execBounce x y
        | .inr (.inl (.inr (.inr (x, y)))) => .execApply x y
        | .inr (.inr (.inl (.inl (w, x, y, z)))) => .execWrite w x y z
        | .inr (.inr (.inl (.inr (x, y)))) => .execMoveStay x y
        | .inr (.inr (.inr (.inl (x, y)))) => .execMoveLeft x y
        | .inr (.inr (.inr (.inr (.inl x)))) => .execCheckLeft x
        | .inr (.inr (.inr (.inr (.inr (x, y))))) => .execStepLeftBlock x y
      left_inv s := by cases s <;> rfl
      right_inv x := by
        rcases x with
          ((((⟨⟩ | ⟨a, b⟩) | (⟨a, b, c⟩ | ⟨a, b⟩)) | ((a | a) | (⟨a, b⟩ | a))) |
            ((⟨⟩ | ⟨⟩) | (⟨⟩ | (⟨⟩ | ⟨⟩)))) |
          (((⟨a, b, c⟩ | ⟨a, b, c⟩) | (⟨a, b⟩ | ⟨a, b⟩)) |
            ((⟨a, b, c, d⟩ | ⟨a, b⟩) | (⟨a, b⟩ | (a | ⟨a, b⟩)))) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Transition relation of `B.toBinNTM`. -/
private noncomputable def binSimTrans :
    BinSimState B → Option Bool → List (BinSimState B × Option Bool × NTMDir)
  | .expInit, none =>
      [(.execRead B.q0 ⟨0, by have := blockWidth_ge_two B; omega⟩ none, none, .R)]
  | .expInit, some bit => [(.expShift bit ⟨B.blockWidth + 1, by omega⟩, none, .R)]
  | .expShift bit rem, a =>
      if h : rem.val = 0 then [(.expPreWrite1 bit, a, .L)]
      else match a with
        | none => [(.expShift bit ⟨rem.val - 1, by omega⟩, none, .R)]
        | some c => [(.expCarry bit ⟨rem.val - 1, by omega⟩ c, none, .R)]
  | .expCarry bit rem carry, none => [(.expShiftRew bit rem, some carry, .L)]
  | .expCarry bit rem carry, some old => [(.expCarry bit rem old, some carry, .R)]
  | .expShiftRew bit rem, some a => [(.expShiftRew bit rem, some a, .L)]
  | .expShiftRew bit rem, none => [(.expShift bit rem, none, .R)]
  | .expPreWrite1 bit, a => [(.expPreWrite2 bit, a, .L)]
  | .expPreWrite2 bit, _ =>
      let j : Fin B.blockWidth := ⟨B.blockWidth - 1, by have := blockWidth_ge_two B; omega⟩
      [(.expWriteLeft bit ⟨B.blockWidth - 2, by have := blockWidth_ge_two B; omega⟩,
        some (encSymBit B (B.ofBool bit) j), .L)]
  | .expWriteLeft bit off, _ =>
      let wBit := encSymBit B (B.ofBool bit) off
      if h : off.val = 0 then
        [(.expGoRight ⟨B.blockWidth - 1, by have := blockWidth_ge_two B; omega⟩, some wBit, .R)]
      else [(.expWriteLeft bit ⟨off.val - 1, by omega⟩, some wBit, .L)]
  | .expGoRight rem, a =>
      if h : rem.val = 0 then [(.expCheck, a, .R)]
      else [(.expGoRight ⟨rem.val - 1, by omega⟩, a, .R)]
  | .expCheck, none => [(.expDoneStep, none, .L)]
  | .expCheck, some bit =>
      [(.expShift bit ⟨B.blockWidth - 1, by have := blockWidth_ge_two B; omega⟩, none, .R)]
  | .expDoneStep, a => [(.expDoneRew, a, .L)]
  | .expDoneRew, some a => [(.expDoneRew, some a, .L)]
  | .expDoneRew, none =>
      [(.execRead B.q0 ⟨0, by have := blockWidth_ge_two B; omega⟩ none, none, .R)]
  | .execRead q off _, none =>
      if h : off.val = 0 then [(.execBounce q B.blank, none, .R)]
      else [(.execReadRew q ⟨off.val - 1, by omega⟩ B.blank, none, .L)]
  | .execRead q off found, some bit =>
      let found' : Option B.Sym :=
        if bit then
          if h : off.val < Fintype.card B.Sym then some ((Fintype.equivFin B.Sym).symm ⟨off.val, h⟩)
          else found
        else found
      if h : off.val + 1 < B.blockWidth then [(.execRead q ⟨off.val + 1, h⟩ found', some bit, .R)]
      else if h2 : B.blockWidth - 2 = 0 then [(.execApply q (found'.getD B.blank), some bit, .L)]
      else [(.execReadRew q ⟨B.blockWidth - 3, by have := blockWidth_ge_two B; omega⟩
        (found'.getD B.blank), some bit, .L)]
  | .execBounce q a, s => [(.execApply q a, s, .L)]
  | .execReadRew q rem a, s =>
      if h : rem.val = 0 then [(.execApply q a, s, .L)]
      else [(.execReadRew q ⟨rem.val - 1, by omega⟩ a, s, .L)]
  | .execApply q a, _ =>
      (B.trans q a).map fun (q', a', mv) =>
        (.execWrite ⟨1, by have := blockWidth_ge_two B; omega⟩ q' a' mv,
          some (encSymBit B a' ⟨0, by have := blockWidth_ge_two B; omega⟩), .R)
  | .execWrite off q' a' mv, _ =>
      let wBit := encSymBit B a' off
      if h : off.val + 1 < B.blockWidth then [(.execWrite ⟨off.val + 1, h⟩ q' a' mv, some wBit, .R)]
      else match mv with
        | .right => [(.execRead q' ⟨0, by have := blockWidth_ge_two B; omega⟩ none, some wBit, .R)]
        | .stay => [(.execMoveStay ⟨B.blockWidth - 1, by have := blockWidth_ge_two B; omega⟩ q',
            some wBit, .R)]
        | .left => [(.execMoveLeft ⟨B.blockWidth, by omega⟩ q', some wBit, .R)]
  | .execMoveStay rem q', s =>
      if h : rem.val = 0 then
        [(.execRead q' ⟨0, by have := blockWidth_ge_two B; omega⟩ none, s, .L)]
      else [(.execMoveStay ⟨rem.val - 1, by omega⟩ q', s, .L)]
  | .execMoveLeft rem q', s =>
      if h : rem.val = 0 then [(.execCheckLeft q', s, .L)]
      else [(.execMoveLeft ⟨rem.val - 1, by omega⟩ q', s, .L)]
  | .execCheckLeft q', none =>
      [(.execRead q' ⟨0, by have := blockWidth_ge_two B; omega⟩ none, none, .R)]
  | .execCheckLeft q', some bit =>
      if h : B.blockWidth - 2 = 0 then
        [(.execRead q' ⟨0, by have := blockWidth_ge_two B; omega⟩ none, some bit, .L)]
      else [(.execStepLeftBlock ⟨B.blockWidth - 3, by have := blockWidth_ge_two B; omega⟩ q',
        some bit, .L)]
  | .execStepLeftBlock rem q', s =>
      if h : rem.val = 0 then
        [(.execRead q' ⟨0, by have := blockWidth_ge_two B; omega⟩ none, s, .L)]
      else [(.execStepLeftBlock ⟨rem.val - 1, by omega⟩ q', s, .L)]
  | .qAcc, _ => []
  | .qRej, _ => []

/-- Compile any general-alphabet `BigNTM` into a binary-alphabet `BinNTM`. -/
noncomputable def BigNTM.toBinNTM : BinNTM where
  Q := BinSimState B
  q0 := .expInit
  qAcc := .qAcc
  qRej := .qRej
  hAccNeRej := by simp
  trans := binSimTrans B

/-- Extract the underlying `BigNTM` transitions from a binary run of `B.toBinNTM` by keeping each
`execApply → execWrite` transition. -/
private noncomputable def extractBigTrans (tr : B.toBinNTM.Trans) : Option B.Trans :=
  match tr with
  | (.execApply q a, _, .execWrite _ q' a' mv, _, _) => some (q, a, q', a', mv)
  | _ => none

/-- Extract the simulated `BigNTM` run from a binary run of `B.toBinNTM`. -/
noncomputable def BigNTM.extractBigRun (deltas : List B.toBinNTM.Trans) : List B.Trans :=
  deltas.filterMap (extractBigTrans B)

/-- Block-encoded binary tape representing a `BigNTM` tape `tp` with active prefix `[0, R)`. -/
private noncomputable def blockTape (tp : ℕ → B.Sym) (R : ℕ) (i : ℕ) : Option Bool :=
  if i = 0 then none
  else
    let k := i - 1
    if k / B.blockWidth < R then
      some (encSymBit B (tp (k / B.blockWidth))
        ⟨k % B.blockWidth, Nat.mod_lt k (by have := blockWidth_ge_two B; omega)⟩)
    else none

/-- Expansion-phase tape: cell `0` is `none`, cells `1 .. k * b` hold blocks for `doneBits`,
cells `1 + k * b .. 1 + k * b + gap - 1` are `none`, cells `1 + k * b + gap ..` hold `tailBits`,
and everything past `tailBits` is `none`. -/
private noncomputable def expTape (doneBits tailBits : List Bool) (gap : ℕ) (i : ℕ) : Option Bool :=
  if i = 0 then none
  else
    let k := i - 1
    let doneLen := doneBits.length * B.blockWidth
    if k < doneLen then
      let j := k / B.blockWidth
      let o := k % B.blockWidth
      some (encSymBit B (B.ofBool (doneBits.getD j false))
        ⟨o, Nat.mod_lt k (by have := blockWidth_ge_two B; omega)⟩)
    else if k < doneLen + gap then none
    else tailBits[k - (doneLen + gap)]?

private theorem expTape_nil_eq_blockTape (x : List Bool) (gap : ℕ) :
    expTape B x [] gap = blockTape B (B.initTape x) x.length := by
  funext i
  dsimp only [expTape, blockTape]
  by_cases hi : i = 0
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hb : 0 < B.blockWidth := by have := blockWidth_ge_two B; omega
    by_cases hlt : i - 1 < x.length * B.blockWidth
    · have hdiv : (i - 1) / B.blockWidth < x.length := (Nat.div_lt_iff_lt_mul hb).mpr hlt
      simp only [hlt, hdiv, ↓reduceIte, BigNTM.initTape_of_lt _ _ hdiv, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hdiv, Option.getD_some]
    · have hndiv : ¬ (i - 1) / B.blockWidth < x.length := fun h =>
        hlt ((Nat.div_lt_iff_lt_mul hb).mp h)
      simp only [hlt, hndiv, ↓reduceIte]
      split_ifs <;> rfl

private theorem expTape_at_gap (doneBits tailBits : List Bool) (gap : ℕ) :
    expTape B doneBits tailBits gap (1 + doneBits.length * B.blockWidth + gap) = tailBits[0]? := by
  dsimp only [expTape]
  simp only [show 1 + doneBits.length * B.blockWidth + gap ≠ 0 by omega,
    show 1 + doneBits.length * B.blockWidth + gap - 1 = doneBits.length * B.blockWidth + gap by
      omega,
    show ¬ doneBits.length * B.blockWidth + gap < doneBits.length * B.blockWidth by omega,
    lt_self_iff_false, ↓reduceIte, Nat.sub_self]

private theorem binNTM_det_step {M : BinNTM} {c : NTMCfg M} {q' : M.Q} {a' : Option Bool}
    {d : NTMDir} (hdet : M.trans c.state (c.tape c.head) = [(q', a', d)]) :
    (∀ tr rest, M.ValidRunFrom c (tr :: rest) ↔
      tr = (c.state, c.tape c.head, q', a', d) ∧ M.ValidRunFrom (M.stepCfg c q' a' d) rest) ∧
    M.ValidRunFrom c [(c.state, c.tape c.head, q', a', d)] := by
  constructor
  · intro tr rest
    rcases tr with ⟨q0, a0, q1, a1, d1⟩
    rw [BinNTM.validRunFrom_cons_iff]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl, hmem, hrest⟩
      rw [hdet, List.mem_singleton] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hrest⟩
    · rintro ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hrest⟩
      exact ⟨rfl, rfl, by rw [hdet]; simp, hrest⟩
  · rw [BinNTM.validRunFrom_cons_iff]; simp [hdet]

/-- A deterministic non-`execApply` transition sequence `p` of length `≤ n` from `c₁` to `c₂` such
that every valid run `l` from `c₁` is either a proper prefix of `p` or starts with `p`. -/
private def DetSeg (c₁ c₂ : NTMCfg B.toBinNTM) (n : ℕ) : Prop :=
  ∃ p : List B.toBinNTM.Trans,
    p.length ≤ n ∧ B.extractBigRun p = [] ∧
    B.toBinNTM.execCfg c₁ p = c₂ ∧ B.toBinNTM.ValidRunFrom c₁ p ∧
    ∀ l, B.toBinNTM.ValidRunFrom c₁ l →
      (l.length < p.length ∧ l <+: p) ∨
      (∃ l₂, l = p ++ l₂ ∧ B.toBinNTM.ValidRunFrom c₂ l₂)

private theorem extractBigRun_eq_nil_of_prefix {l p : List B.toBinNTM.Trans}
    (hpref : l <+: p) (hnil : B.extractBigRun p = []) : B.extractBigRun l = [] := by
  obtain ⟨r, rfl⟩ := hpref
  simp only [BigNTM.extractBigRun, List.filterMap_append, List.append_eq_nil_iff] at hnil
  exact hnil.1

private theorem detSeg_refl (c : NTMCfg B.toBinNTM) : DetSeg B c c 0 :=
  ⟨[], le_rfl, rfl, rfl, trivial, fun l hl => Or.inr ⟨l, rfl, hl⟩⟩

private theorem detSeg_mono {c₁ c₂ : NTMCfg B.toBinNTM} {n₁ n₂ : ℕ}
    (h : DetSeg B c₁ c₂ n₁) (hle : n₁ ≤ n₂) : DetSeg B c₁ c₂ n₂ := by
  obtain ⟨p, hlen, hrest⟩ := h; exact ⟨p, hlen.trans hle, hrest⟩

private theorem detSeg_step {c c' : NTMCfg B.toBinNTM}
    (h : match B.toBinNTM.trans c.state (c.tape c.head) with
      | [(q', a', d)] =>
        B.toBinNTM.stepCfg c q' a' d = c' ∧
        extractBigTrans B (c.state, c.tape c.head, q', a', d) = none
      | _ => False) :
    DetSeg B c c' 1 := by
  cases htr : B.toBinNTM.trans c.state (c.tape c.head) with
  | nil => rw [htr] at h; exact h.elim
  | cons x xs =>
    cases xs with
    | cons _ _ => rw [htr] at h; exact h.elim
    | nil =>
      rcases x with ⟨q', a', d⟩
      rw [htr] at h
      obtain ⟨hstep, hno⟩ := h
      let tr : B.toBinNTM.Trans := (c.state, c.tape c.head, q', a', d)
      refine ⟨[tr], le_rfl, by simp [BigNTM.extractBigRun, tr, hno], hstep,
        (binNTM_det_step htr).2, fun l hl => ?_⟩
      cases l with
      | nil => exact Or.inl ⟨Nat.zero_lt_one, List.nil_prefix⟩
      | cons t l' =>
        have hs := ((binNTM_det_step htr).1 t l').mp hl
        exact Or.inr ⟨l', by simp [tr, hs.1], by rw [← hstep]; exact hs.2⟩

private theorem detSeg_trans {c₁ c₂ c₃ : NTMCfg B.toBinNTM} {n₁ n₂ : ℕ}
    (h1 : DetSeg B c₁ c₂ n₁) (h2 : DetSeg B c₂ c₃ n₂) :
    DetSeg B c₁ c₃ (n₁ + n₂) := by
  obtain ⟨p₁, hl₁, he₁, hx₁, hv₁, hf₁⟩ := h1
  obtain ⟨p₂, hl₂, he₂, hx₂, hv₂, hf₂⟩ := h2
  have he12 : B.extractBigRun (p₁ ++ p₂) = [] := by
    simp only [BigNTM.extractBigRun, List.filterMap_append]
    change B.extractBigRun p₁ ++ B.extractBigRun p₂ = []
    rw [he₁, he₂]; rfl
  refine ⟨p₁ ++ p₂, by simp; omega, he12,
    by rw [BinNTM.execCfg_append, hx₁, hx₂],
    BinNTM.validRunFrom_append.mpr ⟨hv₁, by rw [hx₁]; exact hv₂⟩, fun l hl => ?_⟩
  rcases hf₁ l hl with ⟨hlt, hpref⟩ | ⟨l₂, rfl, hl₂Val⟩
  · exact Or.inl ⟨by simp; omega, hpref.trans (List.prefix_append p₁ p₂)⟩
  · rcases hf₂ l₂ hl₂Val with ⟨hlt2, hpref2⟩ | ⟨l₃, rfl, hl₃Val⟩
    · obtain ⟨r, hr⟩ := hpref2
      exact Or.inl ⟨by simp; omega, ⟨r, by rw [← hr, List.append_assoc]⟩⟩
    · exact Or.inr ⟨l₃, by simp [List.append_assoc], hl₃Val⟩

private theorem detSeg_loop (f : ℕ → NTMCfg B.toBinNTM) (m stepBound : ℕ)
    (h : ∀ j < m, DetSeg B (f j) (f (j + 1)) stepBound) :
    DetSeg B (f 0) (f m) (m * stepBound) := by
  induction m with
  | zero => simpa using detSeg_refl B (f 0)
  | succ m ih =>
    simpa [Nat.succ_mul] using detSeg_trans B (ih fun j hj => h j (by omega))
      (h m (Nat.lt_succ_self m))

private theorem ntmCfg_eq {M : BinNTM} {t1 t2 : ℕ → Option Bool} {h1 h2 : ℕ} {s1 s2 : M.Q}
    (ht : t1 = t2) (hh : h1 = h2) (hs : s1 = s2) :
    (⟨t1, h1, s1⟩ : NTMCfg M) = ⟨t2, h2, s2⟩ := by
  subst ht; subst hh; subst hs; rfl

private theorem fun_update_self {tp : ℕ → Option Bool} {k : ℕ} :
    (fun i => if i = k then tp k else tp i) = tp := by
  funext i; split_ifs with hi <;> [subst hi; skip] <;> rfl

/-- Single shift-right deterministic segment during expansion. -/
private theorem expShift_one_step (doneBits tailBits : List Bool) (gap : ℕ) (bit : Bool)
    (rem : ℕ) (hrem : rem + 1 < B.blockWidth + 2) :
    DetSeg B
      ⟨expTape B doneBits tailBits gap, 1 + doneBits.length * B.blockWidth + gap,
        .expShift bit ⟨rem + 1, hrem⟩⟩
      ⟨expTape B doneBits tailBits (gap + 1), 1 + doneBits.length * B.blockWidth + (gap + 1),
        .expShift bit ⟨rem, by omega⟩⟩ (2 * tailBits.length + 2) := by
  set dLen := doneBits.length * B.blockWidth with hdLen
  set pos := 1 + dLen + gap
  cases tailBits with
  | nil =>
    refine detSeg_mono B (detSeg_step B ?_) (by omega)
    have hr : expTape B doneBits [] gap pos = none := expTape_at_gap B doneBits [] gap
    simp only [hr, BigNTM.toBinNTM, binSimTrans, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceDIte, Nat.add_sub_cancel]
    refine ⟨BinNTM.stepCfg_R_eq_mk ?_ (by omega) rfl, rfl⟩
    funext i; by_cases hi : i = pos
    · subst hi; simp only [↓reduceIte, expTape, ← hdLen, pos,
        show 1 + dLen + gap ≠ 0 by omega, show 1 + dLen + gap - 1 = dLen + gap by omega,
        show ¬ dLen + gap < dLen by omega, show dLen + gap < dLen + (gap + 1) by omega]
    · simp only [hi, ↓reduceIte, expTape, ← hdLen, pos]; split_ifs <;> rfl
  | cons b0 rest =>
    let carryTape (j i : ℕ) : Option Bool :=
      if i = pos then none
      else if pos < i ∧ i ≤ pos + j then (b0 :: rest)[i - (pos + 1)]?
      else expTape B doneBits (b0 :: rest) gap i
    have h0 : DetSeg B
        ⟨expTape B doneBits (b0 :: rest) gap, pos, .expShift bit ⟨rem + 1, hrem⟩⟩
        ⟨carryTape 0, pos + 1, .expCarry bit ⟨rem, by omega⟩ b0⟩ 1 := by
      apply detSeg_step B
      have hr : expTape B doneBits (b0 :: rest) gap pos = some b0 :=
        expTape_at_gap B doneBits (b0 :: rest) gap
      simp only [hr, BigNTM.toBinNTM, binSimTrans, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte, Nat.add_sub_cancel]
      refine ⟨BinNTM.stepCfg_R_eq_mk ?_ rfl rfl, rfl⟩
      funext i; dsimp only [carryTape]; split_ifs <;> first | rfl | omega
    have hcarry : DetSeg B
        ⟨carryTape 0, pos + 1, .expCarry bit ⟨rem, by omega⟩ b0⟩
        ⟨carryTape rest.length, pos + 1 + rest.length,
          .expCarry bit ⟨rem, by omega⟩ ((b0 :: rest).getD rest.length false)⟩ rest.length := by
      simpa using detSeg_loop B
        (fun j => ⟨carryTape j, pos + 1 + j,
          .expCarry bit ⟨rem, by omega⟩ ((b0 :: rest).getD j false)⟩) rest.length 1
        (fun j hj => by
          apply detSeg_step B
          let nextBit := rest[j]'hj
          have hr : carryTape j (pos + 1 + j) = some nextBit := by
            dsimp only [carryTape, expTape]
            simp only [← hdLen, show pos + 1 + j ≠ pos by omega,
              show ¬ (pos < pos + 1 + j ∧ pos + 1 + j ≤ pos + j) by omega, ↓reduceIte,
              show pos + 1 + j ≠ 0 by omega, show ¬ pos + 1 + j - 1 < dLen by omega,
              show ¬ pos + 1 + j - 1 < dLen + gap by omega,
              show pos + 1 + j - 1 - (dLen + gap) = j + 1 by omega]; simp [nextBit]
          simp only [hr, BigNTM.toBinNTM, binSimTrans]
          refine ⟨BinNTM.stepCfg_R_eq_mk ?_ (by omega)
            (by congr 1; simp [nextBit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]),
            rfl⟩
          funext i; dsimp only [carryTape]
          by_cases hi : i = pos + 1 + j
          · subst hi; simp only [↓reduceIte, show pos + 1 + j ≠ pos by omega,
              show pos < pos + 1 + j by omega, show pos + 1 + j ≤ pos + (j + 1) by omega,
              and_self, show pos + 1 + j - (pos + 1) = j by omega, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (show j < (b0 :: rest).length by simp; omega),
              Option.getD_some]
          · by_cases hp : i = pos
            · subst hp; simp [show pos ≠ pos + 1 + j by omega]
            · by_cases hr2 : pos < i ∧ i ≤ pos + j
              · simp [hi, hp, hr2, show i ≤ pos + (j + 1) by omega]
              · simp [hi, hp, hr2, show ¬ (pos < i ∧ i ≤ pos + (j + 1)) by omega])
    let tpFinal := expTape B doneBits (b0 :: rest) (gap + 1)
    let lastBit := (b0 :: rest).getD rest.length false
    have hturn : DetSeg B
        ⟨carryTape rest.length, pos + 1 + rest.length, .expCarry bit ⟨rem, by omega⟩ lastBit⟩
        ⟨tpFinal, pos + rest.length, .expShiftRew bit ⟨rem, by omega⟩⟩ 1 := by
      apply detSeg_step B
      have hr : carryTape rest.length (pos + 1 + rest.length) = none := by
        dsimp only [carryTape, expTape]
        simp only [← hdLen, show pos + 1 + rest.length ≠ pos by omega,
          show ¬ (pos < pos + 1 + rest.length ∧ pos + 1 + rest.length ≤ pos + rest.length) by
            omega, ↓reduceIte, show pos + 1 + rest.length ≠ 0 by omega,
          show ¬ pos + 1 + rest.length - 1 < dLen by omega,
          show ¬ pos + 1 + rest.length - 1 < dLen + gap by omega,
          show pos + 1 + rest.length - 1 - (dLen + gap) = rest.length + 1 by omega]
        exact List.getElem?_eq_none (by simp)
      simp only [hr, BigNTM.toBinNTM, binSimTrans]
      refine ⟨BinNTM.stepCfg_L_eq_mk ?_ (by omega) rfl, rfl⟩
      funext i; by_cases hi : i = pos + 1 + rest.length
      · subst hi; simp only [↓reduceIte, tpFinal, expTape, ← hdLen,
          show pos + 1 + rest.length ≠ 0 by omega,
          show ¬ pos + 1 + rest.length - 1 < dLen by omega,
          show ¬ pos + 1 + rest.length - 1 < dLen + (gap + 1) by omega,
          show pos + 1 + rest.length - 1 - (dLen + (gap + 1)) = rest.length by omega, lastBit,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show rest.length < (b0 :: rest).length by simp),
          Option.getD_some]
      · simp only [hi, ↓reduceIte, carryTape, tpFinal, expTape, ← hdLen]
        by_cases hp : i = pos
        · subst hp; simp only [↓reduceIte, show pos ≠ 0 by omega, show ¬ pos - 1 < dLen by omega,
            show pos - 1 < dLen + (gap + 1) by omega]
        · by_cases hlt : pos < i ∧ i ≤ pos + rest.length
          · simp only [hp, hlt, and_self, ↓reduceIte, show i ≠ 0 by omega,
              show ¬ i - 1 < dLen by omega, show ¬ i - 1 < dLen + (gap + 1) by omega,
              show i - (pos + 1) = i - 1 - (dLen + (gap + 1)) by omega]
          · simp only [hp, hlt, ↓reduceIte]
            by_cases h0' : i = 0
            · simp [h0']
            · by_cases h1 : i - 1 < dLen
              · simp [h0', h1]
              · by_cases h2 : i - 1 < dLen + gap
                · simp [h0', h1, h2, show i - 1 < dLen + (gap + 1) by omega]
                · simp only [h0', h1, h2, ↓reduceIte, show ¬ i - 1 < dLen + (gap + 1) by omega]
                  rw [List.getElem?_eq_none (by simp; omega),
                    List.getElem?_eq_none (by simp; omega)]
    have hrew : DetSeg B
        ⟨tpFinal, pos + rest.length, .expShiftRew bit ⟨rem, by omega⟩⟩
        ⟨tpFinal, pos, .expShiftRew bit ⟨rem, by omega⟩⟩ rest.length := by
      have h := detSeg_loop B
        (fun d => ⟨tpFinal, pos + rest.length - d, .expShiftRew bit ⟨rem, by omega⟩⟩)
        rest.length 1
        (fun d hd => by
          apply detSeg_step B
          let idx := rest.length - 1 - d
          have hidx : idx < (b0 :: rest).length := by simp [idx]; omega
          have hr : tpFinal (pos + rest.length - d) = some ((b0 :: rest)[idx]'hidx) := by
            dsimp only [tpFinal, expTape]
            simp only [← hdLen, show pos + rest.length - d ≠ 0 by omega,
              show ¬ pos + rest.length - d - 1 < dLen by omega,
              show ¬ pos + rest.length - d - 1 < dLen + (gap + 1) by omega, ↓reduceIte,
              show pos + rest.length - d - 1 - (dLen + (gap + 1)) = idx by omega,
              List.getElem?_eq_getElem hidx]
          simp only [hr, BigNTM.toBinNTM, binSimTrans]
          exact ⟨BinNTM.stepCfg_L_eq_mk (by rw [← hr]; exact fun_update_self) (by omega) rfl, rfl⟩)
      simpa only [Nat.sub_zero, Nat.add_sub_cancel, Nat.mul_one] using h
    have hend : DetSeg B
        ⟨tpFinal, pos, .expShiftRew bit ⟨rem, by omega⟩⟩
        ⟨tpFinal, 1 + dLen + (gap + 1), .expShift bit ⟨rem, by omega⟩⟩ 1 := by
      apply detSeg_step B
      have hr : tpFinal pos = none := by
        dsimp only [tpFinal, expTape]
        simp only [← hdLen, show pos ≠ 0 by omega, show ¬ pos - 1 < dLen by omega,
          show pos - 1 < dLen + (gap + 1) by omega, ↓reduceIte]
      simp only [hr, BigNTM.toBinNTM, binSimTrans]
      exact ⟨BinNTM.stepCfg_R_eq_mk (by rw [← hr]; exact fun_update_self)
        (by dsimp only [pos]; omega) rfl, rfl⟩
    exact detSeg_mono B
      (detSeg_trans B (detSeg_trans B (detSeg_trans B (detSeg_trans B h0 hcarry) hturn) hrew) hend)
      (by simp; omega)

private theorem expShift_many (doneBits tailBits : List Bool) (gap : ℕ) (bit : Bool)
    (k : ℕ) (hk : k < B.blockWidth + 2) :
    DetSeg B
      ⟨expTape B doneBits tailBits gap, 1 + doneBits.length * B.blockWidth + gap,
        .expShift bit ⟨k, hk⟩⟩
      ⟨expTape B doneBits tailBits (gap + k), 1 + doneBits.length * B.blockWidth + (gap + k),
        .expShift bit ⟨0, by omega⟩⟩
      (k * (2 * tailBits.length + 2)) := by
  have h := detSeg_loop B
    (fun j => ⟨expTape B doneBits tailBits (gap + j),
      1 + doneBits.length * B.blockWidth + (gap + j),
      .expShift bit ⟨k - j, by omega⟩⟩) k (2 * tailBits.length + 2)
    (fun j hj => by
      have hsub : k - j = (k - (j + 1)) + 1 := by omega
      have h1 := expShift_one_step B doneBits tailBits (gap + j) bit (k - (j + 1)) (by omega)
      simpa only [hsub, Nat.add_assoc] using h1)
  simpa only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] using h

private theorem expWriteAndGo (doneBits tailBits : List Bool) (bit : Bool) :
    DetSeg B
      ⟨expTape B doneBits tailBits (B.blockWidth + 1),
        1 + doneBits.length * B.blockWidth + (B.blockWidth + 1), .expShift bit ⟨0, by omega⟩⟩
      ⟨expTape B (doneBits ++ [bit]) tailBits 1,
        1 + (doneBits ++ [bit]).length * B.blockWidth + 1, .expCheck⟩
      (2 * B.blockWidth + 2) := by
  have hb2 := blockWidth_ge_two B
  set dLen := doneBits.length * B.blockWidth
  let tp0 := expTape B doneBits tailBits (B.blockWidth + 1)
  let tpWrite (m : ℕ) (i : ℕ) : Option Bool :=
    if dLen + B.blockWidth - m < i ∧ i ≤ dLen + B.blockWidth then
      some (encSymBit B (B.ofBool bit) ⟨min (i - (1 + dLen)) (B.blockWidth - 1), by omega⟩)
    else tp0 i
  have hp1 : DetSeg B ⟨tp0, 1 + dLen + (B.blockWidth + 1), .expShift bit ⟨0, by omega⟩⟩
      ⟨tp0, 1 + dLen + B.blockWidth, .expPreWrite1 bit⟩ 1 := by
    apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
    exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩
  have hp2 : DetSeg B ⟨tp0, 1 + dLen + B.blockWidth, .expPreWrite1 bit⟩
      ⟨tp0, dLen + B.blockWidth, .expPreWrite2 bit⟩ 1 := by
    apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans]
    exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩
  have hp3 : DetSeg B ⟨tp0, dLen + B.blockWidth, .expPreWrite2 bit⟩
      ⟨tpWrite 1, dLen + B.blockWidth - 1, .expWriteLeft bit ⟨B.blockWidth - 2, by omega⟩⟩ 1 := by
    apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans]
    refine ⟨BinNTM.stepCfg_L_eq_mk ?_ (by omega) rfl, rfl⟩
    funext i; dsimp only [tpWrite]
    by_cases hi : i = dLen + B.blockWidth
    · subst hi; simp only [↓reduceIte, show dLen + B.blockWidth - 1 < dLen + B.blockWidth by omega,
        le_refl, and_self]
      congr 2; apply Fin.ext; dsimp; omega
    · simp [hi, show ¬ (dLen + B.blockWidth - 1 < i ∧ i ≤ dLen + B.blockWidth) by omega]
  have hwrLoop : DetSeg B
      ⟨tpWrite 1, dLen + B.blockWidth - 1, .expWriteLeft bit ⟨B.blockWidth - 2, by omega⟩⟩
      ⟨tpWrite (B.blockWidth - 1), 1 + dLen, .expWriteLeft bit ⟨0, by omega⟩⟩
      (B.blockWidth - 2) := by
    have h := detSeg_loop B
      (fun j => ⟨tpWrite (j + 1), dLen + B.blockWidth - (j + 1),
        .expWriteLeft bit ⟨B.blockWidth - 2 - j, by omega⟩⟩) (B.blockWidth - 2) 1
      (fun j hj => by
        apply detSeg_step B
        simp only [BigNTM.toBinNTM, binSimTrans, show B.blockWidth - 2 - j ≠ 0 by omega,
          ↓reduceDIte]
        refine ⟨BinNTM.stepCfg_L_eq_mk ?_ (by omega) rfl, rfl⟩
        funext i; dsimp only [tpWrite]
        by_cases hi : i = dLen + B.blockWidth - (j + 1)
        · subst hi
          simp only [↓reduceIte,
            show dLen + B.blockWidth - (j + 1 + 1) < dLen + B.blockWidth - (j + 1) by omega,
            show dLen + B.blockWidth - (j + 1) ≤ dLen + B.blockWidth by omega, and_self]
          congr 2; apply Fin.ext; dsimp; omega
        · by_cases hr : dLen + B.blockWidth - (j + 1) < i ∧ i ≤ dLen + B.blockWidth
          · simp [hi, hr, show dLen + B.blockWidth - (j + 1 + 1) < i by omega]
          · simp [hi, hr, show ¬ (dLen + B.blockWidth - (j + 1 + 1) < i ∧
              i ≤ dLen + B.blockWidth) by omega])
    have he1 : B.blockWidth - 2 + 1 = B.blockWidth - 1 := by omega
    have he2 : dLen + B.blockWidth - (B.blockWidth - 1) = 1 + dLen := by omega
    have he3 : B.blockWidth - 2 - (B.blockWidth - 2) = 0 := Nat.sub_self _
    simpa only [Nat.zero_add, Nat.sub_zero, Nat.mul_one, he1, he2, he3] using h
  let tpDone := expTape B (doneBits ++ [bit]) tailBits 1
  have hwr0 : DetSeg B
      ⟨tpWrite (B.blockWidth - 1), 1 + dLen, .expWriteLeft bit ⟨0, by omega⟩⟩
      ⟨tpDone, 2 + dLen, .expGoRight ⟨B.blockWidth - 1, by omega⟩⟩ 1 := by
    apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
    refine ⟨BinNTM.stepCfg_R_eq_mk ?_ (by omega) rfl, rfl⟩
    funext i; dsimp only [tpWrite, tpDone, tp0, expTape, dLen]
    have hlenApp : (doneBits ++ [bit]).length * B.blockWidth =
        doneBits.length * B.blockWidth + B.blockWidth := by simp [Nat.add_mul]
    by_cases hi : i = 1 + doneBits.length * B.blockWidth
    · subst hi
      have hdiv : (doneBits.length * B.blockWidth) / B.blockWidth = doneBits.length :=
        Nat.mul_div_cancel _ (by omega)
      have hmod : (doneBits.length * B.blockWidth) % B.blockWidth = 0 := Nat.mul_mod_left _ _
      simp only [↓reduceIte, show 1 + doneBits.length * B.blockWidth ≠ 0 by omega,
        show 1 + doneBits.length * B.blockWidth - 1 = doneBits.length * B.blockWidth by omega,
        hlenApp, show doneBits.length * B.blockWidth <
          doneBits.length * B.blockWidth + B.blockWidth by omega,
        hdiv, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
      congr 2; apply Fin.ext; simp [hmod]
    · by_cases hmid : doneBits.length * B.blockWidth + B.blockWidth - (B.blockWidth - 1) < i ∧
          i ≤ doneBits.length * B.blockWidth + B.blockWidth
      · have hltApp : i - 1 < (doneBits ++ [bit]).length * B.blockWidth := by omega
        have hdiv : (i - 1) / B.blockWidth = doneBits.length :=
          Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
        have hmod : (i - 1) % B.blockWidth = i - (1 + doneBits.length * B.blockWidth) := by
          have hdm := Nat.div_add_mod (i - 1) B.blockWidth
          rw [hdiv, Nat.mul_comm] at hdm; omega
        simp only [hi, hmid, and_self, ↓reduceIte, show i ≠ 0 by omega, hltApp, hdiv,
          List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        congr 2; apply Fin.ext; dsimp; omega
      · simp only [hi, hmid, ↓reduceIte]
        by_cases h0' : i = 0
        · simp [h0']
        · simp only [h0', ↓reduceIte, hlenApp]
          by_cases h1 : i - 1 < doneBits.length * B.blockWidth
          · have hdiv : (i - 1) / B.blockWidth < doneBits.length :=
              (Nat.div_lt_iff_lt_mul (by omega)).mpr h1
            simp only [h1, show i - 1 < doneBits.length * B.blockWidth + B.blockWidth by omega,
              ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hdiv]
          · have hn1 : ¬ i - 1 < doneBits.length * B.blockWidth + B.blockWidth := by omega
            simp only [h1, hn1, ↓reduceIte]
            by_cases h2 : i - 1 < doneBits.length * B.blockWidth + (B.blockWidth + 1)
            · simp [h2, show i - 1 < doneBits.length * B.blockWidth + B.blockWidth + 1 by omega]
            · simp only [h2, ↓reduceIte, Nat.add_assoc]
  have hgoLoop : DetSeg B ⟨tpDone, 2 + dLen, .expGoRight ⟨B.blockWidth - 1, by omega⟩⟩
      ⟨tpDone, 1 + dLen + B.blockWidth, .expGoRight ⟨0, by omega⟩⟩ (B.blockWidth - 1) := by
    have h := detSeg_loop B
      (fun j => ⟨tpDone, 2 + dLen + j, .expGoRight ⟨B.blockWidth - 1 - j, by omega⟩⟩)
      (B.blockWidth - 1) 1
      (fun j hj => by
        apply detSeg_step B
        simp only [BigNTM.toBinNTM, binSimTrans, show B.blockWidth - 1 - j ≠ 0 by omega,
          ↓reduceDIte]
        exact ⟨BinNTM.stepCfg_R_eq_mk fun_update_self (by omega) rfl, rfl⟩)
    have he1 : 2 + dLen + (B.blockWidth - 1) = 1 + dLen + B.blockWidth := by omega
    simpa only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, Nat.mul_one, he1] using h
  have hgoEnd : DetSeg B ⟨tpDone, 1 + dLen + B.blockWidth, .expGoRight ⟨0, by omega⟩⟩
      ⟨tpDone, 1 + (doneBits ++ [bit]).length * B.blockWidth + 1, .expCheck⟩ 1 := by
    apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
    exact ⟨BinNTM.stepCfg_R_eq_mk fun_update_self (by simp [dLen, Nat.add_mul]; omega) rfl, rfl⟩
  exact detSeg_mono B
    (detSeg_trans B (detSeg_trans B (detSeg_trans B (detSeg_trans B (detSeg_trans B
      (detSeg_trans B hp1 hp2) hp3) hwrLoop) hwr0) hgoLoop) hgoEnd)
    (by omega)

/-- Full deterministic expansion of any input `x : List Bool` from `B.toBinNTM.initCfg x` to
`⟨blockTape B (B.initTape x) x.length, 1, .execRead B.q0 0 none⟩`. -/
private theorem expPhase_det (x : List Bool) :
    DetSeg B (B.toBinNTM.initCfg x)
      ⟨blockTape B (B.initTape x) x.length, 1,
        .execRead B.q0 ⟨0, by have := blockWidth_ge_two B; omega⟩ none⟩
      ((2 * B.blockWidth + 6) * (x.length + 1) ^ 2) := by
  have hb2 := blockWidth_ge_two B
  cases x with
  | nil =>
    refine detSeg_mono B (detSeg_step B ?_) (by simp)
    simp only [BinNTM.initCfg_state, BinNTM.initCfg_tape, BinNTM.initCfg_head, ntmInitTape_nil,
      BigNTM.toBinNTM, binSimTrans]
    exact ⟨BinNTM.stepCfg_R_eq_mk (by funext i; simp [blockTape]) rfl rfl, rfl⟩
  | cons b0 rest =>
    have hinit : DetSeg B (B.toBinNTM.initCfg (b0 :: rest))
        ⟨expTape B [] rest 0, 1 + ([] : List Bool).length * B.blockWidth + 0,
          .expShift b0 ⟨B.blockWidth + 1, by omega⟩⟩ 1 := by
      apply detSeg_step B
      simp only [BinNTM.initCfg_state, BinNTM.initCfg_tape, BinNTM.initCfg_head,
        ntmInitTape_cons_zero, BigNTM.toBinNTM, binSimTrans]
      refine ⟨BinNTM.stepCfg_R_eq_mk ?_ (by simp) rfl, rfl⟩
      funext i; simp only [expTape, List.length_nil, Nat.zero_mul, Nat.add_zero]
      by_cases hi : i = 0
      · simp [hi]
      · simp only [hi, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero]
        cases i with
        | zero => contradiction
        | succ k =>
          simp only [ntmInitTape_cons_succ, Nat.add_sub_cancel]
          by_cases hk : k < rest.length
          · rw [ntmInitTape_of_lt _ hk, List.getElem?_eq_getElem hk]
          · rw [ntmInitTape_of_ge _ (by omega), List.getElem?_eq_none (by omega)]
    have hsh0 := expShift_many B [] rest 0 b0 (B.blockWidth + 1) (by omega)
    have hwg0 := expWriteAndGo B [] rest b0
    have hloop : ∀ (done t : List Bool),
        DetSeg B
          ⟨expTape B done t 1, 1 + done.length * B.blockWidth + 1, .expCheck⟩
          ⟨expTape B (done ++ t) [] 1, 1 + (done ++ t).length * B.blockWidth + 1, .expCheck⟩
          (t.length * ((B.blockWidth - 1) * (2 * t.length + 2) + (2 * B.blockWidth + 3))) := by
      intro done t
      induction t generalizing done with
      | nil =>
        simpa using detSeg_refl B
          ⟨expTape B done [] 1, 1 + done.length * B.blockWidth + 1, .expCheck⟩
      | cons c cs ih =>
        have hstep1 : DetSeg B
            ⟨expTape B done (c :: cs) 1, 1 + done.length * B.blockWidth + 1, .expCheck⟩
            ⟨expTape B done cs 2, 1 + done.length * B.blockWidth + 2,
              .expShift c ⟨B.blockWidth - 1, by omega⟩⟩ 1 := by
          apply detSeg_step B
          have hr : expTape B done (c :: cs) 1 (1 + done.length * B.blockWidth + 1) = some c :=
            expTape_at_gap B done (c :: cs) 1
          simp only [hr, BigNTM.toBinNTM, binSimTrans]
          refine ⟨BinNTM.stepCfg_R_eq_mk ?_ (by omega) rfl, rfl⟩
          funext i; dsimp only [expTape]
          by_cases hi : i = 1 + done.length * B.blockWidth + 1
          · subst hi
            simp only [↓reduceIte, show 1 + done.length * B.blockWidth + 1 ≠ 0 by omega,
              show 1 + done.length * B.blockWidth + 1 - 1 = done.length * B.blockWidth + 1 by omega,
              show ¬ done.length * B.blockWidth + 1 < done.length * B.blockWidth by omega,
              show done.length * B.blockWidth + 1 < done.length * B.blockWidth + 2 by omega]
          · simp only [hi, ↓reduceIte]
            by_cases h0' : i = 0
            · simp [h0']
            · simp only [h0', ↓reduceIte]
              by_cases h1 : i - 1 < done.length * B.blockWidth
              · simp [h1]
              · by_cases h2 : i - 1 < done.length * B.blockWidth + 1
                · simp [h1, h2, show i - 1 < done.length * B.blockWidth + 2 by omega]
                · simp only [h1, h2, show ¬ i - 1 < done.length * B.blockWidth + 2 by omega,
                    ↓reduceIte]
                  have heq : i - 1 - (done.length * B.blockWidth + 1) =
                      (i - 1 - (done.length * B.blockWidth + 2)) + 1 := by omega
                  rw [heq]; rfl
        have hsh := expShift_many B done cs 2 c (B.blockWidth - 1) (by omega)
        have hgapEq : 2 + (B.blockWidth - 1) = B.blockWidth + 1 := by omega
        rw [hgapEq] at hsh
        have hwg := expWriteAndGo B done cs c
        have hrest := ih (done ++ [c])
        have hcat : (done ++ [c]) ++ cs = done ++ c :: cs := by simp
        rw [hcat] at hrest
        refine detSeg_mono B
          (detSeg_trans B (detSeg_trans B (detSeg_trans B hstep1 hsh) hwg) hrest) ?_
        have hle1 : 2 * cs.length + 2 ≤ 2 * (c :: cs).length + 2 := by simp
        have hle2 : (B.blockWidth - 1) * (2 * cs.length + 2) ≤
            (B.blockWidth - 1) * (2 * (c :: cs).length + 2) := Nat.mul_le_mul_left _ hle1
        have hle3 : cs.length * ((B.blockWidth - 1) * (2 * cs.length + 2) +
            (2 * B.blockWidth + 3)) ≤
            cs.length * ((B.blockWidth - 1) * (2 * (c :: cs).length + 2) +
              (2 * B.blockWidth + 3)) := Nat.mul_le_mul_left _ (by omega)
        simp only [List.length_cons, Nat.add_mul, one_mul]
        nlinarith
    let x := b0 :: rest
    have hfin1 : DetSeg B
        ⟨expTape B x [] 1, 1 + x.length * B.blockWidth + 1, .expCheck⟩
        ⟨expTape B x [] 1, 1 + x.length * B.blockWidth, .expDoneStep⟩ 1 := by
      apply detSeg_step B
      have hr : expTape B x [] 1 (1 + x.length * B.blockWidth + 1) = none :=
        expTape_at_gap B x [] 1
      simp only [hr, BigNTM.toBinNTM, binSimTrans]
      exact ⟨BinNTM.stepCfg_L_eq_mk (by rw [← hr]; exact fun_update_self) (by omega) rfl, rfl⟩
    have hfin2 : DetSeg B
        ⟨expTape B x [] 1, 1 + x.length * B.blockWidth, .expDoneStep⟩
        ⟨expTape B x [] 1, x.length * B.blockWidth, .expDoneRew⟩ 1 := by
      apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans]
      exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩
    have hfinRew : DetSeg B
        ⟨expTape B x [] 1, x.length * B.blockWidth, .expDoneRew⟩
        ⟨expTape B x [] 1, 0, .expDoneRew⟩ (x.length * B.blockWidth) := by
      have h := detSeg_loop B
        (fun d => ⟨expTape B x [] 1, x.length * B.blockWidth - d, .expDoneRew⟩)
        (x.length * B.blockWidth) 1
        (fun d hd => by
          apply detSeg_step B
          have hr : ∃ bit, expTape B x [] 1 (x.length * B.blockWidth - d) = some bit := by
            dsimp only [expTape]
            simp only [show x.length * B.blockWidth - d ≠ 0 by omega,
              show x.length * B.blockWidth - d - 1 < x.length * B.blockWidth by omega, ↓reduceIte]
            exact ⟨_, rfl⟩
          obtain ⟨bit, hbit⟩ := hr
          simp only [hbit, BigNTM.toBinNTM, binSimTrans]
          exact ⟨BinNTM.stepCfg_L_eq_mk (by rw [← hbit]; exact fun_update_self) (by omega) rfl,
            rfl⟩)
      simpa only [Nat.sub_zero, Nat.sub_self, Nat.mul_one] using h
    have hfinEnd : DetSeg B
        ⟨expTape B x [] 1, 0, .expDoneRew⟩
        ⟨blockTape B (B.initTape x) x.length, 1, .execRead B.q0 ⟨0, by omega⟩ none⟩ 1 := by
      apply detSeg_step B
      have hr : expTape B x [] 1 0 = none := by simp [expTape]
      simp only [hr, BigNTM.toBinNTM, binSimTrans]
      exact ⟨BinNTM.stepCfg_R_eq_mk
        (by rw [← expTape_nil_eq_blockTape B x 1, ← hr]; exact fun_update_self) rfl rfl, rfl⟩
    have hmid := hloop [b0] rest
    simp only [List.nil_append, List.cons_append] at hwg0 hmid
    have hall :=
      detSeg_trans B (detSeg_trans B (detSeg_trans B (detSeg_trans B (detSeg_trans B
        (detSeg_trans B (detSeg_trans B hinit (by simpa using hsh0)) hwg0) hmid)
        hfin1) hfin2) hfinRew) hfinEnd
    refine detSeg_mono B hall ?_
    have hmul : (B.blockWidth - 1) * (2 * rest.length + 2) ≤
        B.blockWidth * (2 * rest.length + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
    have hmul2 : rest.length * ((B.blockWidth - 1) * (2 * rest.length + 2) +
        (2 * B.blockWidth + 3)) ≤
        rest.length * (B.blockWidth * (2 * rest.length + 2) + (2 * B.blockWidth + 3)) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [x, List.length_cons]
    nlinarith

/-- Read-block deterministic segment: from `execRead q 0 none` at `1 + pos * b` on `blockTape tp R`
(with `pos ≤ R` and `∀ j ≥ R, tp j = B.blank`), reaches `execApply q (tp pos)` at `1 + pos * b`
in `≤ 2 * b` deterministic non-`execApply` steps without modifying the tape. -/
private theorem execRead_det (tp : ℕ → B.Sym) (R pos : ℕ) (q : B.Q)
    (hpos : pos ≤ R) (hblank : ∀ j, R ≤ j → tp j = B.blank) :
    DetSeg B
      ⟨blockTape B tp R, 1 + pos * B.blockWidth,
        .execRead q ⟨0, by have := blockWidth_ge_two B; omega⟩ none⟩
      ⟨blockTape B tp R, 1 + pos * B.blockWidth, .execApply q (tp pos)⟩
      (2 * B.blockWidth) := by
  have hb2 := blockWidth_ge_two B
  by_cases hlt : pos < R
  · let a := tp pos
    let idxA := (Fintype.equivFin B.Sym a).val
    have hcell : ∀ o (ho : o < B.blockWidth),
        blockTape B tp R (1 + pos * B.blockWidth + o) = some (encSymBit B a ⟨o, ho⟩) :=
      fun o ho => by
        dsimp only [blockTape]
        have hdiv : (pos * B.blockWidth + o) / B.blockWidth = pos := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega),
            Nat.div_eq_of_lt ho, Nat.zero_add]
        have hmod : (pos * B.blockWidth + o) % B.blockWidth = o := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ho]
        simp only [show 1 + pos * B.blockWidth + o ≠ 0 by omega,
          show 1 + pos * B.blockWidth + o - 1 = pos * B.blockWidth + o by omega, hdiv, hlt,
          ↓reduceIte, a]
        congr 2; apply Fin.ext; simpa using hmod
    let foundAt (j : ℕ) : Option B.Sym := if idxA < j then some a else none
    have hscan : DetSeg B
        ⟨blockTape B tp R, 1 + pos * B.blockWidth, .execRead q ⟨0, by omega⟩ none⟩
        ⟨blockTape B tp R, 1 + pos * B.blockWidth + (B.blockWidth - 1),
          .execRead q ⟨B.blockWidth - 1, by omega⟩ (foundAt (B.blockWidth - 1))⟩
        (B.blockWidth - 1) := by
      have h := detSeg_loop B
        (fun j => ⟨blockTape B tp R, 1 + pos * B.blockWidth + j,
          .execRead q ⟨min j (B.blockWidth - 1), by omega⟩ (foundAt j)⟩) (B.blockWidth - 1) 1
        (fun j hj => by
          apply detSeg_step B
          have hminJ : min j (B.blockWidth - 1) = j := by omega
          have hminJ1 : min (j + 1) (B.blockWidth - 1) = j + 1 := by omega
          have hr := hcell j (by omega)
          have hfEq : (if encSymBit B a ⟨j, by omega⟩ then
              if h : j < Fintype.card B.Sym then some ((Fintype.equivFin B.Sym).symm ⟨j, h⟩)
              else foundAt j else foundAt j) = foundAt (j + 1) := by
            dsimp only [encSymBit, foundAt, idxA]
            by_cases hje : j = (Fintype.equivFin B.Sym a).val
            · subst hje
              simp only [↓reduceIte, decide_true, Fin.eta, Equiv.symm_apply_apply,
                Nat.lt_succ_self, (Fintype.equivFin B.Sym a).isLt, ↓reduceDIte]
            · simp only [hje, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases hltj : (Fintype.equivFin B.Sym a).val < j
              · simp [hltj, show (Fintype.equivFin B.Sym a).val < j + 1 by omega]
              · simp [hltj, show ¬ (Fintype.equivFin B.Sym a).val < j + 1 by omega]
          simp only [hminJ, hr, BigNTM.toBinNTM, binSimTrans, show j + 1 < B.blockWidth by omega,
            ↓reduceDIte, hfEq]
          exact ⟨BinNTM.stepCfg_R_eq_mk (by rw [← hr]; exact fun_update_self) (by omega)
            (by simp [hminJ1]), rfl⟩)
      have hmin0 : min 0 (B.blockWidth - 1) = 0 := Nat.zero_min _
      have hminEnd : min (B.blockWidth - 1) (B.blockWidth - 1) = B.blockWidth - 1 := min_self _
      simpa only [Nat.add_zero, Nat.mul_one, foundAt, Nat.not_lt_zero, ↓reduceIte, hmin0,
        hminEnd] using h
    have hfoundEnd : foundAt (B.blockWidth - 1) = some a := by
      dsimp only [foundAt, idxA, BigNTM.blockWidth]; simp
    have hlastBit : encSymBit B a ⟨B.blockWidth - 1, by omega⟩ = false := by
      dsimp only [encSymBit, BigNTM.blockWidth]; rw [decide_eq_false_iff_not]; omega
    have hrEnd : blockTape B tp R (1 + pos * B.blockWidth + (B.blockWidth - 1)) = some false := by
      rw [hcell (B.blockWidth - 1) (by omega), hlastBit]
    by_cases hbEq : B.blockWidth - 2 = 0
    · have hturn : DetSeg B
          ⟨blockTape B tp R, 1 + pos * B.blockWidth + (B.blockWidth - 1),
            .execRead q ⟨B.blockWidth - 1, by omega⟩ (some a)⟩
          ⟨blockTape B tp R, 1 + pos * B.blockWidth, .execApply q a⟩ 1 := by
        apply detSeg_step B
        simp only [hrEnd, BigNTM.toBinNTM, binSimTrans, Bool.false_eq_true, ↓reduceIte,
          show ¬ B.blockWidth - 1 + 1 < B.blockWidth by omega, ↓reduceDIte, hbEq, Option.getD_some]
        exact ⟨BinNTM.stepCfg_L_eq_mk (by rw [← hrEnd]; exact fun_update_self) (by omega) rfl, rfl⟩
      rw [hfoundEnd] at hscan
      exact detSeg_mono B (detSeg_trans B hscan hturn) (by omega)
    · have hturn : DetSeg B
          ⟨blockTape B tp R, 1 + pos * B.blockWidth + (B.blockWidth - 1),
            .execRead q ⟨B.blockWidth - 1, by omega⟩ (some a)⟩
          ⟨blockTape B tp R, 1 + pos * B.blockWidth + (B.blockWidth - 2),
            .execReadRew q ⟨B.blockWidth - 3, by omega⟩ a⟩ 1 := by
        apply detSeg_step B
        simp only [hrEnd, BigNTM.toBinNTM, binSimTrans, Bool.false_eq_true, ↓reduceIte,
          show ¬ B.blockWidth - 1 + 1 < B.blockWidth by omega, ↓reduceDIte, hbEq, Option.getD_some]
        exact ⟨BinNTM.stepCfg_L_eq_mk (by rw [← hrEnd]; exact fun_update_self) (by omega) rfl, rfl⟩
      have hrewLoop : DetSeg B
          ⟨blockTape B tp R, 1 + pos * B.blockWidth + (B.blockWidth - 2),
            .execReadRew q ⟨B.blockWidth - 3, by omega⟩ a⟩
          ⟨blockTape B tp R, 1 + pos * B.blockWidth + 1, .execReadRew q ⟨0, by omega⟩ a⟩
          (B.blockWidth - 3) := by
        have h := detSeg_loop B
          (fun j => ⟨blockTape B tp R, 1 + pos * B.blockWidth + (B.blockWidth - 2 - j),
            .execReadRew q ⟨B.blockWidth - 3 - j, by omega⟩ a⟩) (B.blockWidth - 3) 1
          (fun j hj => by
            apply detSeg_step B
            simp only [BigNTM.toBinNTM, binSimTrans, show B.blockWidth - 3 - j ≠ 0 by omega,
              ↓reduceDIte]
            exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩)
        have he1 : B.blockWidth - 2 - (B.blockWidth - 3) = 1 := by omega
        simpa only [Nat.sub_zero, Nat.sub_self, Nat.mul_one, he1] using h
      have hrewEnd : DetSeg B
          ⟨blockTape B tp R, 1 + pos * B.blockWidth + 1, .execReadRew q ⟨0, by omega⟩ a⟩
          ⟨blockTape B tp R, 1 + pos * B.blockWidth, .execApply q a⟩ 1 := by
        apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
        exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩
      rw [hfoundEnd] at hscan
      exact detSeg_mono B
        (detSeg_trans B (detSeg_trans B (detSeg_trans B hscan hturn) hrewLoop) hrewEnd) (by omega)
  · have hposEq : pos = R := by omega
    subst hposEq
    have htp : tp pos = B.blank := hblank pos le_rfl
    have hr : blockTape B tp pos (1 + pos * B.blockWidth) = none := by
      dsimp only [blockTape]
      have hsub : 1 + pos * B.blockWidth - 1 = pos * B.blockWidth := by omega
      have hdiv : (pos * B.blockWidth) / B.blockWidth = pos := Nat.mul_div_cancel _ (by omega)
      simp only [show 1 + pos * B.blockWidth ≠ 0 by omega, hsub, hdiv, lt_self_iff_false,
        ↓reduceIte]
    have h1 : DetSeg B
        ⟨blockTape B tp pos, 1 + pos * B.blockWidth, .execRead q ⟨0, by omega⟩ none⟩
        ⟨blockTape B tp pos, 1 + pos * B.blockWidth + 1, .execBounce q B.blank⟩ 1 := by
      apply detSeg_step B; simp only [hr, BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
      exact ⟨BinNTM.stepCfg_R_eq_mk (by rw [← hr]; exact fun_update_self) rfl rfl, rfl⟩
    have h2 : DetSeg B
        ⟨blockTape B tp pos, 1 + pos * B.blockWidth + 1, .execBounce q B.blank⟩
        ⟨blockTape B tp pos, 1 + pos * B.blockWidth, .execApply q (tp pos)⟩ 1 := by
      apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans]
      exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) (by rw [htp]), rfl⟩
    exact detSeg_mono B (detSeg_trans B h1 h2) (by omega)

/-- Write-and-move deterministic segment after the single `execApply → execWrite 1` transition. -/
private theorem execWriteMove_det (tp : ℕ → B.Sym) (R pos : ℕ) (q' : B.Q) (a' : B.Sym)
    (mv : OneMove) (hpos : pos ≤ R) :
    let tp' : ℕ → B.Sym := fun i => if i = pos then a' else tp i
    let R' := max R (pos + 1)
    let tpAfter0 : ℕ → Option Bool := fun i =>
      if i = 1 + pos * B.blockWidth then
        some (encSymBit B a' ⟨0, by have := blockWidth_ge_two B; omega⟩)
      else blockTape B tp R i
    DetSeg B
      ⟨tpAfter0, 1 + pos * B.blockWidth + 1,
        .execWrite ⟨1, by have := blockWidth_ge_two B; omega⟩ q' a' mv⟩
      ⟨blockTape B tp' R', 1 + mv.apply pos * B.blockWidth,
        .execRead q' ⟨0, by have := blockWidth_ge_two B; omega⟩ none⟩
      (3 * B.blockWidth + 2) := by
  have hb2 := blockWidth_ge_two B
  let tp' : ℕ → B.Sym := fun i => if i = pos then a' else tp i
  let R' := max R (pos + 1)
  let tpW (k : ℕ) (i : ℕ) : Option Bool :=
    if 1 + pos * B.blockWidth ≤ i ∧ i < 1 + pos * B.blockWidth + k then
      some (encSymBit B a' ⟨min (i - (1 + pos * B.blockWidth)) (B.blockWidth - 1), by omega⟩)
    else blockTape B tp R i
  have htpW1 : (fun i => if i = 1 + pos * B.blockWidth then
      some (encSymBit B a' ⟨0, by omega⟩) else blockTape B tp R i) = tpW 1 := by
    funext i; dsimp only [tpW]
    by_cases hi : i = 1 + pos * B.blockWidth
    · subst hi; simp only [↓reduceIte, le_refl, Nat.lt_succ_self, and_self]
      congr 2; apply Fin.ext; simp
    · simp only [hi, ↓reduceIte, show ¬ (1 + pos * B.blockWidth ≤ i ∧
        i < 1 + pos * B.blockWidth + 1) by omega]
  have htpWb : tpW B.blockWidth = blockTape B tp' R' := by
    funext i; dsimp only [tpW, blockTape, tp', R']
    by_cases hmid : 1 + pos * B.blockWidth ≤ i ∧ i < 1 + pos * B.blockWidth + B.blockWidth
    · have hdiv : (i - 1) / B.blockWidth = pos :=
        Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
      have hmod : (i - 1) % B.blockWidth = i - (1 + pos * B.blockWidth) := by
        have hdm := Nat.div_add_mod (i - 1) B.blockWidth; rw [hdiv, Nat.mul_comm] at hdm; omega
      simp only [hmid, and_self, ↓reduceIte, show i ≠ 0 by omega, hdiv,
        show pos < max R (pos + 1) by omega]
      congr 2; apply Fin.ext; dsimp; omega
    · simp only [hmid, ↓reduceIte]
      by_cases hi0 : i = 0
      · simp [hi0]
      · simp only [hi0, ↓reduceIte]
        have hdivNe : (i - 1) / B.blockWidth ≠ pos := by
          intro heq
          have hdm := Nat.div_add_mod (i - 1) B.blockWidth
          have hlt := Nat.mod_lt (i - 1) (by omega : 0 < B.blockWidth)
          rw [heq, Nat.mul_comm] at hdm; omega
        by_cases hR : (i - 1) / B.blockWidth < R
        · simp [hR, show (i - 1) / B.blockWidth < max R (pos + 1) by omega, hdivNe]
        · simp [hR, show ¬ (i - 1) / B.blockWidth < max R (pos + 1) by omega]
  have hwrLoop : DetSeg B
      ⟨tpW 1, 1 + pos * B.blockWidth + 1, .execWrite ⟨1, by omega⟩ q' a' mv⟩
      ⟨tpW (B.blockWidth - 1), 1 + pos * B.blockWidth + (B.blockWidth - 1),
        .execWrite ⟨B.blockWidth - 1, by omega⟩ q' a' mv⟩ (B.blockWidth - 2) := by
    have h := detSeg_loop B
      (fun j => ⟨tpW (j + 1), 1 + pos * B.blockWidth + (j + 1),
        .execWrite ⟨min (j + 1) (B.blockWidth - 1), by omega⟩ q' a' mv⟩) (B.blockWidth - 2) 1
      (fun j hj => by
        apply detSeg_step B
        have hm1 : min (j + 1) (B.blockWidth - 1) = j + 1 := by omega
        have hm2 : min (j + 1 + 1) (B.blockWidth - 1) = j + 1 + 1 := by omega
        simp only [hm1, BigNTM.toBinNTM, binSimTrans, show j + 1 + 1 < B.blockWidth by omega,
          ↓reduceDIte]
        refine ⟨BinNTM.stepCfg_R_eq_mk ?_ (by omega) (by simp [hm2]), rfl⟩
        funext i; dsimp only [tpW]
        by_cases hi : i = 1 + pos * B.blockWidth + (j + 1)
        · subst hi
          simp only [↓reduceIte, show 1 + pos * B.blockWidth ≤ 1 + pos * B.blockWidth + (j + 1) by
              omega,
            show 1 + pos * B.blockWidth + (j + 1) < 1 + pos * B.blockWidth + (j + 1 + 1) by omega,
            and_self]
          congr 2; apply Fin.ext; dsimp; omega
        · by_cases hr : 1 + pos * B.blockWidth ≤ i ∧ i < 1 + pos * B.blockWidth + (j + 1)
          · simp [hi, hr, show i < 1 + pos * B.blockWidth + (j + 1 + 1) by omega]
          · simp [hi, hr, show ¬ (1 + pos * B.blockWidth ≤ i ∧
              i < 1 + pos * B.blockWidth + (j + 1 + 1)) by omega])
    have he1 : B.blockWidth - 2 + 1 = B.blockWidth - 1 := by omega
    have hm0 : min 1 (B.blockWidth - 1) = 1 := by omega
    have hme : min (B.blockWidth - 1) (B.blockWidth - 1) = B.blockWidth - 1 := min_self _
    simpa only [Nat.zero_add, Nat.mul_one, he1, hm0, hme] using h
  have hupdLast : (fun i => if i = 1 + pos * B.blockWidth + (B.blockWidth - 1) then
      some (encSymBit B a' ⟨B.blockWidth - 1, by omega⟩)
      else tpW (B.blockWidth - 1) i) = blockTape B tp' R' := by
    rw [← htpWb]
    funext i; dsimp only [tpW]
    by_cases hi : i = 1 + pos * B.blockWidth + (B.blockWidth - 1)
    · subst hi
      simp only [↓reduceIte,
        show 1 + pos * B.blockWidth ≤ 1 + pos * B.blockWidth + (B.blockWidth - 1) by omega,
        show 1 + pos * B.blockWidth + (B.blockWidth - 1) <
          1 + pos * B.blockWidth + B.blockWidth by omega, and_self]
      congr 2; apply Fin.ext; dsimp; omega
    · by_cases hr : 1 + pos * B.blockWidth ≤ i ∧ i < 1 + pos * B.blockWidth + (B.blockWidth - 1)
      · simp [hi, hr, show i < 1 + pos * B.blockWidth + B.blockWidth by omega]
      · simp [hi, hr, show ¬ (1 + pos * B.blockWidth ≤ i ∧
          i < 1 + pos * B.blockWidth + B.blockWidth) by omega]
  rw [htpW1]
  cases mv with
  | right =>
    have hlast : DetSeg B
        ⟨tpW (B.blockWidth - 1), 1 + pos * B.blockWidth + (B.blockWidth - 1),
          .execWrite ⟨B.blockWidth - 1, by omega⟩ q' a' .right⟩
        ⟨blockTape B tp' R', 1 + (pos + 1) * B.blockWidth, .execRead q' ⟨0, by omega⟩ none⟩ 1 := by
      apply detSeg_step B
      simp only [BigNTM.toBinNTM, binSimTrans, show ¬ B.blockWidth - 1 + 1 < B.blockWidth by omega,
        ↓reduceDIte]
      exact ⟨BinNTM.stepCfg_R_eq_mk hupdLast (by rw [Nat.add_mul, one_mul]; omega) rfl, rfl⟩
    exact detSeg_mono B (detSeg_trans B hwrLoop hlast) (by omega)
  | stay =>
    have hlast : DetSeg B
        ⟨tpW (B.blockWidth - 1), 1 + pos * B.blockWidth + (B.blockWidth - 1),
          .execWrite ⟨B.blockWidth - 1, by omega⟩ q' a' .stay⟩
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth + B.blockWidth,
          .execMoveStay ⟨B.blockWidth - 1, by omega⟩ q'⟩ 1 := by
      apply detSeg_step B
      simp only [BigNTM.toBinNTM, binSimTrans, show ¬ B.blockWidth - 1 + 1 < B.blockWidth by omega,
        ↓reduceDIte]
      exact ⟨BinNTM.stepCfg_R_eq_mk hupdLast (by omega) rfl, rfl⟩
    have hstayLoop : DetSeg B
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth + B.blockWidth,
          .execMoveStay ⟨B.blockWidth - 1, by omega⟩ q'⟩
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth + 1, .execMoveStay ⟨0, by omega⟩ q'⟩
        (B.blockWidth - 1) := by
      have h := detSeg_loop B
        (fun j => ⟨blockTape B tp' R', 1 + pos * B.blockWidth + (B.blockWidth - j),
          .execMoveStay ⟨B.blockWidth - 1 - j, by omega⟩ q'⟩) (B.blockWidth - 1) 1
        (fun j hj => by
          apply detSeg_step B
          simp only [BigNTM.toBinNTM, binSimTrans, show B.blockWidth - 1 - j ≠ 0 by omega,
            ↓reduceDIte]
          exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩)
      have he1 : B.blockWidth - (B.blockWidth - 1) = 1 := by omega
      simpa only [Nat.sub_zero, Nat.sub_self, Nat.mul_one, he1] using h
    have hstayEnd : DetSeg B
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth + 1, .execMoveStay ⟨0, by omega⟩ q'⟩
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth, .execRead q' ⟨0, by omega⟩ none⟩ 1 := by
      apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
      exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩
    exact detSeg_mono B
      (detSeg_trans B (detSeg_trans B (detSeg_trans B hwrLoop hlast) hstayLoop) hstayEnd) (by omega)
  | left =>
    have hlast : DetSeg B
        ⟨tpW (B.blockWidth - 1), 1 + pos * B.blockWidth + (B.blockWidth - 1),
          .execWrite ⟨B.blockWidth - 1, by omega⟩ q' a' .left⟩
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth + B.blockWidth,
          .execMoveLeft ⟨B.blockWidth, by omega⟩ q'⟩ 1 := by
      apply detSeg_step B
      simp only [BigNTM.toBinNTM, binSimTrans, show ¬ B.blockWidth - 1 + 1 < B.blockWidth by omega,
        ↓reduceDIte]
      exact ⟨BinNTM.stepCfg_R_eq_mk hupdLast (by omega) rfl, rfl⟩
    have hmlLoop : DetSeg B
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth + B.blockWidth,
          .execMoveLeft ⟨B.blockWidth, by omega⟩ q'⟩
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth, .execMoveLeft ⟨0, by omega⟩ q'⟩
        B.blockWidth := by
      have h := detSeg_loop B
        (fun j => ⟨blockTape B tp' R', 1 + pos * B.blockWidth + (B.blockWidth - j),
          .execMoveLeft ⟨B.blockWidth - j, by omega⟩ q'⟩) B.blockWidth 1
        (fun j hj => by
          apply detSeg_step B
          simp only [BigNTM.toBinNTM, binSimTrans, show B.blockWidth - j ≠ 0 by omega, ↓reduceDIte]
          exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩)
      simpa only [Nat.sub_zero, Nat.sub_self, Nat.add_zero, Nat.mul_one] using h
    have hmlEnd : DetSeg B
        ⟨blockTape B tp' R', 1 + pos * B.blockWidth, .execMoveLeft ⟨0, by omega⟩ q'⟩
        ⟨blockTape B tp' R', pos * B.blockWidth, .execCheckLeft q'⟩ 1 := by
      apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
      exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩
    have hchk : DetSeg B
        ⟨blockTape B tp' R', pos * B.blockWidth, .execCheckLeft q'⟩
        ⟨blockTape B tp' R', 1 + pos.pred * B.blockWidth, .execRead q' ⟨0, by omega⟩ none⟩
        B.blockWidth := by
      cases pos with
      | zero =>
        refine detSeg_mono B (detSeg_step B ?_) (by omega)
        have hr : blockTape B tp' R' 0 = none := by simp [blockTape]
        simp only [Nat.zero_mul, hr, BigNTM.toBinNTM, binSimTrans]
        exact ⟨BinNTM.stepCfg_R_eq_mk (by rw [← hr]; exact fun_update_self) (by simp) rfl, rfl⟩
      | succ p =>
        have hr : ∃ bit, blockTape B tp' R' ((p + 1) * B.blockWidth) = some bit := by
          dsimp only [blockTape, R']
          have hpos' : (p + 1) * B.blockWidth ≠ 0 := by nlinarith
          have hdiv : ((p + 1) * B.blockWidth - 1) / B.blockWidth = p :=
            Nat.div_eq_of_lt_le (by rw [Nat.add_mul, one_mul]; omega)
              (by rw [Nat.add_mul, one_mul]; omega)
          simp only [hpos', ↓reduceIte, hdiv, show p < max R (p + 1 + 1) by omega]
          exact ⟨_, rfl⟩
        obtain ⟨bit, hbit⟩ := hr
        by_cases hbEq : B.blockWidth - 2 = 0
        · refine detSeg_mono B (detSeg_step B ?_) (by omega)
          simp only [hbit, BigNTM.toBinNTM, binSimTrans, hbEq, ↓reduceDIte]
          exact ⟨BinNTM.stepCfg_L_eq_mk (by rw [← hbit]; exact fun_update_self)
            (by rw [Nat.add_mul, one_mul, Nat.pred_succ]; omega) rfl, rfl⟩
        · have hc1 : DetSeg B
              ⟨blockTape B tp' R', (p + 1) * B.blockWidth, .execCheckLeft q'⟩
              ⟨blockTape B tp' R', 1 + p * B.blockWidth + (B.blockWidth - 2),
                .execStepLeftBlock ⟨B.blockWidth - 3, by omega⟩ q'⟩ 1 := by
            apply detSeg_step B; simp only [hbit, BigNTM.toBinNTM, binSimTrans, hbEq, ↓reduceDIte]
            exact ⟨BinNTM.stepCfg_L_eq_mk (by rw [← hbit]; exact fun_update_self)
              (by rw [Nat.add_mul, one_mul]; omega) rfl, rfl⟩
          have hsbLoop : DetSeg B
              ⟨blockTape B tp' R', 1 + p * B.blockWidth + (B.blockWidth - 2),
                .execStepLeftBlock ⟨B.blockWidth - 3, by omega⟩ q'⟩
              ⟨blockTape B tp' R', 1 + p * B.blockWidth + 1, .execStepLeftBlock ⟨0, by omega⟩ q'⟩
              (B.blockWidth - 3) := by
            have h := detSeg_loop B
              (fun j => ⟨blockTape B tp' R', 1 + p * B.blockWidth + (B.blockWidth - 2 - j),
                .execStepLeftBlock ⟨B.blockWidth - 3 - j, by omega⟩ q'⟩) (B.blockWidth - 3) 1
              (fun j hj => by
                apply detSeg_step B
                simp only [BigNTM.toBinNTM, binSimTrans, show B.blockWidth - 3 - j ≠ 0 by omega,
                  ↓reduceDIte]
                exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩)
            have he1 : B.blockWidth - 2 - (B.blockWidth - 3) = 1 := by omega
            simpa only [Nat.sub_zero, Nat.sub_self, Nat.mul_one, he1] using h
          have hsbEnd : DetSeg B
              ⟨blockTape B tp' R', 1 + p * B.blockWidth + 1, .execStepLeftBlock ⟨0, by omega⟩ q'⟩
              ⟨blockTape B tp' R', 1 + p * B.blockWidth, .execRead q' ⟨0, by omega⟩ none⟩ 1 := by
            apply detSeg_step B; simp only [BigNTM.toBinNTM, binSimTrans, ↓reduceDIte]
            exact ⟨BinNTM.stepCfg_L_eq_mk fun_update_self (by omega) rfl, rfl⟩
          exact detSeg_mono B (detSeg_trans B (detSeg_trans B hc1 hsbLoop) hsbEnd) (by omega)
    exact detSeg_mono B
      (detSeg_trans B (detSeg_trans B (detSeg_trans B (detSeg_trans B hwrLoop hlast) hmlLoop)
        hmlEnd) hchk) (by omega)

private theorem bigExecCfg_append (c : BigCfg B) (l₁ l₂ : List B.Trans) :
    B.execCfg c (l₁ ++ l₂) = B.execCfg (B.execCfg c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons tr rest ih => rcases tr with ⟨_, _, _, _, _⟩; exact ih _

/-- Forward simulation of a `BigNTM` step inside `B.toBinNTM`. -/
private theorem execStep_fwd (tp : ℕ → B.Sym) (R pos : ℕ) (q q' : B.Q) (a' : B.Sym) (mv : OneMove)
    (hpos : pos ≤ R) (hblank : ∀ j, R ≤ j →
      tp j = B.blank) (htr : (q', a', mv) ∈ B.trans q (tp pos)) :
    let tp' : ℕ → B.Sym := fun i => if i = pos then a' else tp i
    ∃ seg : List B.toBinNTM.Trans,
      1 ≤ seg.length ∧
      B.toBinNTM.ValidRunFrom ⟨blockTape B tp R, 1 + pos * B.blockWidth,
        .execRead q ⟨0, by have := blockWidth_ge_two B; omega⟩ none⟩ seg ∧
      B.toBinNTM.execCfg ⟨blockTape B tp R, 1 + pos * B.blockWidth,
        .execRead q ⟨0, by have := blockWidth_ge_two B; omega⟩ none⟩ seg =
        ⟨blockTape B tp' (max R (pos + 1)), 1 + mv.apply pos * B.blockWidth,
          .execRead q' ⟨0, by have := blockWidth_ge_two B; omega⟩ none⟩ := by
  have hb2 := blockWidth_ge_two B
  obtain ⟨pR, _, _, hxR, hvR, _⟩ := execRead_det B tp R pos q hpos hblank
  let cApp : NTMCfg B.toBinNTM := ⟨blockTape B tp R, 1 + pos * B.blockWidth, .execApply q (tp pos)⟩
  let w0 : Option Bool := some (encSymBit B a' ⟨0, by omega⟩)
  let trA : B.toBinNTM.Trans :=
    (.execApply q (tp pos), cApp.tape cApp.head, .execWrite ⟨1, by omega⟩ q' a' mv, w0, .R)
  have hmemA : (.execWrite ⟨1, by omega⟩ q' a' mv, w0, .R) ∈
      B.toBinNTM.trans (.execApply q (tp pos)) (cApp.tape cApp.head) := by
    simp only [BigNTM.toBinNTM, binSimTrans]
    exact List.mem_map.mpr ⟨(q', a', mv), htr, rfl⟩
  have hvA : B.toBinNTM.ValidRunFrom cApp [trA] := ⟨rfl, rfl, hmemA, trivial⟩
  obtain ⟨pW, _, _, hxW, hvW, _⟩ := execWriteMove_det B tp R pos q' a' mv hpos
  refine ⟨pR ++ [trA] ++ pW, by simp; omega, ?_, ?_⟩
  · rw [BinNTM.validRunFrom_append, BinNTM.validRunFrom_append]
    exact ⟨⟨hvR, by rw [hxR]; exact hvA⟩, by rw [BinNTM.execCfg_append, hxR]; exact hvW⟩
  · rw [BinNTM.execCfg_append, BinNTM.execCfg_append, hxR]; exact hxW

/-- Any infinite run of `B` on `x` compiles to an infinite run of `B.toBinNTM` on `x`. -/
theorem BigNTM.toBinNTM_hasInfiniteRun (x : List Bool) (h : B.HasInfiniteRun x) :
    B.toBinNTM.HasInfiniteRun x := by
  have hb2 := blockWidth_ge_two B
  obtain ⟨δ, hδ⟩ := h
  let bigCfg : ℕ → BigCfg B := fun n => B.execCfg (B.initCfg x) ((List.range n).map δ)
  let bigR : ℕ → ℕ := fun n => Nat.rec x.length (fun k rk => max rk ((bigCfg k).head + 1)) n
  have hstepCfgOf : ∀ n qn an qn' an' mvn, δ n = (qn, an, qn', an', mvn) →
      bigCfg (n + 1) = B.stepCfg (bigCfg n) qn' an' mvn := by
    intro n qn an qn' an' mvn htr
    dsimp only [bigCfg]
    rw [List.range_succ, List.map_append, List.map_singleton, bigExecCfg_append]
    simp [htr]
  have hbigInv : ∀ n, (bigCfg n).head ≤ bigR n ∧
      (∀ j, bigR n ≤ j → (bigCfg n).tape j = B.blank) := by
    intro n
    induction n with
    | zero =>
      refine ⟨Nat.zero_le _, fun j hj => ?_⟩
      simp only [bigCfg, List.range_zero, List.map_nil, BigNTM.execCfg_nil, BigNTM.initCfg_tape]
      exact B.initTape_of_ge x hj
    | succ n ih =>
      rcases htr : δ n with ⟨qn, an, qn', an', mvn⟩
      rw [hstepCfgOf n qn an qn' an' mvn htr]
      have hR : bigR (n + 1) = max (bigR n) ((bigCfg n).head + 1) := rfl
      rw [hR]
      refine ⟨by cases mvn <;> simp; omega,
        fun j hj => by
          simp only [BigNTM.stepCfg_tape, show j ≠ (bigCfg n).head by omega, ↓reduceIte]
          exact ih.2 j (by omega)⟩
  have hstepSeg : ∀ n, ∃ seg : List B.toBinNTM.Trans,
      1 ≤ seg.length ∧
      B.toBinNTM.ValidRunFrom ⟨blockTape B (bigCfg n).tape (bigR n),
        1 + (bigCfg n).head * B.blockWidth, .execRead (bigCfg n).state ⟨0, by omega⟩ none⟩ seg ∧
      B.toBinNTM.execCfg ⟨blockTape B (bigCfg n).tape (bigR n),
        1 + (bigCfg n).head * B.blockWidth, .execRead (bigCfg n).state ⟨0, by omega⟩ none⟩ seg =
        ⟨blockTape B (bigCfg (n + 1)).tape (bigR (n + 1)),
          1 + (bigCfg (n + 1)).head * B.blockWidth,
          .execRead (bigCfg (n + 1)).state ⟨0, by omega⟩ none⟩ := by
    intro n
    have hvalid := hδ (n + 1)
    rw [List.range_succ, List.map_append, List.map_singleton, BigNTM.validRun_append] at hvalid
    rcases htr : δ n with ⟨qn, an, qn', an', mvn⟩
    rw [htr] at hvalid
    obtain ⟨hqn, han, hmem, _⟩ := hvalid.2
    rw [hqn, han] at hmem
    obtain ⟨seg, hlen, hv, hx⟩ := execStep_fwd B (bigCfg n).tape (bigR n) (bigCfg n).head
      (bigCfg n).state qn' an' mvn (hbigInv n).1 (hbigInv n).2 hmem
    exact ⟨seg, hlen, hv, by rw [hx, hstepCfgOf n qn an qn' an' mvn htr]; rfl⟩
  choose seg hsegLen hsegVal hsegExec using hstepSeg
  obtain ⟨pExp, _, _, hxExp, hvExp, _⟩ := expPhase_det B x
  let pref : ℕ → List B.toBinNTM.Trans := Nat.rec pExp (fun k acc => acc ++ seg k)
  have hprefLen : ∀ k, k ≤ (pref k).length := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      change k + 1 ≤ (pref k ++ seg k).length
      have := hsegLen k; simp; omega
  have hprefSpec : ∀ k,
      B.toBinNTM.ValidRun x (pref k) ∧
      B.toBinNTM.execCfg (B.toBinNTM.initCfg x) (pref k) =
        ⟨blockTape B (bigCfg k).tape (bigR k), 1 + (bigCfg k).head * B.blockWidth,
          .execRead (bigCfg k).state ⟨0, by omega⟩ none⟩ := by
    intro k; induction k with
    | zero => exact ⟨hvExp, by simpa [pref, bigCfg, bigR, BigNTM.initCfg_tape_eq] using hxExp⟩
    | succ k ih =>
      refine ⟨BinNTM.validRunFrom_append.mpr ⟨ih.1, by rw [ih.2]; exact hsegVal k⟩,
        by rw [BinNTM.execCfg_append, ih.2]; exact hsegExec k⟩
  have hprefMonoLen : ∀ a b, a ≤ b → (pref a).length ≤ (pref b).length := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      change (pref a).length ≤ (pref (a + d) ++ seg (a + d)).length; simp; omega
  have hprefMonoAdd : ∀ a d i (hi : i < (pref a).length),
      (pref a)[i]'hi =
        (pref (a + d))[i]'(lt_of_lt_of_le hi (hprefMonoLen a (a + d) (Nat.le_add_right _ _))) := by
    intro a d
    induction d with
    | zero => intro i _; rfl
    | succ d ih =>
      intro i hi
      have hi' : i < (pref (a + d)).length :=
        lt_of_lt_of_le hi (hprefMonoLen a (a + d) (Nat.le_add_right _ _))
      rw [ih i hi]
      change (pref (a + d))[i]'hi' = (pref (a + d) ++ seg (a + d))[i]'_
      exact (List.getElem_append_left hi').symm
  let δBin : ℕ → B.toBinNTM.Trans := fun i =>
    (pref (i + 1))[i]'(by have := hprefLen (i + 1); omega)
  refine ⟨δBin, fun n => ?_⟩
  have htake : (List.range n).map δBin = (pref n).take n := by
    apply List.ext_getElem
    · have := hprefLen n; simp; omega
    · intro i hi1 _
      have hin : i < n := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, δBin]
      have hEq : (i + 1) + (n - (i + 1)) = n := by omega
      have h := hprefMonoAdd (i + 1) (n - (i + 1)) i (by have := hprefLen (i + 1); omega)
      simpa [hEq] using h
  rw [htake]
  exact BinNTM.validRunFrom_take (hprefSpec n).1 n

/-- Immortality is preserved by the binary block compiler. -/
theorem BigNTM.toBinNTM_immortal (h : B.Immortal) : B.toBinNTM.Immortal :=
  fun x => B.toBinNTM_hasInfiniteRun x (h x)

/-- Backward soundness and linear step bound for `B.extractBigRun`: every valid binary run `deltas`
of `B.toBinNTM` on `x` extracts to a valid `BigNTM` run of `B` on `x` whose length is within a
constant factor of `deltas.length` past the quadratic expansion overhead. -/
theorem BigNTM.toBinNTM_extractBigRun_spec (x : List Bool) (deltas : List B.toBinNTM.Trans)
    (hVal : B.toBinNTM.ValidRun x deltas) :
    B.ValidRun x (B.extractBigRun deltas) ∧
    deltas.length ≤ (2 * B.blockWidth + 6) * (x.length + 1) ^ 2 +
      (5 * B.blockWidth + 4) * ((B.extractBigRun deltas).length + 1) := by
  have hb2 := blockWidth_ge_two B
  have hloop : ∀ (n : ℕ) (l : List B.toBinNTM.Trans) (tp : ℕ → B.Sym) (R pos : ℕ) (q : B.Q),
      l.length ≤ n → pos ≤ R → (∀ j, R ≤ j → tp j = B.blank) →
      B.toBinNTM.ValidRunFrom ⟨blockTape B tp R, 1 + pos * B.blockWidth,
        .execRead q ⟨0, by omega⟩ none⟩ l →
      B.ValidRunFrom ⟨tp, pos, q⟩ (B.extractBigRun l) ∧
      l.length ≤ (5 * B.blockWidth + 4) * ((B.extractBigRun l).length + 1) := by
    intro n; induction n with
    | zero =>
      intro l _ _ _ _ hl _ _ _
      cases l with | nil => exact ⟨trivial, by simp [BigNTM.extractBigRun]⟩ | cons _ _ => simp at hl
    | succ n ih =>
      intro l tp R pos q hlen hpos hblank hlVal
      obtain ⟨pR, hpRlen, hpRext, _, _, hpRforce⟩ := execRead_det B tp R pos q hpos hblank
      rcases hpRforce l hlVal with ⟨hlt, hpref⟩ | ⟨l₁, rfl, hl₁Val⟩
      · rw [extractBigRun_eq_nil_of_prefix B hpref hpRext]; exact ⟨trivial, by simp; omega⟩
      · cases l₁ with
        | nil => simp only [List.append_nil, hpRext]; exact ⟨trivial, by simp; omega⟩
        | cons trA l₂ =>
          rcases trA with ⟨qA, aA, qW, w0, dA⟩
          obtain ⟨hqA, haA, hmemA, hl₂Val⟩ := hl₁Val; subst hqA
          simp only [BigNTM.toBinNTM, binSimTrans] at hmemA
          obtain ⟨⟨q', a', mv⟩, htr, hEqA⟩ := List.mem_map.mp hmemA
          injection hEqA with h1 h2; injection h2 with h2a h2b; subst h1; subst h2a; subst h2b
          let trBig : B.Trans := (q, tp pos, q', a', mv)
          let trFull : B.toBinNTM.Trans := (.execApply q (tp pos), aA,
            .execWrite ⟨1, by omega⟩ q' a' mv, some (encSymBit B a' ⟨0, by omega⟩), .R)
          have hextA : extractBigTrans B trFull = some trBig := rfl
          obtain ⟨pW, hpWlen, hpWext, _, _, hpWforce⟩ := execWriteMove_det B tp R pos q' a' mv hpos
          rcases hpWforce l₂ hl₂Val with ⟨hltW, hprefW⟩ | ⟨l₃, rfl, hl₃Val⟩
          · have hext₂ := extractBigRun_eq_nil_of_prefix B hprefW hpWext
            have hextAll : B.extractBigRun (pR ++ trFull :: l₂) = [trBig] := by
              simp only [BigNTM.extractBigRun, List.filterMap_append, List.filterMap_cons, hextA]
              change B.extractBigRun pR ++ trBig :: B.extractBigRun l₂ = [trBig]
              rw [hpRext, hext₂]; rfl
            change B.ValidRunFrom ⟨tp, pos, q⟩ (B.extractBigRun (pR ++ trFull :: l₂)) ∧
              (pR ++ trFull :: l₂).length ≤
                (5 * B.blockWidth + 4) * ((B.extractBigRun (pR ++ trFull :: l₂)).length + 1)
            rw [hextAll]; exact ⟨⟨rfl, rfl, htr, trivial⟩, by simp; omega⟩
          · have hlen₃ : l₃.length ≤ n := by simp at hlen; omega
            have hpos' : mv.apply pos ≤ max R (pos + 1) := by
              cases mv <;> simp; omega
            have hblank' : ∀ j, max R (pos + 1) ≤ j →
                (if j = pos then a' else tp j) = B.blank := fun j hj => by
              simp only [show j ≠ pos by omega, ↓reduceIte]; exact hblank j (by omega)
            obtain ⟨hv₃, hl₃⟩ := ih l₃ (fun i => if i = pos then a' else tp i)
              (max R (pos + 1)) (mv.apply pos) q' hlen₃ hpos' hblank' hl₃Val
            have hextAll : B.extractBigRun (pR ++ trFull :: (pW ++ l₃)) =
                trBig :: B.extractBigRun l₃ := by
              simp only [BigNTM.extractBigRun, List.filterMap_append, List.filterMap_cons, hextA]
              change B.extractBigRun pR ++ trBig :: (B.extractBigRun pW ++ B.extractBigRun l₃) = _
              rw [hpRext, hpWext]; rfl
            change B.ValidRunFrom ⟨tp, pos, q⟩ (B.extractBigRun (pR ++ trFull :: (pW ++ l₃))) ∧
              (pR ++ trFull :: (pW ++ l₃)).length ≤ (5 * B.blockWidth + 4) *
                ((B.extractBigRun (pR ++ trFull :: (pW ++ l₃))).length + 1)
            rw [hextAll]
            refine ⟨⟨rfl, rfl, htr, hv₃⟩, ?_⟩
            simp only [List.length_append, List.length_cons] at hl₃ ⊢; nlinarith
  obtain ⟨pExp, hpExpLen, hpExpExt, _, _, hpExpForce⟩ := expPhase_det B x
  rcases hpExpForce deltas hVal with ⟨hlt, hpref⟩ | ⟨l₁, rfl, hl₁Val⟩
  · rw [extractBigRun_eq_nil_of_prefix B hpref hpExpExt]; exact ⟨trivial, by omega⟩
  · have hblank0 : ∀ j, x.length ≤ j → B.initTape x j = B.blank := fun j hj => B.initTape_of_ge x hj
    obtain ⟨hv₁, hl₁⟩ := hloop l₁.length l₁ (B.initTape x) x.length 0 B.q0
      le_rfl (Nat.zero_le _) hblank0 (by simpa using hl₁Val)
    have hextAll : B.extractBigRun (pExp ++ l₁) = B.extractBigRun l₁ := by
      simp only [BigNTM.extractBigRun, List.filterMap_append]
      change B.extractBigRun pExp ++ B.extractBigRun l₁ = _
      rw [hpExpExt, List.nil_append]; rfl
    rw [hextAll]; exact ⟨hv₁, by simp; omega⟩

/-- Extracting a `BigNTM` run from a binary run of `B.toBinNTM` is polynomial-time computable. -/
theorem BigNTM.computableInPolyTime_extractBigRun :
    ComputableInPolyTime B.extractBigRun (encList B.toBinNTM.encTrans)
      (encList (encFinite B.Trans)) := by
  have hfm : ComputableInPolyTime
      (fun deltas : List B.toBinNTM.Trans =>
        deltas.flatMap fun tr => (extractBigTrans B tr).toList)
      (encList B.toBinNTM.encTrans) (encList (encFinite B.Trans)) :=
    ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id'
      ((ComputableInPolyTime.of_finite (fun tr : B.toBinNTM.Trans =>
        (extractBigTrans B tr).toList)).comp
        (ComputableInPolyTime.snd (encList B.toBinNTM.encTrans) B.toBinNTM.encTrans))
  have hEq : (fun deltas : List B.toBinNTM.Trans =>
      deltas.flatMap fun tr => (extractBigTrans B tr).toList) = B.extractBigRun := by
    funext deltas; dsimp only [BigNTM.extractBigRun]
    induction deltas with
    | nil => rfl
    | cons tr rest ih =>
      simp only [List.flatMap_cons, List.filterMap_cons]; cases extractBigTrans B tr <;> simp [ih]
  rw [← hEq]; exact hfm

end BinaryCompiler

end Papers.arxiv_2504_04639
