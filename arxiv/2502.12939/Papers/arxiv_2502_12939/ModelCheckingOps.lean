module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.FlowProg
public import Papers.arxiv_2502_12939.ModelCheckingEnc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section-3 `K`-TM Alphabet, `K`-Stack Operations, and Non-Destructive `π`-Indexing

This module defines the finite tape alphabet `MCAlpha`, 4-register set `MCReg`, and `K`-valued
primitives used across Section 3 of `arXiv:2502.12939`:

* `KStackAt`: invariant for the leftward-growing `K`-stack in `[-d .. -1]` bounded by `kSep` at `0`.
* `pushKConst`, `pushKReg`, `popKBinArith`, `popKBinCmp`, `outputTopK`, `outputTopKNonzero`,
  `outputConst`, `initOneReg`.
* `readPiFromIdx`: non-destructive `π[idx]` lookup saving/restoring overwritten `K`-cells via
  `rSave` and `0 + r = r`, pushing `π[idx]` onto the `K`-stack.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Section-3 Tape Alphabet `MCAlpha` and Registers `MCReg` -/

/-- Binary connective/comparison tags stored in-place on active AST ancestors during DFS. -/
inductive BinOp : Type
  | and
  | or
  | cmpEq
  | cmpNeq
  | cmpLe
  | cmpNle
  deriving DecidableEq

namespace BinOp

/-- Map `BinOp` to `Fin 6`. -/
@[expose] def toFin : BinOp → Fin 6
  | .and => 0 | .or => 1 | .cmpEq => 2 | .cmpNeq => 3 | .cmpLe => 4 | .cmpNle => 5

/-- Inverse map `Fin 6 → BinOp`. -/
@[expose] def ofFin (i : Fin 6) : BinOp :=
  match i.val with
  | 0 => .and | 1 => .or | 2 => .cmpEq | 3 => .cmpNeq | 4 => .cmpLe | _ => .cmpNle

theorem ofFin_toFin (b : BinOp) : ofFin (toFin b) = b := by cases b <;> rfl
theorem toFin_ofFin (i : Fin 6) : toFin (ofFin i) = i := by fin_cases i <;> rfl

instance instFintype : Fintype BinOp :=
  Fintype.ofEquiv (Fin 6) ⟨ofFin, toFin, toFin_ofFin, ofFin_toFin⟩

/-- Corresponding `HdrTok` for each binary operator. -/
@[expose] def toHdrTok : BinOp → HdrTok
  | .and => .tAnd
  | .or => .tOr
  | .cmpEq => .tCmpEq
  | .cmpNeq => .tCmpNeq
  | .cmpLe => .tCmpLe
  | .cmpNle => .tCmpNle

@[simp] theorem toHdrTok_and : BinOp.and.toHdrTok = .tAnd := rfl
@[simp] theorem toHdrTok_or : BinOp.or.toHdrTok = .tOr := rfl
@[simp] theorem toHdrTok_cmpEq : BinOp.cmpEq.toHdrTok = .tCmpEq := rfl
@[simp] theorem toHdrTok_cmpNeq : BinOp.cmpNeq.toHdrTok = .tCmpNeq := rfl
@[simp] theorem toHdrTok_cmpLe : BinOp.cmpLe.toHdrTok = .tCmpLe := rfl
@[simp] theorem toHdrTok_cmpNle : BinOp.cmpNle.toHdrTok = .tCmpNle := rfl

end BinOp

/-- Structural control and marker symbols of the Section-3 `K`-TM work tape. -/
inductive MCSym : Type
  | blank
  | kSep
  | pad
  | piStart
  | piMark
  | wSep
  | hdrEnd
  | hdrEndCur
  | mQuantEx
  | mQuantAll
  | mAtomPos
  | mAtomNeg
  | envWorkStart
  | envEnd
  | qRem
  | uMark
  | qStart
  | qEnd
  | valHit
  | idxStart
  | idxSep
  | idxEnd
  | vMark
  | argMark
  | flagOk
  | flagErr
  | copyMark
  | varMark
  deriving DecidableEq

namespace MCSym

/-- Bijection `MCSym → Fin 28`. -/
@[expose] def toFin : MCSym → Fin 28
  | .blank => 0 | .kSep => 1 | .pad => 2 | .piStart => 3 | .piMark => 4 | .wSep => 5
  | .hdrEnd => 6 | .hdrEndCur => 7 | .mQuantEx => 8 | .mQuantAll => 9 | .mAtomPos => 10
  | .mAtomNeg => 11 | .envWorkStart => 12 | .envEnd => 13 | .qRem => 14 | .uMark => 15
  | .qStart => 16 | .qEnd => 17 | .valHit => 18 | .idxStart => 19 | .idxSep => 20
  | .idxEnd => 21 | .vMark => 22 | .argMark => 23 | .flagOk => 24 | .flagErr => 25
  | .copyMark => 26 | .varMark => 27

/-- Inverse bijection `Fin 28 → MCSym`. -/
@[expose] def ofFin (i : Fin 28) : MCSym :=
  match i.val with
  | 0 => .blank | 1 => .kSep | 2 => .pad | 3 => .piStart | 4 => .piMark | 5 => .wSep
  | 6 => .hdrEnd | 7 => .hdrEndCur | 8 => .mQuantEx | 9 => .mQuantAll | 10 => .mAtomPos
  | 11 => .mAtomNeg | 12 => .envWorkStart | 13 => .envEnd | 14 => .qRem | 15 => .uMark
  | 16 => .qStart | 17 => .qEnd | 18 => .valHit | 19 => .idxStart | 20 => .idxSep
  | 21 => .idxEnd | 22 => .vMark | 23 => .argMark | 24 => .flagOk | 25 => .flagErr
  | 26 => .copyMark | _ => .varMark

theorem ofFin_toFin (s : MCSym) : ofFin (toFin s) = s := by cases s <;> rfl
theorem toFin_ofFin (i : Fin 28) : toFin (ofFin i) = i := by fin_cases i <;> rfl

instance instFintype : Fintype MCSym :=
  Fintype.ofEquiv (Fin 28) ⟨ofFin, toFin, toFin_ofFin, ofFin_toFin⟩

end MCSym

/-- Full finite tape alphabet of the Section-3 model-checking `K`-TM. -/
inductive MCAlpha : Type
  | sym (s : MCSym)
  | tok (t : HdrTok) (cur : Bool)
  | mBin (second : Bool) (op : BinOp)
  deriving DecidableEq

namespace MCAlpha

instance instFintype : Fintype MCAlpha :=
  Fintype.ofEquiv (MCSym ⊕ (HdrTok × Bool) ⊕ (Bool × BinOp))
    { toFun
        | .inl s => .sym s
        | .inr (.inl (t, c)) => .tok t c
        | .inr (.inr (b, op)) => .mBin b op
      invFun
        | .sym s => .inl s
        | .tok t c => .inr (.inl (t, c))
        | .mBin b op => .inr (.inr (b, op))
      left_inv := fun x => by rcases x with s | ⟨t, c⟩ | ⟨b, op⟩ <;> rfl
      right_inv := fun x => by cases x <;> rfl }

/-- Designated blank symbol of `MCAlpha`. -/
abbrev blank : MCAlpha := .sym .blank

end MCAlpha

/-- The 4 registers of the Section-3 model-checking `K`-TM. -/
inductive MCReg : Type
  | rZero
  | rOne
  | rSave
  | rOp
  deriving DecidableEq

namespace MCReg

/-- Map an `MCReg` register into `Fin 4`. -/
@[expose] def toFin : MCReg → Fin 4
  | .rZero => 0 | .rOne => 1 | .rSave => 2 | .rOp => 3

/-- Inverse mapping from `Fin 4` back to `MCReg`. -/
@[expose] def ofFin (i : Fin 4) : MCReg :=
  match i.val with
  | 0 => .rZero | 1 => .rOne | 2 => .rSave | _ => .rOp

theorem ofFin_toFin (r : MCReg) : ofFin (toFin r) = r := by cases r <;> rfl
theorem toFin_ofFin (i : Fin 4) : toFin (ofFin i) = i := by fin_cases i <;> rfl

instance instFintype : Fintype MCReg :=
  Fintype.ofEquiv (Fin 4) ⟨ofFin, toFin, toFin_ofFin, ofFin_toFin⟩

end MCReg

/-- Shorthand for a `FlowProg` over the Section-3 tape alphabet and 4 registers. -/
abbrev MCProg (K : Type u) [Semiring K] (bo : BranchOrder K) :=
  FlowProg K bo MCAlpha MCAlpha.blank MCReg

/-- Predicate testing whether a tape cell equals `.inl c`. -/
@[expose] def isSym (c : MCAlpha) : MCAlpha ⊕ Unit → Bool
  | .inl g => decide (g = c)
  | .inr () => false

@[simp] theorem isSym_inl_eq_true (c g : MCAlpha) : isSym c (.inl g) = true ↔ g = c := by
  simp [isSym]
@[simp] theorem isSym_inl_eq_false (c g : MCAlpha) : isSym c (.inl g) = false ↔ g ≠ c := by
  simp [isSym]
@[simp] theorem isSym_inr (c : MCAlpha) : isSym c (.inr ()) = false := rfl
theorem isSym_inl_decide (c g : MCAlpha) : isSym c (.inl g) = decide (g = c) := rfl
theorem isSym_eq (c : MCAlpha) (x : MCAlpha ⊕ Unit) :
    isSym c x = match x with | .inl g => decide (g = c) | .inr () => false := rfl

/-- Predicate testing whether a tape cell is a `K` value. -/
@[expose] def isK : MCAlpha ⊕ Unit → Bool
  | .inl _ => false
  | .inr () => true

/-- Predicate testing whether a tape cell is NOT a `K` value. -/
@[expose] def isNotK : MCAlpha ⊕ Unit → Bool
  | .inl _ => true
  | .inr () => false

/-! ### `K`-Stack Layout and Operations (`[-d .. -1]`, bounded by `kSep` at `0`) -/

/-- `KStackAt T stk` asserts that the `K`-value stack `stk` (head = top of stack) is stored in
cells `[-stk.length .. -1]` as `stk.reverse`, cell `0` holds `.sym .kSep`, and every cell
`< -stk.length` holds `MCAlpha.blank`. -/
def KStackAt {K : Type u} (T : ℤ → MCAlpha ⊕ K) (stk : List K) : Prop :=
  T 0 = .inl (.sym .kSep) ∧
  (∀ k : ℕ, (hk : k < stk.length) → T (-(k + 1 : ℤ)) = .inr (stk.reverse[k]'(by simpa using hk))) ∧
  (∀ i : ℤ, i < -(stk.length : ℤ) → T i = .inl MCAlpha.blank)

theorem KStackAt.top {K : Type u} {T : ℤ → MCAlpha ⊕ K} {v : K} {stk : List K}
    (h : KStackAt T (v :: stk)) : T (-(stk.length + 1 : ℤ)) = .inr v := by
  have hk : stk.length < (v :: stk).length := by simp
  have h1 := h.2.1 stk.length hk
  simpa [List.reverse_cons] using h1

theorem KStackAt.push {K : Type u} {T : ℤ → MCAlpha ⊕ K} {stk : List K} (v : K)
    (h : KStackAt T stk) :
    KStackAt (Function.update T (-(stk.length + 1 : ℤ)) (.inr v)) (v :: stk) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.1
  · intro k hk
    simp only [List.length_cons] at hk
    by_cases hkeq : k = stk.length
    · subst hkeq
      rw [Function.update_self]
      simp [List.reverse_cons]
    · have hklt : k < stk.length := by omega
      rw [Function.update_of_ne (by omega), h.2.1 k hklt]
      simp only [List.reverse_cons]
      rw [List.getElem_append_left (by simpa using hklt)]
  · intro i hi
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hi
    rw [Function.update_of_ne (by omega)]
    exact h.2.2 i (by omega)

theorem KStackAt.pop {K : Type u} {T : ℤ → MCAlpha ⊕ K} {v : K} {stk : List K}
    (h : KStackAt T (v :: stk)) :
    KStackAt (Function.update T (-(stk.length + 1 : ℤ)) (.inl MCAlpha.blank)) stk := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.1
  · intro k hk
    rw [Function.update_of_ne (by omega)]
    have h1 := h.2.1 k (by simp; omega)
    simp only [List.reverse_cons] at h1
    rw [List.getElem_append_left (by simpa using hk)] at h1
    exact h1
  · intro i hi
    by_cases hieq : i = -(stk.length + 1 : ℤ)
    · subst hieq; rw [Function.update_self]
    · rw [Function.update_of_ne hieq]
      exact h.2.2 i (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega)

theorem KStackAt.replaceTop {K : Type u} {T : ℤ → MCAlpha ⊕ K} {v : K} {stk : List K} (v' : K)
    (h : KStackAt T (v :: stk)) :
    KStackAt (Function.update T (-(stk.length + 1 : ℤ)) (.inr v')) (v' :: stk) := by
  have hp := h.pop.push v'
  simpa only [Function.update_idem] using hp

theorem KStackAt.update_pos {K : Type u} {T : ℤ → MCAlpha ⊕ K} {stk : List K}
    (h : KStackAt T stk) {p : ℤ} (hp : 1 ≤ p) (val : MCAlpha ⊕ K) :
    KStackAt (Function.update T p val) stk := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.1
  · intro k hk; rw [Function.update_of_ne (by omega)]; exact h.2.1 k hk
  · intro i hi; rw [Function.update_of_ne (by omega)]; exact h.2.2 i hi

theorem KStackAt.congr_nonpos {K : Type u} {T₁ T₂ : ℤ → MCAlpha ⊕ K} {stk : List K}
    (h : KStackAt T₁ stk) (heq : ∀ i : ℤ, i ≤ 0 → T₂ i = T₁ i) : KStackAt T₂ stk :=
  ⟨by rw [heq 0 (le_refl 0)]; exact h.1,
   fun k hk => by rw [heq _ (by omega)]; exact h.2.1 k hk,
   fun i hi => by rw [heq i (by omega)]; exact h.2.2 i hi⟩

theorem KStackAt.sep {K : Type u} {T : ℤ → MCAlpha ⊕ K} {stk : List K} (h : KStackAt T stk) :
    T 0 = .inl (.sym .kSep) := h.1

theorem KStackAt.get {K : Type u} {T : ℤ → MCAlpha ⊕ K} {stk : List K} (h : KStackAt T stk)
    (k : ℕ) (hk : k < stk.length) :
    T (-(k + 1 : ℤ)) = .inr (stk.reverse[k]'(by simpa using hk)) := h.2.1 k hk

theorem KStackAt.blank {K : Type u} {T : ℤ → MCAlpha ⊕ K} {stk : List K} (h : KStackAt T stk)
    (i : ℤ) (hi : i < -(stk.length : ℤ)) : T i = .inl MCAlpha.blank := h.2.2 i hi

theorem KStackAt.mk_empty {K : Type u} {T : ℤ → MCAlpha ⊕ K} (h0 : T 0 = .inl (.sym .kSep))
    (hbl : ∀ i : ℤ, i < 0 → T i = .inl MCAlpha.blank) : KStackAt T [] :=
  ⟨h0, (fun _ hk => by cases hk), fun i hi => hbl i (by simpa using hi)⟩

section KStackOps

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- Move the tape head by `sh` in `MCProg`. -/
abbrev mcMove (sh : KTMShift) : MCProg K bo := FlowProg.move .rZero sh
/-- Write tape symbol `g` and shift by `sh` in `MCProg`. -/
abbrev mcWriteSym (g : MCAlpha) (sh : KTMShift) : MCProg K bo := FlowProg.writeSym .rZero g sh
/-- Write semiring constant `c` and shift by `sh` in `MCProg`. -/
abbrev mcWriteConst (c : K) (sh : KTMShift) : MCProg K bo := FlowProg.writeConst .rZero c sh
/-- Load the current tape `K`-value into register `r` and shift by `sh` in `MCProg`. -/
abbrev mcLoadReg (r : MCReg) (sh : KTMShift) : MCProg K bo := FlowProg.loadReg r sh
/-- Apply semiring arithmetic `aop` between register `r` and the current tape cell in `MCProg`. -/
abbrev mcArithK (aop : KTMArithOp) (r : MCReg) (sh : KTMShift) : MCProg K bo :=
  FlowProg.arithK aop r sh
/-- Write the value of register `r` to the tape and shift by `sh` in `MCProg`. -/
abbrev mcRestore (r : MCReg) (sh : KTMShift) : MCProg K bo := FlowProg.restoreFromReg .rZero r sh
/-- Scan right until `stop` holds in `MCProg`. -/
abbrev mcScanR (stop : MCAlpha ⊕ Unit → Bool) : MCProg K bo := FlowProg.scanRight .rZero stop
/-- Scan left until `stop` holds in `MCProg`. -/
abbrev mcScanL (stop : MCAlpha ⊕ Unit → Bool) : MCProg K bo := FlowProg.scanLeft .rZero stop
/-- Branch on a semiring comparison `op` between the current tape cell and register `r`. -/
abbrev mcIteK (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (r : MCReg)
    (P₁ P₂ : MCProg K bo) : MCProg K bo := FlowProg.iteK op hop r P₁ P₂
/-- Loop `body` while `cond` holds on the current tape cell in `MCProg`. -/
abbrev mcWhile (cond : MCAlpha ⊕ Unit → Bool) (body : MCProg K bo) : MCProg K bo :=
  FlowProg.whileCell .rZero cond body

/-- Push a `K`-constant `c` onto the `K`-stack (starting and ending at `kSep` = cell `0`). -/
def pushKConst (c : K) : MCProg K bo :=
  (mcMove .right).seq <|
  (mcScanL isNotK).seq <|
  (mcWriteConst c .left).seq <|
  mcScanR (isSym (.sym .kSep))

theorem runs_pushKConst (c : K) (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (stk : List K)
    (hstk : KStackAt T stk) :
    (pushKConst (K := K) (bo := bo) c).Runs regs T 0
      regs (Function.update T (-(stk.length + 1 : ℤ)) (.inr c)) 0
      (-(stk.length + 1 : ℤ)) 0 (2 * stk.length + 4) := by
  set d := stk.length
  set T' := Function.update T (-(d + 1 : ℤ)) (.inr c)
  have h1 := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
    .rZero .right regs T 0
  have h2 := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero isNotK regs T (-1) d
    (fun k hk => by
      have heq : (-1 : ℤ) - (k : ℤ) = -(k + 1 : ℤ) := by omega
      rw [heq, hstk.2.1 k hk]; rfl)
    (by
      have heq : (-1 : ℤ) - (d : ℤ) = -(d + 1 : ℤ) := by omega
      rw [heq, hstk.2.2 _ (by omega)]; rfl)
  have h3 := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
    .rZero c .left regs T (-(d + 1 : ℤ))
  have h4 := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero (isSym (.sym .kSep)) regs T' (-d : ℤ) d
    (fun k hk => by
      have heq : -(d : ℤ) + (k : ℤ) = -(((d - 1 - k : ℕ) : ℤ) + 1) := by omega
      have hne : -(d : ℤ) + (k : ℤ) ≠ -(d + 1 : ℤ) := by omega
      dsimp only [T']
      rw [Function.update_of_ne hne, heq, hstk.2.1 (d - 1 - k) (by omega)]; rfl)
    (by
      have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
      dsimp only [T']
      rw [heq, Function.update_of_ne (by omega), hstk.1]; rfl)
  have h1' : (mcMove (K := K) (bo := bo) .right).Runs regs T 0 regs T (-1) (-(d + 1 : ℤ)) 0 1 := by
    refine (h1.mono_band ?_ ?_)
    · simp
    · simp
  have h2' : (mcScanL (K := K) (bo := bo) isNotK).Runs regs T (-1) regs T (-(d + 1 : ℤ))
      (-(d + 1 : ℤ)) 0 (d + 1) := by
    have heq : (-1 : ℤ) - (d : ℤ) = -(d + 1 : ℤ) := by omega
    rw [heq] at h2
    exact h2.mono_band (le_refl _) (by omega)
  have h3' : (mcWriteConst (K := K) (bo := bo) c .left).Runs regs T (-(d + 1 : ℤ)) regs T' (-d : ℤ)
      (-(d + 1 : ℤ)) 0 1 := by
    have heq : -(d + 1 : ℤ) + KTMShift.left.delta = -(d : ℤ) := by simp
    rw [heq] at h3
    exact h3.mono_band (by omega) (by omega)
  have h4' : (mcScanR (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T' (-d : ℤ) regs T' 0
      (-(d + 1 : ℤ)) 0 (d + 1) := by
    have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
    rw [heq] at h4
    exact h4.mono_band (by omega) (le_refl _)
  have htot := h1'.seq (h2'.seq (h3'.seq h4'))
  have ht : 1 + (d + 1 + (1 + (d + 1))) = 2 * d + 4 := by omega
  rwa [ht] at htot

/-- Push register `r`'s value onto the `K`-stack (starting and ending at `kSep` = cell `0`). -/
def pushKReg (r : MCReg) : MCProg K bo :=
  (mcMove .right).seq <|
  (mcScanL isNotK).seq <|
  (mcRestore r .left).seq <|
  mcScanR (isSym (.sym .kSep))

theorem runs_pushKReg (r : MCReg) (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (stk : List K)
    (hstk : KStackAt T stk) :
    (pushKReg (K := K) (bo := bo) r).Runs regs T 0
      regs (Function.update T (-(stk.length + 1 : ℤ)) (.inr (regs r))) 0
      (-(stk.length + 1 : ℤ)) 0 (2 * stk.length + 5) := by
  set d := stk.length
  set T' := Function.update T (-(d + 1 : ℤ)) (.inr (regs r))
  have h1 := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
    .rZero .right regs T 0
  have h2 := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero isNotK regs T (-1) d
    (fun k hk => by
      have heq : (-1 : ℤ) - (k : ℤ) = -(k + 1 : ℤ) := by omega
      rw [heq, hstk.2.1 k hk]; rfl)
    (by
      have heq : (-1 : ℤ) - (d : ℤ) = -(d + 1 : ℤ) := by omega
      rw [heq, hstk.2.2 _ (by omega)]; rfl)
  have h3 := FlowProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := MCAlpha)
    (blank := MCAlpha.blank) .rZero r .left regs T (-(d + 1 : ℤ))
  have h4 := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
    .rZero (isSym (.sym .kSep)) regs T' (-d : ℤ) d
    (fun k hk => by
      have heq : -(d : ℤ) + (k : ℤ) = -(((d - 1 - k : ℕ) : ℤ) + 1) := by omega
      have hne : -(d : ℤ) + (k : ℤ) ≠ -(d + 1 : ℤ) := by omega
      dsimp only [T']
      rw [Function.update_of_ne hne, heq, hstk.2.1 (d - 1 - k) (by omega)]; rfl)
    (by
      have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
      dsimp only [T']
      rw [heq, Function.update_of_ne (by omega), hstk.1]; rfl)
  have h1' : (mcMove (K := K) (bo := bo) .right).Runs regs T 0 regs T (-1) (-(d + 1 : ℤ)) 0 1 := by
    refine (h1.mono_band ?_ ?_)
    · simp
    · simp
  have h2' : (mcScanL (K := K) (bo := bo) isNotK).Runs regs T (-1) regs T (-(d + 1 : ℤ))
      (-(d + 1 : ℤ)) 0 (d + 1) := by
    have heq : (-1 : ℤ) - (d : ℤ) = -(d + 1 : ℤ) := by omega
    rw [heq] at h2
    exact h2.mono_band (le_refl _) (by omega)
  have h3' : (mcRestore (K := K) (bo := bo) r .left).Runs regs T (-(d + 1 : ℤ)) regs T' (-d : ℤ)
      (-(d + 1 : ℤ)) 0 2 := by
    have heq : -(d + 1 : ℤ) + KTMShift.left.delta = -(d : ℤ) := by simp
    rw [heq] at h3
    exact h3.mono_band (by omega) (by omega)
  have h4' : (mcScanR (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T' (-d : ℤ) regs T' 0
      (-(d + 1 : ℤ)) 0 (d + 1) := by
    have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
    rw [heq] at h4
    exact h4.mono_band (by omega) (le_refl _)
  have htot := h1'.seq (h2'.seq (h3'.seq h4'))
  have ht : 1 + (d + 1 + (2 + (d + 1))) = 2 * d + 5 := by omega
  rwa [ht] at htot

/-- Pop top two values `(v₂ :: v₁ :: stk)` from the `K`-stack and replace them with
`aop.apply v₁ v₂ :: stk` (starting and ending at `kSep` = cell `0`). Modifies only `rOp`. -/
def popKBinArith (aop : KTMArithOp) : MCProg K bo :=
  (mcMove .right).seq <|
  (mcScanL isNotK).seq <|
  (mcMove .left).seq <|
  (mcLoadReg .rOp .stay).seq <|
  (mcWriteSym MCAlpha.blank .left).seq <|
  (mcArithK aop .rOp .left).seq <|
  mcScanR (isSym (.sym .kSep))

theorem runs_popKBinArith (aop : KTMArithOp) (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    (v₂ v₁ : K) (stk : List K) (hstk : KStackAt T (v₂ :: v₁ :: stk)) :
    let T1 := Function.update T (-(stk.length + 2 : ℤ)) (.inl MCAlpha.blank)
    let T2 := Function.update T1 (-(stk.length + 1 : ℤ)) (.inr (aop.apply v₁ v₂))
    (popKBinArith (K := K) (bo := bo) aop).Runs regs T 0
      (Function.update regs .rOp v₂) T2 0 (-(stk.length + 3 : ℤ)) 0 (2 * stk.length + 9) := by
  dsimp only
  set d := stk.length
  set T1 := Function.update T (-(d + 2 : ℤ)) (.inl MCAlpha.blank)
  set T2 := Function.update T1 (-(d + 1 : ℤ)) (.inr (aop.apply v₁ v₂))
  have hlen : (v₂ :: v₁ :: stk).length = d + 2 := by simp [d]
  have hv2 : T (-(d + 2 : ℤ)) = .inr v₂ := by
    have := hstk.top; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at this; exact this
  have hstk1 : KStackAt T1 (v₁ :: stk) := by
    have := hstk.pop; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at this; exact this
  have hv1 : T1 (-(d + 1 : ℤ)) = .inr v₁ := hstk1.top
  have hstk2 : KStackAt T2 (aop.apply v₁ v₂ :: stk) := hstk1.replaceTop (aop.apply v₁ v₂)
  have h1 : (mcMove (K := K) (bo := bo) .right).Runs regs T 0 regs T (-1) (-(d + 3 : ℤ)) 0 1 := by
    refine ((FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .right regs T 0).mono_band ?_ ?_)
    · simp
    · simp
  have h2 : (mcScanL (K := K) (bo := bo) isNotK).Runs regs T (-1) regs T (-(d + 3 : ℤ))
      (-(d + 3 : ℤ)) 0 (d + 3) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero isNotK regs T (-1) (d + 2)
      (fun k hk => by
        have heq : (-1 : ℤ) - (k : ℤ) = -(k + 1 : ℤ) := by omega
        rw [heq, hstk.2.1 k (by omega)]; rfl)
      (by
        have heq : (-1 : ℤ) - ((d + 2 : ℕ) : ℤ) = -(d + 3 : ℤ) := by omega
        rw [heq, hstk.2.2 _ (by rw [hlen]; omega)]; rfl)
    have heq : (-1 : ℤ) - ((d + 2 : ℕ) : ℤ) = -(d + 3 : ℤ) := by omega
    rw [heq] at hsc
    exact hsc.mono_band (le_refl _) (by omega)
  have h3 : (mcMove (K := K) (bo := bo) .left).Runs regs T (-(d + 3 : ℤ)) regs T (-(d + 2 : ℤ))
      (-(d + 3 : ℤ)) 0 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T (-(d + 3 : ℤ))
    have heq : -(d + 3 : ℤ) + KTMShift.left.delta = -(d + 2 : ℤ) := by simp; omega
    rw [heq] at hm
    exact hm.mono_band (by omega) (by omega)
  have h4 : (mcLoadReg (K := K) (bo := bo) .rOp .stay).Runs regs T (-(d + 2 : ℤ))
      (Function.update regs .rOp v₂) T (-(d + 2 : ℤ)) (-(d + 3 : ℤ)) 0 1 := by
    have hl := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rOp .stay regs T (-(d + 2 : ℤ)) hv2
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hl
    exact hl.mono_band (by omega) (by omega)
  have h5 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .left).Runs
      (Function.update regs .rOp v₂) T (-(d + 2 : ℤ))
      (Function.update regs .rOp v₂) T1 (-(d + 1 : ℤ)) (-(d + 3 : ℤ)) 0 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero MCAlpha.blank .left (Function.update regs .rOp v₂) T (-(d + 2 : ℤ))
    have heq : -(d + 2 : ℤ) + KTMShift.left.delta = -(d + 1 : ℤ) := by simp; omega
    rw [heq] at hw
    exact hw.mono_band (by omega) (by omega)
  have h6 : (mcArithK (K := K) (bo := bo) aop .rOp .left).Runs
      (Function.update regs .rOp v₂) T1 (-(d + 1 : ℤ))
      (Function.update regs .rOp v₂) T2 (-d : ℤ) (-(d + 3 : ℤ)) 0 1 := by
    have ha := FlowProg.runs_arithK (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      aop .rOp .left (Function.update regs .rOp v₂) T1 (-(d + 1 : ℤ)) hv1
    have heq : -(d + 1 : ℤ) + KTMShift.left.delta = -(d : ℤ) := by simp
    rw [heq, Function.update_self] at ha
    exact ha.mono_band (by omega) (by omega)
  have h7 : (mcScanR (K := K) (bo := bo) (isSym (.sym .kSep))).Runs
      (Function.update regs .rOp v₂) T2 (-d : ℤ)
      (Function.update regs .rOp v₂) T2 0 (-(d + 3 : ℤ)) 0 (d + 1) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .kSep)) (Function.update regs .rOp v₂) T2 (-d : ℤ) d
      (fun k hk => by
        have heq : -(d : ℤ) + (k : ℤ) = -(((d - 1 - k : ℕ) : ℤ) + 1) := by omega
        rw [heq, hstk2.2.1 (d - 1 - k) (by simp [d]; omega)]; rfl)
      (by
        have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
        rw [heq, hstk2.1]; rfl)
    have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
    rw [heq] at hsc
    exact hsc.mono_band (by omega) (le_refl _)
  have htot := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))
  have ht : 1 + (d + 3 + (1 + (1 + (1 + (1 + (d + 1)))))) = 2 * d + 9 := by omega
  rwa [ht] at htot

/-- Pop top two values `(v₂ :: v₁ :: stk)` from the `K`-stack and replace them with `cTrue` if
`bo.evalRel op.toRelOp v₁ v₂` else `cFalse` (starting and ending at `kSep` = cell `0`). -/
def popKBinCmp (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (cTrue cFalse : K) : MCProg K bo :=
  (mcMove .right).seq <|
  (mcScanL isNotK).seq <|
  (mcMove .left).seq <|
  (mcLoadReg .rOp .stay).seq <|
  (mcWriteSym MCAlpha.blank .left).seq <|
  (mcIteK op hop .rOp (mcWriteConst cTrue .left) (mcWriteConst cFalse .left)).seq <|
  mcScanR (isSym (.sym .kSep))

theorem runs_popKBinCmp (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (cTrue cFalse : K)
    (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (v₂ v₁ : K) (stk : List K)
    (hstk : KStackAt T (v₂ :: v₁ :: stk)) :
    let res : K := by classical exact if bo.evalRel op.toRelOp v₁ v₂ then cTrue else cFalse
    let T1 := Function.update T (-(stk.length + 2 : ℤ)) (.inl MCAlpha.blank)
    let T2 := Function.update T1 (-(stk.length + 1 : ℤ)) (.inr res)
    (popKBinCmp (K := K) (bo := bo) op hop cTrue cFalse).Runs regs T 0
      (Function.update regs .rOp v₂) T2 0 (-(stk.length + 3 : ℤ)) 0 (2 * stk.length + 10) := by
  classical
  dsimp only
  set d := stk.length
  set res : K := if bo.evalRel op.toRelOp v₁ v₂ then cTrue else cFalse
  set T1 := Function.update T (-(d + 2 : ℤ)) (.inl MCAlpha.blank)
  set T2 := Function.update T1 (-(d + 1 : ℤ)) (.inr res)
  have hlen : (v₂ :: v₁ :: stk).length = d + 2 := by simp [d]
  have hv2 : T (-(d + 2 : ℤ)) = .inr v₂ := by
    have := hstk.top; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at this; exact this
  have hstk1 : KStackAt T1 (v₁ :: stk) := by
    have := hstk.pop; simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at this; exact this
  have hv1 : T1 (-(d + 1 : ℤ)) = .inr v₁ := hstk1.top
  have hstk2 : KStackAt T2 (res :: stk) := hstk1.replaceTop res
  have h1 : (mcMove (K := K) (bo := bo) .right).Runs regs T 0 regs T (-1) (-(d + 3 : ℤ)) 0 1 := by
    refine ((FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .right regs T 0).mono_band ?_ ?_)
    · simp
    · simp
  have h2 : (mcScanL (K := K) (bo := bo) isNotK).Runs regs T (-1) regs T (-(d + 3 : ℤ))
      (-(d + 3 : ℤ)) 0 (d + 3) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero isNotK regs T (-1) (d + 2)
      (fun k hk => by
        have heq : (-1 : ℤ) - (k : ℤ) = -(k + 1 : ℤ) := by omega
        rw [heq, hstk.2.1 k (by omega)]; rfl)
      (by
        have heq : (-1 : ℤ) - ((d + 2 : ℕ) : ℤ) = -(d + 3 : ℤ) := by omega
        rw [heq, hstk.2.2 _ (by rw [hlen]; omega)]; rfl)
    have heq : (-1 : ℤ) - ((d + 2 : ℕ) : ℤ) = -(d + 3 : ℤ) := by omega
    rw [heq] at hsc
    exact hsc.mono_band (le_refl _) (by omega)
  have h3 : (mcMove (K := K) (bo := bo) .left).Runs regs T (-(d + 3 : ℤ)) regs T (-(d + 2 : ℤ))
      (-(d + 3 : ℤ)) 0 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T (-(d + 3 : ℤ))
    have heq : -(d + 3 : ℤ) + KTMShift.left.delta = -(d + 2 : ℤ) := by simp; omega
    rw [heq] at hm
    exact hm.mono_band (by omega) (by omega)
  have h4 : (mcLoadReg (K := K) (bo := bo) .rOp .stay).Runs regs T (-(d + 2 : ℤ))
      (Function.update regs .rOp v₂) T (-(d + 2 : ℤ)) (-(d + 3 : ℤ)) 0 1 := by
    have hl := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rOp .stay regs T (-(d + 2 : ℤ)) hv2
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hl
    exact hl.mono_band (by omega) (by omega)
  have h5 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .left).Runs
      (Function.update regs .rOp v₂) T (-(d + 2 : ℤ))
      (Function.update regs .rOp v₂) T1 (-(d + 1 : ℤ)) (-(d + 3 : ℤ)) 0 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero MCAlpha.blank .left (Function.update regs .rOp v₂) T (-(d + 2 : ℤ))
    have heq : -(d + 2 : ℤ) + KTMShift.left.delta = -(d + 1 : ℤ) := by simp; omega
    rw [heq] at hw
    exact hw.mono_band (by omega) (by omega)
  have h6 : (mcIteK (K := K) (bo := bo) op hop .rOp
      (mcWriteConst cTrue .left) (mcWriteConst cFalse .left)).Runs
      (Function.update regs .rOp v₂) T1 (-(d + 1 : ℤ))
      (Function.update regs .rOp v₂) T2 (-d : ℤ) (-(d + 3 : ℤ)) 0 2 := by
    by_cases hrel : bo.evalRel op.toRelOp v₁ v₂
    · have hres : res = cTrue := by simp [res, hrel]
      have hw := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha)
        (blank := MCAlpha.blank) .rZero cTrue .left (Function.update regs .rOp v₂) T1 (-(d + 1 : ℤ))
      have heq : -(d + 1 : ℤ) + KTMShift.left.delta = -(d : ℤ) := by simp
      have hT2eq : Function.update T1 (-(d + 1 : ℤ)) (.inr cTrue) = T2 := by
        simp [T2, hres]
      rw [heq, hT2eq] at hw
      have hi := FlowProg.runs_iteK_true op hop .rOp
        (mcWriteConst (K := K) (bo := bo) cTrue .left)
        (mcWriteConst (K := K) (bo := bo) cFalse .left) hv1
        (by simpa [Function.update_self] using hrel) hw
      exact hi.mono_band (by omega) (by omega)
    · have hres : res = cFalse := by simp [res, hrel]
      have hw := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha)
        (blank := MCAlpha.blank) .rZero cFalse .left (Function.update regs .rOp v₂) T1 (-(d +
          1 : ℤ))
      have heq : -(d + 1 : ℤ) + KTMShift.left.delta = -(d : ℤ) := by simp
      have hT2eq : Function.update T1 (-(d + 1 : ℤ)) (.inr cFalse) = T2 := by
        simp [T2, hres]
      rw [heq, hT2eq] at hw
      have hi := FlowProg.runs_iteK_false op hop .rOp
        (mcWriteConst (K := K) (bo := bo) cTrue .left)
        (mcWriteConst (K := K) (bo := bo) cFalse .left) hv1
        (by simpa [Function.update_self] using hrel) hw
      exact hi.mono_band (by omega) (by omega)
  have h7 : (mcScanR (K := K) (bo := bo) (isSym (.sym .kSep))).Runs
      (Function.update regs .rOp v₂) T2 (-d : ℤ)
      (Function.update regs .rOp v₂) T2 0 (-(d + 3 : ℤ)) 0 (d + 1) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .kSep)) (Function.update regs .rOp v₂) T2 (-d : ℤ) d
      (fun k hk => by
        have heq : -(d : ℤ) + (k : ℤ) = -(((d - 1 - k : ℕ) : ℤ) + 1) := by omega
        rw [heq, hstk2.2.1 (d - 1 - k) (by simp [d]; omega)]; rfl)
      (by
        have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
        rw [heq, hstk2.1]; rfl)
    have heq : -(d : ℤ) + (d : ℤ) = 0 := by omega
    rw [heq] at hsc
    exact hsc.mono_band (by omega) (le_refl _)
  have htot := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))
  have ht : 1 + (d + 3 + (1 + (1 + (1 + (2 + (d + 1)))))) = 2 * d + 10 := by omega
  rwa [ht] at htot

/-- Output the singleton `K`-stack `[val]` sitting at `-1` by clearing `kSep` at `0` to `blank`
and positioning the head at `-1`. -/
def outputTopK : MCProg K bo :=
  mcWriteSym MCAlpha.blank .right

theorem runs_outputTopK (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (val : K)
    (hstk : KStackAt T [val]) :
    let TFin := Function.update T 0 (.inl MCAlpha.blank)
    (outputTopK (K := K) (bo := bo)).Runs regs T 0 regs TFin (-1) (-1) 0 1 ∧
    TFin (-1) = .inr val ∧ TFin 0 = .inl MCAlpha.blank := by
  refine ⟨?_, ?_, ?_⟩
  · have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero MCAlpha.blank .right regs T 0
    simpa [outputTopK] using hw
  · rw [Function.update_of_ne (by decide)]
    simpa using hstk.top
  · exact Function.update_self 0 _ T

/-- Output `[0]` if top-of-stack `val = 0` else `[1]`, assuming `regs .rZero = 0`. -/
def outputTopKNonzero : MCProg K bo :=
  (mcWriteSym MCAlpha.blank .right).seq <|
  mcIteK .eq bo.allowsOp_eq .rZero (mcWriteConst 0 .stay) (mcWriteConst 1 .stay)

theorem runs_outputTopKNonzero (regs : MCReg → K) (hr0 : regs .rZero = 0)
    (T : ℤ → MCAlpha ⊕ K) (val : K) (hstk : KStackAt T [val]) :
    let bit : K := by classical exact if val = 0 then 0 else 1
    let TFin := Function.update (Function.update T 0 (.inl MCAlpha.blank)) (-1) (.inr bit)
    (outputTopKNonzero (K := K) (bo := bo)).Runs regs T 0 regs TFin (-1) (-1) 0 3 ∧
    TFin (-1) = .inr bit ∧ TFin 0 = .inl MCAlpha.blank := by
  classical
  set bit : K := if val = 0 then 0 else 1
  set T1 := Function.update T 0 (.inl MCAlpha.blank)
  set TFin := Function.update T1 (-1) (.inr bit)
  have hv : T1 (-1) = .inr val := by
    dsimp only [T1]; rw [Function.update_of_ne (by decide)]; simpa using hstk.top
  have h1 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .right).Runs regs T 0 regs T1 (-1)
      (-1) 0 1 := by
    simpa [T1] using FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero MCAlpha.blank .right regs T 0
  have h2 : (mcIteK (K := K) (bo := bo) .eq bo.allowsOp_eq .rZero
      (mcWriteConst 0 .stay) (mcWriteConst 1 .stay)).Runs
      regs T1 (-1) regs TFin (-1) (-1) 0 2 := by
    by_cases hv0 : val = 0
    · have hb : bit = 0 := by simp [bit, hv0]
      have hw := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha)
        (blank := MCAlpha.blank) .rZero (0 : K) .stay regs T1 (-1)
      have hTeq : Function.update T1 (-1) (.inr (0 : K)) = TFin := by simp [TFin, hb]
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hTeq] at hw
      have hi := FlowProg.runs_iteK_true .eq bo.allowsOp_eq .rZero
        (mcWriteConst (K := K) (bo := bo) 0 .stay) (mcWriteConst (K := K) (bo := bo) 1 .stay) hv
        (by simp [hr0, hv0]) hw
      exact hi.mono_band (by omega) (by omega)
    · have hb : bit = 1 := by simp [bit, hv0]
      have hw := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha)
        (blank := MCAlpha.blank) .rZero (1 : K) .stay regs T1 (-1)
      have hTeq : Function.update T1 (-1) (.inr (1 : K)) = TFin := by simp [TFin, hb]
      simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hTeq] at hw
      have hi := FlowProg.runs_iteK_false .eq bo.allowsOp_eq .rZero
        (mcWriteConst (K := K) (bo := bo) 0 .stay) (mcWriteConst (K := K) (bo := bo) 1 .stay) hv
        (by simp [hr0, hv0]) hw
      exact hi.mono_band (by omega) (by omega)
  refine ⟨h1.seq h2, Function.update_self (-1) _ T1, ?_⟩
  dsimp only [TFin, T1]
  rw [Function.update_of_ne (by decide), Function.update_self]

/-- Abort from any cell `h ≥ 0` (with unique `kSep` at `0`), outputting `[c]` at `-1`. -/
def outputConst (c : K) : MCProg K bo :=
  (mcScanL (isSym (.sym .kSep))).seq <|
  (mcWriteSym MCAlpha.blank .right).seq <|
  mcWriteConst c .stay

theorem runs_outputConst (c : K) (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (h : ℤ) (hh : 0 ≤ h)
    (h0 : T 0 = .inl (.sym .kSep)) (hno : ∀ i : ℤ, 1 ≤ i → i ≤ h → T i ≠ .inl (.sym .kSep)) :
    let TFin := Function.update (Function.update T 0 (.inl MCAlpha.blank)) (-1) (.inr c)
    (outputConst (K := K) (bo := bo) c).Runs regs T h regs TFin (-1) (-1) h (h.toNat + 3) ∧
    TFin (-1) = .inr c ∧ TFin 0 = .inl MCAlpha.blank := by
  set d := h.toNat
  set T1 := Function.update T 0 (.inl MCAlpha.blank)
  set TFin := Function.update T1 (-1) (.inr c)
  have hd : h - (d : ℤ) = 0 := by omega
  have h1 : (mcScanL (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regs T h regs T 0 (-1) h
      (d + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .kSep)) regs T h d
      (fun k hk => by
        have hne := hno (h - (k : ℤ)) (by omega) (by omega)
        rcases hcell : T (h - (k : ℤ)) with g | a
        · rw [hcell] at hne
          simp only [isSym, decide_eq_false_iff_not]
          intro heq; exact hne (congrArg Sum.inl heq)
        · rfl)
      (by rw [hd, h0]; rfl)
    rw [hd] at hsc
    exact hsc.mono_band (by omega) (le_refl _)
  have h2 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .right).Runs regs T 0 regs T1 (-1)
      (-1) h 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero MCAlpha.blank .right regs T 0
    simp only [KTMShift.delta_right, zero_add] at hw
    exact hw.mono_band (by omega) (by omega)
  have h3 : (mcWriteConst (K := K) (bo := bo) c .stay).Runs regs T1 (-1) regs TFin (-1)
      (-1) h 1 := by
    have hw := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha)
      (blank := MCAlpha.blank) .rZero c .stay regs T1 (-1)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    exact hw.mono_band (le_refl _) (by omega)
  have htot := h1.seq (h2.seq h3)
  have ht : d + 1 + (1 + 1) = d + 3 := by omega
  rw [ht] at htot
  refine ⟨htot, Function.update_self (-1) _ T1, ?_⟩
  dsimp only [TFin, T1]; rw [Function.update_of_ne (by decide), Function.update_self]

/-- Initialize `rOne := 1` and place `kSep` at cell `0` (starting at `h = 1` on `inputTape xs`). -/
def initOneReg : MCProg K bo :=
  (mcMove .right).seq <|
  (mcWriteSym (.sym .kSep) .right).seq <|
  (mcWriteConst 1 .stay).seq <|
  (mcLoadReg .rOne .stay).seq <|
  (mcWriteSym MCAlpha.blank .left).seq <|
  mcMove .left

theorem runs_initOneReg (T : ℤ → MCAlpha ⊕ K) (hbl : ∀ i : ℤ, i ≤ 0 → T i = .inl MCAlpha.blank) :
    let regs' := Function.update (fun _ : MCReg => (0 : K)) .rOne 1
    let T' := Function.update T 0 (.inl (.sym .kSep))
    (initOneReg (K := K) (bo := bo)).Runs (fun _ => 0) T 1 regs' T' 1 (-1) 1 6 ∧
    regs' .rZero = 0 ∧ regs' .rOne = 1 ∧ KStackAt T' [] := by
  set regs0 : MCReg → K := fun _ => 0
  set regs' := Function.update regs0 .rOne 1
  set T1 := Function.update T 0 (.inl (.sym .kSep))
  set T2 := Function.update T1 (-1) (.inr (1 : K))
  have hT3 : Function.update T2 (-1) (.inl MCAlpha.blank) = T1 := by
    funext i
    by_cases hi : i = -1
    · subst hi
      rw [Function.update_self]
      dsimp only [T1]
      rw [Function.update_of_ne (by decide), hbl (-1) (by decide)]
    · dsimp only [T2]
      rw [Function.update_of_ne hi, Function.update_of_ne hi]
  have h1 : (mcMove (K := K) (bo := bo) .right).Runs regs0 T 1 regs0 T 0 (-1) 1 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .right regs0 T 1
    simp only [KTMShift.delta_right] at hm
    exact hm.mono_band (by omega) (by omega)
  have h2 : (mcWriteSym (K := K) (bo := bo) (.sym .kSep) .right).Runs regs0 T 0 regs0 T1 (-1)
      (-1) 1 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .kSep) .right regs0 T 0
    simp only [KTMShift.delta_right, zero_add] at hw
    exact hw.mono_band (by omega) (by omega)
  have h3 : (mcWriteConst (K := K) (bo := bo) 1 .stay).Runs regs0 T1 (-1) regs0 T2 (-1)
      (-1) 1 1 := by
    have hw := FlowProg.runs_writeConst (K := K) (bo := bo) (Γ := MCAlpha)
      (blank := MCAlpha.blank) .rZero (1 : K) .stay regs0 T1 (-1)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    exact hw.mono_band (le_refl _) (by omega)
  have h4 : (mcLoadReg (K := K) (bo := bo) .rOne .stay).Runs regs0 T2 (-1) regs' T2 (-1)
      (-1) 1 1 := by
    have hl := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha)
      (blank := MCAlpha.blank) .rOne .stay regs0 T2 (-1) (Function.update_self (-1) _ T1)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hl
    exact hl.mono_band (le_refl _) (by omega)
  have h5 : (mcWriteSym (K := K) (bo := bo) MCAlpha.blank .left).Runs regs' T2 (-1) regs' T1 0
      (-1) 1 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero MCAlpha.blank .left regs' T2 (-1)
    simp only [KTMShift.delta_left, hT3] at hw
    have heq : (-1 : ℤ) + 1 = 0 := by decide
    rw [heq] at hw
    exact hw.mono_band (by omega) (by omega)
  have h6 : (mcMove (K := K) (bo := bo) .left).Runs regs' T1 0 regs' T1 1 (-1) 1 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs' T1 0
    simp only [KTMShift.delta_left, zero_add] at hm
    exact hm.mono_band (by omega) (by omega)
  refine ⟨h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6)))), ?_, ?_, ?_⟩
  · simp [regs', regs0]
  · simp [regs']
  · refine ⟨Function.update_self 0 _ T, (fun k hk => by cases hk), fun i hi => ?_⟩
    simp only [List.length_nil, Nat.cast_zero, neg_zero] at hi
    dsimp only [T1]
    rw [Function.update_of_ne (by omega)]
    exact hbl i (by omega)

/-! ### Non-Destructive `π`-Indexing (`readPiFromIdx`) -/

/-- Advance `.piMark` one cell right inside `π` during `readPiFromIdx`. -/
def readPiStep : MCProg K bo :=
  (mcWriteSym (.sym .uMark) .right).seq <|
  (mcScanL (isSym (.sym .piMark))).seq <|
  (mcRestore .rSave .left).seq <|
  (mcLoadReg .rSave .stay).seq <|
  (mcWriteSym (.sym .piMark) .left).seq <|
  (mcScanR (isSym (.sym .uMark))).seq <|
  mcWriteSym (.tok .uOne false) .left

/-- Read `π[idx]` (given unary tally `idxStart, uOne^idx, idxEnd`) without modifying `π` or the
tally, and push `π[idx]` onto the `K`-stack, ending at `kSep` (`0`). -/
def readPiFromIdx : MCProg K bo :=
  (mcScanL (isSym (.sym .piStart))).seq <|
  (mcMove .left).seq <|
  (mcLoadReg .rSave .stay).seq <|
  (mcWriteSym (.sym .piMark) .left).seq <|
  (mcScanR (isSym (.sym .idxStart))).seq <|
  (mcMove .left).seq <|
  (mcWhile (isSym (.tok .uOne false)) readPiStep).seq <|
  (mcScanL (isSym (.sym .piMark))).seq <|
  (mcRestore .rSave .right).seq <|
  (mcScanL (isSym (.sym .kSep))).seq <|
  pushKReg .rSave

private theorem runs_readPiStep (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K)
    {piBase idxPos : ℤ} {pi : List K} {j idx : ℕ}
    (_hpi : 1 ≤ piBase) (hord : piBase + (pi.length : ℤ) < idxPos)
    (hj : j < idx) (hidx : idx < pi.length)
    (hPiSeg : ∀ k : ℕ, (hk : k < pi.length) → T (piBase + (k : ℤ)) = .inr (pi[k]'hk))
    (hIdxSeg : ∀ k : ℕ, k < idx → T (idxPos + 1 + (k : ℤ)) = .inl (.tok .uOne false))
    (hnoMark : ∀ i : ℤ, piBase ≤ i → i ≤ idxPos + (idx : ℤ) + 1 →
      T i ≠ .inl (.sym .piMark) ∧ T i ≠ .inl (.sym .uMark)) :
    let regs1 := Function.update regs .rSave (pi[j]'(by omega))
    let regs2 := Function.update regs .rSave (pi[j + 1]'(by omega))
    let T1 := Function.update T (piBase + (j : ℤ)) (.inl (.sym .piMark))
    let T2 := Function.update T (piBase + (j : ℤ) + 1) (.inl (.sym .piMark))
    ∃ t ≤ 2 * (idxPos + (idx : ℤ) - piBase + 1).toNat + 10,
      (readPiStep (K := K) (bo := bo)).Runs regs1 T1 (idxPos + 1 + (j : ℤ))
        regs2 T2 (idxPos + 1 + ((j + 1 : ℕ) : ℤ)) piBase (idxPos + (idx : ℤ) + 1) t := by
  dsimp only
  set regs1 := Function.update regs .rSave (pi[j]'(by omega))
  set regs2 := Function.update regs .rSave (pi[j + 1]'(by omega))
  set T1 := Function.update T (piBase + (j : ℤ)) (.inl (.sym .piMark))
  set T2 := Function.update T (piBase + (j : ℤ) + 1) (.inl (.sym .piMark))
  set pU : ℤ := idxPos + 1 + (j : ℤ)
  set pM : ℤ := piBase + (j : ℤ)
  set T1a := Function.update T1 pU (.inl (.sym .uMark))
  set T1b := Function.update T1a pM (.inr (pi[j]'(by omega)))
  set T1c := Function.update T1b (pM + 1) (.inl (.sym .piMark))
  have hpM_lt_pU : pM + 1 < pU := by omega
  have hT1b_eq : T1b = Function.update T pU (.inl (.sym .uMark)) := by
    funext i
    dsimp only [T1b, T1a, T1]
    by_cases hi1 : i = pM
    · subst hi1
      rw [Function.update_self, Function.update_of_ne (by omega), hPiSeg j (by omega)]
    · rw [Function.update_of_ne hi1]
      by_cases hi2 : i = pU
      · subst hi2; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi2, Function.update_of_ne hi2, Function.update_of_ne hi1]
  have hT1c_eq : T1c = Function.update T2 pU (.inl (.sym .uMark)) := by
    funext i
    dsimp only [T1c, T2]
    rw [hT1b_eq]
    by_cases hi1 : i = pM + 1
    · subst hi1; rw [Function.update_self, Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_of_ne hi1]
      by_cases hi2 : i = pU
      · subst hi2; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hi2, Function.update_of_ne hi2, Function.update_of_ne hi1]
  have hT1c_restore : Function.update T1c pU (.inl (.tok .uOne false)) = T2 := by
    rw [hT1c_eq]
    funext i
    by_cases hi : i = pU
    · subst hi
      rw [Function.update_self]
      dsimp only [T2]; rw [Function.update_of_ne (by omega), hIdxSeg j hj]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  have hregs2_eq : Function.update regs1 .rSave (pi[j + 1]'(by omega)) = regs2 := by
    simp [regs1, regs2]
  have h1 : (mcWriteSym (K := K) (bo := bo) (.sym .uMark) .right).Runs regs1 T1 pU regs1 T1a
      (pU - 1) piBase (idxPos + (idx : ℤ) + 1) 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .uMark) .right regs1 T1 pU
    have heq : pU + KTMShift.right.delta = pU - 1 := by simp; omega
    rw [heq] at hw
    exact hw.mono_band (by omega) (by omega)
  set d1 := (pU - 1 - pM).toNat
  have hd1 : pU - 1 - (d1 : ℤ) = pM := by omega
  have h2 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piMark))).Runs regs1 T1a (pU - 1) regs1 T1a
      pM piBase (idxPos + (idx : ℤ) + 1) (d1 + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .piMark)) regs1 T1a (pU - 1) d1
      (fun k hk => by
        have hpos : pU - 1 - (k : ℤ) ≠ pU := by omega
        have hpos2 : pU - 1 - (k : ℤ) ≠ pM := by omega
        have hno := (hnoMark (pU - 1 - (k : ℤ)) (by omega) (by omega)).1
        dsimp only [T1a, T1]
        rw [Function.update_of_ne hpos, Function.update_of_ne hpos2]
        rcases hcell : T (pU - 1 - (k : ℤ)) with g | a
        · rw [hcell] at hno; simp only [isSym, decide_eq_false_iff_not]
          intro heq; exact hno (congrArg Sum.inl heq)
        · rfl)
      (by
        rw [hd1]; dsimp only [T1a, T1]
        rw [Function.update_of_ne (by omega), Function.update_self]; rfl)
    rw [hd1] at hsc
    exact hsc.mono_band (by omega) (by omega)
  have h3 : (mcRestore (K := K) (bo := bo) .rSave .left).Runs regs1 T1a pM regs1 T1b (pM + 1)
      piBase (idxPos + (idx : ℤ) + 1) 2 := by
    have hr := FlowProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := MCAlpha)
      (blank := MCAlpha.blank) .rZero .rSave .left regs1 T1a pM
    simp only [KTMShift.delta_left, regs1, Function.update_self] at hr
    exact hr.mono_band (by omega) (by omega)
  have hpiNext : T1b (pM + 1) = .inr (pi[j + 1]'(by omega)) := by
    rw [hT1b_eq, Function.update_of_ne (by omega)]
    have heq : pM + 1 = piBase + ((j + 1 : ℕ) : ℤ) := by omega
    rw [heq]; exact hPiSeg (j + 1) (by omega)
  have h4 : (mcLoadReg (K := K) (bo := bo) .rSave .stay).Runs regs1 T1b (pM + 1) regs2 T1b (pM + 1)
      piBase (idxPos + (idx : ℤ) + 1) 1 := by
    have hl := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rSave .stay regs1 T1b (pM + 1) hpiNext
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self, hregs2_eq] at hl
    exact hl.mono_band (by omega) (by omega)
  have h5 : (mcWriteSym (K := K) (bo := bo) (.sym .piMark) .left).Runs regs2 T1b (pM + 1) regs2 T1c
      (pM + 2) piBase (idxPos + (idx : ℤ) + 1) 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .piMark) .left regs2 T1b (pM + 1)
    have heq : pM + 1 + KTMShift.left.delta = pM + 2 := by simp; omega
    rw [heq] at hw
    exact hw.mono_band (by omega) (by omega)
  set d2 := (pU - (pM + 2)).toNat
  have hd2 : pM + 2 + (d2 : ℤ) = pU := by omega
  have h6 : (mcScanR (K := K) (bo := bo) (isSym (.sym .uMark))).Runs regs2 T1c (pM + 2) regs2 T1c
      pU piBase (idxPos + (idx : ℤ) + 1) (d2 + 1) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .uMark)) regs2 T1c (pM + 2) d2
      (fun k hk => by
        rw [hT1c_eq]
        have hne1 : pM + 2 + (k : ℤ) ≠ pU := by omega
        have hne2 : pM + 2 + (k : ℤ) ≠ pM + 1 := by omega
        have hno := (hnoMark (pM + 2 + (k : ℤ)) (by omega) (by omega)).2
        dsimp only [T2]
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        rcases hcell : T (pM + 2 + (k : ℤ)) with g | a
        · rw [hcell] at hno; simp only [isSym, decide_eq_false_iff_not]
          intro heq; exact hno (congrArg Sum.inl heq)
        · rfl)
      (by rw [hd2, hT1c_eq, Function.update_self]; rfl)
    rw [hd2] at hsc
    exact hsc.mono_band (by omega) (by omega)
  have h7 : (mcWriteSym (K := K) (bo := bo) (.tok .uOne false) .left).Runs regs2 T1c pU regs2 T2
      (idxPos + 1 + ((j + 1 : ℕ) : ℤ)) piBase (idxPos + (idx : ℤ) + 1) 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.tok .uOne false) .left regs2 T1c pU
    have heq : pU + KTMShift.left.delta = idxPos + 1 + ((j + 1 : ℕ) : ℤ) := by simp [pU]; omega
    rw [heq, hT1c_restore] at hw
    exact hw.mono_band (by omega) (by omega)
  refine ⟨1 + (d1 + 1 + (2 + (1 + (1 + (d2 + 1 + 1))))), ?_,
    h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))⟩
  omega

theorem runs_readPiFromIdx (regs : MCReg → K) (T : ℤ → MCAlpha ⊕ K) (stk : List K)
    {piBase idxPos : ℤ} {pi : List K} {idx : ℕ}
    (hstk : KStackAt T stk)
    (hpiBase : 1 ≤ piBase)
    (hpiStart : T (piBase - 1) = .inl (.sym .piStart))
    (hord : piBase + (pi.length : ℤ) < idxPos)
    (hidx : idx < pi.length)
    (hPiSeg : ∀ k : ℕ, (hk : k < pi.length) → T (piBase + (k : ℤ)) = .inr (pi[k]'hk))
    (hIdxStart : T idxPos = .inl (.sym .idxStart))
    (hIdxSeg : ∀ k : ℕ, k < idx → T (idxPos + 1 + (k : ℤ)) = .inl (.tok .uOne false))
    (hIdxEnd : T (idxPos + 1 + (idx : ℤ)) = .inl (.sym .idxEnd))
    (hUniq : ∀ i : ℤ, 1 ≤ i → i ≤ idxPos + (idx : ℤ) + 1 →
      T i ≠ .inl (.sym .kSep) ∧
      (i ≠ piBase - 1 → T i ≠ .inl (.sym .piStart)) ∧
      (i ≠ idxPos → T i ≠ .inl (.sym .idxStart)) ∧
      T i ≠ .inl (.sym .piMark) ∧ T i ≠ .inl (.sym .uMark)) :
    let regs' := Function.update regs .rSave (pi[idx]'hidx)
    let T' := Function.update T (-(stk.length + 1 : ℤ)) (.inr (pi[idx]'hidx))
    ∃ t ≤ (idx + 2) * (2 * (idxPos + (idx : ℤ) + 2).toNat + 15) + 2 * stk.length + 15,
      (readPiFromIdx (K := K) (bo := bo)).Runs regs T idxPos regs' T' 0
        (-(stk.length + 1 : ℤ)) (idxPos + (idx : ℤ) + 1) t := by
  dsimp only
  set lo : ℤ := -(stk.length + 1 : ℤ)
  set hi : ℤ := idxPos + (idx : ℤ) + 1
  set regs0 := Function.update regs .rSave (pi[0]'(by omega))
  set regsF := Function.update regs .rSave (pi[idx]'hidx)
  set T0 := Function.update T piBase (.inl (.sym .piMark))
  set TF := Function.update T (piBase + (idx : ℤ)) (.inl (.sym .piMark))
  set dA := (idxPos - (piBase - 1)).toNat
  have hdA : idxPos - (dA : ℤ) = piBase - 1 := by omega
  have hA1 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piStart))).Runs regs T idxPos regs T
      (piBase - 1) lo hi (dA + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .piStart)) regs T idxPos dA
      (fun k hk => by
        have hno := (hUniq (idxPos - (k : ℤ)) (by omega) (by omega)).2.1 (by omega)
        rcases hcell : T (idxPos - (k : ℤ)) with g | a
        · rw [hcell] at hno; simp only [isSym, decide_eq_false_iff_not]
          intro heq; exact hno (congrArg Sum.inl heq)
        · rfl)
      (by rw [hdA, hpiStart]; rfl)
    rw [hdA] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hA2 : (mcMove (K := K) (bo := bo) .left).Runs regs T (piBase - 1) regs T piBase lo hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs T (piBase - 1)
    have heq : piBase - 1 + KTMShift.left.delta = piBase := by simp
    rw [heq] at hm; exact hm.mono_band (by omega) (by omega)
  have hA3 : (mcLoadReg (K := K) (bo := bo) .rSave .stay).Runs regs T piBase regs0 T piBase
      lo hi 1 := by
    have hl := FlowProg.runs_loadReg (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rSave .stay regs T piBase (by simpa using hPiSeg 0 (by omega))
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hl
    exact hl.mono_band (by omega) (by omega)
  have hA4 : (mcWriteSym (K := K) (bo := bo) (.sym .piMark) .left).Runs regs0 T piBase regs0 T0
      (piBase + 1) lo hi 1 := by
    have hw := FlowProg.runs_writeSym (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (.sym .piMark) .left regs0 T piBase
    simp only [KTMShift.delta_left] at hw
    exact hw.mono_band (by omega) (by omega)
  set dB := (idxPos - (piBase + 1)).toNat
  have hdB : piBase + 1 + (dB : ℤ) = idxPos := by omega
  have hA5 : (mcScanR (K := K) (bo := bo) (isSym (.sym .idxStart))).Runs regs0 T0 (piBase + 1)
      regs0 T0 idxPos lo hi (dB + 1) := by
    have hsc := FlowProg.runs_scanRight (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .idxStart)) regs0 T0 (piBase + 1) dB
      (fun k hk => by
        have hne : piBase + 1 + (k : ℤ) ≠ piBase := by omega
        have hno := (hUniq (piBase + 1 + (k : ℤ)) (by omega) (by omega)).2.2.1 (by omega)
        dsimp only [T0]; rw [Function.update_of_ne hne]
        rcases hcell : T (piBase + 1 + (k : ℤ)) with g | a
        · rw [hcell] at hno; simp only [isSym, decide_eq_false_iff_not]
          intro heq; exact hno (congrArg Sum.inl heq)
        · rfl)
      (by rw [hdB]; dsimp only [T0]; rw [Function.update_of_ne (by omega), hIdxStart]; rfl)
    rw [hdB] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hA6 : (mcMove (K := K) (bo := bo) .left).Runs regs0 T0 idxPos regs0 T0 (idxPos + 1)
      lo hi 1 := by
    have hm := FlowProg.runs_move (K := K) (bo := bo) (Γ := MCAlpha) (blank := MCAlpha.blank)
      .rZero .left regs0 T0 idxPos
    simp only [KTMShift.delta_left] at hm
    exact hm.mono_band (by omega) (by omega)
  have hLoop : ∀ rem : ℕ, rem ≤ idx →
      let j := idx - rem
      ∃ tL ≤ rem * (2 * (idxPos + (idx : ℤ) - piBase + 1).toNat + 11) + 1,
        (mcWhile (K := K) (bo := bo) (isSym (.tok .uOne false)) readPiStep).Runs
          (Function.update regs .rSave (pi[j]'(by omega)))
          (Function.update T (piBase + (j : ℤ)) (.inl (.sym .piMark)))
          (idxPos + 1 + (j : ℤ))
          regsF TF (idxPos + 1 + (idx : ℤ)) lo hi tL := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      refine ⟨1, by omega, ?_⟩
      have hs := FlowProg.runs_whileCell_stop (K := K) (bo := bo) (blank := MCAlpha.blank)
        .rZero (isSym (.tok .uOne false)) readPiStep regsF TF (idxPos + 1 + (idx : ℤ))
        (by
          dsimp only [TF]
          rw [Function.update_of_ne (by omega), hIdxEnd]; rfl)
      exact hs.mono_band (by omega) (by omega)
    | succ rem ih =>
      intro hrem
      set j := idx - (rem + 1)
      have hj : j < idx := by omega
      have hj1 : j + 1 = idx - rem := by omega
      obtain ⟨tStep, htStep, hStep⟩ := runs_readPiStep (K := K) (bo := bo) regs T hpiBase hord
        hj hidx hPiSeg hIdxSeg (fun i h1 h2 => (hUniq i (by omega) h2).2.2.2)
      obtain ⟨tRest, htRest, hRest⟩ := ih (by omega)
      set Tcur := Function.update T (piBase + (j : ℤ)) (.inl (.sym .piMark))
      have hcond : (match Tcur (idxPos + 1 + (j : ℤ)) with
          | .inl g => isSym (.tok .uOne false) (.inl g)
          | .inr _ => isSym (.tok .uOne false) (.inr ())) = true := by
        dsimp only [Tcur]; rw [Function.update_of_ne (by omega), hIdxSeg j hj]; rfl
      have hRest' : (mcWhile (K := K) (bo := bo) (isSym (.tok .uOne false)) readPiStep).Runs
          (Function.update regs .rSave (pi[j + 1]'(by omega)))
          (Function.update T (piBase + (j : ℤ) + 1) (.inl (.sym .piMark)))
          (idxPos + 1 + ((j + 1 : ℕ) : ℤ))
          regsF TF (idxPos + 1 + (idx : ℤ)) lo hi tRest := by
        have hpos : piBase + (j : ℤ) + 1 = piBase + ((idx - rem : ℕ) : ℤ) := by omega
        rw [hpos]
        simpa only [hj1] using hRest
      have hcomb := FlowProg.runs_whileCell_step (K := K) (bo := bo) (blank := MCAlpha.blank)
        (T := Tcur) (h := idxPos + 1 + (j : ℤ))
        .rZero (isSym (.tok .uOne false)) readPiStep
        (by dsimp only [Tcur]; rw [Function.update_of_ne (by omega), hIdxSeg j hj]; rfl)
        hStep hRest'
      refine ⟨tStep + tRest + 1, ?_, hcomb.mono_band (by omega) (by omega)⟩
      have hmul : (rem + 1) * (2 * (idxPos + (idx : ℤ) - piBase + 1).toNat + 11) + 1 =
          (2 * (idxPos + (idx : ℤ) - piBase + 1).toNat + 11) +
            (rem * (2 * (idxPos + (idx : ℤ) - piBase + 1).toNat + 11) + 1) := by ring
      omega
  obtain ⟨tL, htL, hL⟩ := hLoop idx (le_refl idx)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  set dC := (idxPos + 1 + (idx : ℤ) - (piBase + (idx : ℤ))).toNat
  have hdC : idxPos + 1 + (idx : ℤ) - (dC : ℤ) = piBase + (idx : ℤ) := by omega
  have hC1 : (mcScanL (K := K) (bo := bo) (isSym (.sym .piMark))).Runs regsF TF
      (idxPos + 1 + (idx : ℤ)) regsF TF (piBase + (idx : ℤ)) lo hi (dC + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .piMark)) regsF TF (idxPos + 1 + (idx : ℤ)) dC
      (fun k hk => by
        dsimp only [TF]
        rw [Function.update_of_ne (by omega)]
        have hno := (hUniq (idxPos + 1 + (idx : ℤ) - (k : ℤ)) (by omega) (by omega)).2.2.2.1
        rcases hcell : T (idxPos + 1 + (idx : ℤ) - (k : ℤ)) with g | a
        · rw [hcell] at hno; simp only [isSym, decide_eq_false_iff_not]
          intro heq; exact hno (congrArg Sum.inl heq)
        · rfl)
      (by rw [hdC]; dsimp only [TF]; rw [Function.update_self]; rfl)
    rw [hdC] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hRestPi : Function.update TF (piBase + (idx : ℤ)) (.inr (regsF .rSave)) = T := by
    funext i
    dsimp only [TF, regsF]
    by_cases hi' : i = piBase + (idx : ℤ)
    · subst hi'; rw [Function.update_self, Function.update_self, hPiSeg idx hidx]
    · rw [Function.update_of_ne hi', Function.update_of_ne hi']
  have hC2 : (mcRestore (K := K) (bo := bo) .rSave .right).Runs regsF TF (piBase + (idx : ℤ))
      regsF T (piBase + (idx : ℤ) - 1) lo hi 2 := by
    have hr := FlowProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := MCAlpha)
      (blank := MCAlpha.blank) .rZero .rSave .right regsF TF (piBase + (idx : ℤ))
    have heq : piBase + (idx : ℤ) + KTMShift.right.delta = piBase + (idx : ℤ) - 1 := by simp; omega
    rw [heq, hRestPi] at hr
    exact hr.mono_band (by omega) (by omega)
  set dD := (piBase + (idx : ℤ) - 1).toNat
  have hdD : piBase + (idx : ℤ) - 1 - (dD : ℤ) = 0 := by omega
  have hC3 : (mcScanL (K := K) (bo := bo) (isSym (.sym .kSep))).Runs regsF T
      (piBase + (idx : ℤ) - 1) regsF T 0 lo hi (dD + 1) := by
    have hsc := FlowProg.runs_scanLeft (K := K) (bo := bo) (blank := MCAlpha.blank)
      .rZero (isSym (.sym .kSep)) regsF T (piBase + (idx : ℤ) - 1) dD
      (fun k hk => by
        have hno := (hUniq (piBase + (idx : ℤ) - 1 - (k : ℤ)) (by omega) (by omega)).1
        rcases hcell : T (piBase + (idx : ℤ) - 1 - (k : ℤ)) with g | a
        · rw [hcell] at hno; simp only [isSym, decide_eq_false_iff_not]
          intro heq; exact hno (congrArg Sum.inl heq)
        · rfl)
      (by rw [hdD, hstk.1]; rfl)
    rw [hdD] at hsc; exact hsc.mono_band (by omega) (by omega)
  have hC4 : (pushKReg (K := K) (bo := bo) .rSave).Runs regsF T 0 regsF
      (Function.update T (-(stk.length + 1 : ℤ)) (.inr (pi[idx]'hidx))) 0 lo hi
      (2 * stk.length + 5) := by
    have hp := runs_pushKReg (K := K) (bo := bo) .rSave regsF T stk hstk
    simp only [regsF, Function.update_self] at hp
    exact hp.mono_band (le_refl _) (by omega)
  have hFull := hA1.seq (hA2.seq (hA3.seq (hA4.seq (hA5.seq (hA6.seq
    (hL.seq (hC1.seq (hC2.seq (hC3.seq hC4)))))))))
  refine ⟨dA + 1 + (1 + (1 + (1 + (dB + 1 + (1 + (tL + (dC + 1 + (2 + (dD + 1 +
    (2 * stk.length + 5)))))))))), ?_, hFull⟩
  set M := (idxPos + (idx : ℤ) + 2).toNat
  have hdA_le : dA ≤ M := by omega
  have hdB_le : dB ≤ M := by omega
  have hdC_le : dC ≤ M := by omega
  have hdD_le : dD ≤ M := by omega
  have hdiff_le : (idxPos + (idx : ℤ) - piBase + 1).toNat ≤ M := by omega
  have htL_le : tL ≤ idx * (2 * M + 15) + 1 := by
    have hmul : idx * (2 * (idxPos + (idx : ℤ) - piBase + 1).toNat + 11) ≤ idx * (2 * M + 15) :=
      Nat.mul_le_mul_left idx (by omega)
    omega
  have hsum : (idx + 2) * (2 * M + 15) = idx * (2 * M + 15) + 4 * M + 30 := by ring
  omega

end KStackOps

end Papers.arxiv_2502_12939
