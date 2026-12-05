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

public import Papers.arxiv_2502_12939.BSSMachine
public import Papers.arxiv_2502_12939.KTMProg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear-Space Simulation of `BSS_K` Machines by `K`-Turing Machines (`BSSToKTM`)

This module proves the converse direction to `KTuringSim` for single-output `BSS_K` machines:
every `BSSMachine K bo` halting with single-element output `[y]` in space `S` is simulated by a
`KTuringMachine K bo` in space `O(S)`. This yields the exact equivalence between `BSS_K` and
`K`-TM polynomial-space computability for scalar built-in functions in Section 3 Corollary 1.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section BSSToKTMSim

/-- Tape alphabet for simulating a `BSS_K` machine on a `K`-TM. -/
inductive BSSToKTMSym : Type
  | blank
  | origin
  | mark
  deriving DecidableEq

namespace BSSToKTMSym

/-- Encode `BSSToKTMSym` into `Fin 3`. -/
def toFin : BSSToKTMSym → Fin 3
  | .blank => 0
  | .origin => 1
  | .mark => 2

/-- Decode `Fin 3` into `BSSToKTMSym`. -/
def ofFin (i : Fin 3) : BSSToKTMSym :=
  match i.val with
  | 0 => .blank
  | 1 => .origin
  | _ => .mark

instance instFintype : Fintype BSSToKTMSym :=
  Fintype.ofEquiv (Fin 3) ⟨ofFin, toFin, fun i => by fin_cases i <;> rfl,
    fun s => by cases s <;> rfl⟩

end BSSToKTMSym

/-- Shorthand for `KTMProg` over `BSSToKTMSym` with `Fin 3` registers. -/
abbrev BProg (K : Type u) [Semiring K] (bo : BranchOrder K) :=
  KTMProg K bo BSSToKTMSym .blank (Fin 3)

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-- `K`-TM branch operator matching `bo.branchCond` (`=` for `.unordered`, `≤` for `.ordered`). -/
@[expose] def ktmBranchOp (bo : BranchOrder K) : KTMRelOp :=
  match bo with
  | .unordered => .eq
  | @BranchOrder.ordered _ _ => .le

omit [Semiring K] in
theorem ktmBranchOp_allowed (bo : BranchOrder K) : bo.AllowsOp (ktmBranchOp bo).toRelOp := by
  cases bo <;> simp [ktmBranchOp]

omit [Semiring K] in
theorem evalRel_ktmBranchOp (bo : BranchOrder K) (a b : K) :
    bo.evalRel (ktmBranchOp bo).toRelOp a b ↔ bo.branchCond a b := by
  cases bo <;> simp [ktmBranchOp]

/-- Tape representation invariant: relative cell `c` of BSS tape `x` is represented at absolute
cell `pos + c`, with any symbolic cell representing `0 : K`. -/
private def TapeRep (x : Tape K) (pos : ℤ) (T : ℤ → BSSToKTMSym ⊕ K) : Prop :=
  ∀ c : ℤ, match T (pos + c) with
    | .inl _ => x c = 0
    | .inr v => x c = v

private theorem tapeRep_update_const {x : Tape K} {pos : ℤ} {T : ℤ → BSSToKTMSym ⊕ K}
    (hrep : TapeRep x pos T) (i : ℤ) (c : K) :
    TapeRep (tapeSet x i c) pos (Function.update T (pos + i) (.inr c)) := by
  intro j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne (by omega), tapeSet_apply_ne _ hj]
    exact hrep j

private theorem tapeRep_ensureK {x : Tape K} {pos : ℤ} {T : ℤ → BSSToKTMSym ⊕ K}
    (hrep : TapeRep x pos T) (i : ℤ) {g : BSSToKTMSym} (hg : T (pos + i) = .inl g) :
    TapeRep x pos (Function.update T (pos + i) (.inr 0)) := by
  intro j
  by_cases hj : j = i
  · subst hj
    have hx := hrep j; rw [hg] at hx; simp [hx]
  · rw [Function.update_of_ne (by omega)]
    exact hrep j

private theorem tapeRep_shiftLeft {x : Tape K} {pos : ℤ} {T : ℤ → BSSToKTMSym ⊕ K}
    (hrep : TapeRep x pos T) : TapeRep (shiftLeft x) (pos + 1) T := by
  intro c
  simp only [shiftLeft_apply]
  have h := hrep (c + 1)
  rwa [show pos + (c + 1) = pos + 1 + c by omega] at h

private theorem tapeRep_shiftRight {x : Tape K} {pos : ℤ} {T : ℤ → BSSToKTMSym ⊕ K}
    (hrep : TapeRep x pos T) : TapeRep (shiftRight x) (pos - 1) T := by
  intro c
  simp only [shiftRight_apply]
  have h := hrep (c - 1)
  rwa [show pos + (c - 1) = pos - 1 + c by omega] at h

private def isKCell : BSSToKTMSym ⊕ Unit → Bool
  | .inl _ => false
  | .inr () => true

private def isSymB (s : BSSToKTMSym) : BSSToKTMSym ⊕ Unit → Bool
  | .inl g => decide (g = s)
  | .inr () => false

/-! ### Head Movement & Cell Read/Ensure Helpers -/

private def bEnsureK : BProg K bo :=
  KTMProg.iteCell 0 isKCell KTMProg.nop (KTMProg.writeConst 0 0 .stay)

private def moveRightN : ℕ → BProg K bo
  | 0 => KTMProg.nop
  | n + 1 => (KTMProg.move 0 .left).seq (moveRightN n)

private def moveLeftN : ℕ → BProg K bo
  | 0 => KTMProg.nop
  | n + 1 => (KTMProg.move 0 .right).seq (moveLeftN n)

private def shiftHeadBy (d : ℤ) : BProg K bo :=
  if 0 ≤ d then moveRightN d.toNat else moveLeftN (-d).toNat

private theorem runs_moveRightN (n : ℕ) (regs : Fin 3 → K) (T : ℤ → BSSToKTMSym ⊕ K) (h : ℤ) :
    (moveRightN (K := K) (bo := bo) n).Runs regs T h regs T (h + (n : ℤ)) h (h + (n : ℤ)) n := by
  induction n generalizing h with
  | zero =>
    simpa [moveRightN] using KTMProg.runs_nop (K := K) (bo := bo) (Γ := BSSToKTMSym)
      (blank := .blank) (R := Fin 3) regs T h
  | succ n ih =>
    have hm := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
      (0 : Fin 3) .left regs T h).mono_band (lo' := h) (hi' := h + ((n + 1 : ℕ) : ℤ))
      (by simp) (by simp)
    rw [show h + KTMShift.left.delta = h + 1 by simp] at hm
    have hr := (ih (h + 1)).mono_band (lo' := h) (hi' := h + ((n + 1 : ℕ) : ℤ))
      (by omega) (by omega)
    have hcomb := hm.seq hr
    rw [show h + 1 + (n : ℤ) = h + ((n + 1 : ℕ) : ℤ) by omega,
      show 1 + n = n + 1 by omega] at hcomb
    exact hcomb

private theorem runs_moveLeftN (n : ℕ) (regs : Fin 3 → K) (T : ℤ → BSSToKTMSym ⊕ K) (h : ℤ) :
    (moveLeftN (K := K) (bo := bo) n).Runs regs T h regs T (h - (n : ℤ)) (h - (n : ℤ)) h n := by
  induction n generalizing h with
  | zero =>
    simpa [moveLeftN] using KTMProg.runs_nop (K := K) (bo := bo) (Γ := BSSToKTMSym)
      (blank := .blank) (R := Fin 3) regs T h
  | succ n ih =>
    have hm := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
      (0 : Fin 3) .right regs T h).mono_band (lo' := h - ((n + 1 : ℕ) : ℤ)) (hi' := h)
      (by simp; omega) (by simp)
    rw [show h + KTMShift.right.delta = h - 1 by simp; omega] at hm
    have hr := (ih (h - 1)).mono_band (lo' := h - ((n + 1 : ℕ) : ℤ)) (hi' := h)
      (by omega) (by omega)
    have hcomb := hm.seq hr
    rw [show h - 1 - (n : ℤ) = h - ((n + 1 : ℕ) : ℤ) by omega,
      show 1 + n = n + 1 by omega] at hcomb
    exact hcomb

private theorem runs_shiftHeadBy (d : ℤ) (regs : Fin 3 → K) (T : ℤ → BSSToKTMSym ⊕ K) (h : ℤ) :
    (shiftHeadBy (K := K) (bo := bo) d).Runs regs T h regs T (h + d)
      (min h (h + d)) (max h (h + d)) d.natAbs := by
  unfold shiftHeadBy
  split_ifs with hd
  · have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    have habs : d.toNat = d.natAbs := by omega
    have hr := runs_moveRightN (K := K) (bo := bo) d.toNat regs T h
    rw [hcast] at hr
    rw [← habs]
    exact hr.mono_band (lo' := min h (h + d)) (hi' := max h (h + d)) (by omega) (by omega)
  · have hcast : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have habs : (-d).toNat = d.natAbs := by omega
    have hr := runs_moveLeftN (K := K) (bo := bo) (-d).toNat regs T h
    rw [hcast, show h - -d = h + d by omega] at hr
    rw [← habs]
    exact hr.mono_band (lo' := min h (h + d)) (hi' := max h (h + d)) (by omega) (by omega)

private theorem runs_bEnsureK {x : Tape K} {pos c : ℤ} {T : ℤ → BSSToKTMSym ⊕ K}
    (hrep : TapeRep x pos T) (regs : Fin 3 → K) :
    ∃ (T' : ℤ → BSSToKTMSym ⊕ K) (t : ℕ),
      (bEnsureK (K := K) (bo := bo)).Runs regs T (pos + c) regs T' (pos + c)
        (pos + c) (pos + c) t ∧
      TapeRep x pos T' ∧ T' (pos + c) = .inr (x c) := by
  rcases hcell : T (pos + c) with g | v
  · have hw := KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
      (0 : Fin 3) (0 : K) .stay regs T (pos + c)
    simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at hw
    have hi := KTMProg.runs_iteCell_false (K := K) (bo := bo) (0 : Fin 3) isKCell
      KTMProg.nop (KTMProg.writeConst 0 0 .stay) (by rw [hcell]; rfl) hw
    simp only [min_self, max_self] at hi
    have hx := hrep c; rw [hcell] at hx
    exact ⟨Function.update T (pos + c) (.inr 0), 2, hi, tapeRep_ensureK hrep c hcell, by simp [hx]⟩
  · have hn := KTMProg.runs_nop (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
      (R := Fin 3) regs T (pos + c)
    have hi := KTMProg.runs_iteCell_true (K := K) (bo := bo) (0 : Fin 3) isKCell
      KTMProg.nop (KTMProg.writeConst 0 0 .stay) (by rw [hcell]; rfl) hn
    simp only [min_self, max_self] at hi
    have hx := hrep c; rw [hcell] at hx
    exact ⟨T, 1, hi, hrep, by rw [hcell, hx]⟩

private def readToReg (r : Fin 3) : BProg K bo :=
  bEnsureK.seq (KTMProg.loadReg r .stay)

private theorem runs_readToReg (r : Fin 3) {x : Tape K} {pos : ℤ} (c : ℤ)
    {T : ℤ → BSSToKTMSym ⊕ K} (hrep : TapeRep x pos T) (regs : Fin 3 → K) :
    ∃ (T' : ℤ → BSSToKTMSym ⊕ K) (t : ℕ),
      (readToReg (K := K) (bo := bo) r).Runs regs T (pos + c)
        (Function.update regs r (x c)) T' (pos + c) (pos + c) (pos + c) t ∧
      TapeRep x pos T' := by
  obtain ⟨T', t1, h1, hrep', hcell'⟩ := runs_bEnsureK (K := K) (bo := bo) (c := c) hrep regs
  have h2 := KTMProg.runs_loadReg (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
    r .stay regs T' (pos + c) hcell'
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h2
  exact ⟨T', t1 + 1, h1.seq h2, hrep'⟩

/-! ### Phase 1: Convert `K`-TM Input Tape to `BSS_K` `inputMap xs` Representation -/

private def initLoopBody : BProg K bo :=
  (KTMProg.loadReg 1 .stay).seq <|
  (KTMProg.writeSym 0 .mark .right).seq <|
  (KTMProg.scanLeft 0 (isSymB .blank)).seq <|
  (KTMProg.writeConst 0 1 .left).seq <|
  (KTMProg.scanRight 0 (isSymB .mark)).seq <|
  KTMProg.restoreFromReg 0 1 .left

private def phase1Init : BProg K bo :=
  (KTMProg.move 0 .right).seq <|
  (KTMProg.writeSym 0 .origin .left).seq <|
  (KTMProg.whileCell 0 isKCell initLoopBody).seq <|
  (KTMProg.scanLeft 0 (isSymB .origin)).seq <|
  KTMProg.writeConst 0 0 .stay

private def phase1Tape (xs : List K) (k : ℕ) : ℤ → BSSToKTMSym ⊕ K :=
  fun i =>
    if i = 0 then .inl .origin
    else if -(k : ℤ) ≤ i ∧ i ≤ -1 then .inr 1
    else if h : 1 ≤ i ∧ i ≤ (xs.length : ℤ) then .inr (xs[(i - 1).toNat]'(by omega))
    else .inl .blank

private theorem runs_phase1Init (xs : List K) (T : ℤ → BSSToKTMSym ⊕ K)
    (hT : ∀ i : ℤ, T i =
      if h : 1 ≤ i ∧ i ≤ (xs.length : ℤ) then .inr (xs[(i - 1).toNat]'(by omega))
      else .inl .blank) :
    let lo : ℤ := -(xs.length : ℤ) - 1
    let hi : ℤ := (xs.length : ℤ) + 1
    ∃ (regs1 : Fin 3 → K) (T1 : ℤ → BSSToKTMSym ⊕ K) (t1 : ℕ),
      (phase1Init (K := K) (bo := bo)).Runs (fun _ => 0) T 1 regs1 T1 0 lo hi t1 ∧
      TapeRep (inputMap xs) 0 T1 := by
  dsimp only
  set N := xs.length
  set lo : ℤ := -(N : ℤ) - 1
  set hi : ℤ := (N : ℤ) + 1
  have hm1 := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
    (0 : Fin 3) .right (fun _ => 0) T 1).mono_band (lo' := lo) (hi' := hi)
    (by simp [lo]) (by simp [hi])
  simp only [KTMShift.delta_right, show (1 : ℤ) + -1 = 0 by omega] at hm1
  have hT0eq : Function.update T 0 (.inl BSSToKTMSym.origin) = phase1Tape xs 0 := by
    funext i
    by_cases h0 : i = 0
    · subst h0; simp [phase1Tape]
    · rw [Function.update_of_ne h0, hT i]
      simp only [phase1Tape, h0, ↓reduceIte, Nat.cast_zero, neg_zero]
      have hnot : ¬ ((0 : ℤ) ≤ i ∧ i ≤ -1) := by omega
      simp only [hnot, ↓reduceIte]
  have hw0 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
    (0 : Fin 3) .origin .left (fun _ => 0) T 0).mono_band (lo' := lo) (hi' := hi)
    (by simp [lo]) (by simp [hi])
  simp only [KTMShift.delta_left, zero_add, hT0eq] at hw0
  have hLoop : ∀ (r : ℕ) (_ : r ≤ N) (regs : Fin 3 → K),
      let k := N - r
      ∃ (regsL : Fin 3 → K) (tL : ℕ),
        (KTMProg.whileCell (K := K) (bo := bo) (0 : Fin 3) isKCell initLoopBody).Runs
          regs (phase1Tape xs k) (1 + (k : ℤ)) regsL (phase1Tape xs N) (1 + (N : ℤ)) lo hi tL := by
    intro r
    induction r with
    | zero =>
      intro _ regs; dsimp only
      simp only [Nat.sub_zero]
      have hstop := (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
        (0 : Fin 3) isKCell initLoopBody regs (phase1Tape xs N) (1 + (N : ℤ)) (by
          have : phase1Tape xs N (1 + (N : ℤ)) = .inl .blank := by
            unfold phase1Tape; split_ifs <;> first | omega | rfl
          rw [this]; rfl)).mono_band (lo' := lo) (hi' := hi)
        (by dsimp only [lo]; omega) (by dsimp only [hi]; omega)
      exact ⟨regs, 1, hstop⟩
    | succ r ih =>
      intro hr regs; dsimp only
      set k := N - (r + 1)
      have hk : k < N := by omega
      have hcellK : phase1Tape xs k (1 + (k : ℤ)) = .inr (xs[k]'hk) := by
        unfold phase1Tape; split_ifs <;>
          first | omega | (congr 1; simp only [show ((1 + (k : ℤ) - 1).toNat) = k by omega])
      have hb1 := (KTMProg.runs_loadReg (K := K) (bo := bo) (Γ := BSSToKTMSym)
        (blank := BSSToKTMSym.blank) (1 : Fin 3) .stay regs (phase1Tape xs k) (1 + (k : ℤ))
        hcellK).mono_band (lo' := lo) (hi' := hi) (by simp [lo]; omega) (by simp [hi]; omega)
      simp only [KTMShift.delta_stay, add_zero] at hb1
      set regs' := Function.update regs 1 (xs[k]'hk)
      set Tm := Function.update (phase1Tape xs k) (1 + (k : ℤ)) (.inl BSSToKTMSym.mark)
      have hb2 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
        (0 : Fin 3) .mark .right regs' (phase1Tape xs k) (1 + (k : ℤ))).mono_band
        (lo' := lo) (hi' := hi) (by simp [lo]; omega) (by simp [hi]; omega)
      simp only [KTMShift.delta_right, show 1 + (k : ℤ) + -1 = (k : ℤ) by omega] at hb2
      have hb3 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
          (0 : Fin 3) (isSymB .blank)).Runs regs' Tm (k : ℤ) regs' Tm (-(k : ℤ) - 1) lo hi
          (2 * k + 2) := by
        have hs := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
          (0 : Fin 3) (isSymB .blank) regs' Tm (k : ℤ) (2 * k + 1)
          (fun q hq => by
            dsimp only [Tm]; rw [Function.update_of_ne (by omega)]
            simp only [phase1Tape]; split_ifs <;> first | omega | rfl)
          (by dsimp only [Tm]; rw [Function.update_of_ne (by omega)]
              have hcell : phase1Tape xs k ((k : ℤ) - ((2 * k + 1 : ℕ) : ℤ)) = .inl .blank := by
                unfold phase1Tape; split_ifs <;> first | omega | rfl
              rw [hcell]; rfl)
        rw [show (k : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega] at hs
        exact hs.mono_band (by dsimp only [lo]; omega) (by dsimp only [hi]; omega)
      set Tm1 := Function.update Tm (-(k : ℤ) - 1) (.inr (1 : K))
      have hb4 := (KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := BSSToKTMSym)
        (blank := BSSToKTMSym.blank) (0 : Fin 3) (1 : K) .left regs' Tm (-(k : ℤ) - 1)).mono_band
        (lo' := lo) (hi' := hi) (by simp [lo]; omega) (by simp [hi]; omega)
      simp only [KTMShift.delta_left, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hb4
      have hb5 : (KTMProg.scanRight (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
          (0 : Fin 3) (isSymB .mark)).Runs regs' Tm1 (-(k : ℤ)) regs' Tm1 (1 + (k : ℤ)) lo hi
          (2 * k + 2) := by
        have hs := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
          (0 : Fin 3) (isSymB .mark) regs' Tm1 (-(k : ℤ)) (2 * k + 1)
          (fun q hq => by
            dsimp only [Tm1, Tm]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            simp only [phase1Tape]; split_ifs <;> first | omega | rfl)
          (by rw [show -(k : ℤ) + ((2 * k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega]
              dsimp only [Tm1, Tm]
              rw [Function.update_of_ne (by omega), Function.update_self]; rfl)
        rw [show -(k : ℤ) + ((2 * k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) by omega] at hs
        exact hs.mono_band (by dsimp only [lo]; omega) (by dsimp only [hi]; omega)
      have hTnext : Function.update Tm1 (1 + (k : ℤ)) (.inr (regs' 1)) = phase1Tape xs (k + 1) := by
        funext i
        by_cases h1 : i = 1 + (k : ℤ)
        · subst h1
          rw [Function.update_self]; dsimp only [regs']; rw [Function.update_self]
          unfold phase1Tape; split_ifs <;>
            first | omega | (congr 1; simp only [show ((1 + (k : ℤ) - 1).toNat) = k by omega])
        · rw [Function.update_of_ne h1]
          by_cases h2 : i = -(k : ℤ) - 1
          · subst h2
            dsimp only [Tm1]; rw [Function.update_self]
            unfold phase1Tape; split_ifs <;> first | omega | rfl
          · simp only [Tm1, Tm, Function.update_of_ne h2, Function.update_of_ne h1, phase1Tape]
            by_cases h0 : i = 0
            · subst h0; simp
            · simp only [h0, ↓reduceIte]
              have hiff : (-(k : ℤ) ≤ i ∧ i ≤ -1) ↔ (-((k + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -1) := by omega
              simp only [hiff]
      have hb6 := (KTMProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := BSSToKTMSym)
        (blank := BSSToKTMSym.blank) (0 : Fin 3) 1 .left regs' Tm1 (1 + (k : ℤ))).mono_band
        (lo' := lo) (hi' := hi) (by simp [lo]; omega) (by simp [hi]; omega)
      simp only [KTMShift.delta_left, hTnext,
        show 1 + (k : ℤ) + 1 = 1 + ((k + 1 : ℕ) : ℤ) by omega] at hb6
      have hbody := hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6))))
      obtain ⟨regsL, tRest, hRest⟩ := ih (by omega) regs'
      rw [show N - r = k + 1 by omega] at hRest
      have hstep := (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
        (0 : Fin 3) isKCell initLoopBody (by rw [hcellK]; rfl) hbody hRest).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [lo]; omega) (by dsimp only [hi]; omega)
      exact ⟨regsL, _, hstep⟩
  obtain ⟨regsL, tL, hL⟩ := hLoop N (le_refl N) (fun _ => 0)
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at hL
  have hsc0 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
      (0 : Fin 3) (isSymB .origin)).Runs regsL (phase1Tape xs N) (1 + (N : ℤ))
      regsL (phase1Tape xs N) 0 lo hi (N + 2) := by
    have hs := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
      (0 : Fin 3) (isSymB .origin) regsL (phase1Tape xs N) (1 + (N : ℤ)) (N + 1)
      (fun q hq => by
        have h1 : 1 + (N : ℤ) - (q : ℤ) ≠ 0 := by omega
        have h2 : ¬ (-(N : ℤ) ≤ 1 + (N : ℤ) - (q : ℤ) ∧ 1 + (N : ℤ) - (q : ℤ) ≤ -1) := by omega
        simp only [phase1Tape, h1, h2, ↓reduceIte]; split_ifs <;> rfl)
      (by rw [show 1 + (N : ℤ) - ((N + 1 : ℕ) : ℤ) = 0 by omega]; simp [phase1Tape, isSymB])
    rw [show 1 + (N : ℤ) - ((N + 1 : ℕ) : ℤ) = 0 by omega] at hs
    exact hs.mono_band (by dsimp only [lo]; omega) (by dsimp only [hi]; omega)
  have hwZ := (KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := BSSToKTMSym)
    (blank := BSSToKTMSym.blank) (0 : Fin 3) (0 : K) .stay regsL (phase1Tape xs N) 0).mono_band
    (lo' := lo) (hi' := hi) (by simp [lo]) (by simp [hi]; omega)
  simp only [KTMShift.delta_stay, add_zero] at hwZ
  refine ⟨regsL, Function.update (phase1Tape xs N) 0 (.inr 0), _,
    hm1.seq (hw0.seq (hL.seq (hsc0.seq hwZ))), ?_⟩
  intro c
  rw [zero_add]
  by_cases h0 : c = 0
  · subst h0; simp only [Function.update_self]; exact inputMap_apply_zero xs
  · rw [Function.update_of_ne h0]
    simp only [phase1Tape, h0, ↓reduceIte]
    by_cases hneg : -(N : ℤ) ≤ c ∧ c ≤ -1
    · simp only [hneg]; exact inputMap_apply_neg xs hneg.1 hneg.2
    · simp only [hneg, ↓reduceIte]
      by_cases hpos : 1 ≤ c ∧ c ≤ (xs.length : ℤ)
      · simp only [hpos]
        have hk : (c - 1).toNat < xs.length := by omega
        have hEq : ((c - 1).toNat : ℤ) + 1 = c := by omega
        have h2 := inputMap_apply_pos xs hk
        rwa [hEq] at h2
      · simp only [hpos, ↓reduceDIte]
        rcases lt_or_gt_of_ne h0 with hlt | hgt
        · exact inputMap_apply_lt xs (by omega)
        · exact inputMap_apply_gt xs (by omega)

/-! ### Phase 2: Step-for-Step Simulation of `BSSMachine` Nodes -/

/-- Radius covering all relative coordinates accessed by any node of `M`, plus `2`. -/
def bssMaxRadius (M : BSSMachine K bo) : ℕ :=
  (Finset.univ.sup fun v : Fin M.numNodes => (M.nodeCoords v).sup Int.natAbs) + 2

omit [Semiring K] in
private theorem coord_natAbs_le_radius (M : BSSMachine K bo) (v : Fin M.numNodes)
    {c : ℤ} (hc : c ∈ M.nodeCoords v) : c.natAbs + 2 ≤ bssMaxRadius M := by
  have h1 : c.natAbs ≤ (M.nodeCoords v).sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hc
  have h2 : (M.nodeCoords v).sup Int.natAbs ≤
      Finset.univ.sup (fun w : Fin M.numNodes => (M.nodeCoords w).sup Int.natAbs) :=
    Finset.le_sup (f := fun w => (M.nodeCoords w).sup Int.natAbs) (Finset.mem_univ v)
  dsimp only [bssMaxRadius]; omega

private def nodeBodyProg (M : BSSMachine K bo) (v : Fin M.numNodes) : BProg K bo :=
  match M.nodes v with
  | .input _ => KTMProg.nop
  | .output => KTMProg.nop
  | .compute (.const i c) _ =>
    (shiftHeadBy i).seq <| (KTMProg.writeConst 0 c .stay).seq <| shiftHeadBy (-i)
  | .compute (.add i j k) _ =>
    (shiftHeadBy j).seq <| (readToReg 1).seq <|
    (shiftHeadBy (k - j)).seq <| (readToReg 2).seq <|
    (shiftHeadBy (i - k)).seq <| (KTMProg.writeConst 0 0 .stay).seq <|
    (KTMProg.arithK .add 1 .stay).seq <| (KTMProg.arithK .add 2 .stay).seq <| shiftHeadBy (-i)
  | .compute (.mul i j k) _ =>
    (shiftHeadBy j).seq <| (readToReg 1).seq <|
    (shiftHeadBy (k - j)).seq <| (readToReg 2).seq <|
    (shiftHeadBy (i - k)).seq <| (KTMProg.writeConst 0 0 .stay).seq <|
    (KTMProg.arithK .add 1 .stay).seq <| (KTMProg.arithK .mul 2 .stay).seq <| shiftHeadBy (-i)
  | .shift .left _ => KTMProg.move 0 .left
  | .shift .right _ => KTMProg.move 0 .right
  | .branch _ _ =>
    (shiftHeadBy 2).seq <| (readToReg 2).seq <| (KTMProg.move 0 .right).seq <| bEnsureK

private abbrev Phase2State (M : BSSMachine K bo) : Type :=
  Fin M.numNodes ⊕ ((v : Fin M.numNodes) × (nodeBodyProg M v).S) ⊕ Fin M.numNodes

private local instance instFintypeNodeS (M : BSSMachine K bo) (v : Fin M.numNodes) :
    Fintype (nodeBodyProg M v).S := (nodeBodyProg M v).instFin
private local instance instDecNodeS (M : BSSMachine K bo) (v : Fin M.numNodes) :
    DecidableEq (nodeBodyProg M v).S := (nodeBodyProg M v).instDec

private def phase2Next (M : BSSMachine K bo) (v : Fin M.numNodes) : Option (Phase2State M) :=
  match M.nodes v with
  | .input next => some (.inl next)
  | .output => none
  | .compute _ next => some (.inl next)
  | .shift _ next => some (.inl next)
  | .branch _ _ => some (.inr (.inr v))

private def phase2KTMFlow (M : BSSMachine K bo) :
    KTMFlow K bo BSSToKTMSym .blank (Fin 3) (Phase2State M) where
  entry := some (.inl M.startNode)
  branchPred
    | .inl _ => (.eq, 0)
    | .inr (.inl ⟨v, s⟩) => (nodeBodyProg M v).flow.branchPred s
    | .inr (.inr _) => (ktmBranchOp bo, 2)
  branchPred_allowed
    | .inl _ => bo.allowsOp_eq
    | .inr (.inl ⟨v, s⟩) => (nodeBodyProg M v).flow.branchPred_allowed s
    | .inr (.inr _) => ktmBranchOp_allowed bo
  delta
    | .inl v, _ =>
      match M.nodes v with
      | .input next => some (some (.inl next), .keep, ∅, .stay)
      | .output => some (none, .keep, ∅, .stay)
      | _ =>
        some ((nodeBodyProg M v).flow.entry.elim (phase2Next M v)
          (fun s => some (.inr (.inl ⟨v, s⟩))), .keep, ∅, .stay)
    | .inr (.inl ⟨v, s⟩), sym =>
      ((nodeBodyProg M v).flow.delta s sym).map fun t =>
        (t.1.elim (phase2Next M v) (fun s' => some (.inr (.inl ⟨v, s'⟩))), t.2)
    | .inr (.inr _), .inl _ => some (none, .keep, ∅, .stay)
    | .inr (.inr v), .inr b =>
      match M.nodes v with
      | .branch negNext posNext =>
        some (some (.inl (if b then negNext else posNext)), .keep, ∅, .right)
      | _ => some (none, .keep, ∅, .stay)

private def phase2Prog (M : BSSMachine K bo) : BProg K bo :=
  KTMProg.ofKTMFlow (phase2KTMFlow M)

private theorem cleanEval_embed_phase2 (M : BSSMachine K bo) (v : Fin M.numNodes)
    {lo hi : ℤ} {s : Option (nodeBodyProg M v).S}
    {regs regsMid regsFin : Fin 3 → K} {T TMid TFin : ℤ → BSSToKTMSym ⊕ K}
    {h hMid hFin : ℤ} {t₁ t₂ : ℕ}
    (he₁ : (nodeBodyProg M v).flow.CleanEval lo hi s regs T h regsMid TMid hMid t₁)
    (he₂ : (phase2KTMFlow M).CleanEval lo hi (phase2Next M v)
      regsMid TMid hMid regsFin TFin hFin t₂) :
    (phase2KTMFlow M).CleanEval lo hi
      (s.elim (phase2Next M v) (fun s' => some (.inr (.inl ⟨v, s'⟩))))
      regs T h regsFin TFin hFin (t₁ + t₂) := by
  classical
  induction he₁ with
  | exit regs T h _ _ => simpa only [Option.elim_none, Nat.zero_add] using he₂
  | @step s regs regsMid T TMid h hMid t₁ h1 h2 hc _ ih =>
    rcases hcell : T h with g | a
    · obtain ⟨ns, wr, rs, sh, hd, hrs, hwr⟩ := (KTMFlow.cleanExitStep_inl_iff hcell).mp hc
      subst hrs
      have hd2 : (phase2KTMFlow M).delta (.inr (.inl ⟨v, s⟩)) (.inl g) =
          some (ns.elim (phase2Next M v) (fun s' => some (.inr (.inl ⟨v, s'⟩))), wr, ∅, sh) := by
        simp [phase2KTMFlow, hd]
      have hc' : (phase2KTMFlow M).CleanExitStep (.inr (.inl ⟨v, s⟩)) regs T h :=
        (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, wr, ∅, sh, hd2, rfl, hwr⟩
      rw [Nat.add_right_comm]
      refine .step h1 h2 hc' ?_
      rw [KTMFlow.stepAbs_inl hcell hd hwr] at ih
      rw [KTMFlow.stepAbs_inl hcell hd2 hwr]
      simpa only [] using ih he₂
    · have hc0 := (KTMFlow.cleanExitStep_inr_iff hcell).mp hc
      have hc' : (phase2KTMFlow M).CleanExitStep (.inr (.inl ⟨v, s⟩)) regs T h :=
        (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b hb => by
          obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb
          exact ⟨ns.elim (phase2Next M v) (fun s' => some (.inr (.inl ⟨v, s'⟩))), wr, rs, sh,
            by simp [phase2KTMFlow, hd]⟩
      rw [Nat.add_right_comm]
      refine .step h1 h2 hc' ?_
      set b : Bool := decide (bo.evalRel ((nodeBodyProg M v).flow.branchPred s).1.toRelOp a
        (regs ((nodeBodyProg M v).flow.branchPred s).2))
      have hb1 : b = true ↔ bo.evalRel ((nodeBodyProg M v).flow.branchPred s).1.toRelOp a
          (regs ((nodeBodyProg M v).flow.branchPred s).2) := decide_eq_true_iff
      obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb1
      have hd2 : (phase2KTMFlow M).delta (.inr (.inl ⟨v, s⟩)) (.inr b) =
          some (ns.elim (phase2Next M v) (fun s' => some (.inr (.inl ⟨v, s'⟩))), wr, rs, sh) := by
        simp [phase2KTMFlow, hd]
      rw [KTMFlow.stepAbs_inr hcell hb1 hd] at ih
      rw [KTMFlow.stepAbs_inr (F := phase2KTMFlow M) hcell hb1 hd2]
      simpa only [] using ih he₂

private theorem cleanEval_inl_step (M : BSSMachine K bo) (v : Fin M.numNodes)
    {next : Option (Phase2State M)}
    (hδ : ∀ sym, (phase2KTMFlow M).delta (.inl v) sym = some (next, .keep, ∅, .stay))
    {lo hi : ℤ} {regs regsFin : Fin 3 → K} {T TFin : ℤ → BSSToKTMSym ⊕ K} {h hFin : ℤ} {t : ℕ}
    (hlo : lo ≤ h) (hhi : h ≤ hi)
    (hrest : (phase2KTMFlow M).CleanEval lo hi next regs T h regsFin TFin hFin t) :
    (phase2KTMFlow M).CleanEval lo hi (some (.inl v)) regs T h regsFin TFin hFin (t + 1) := by
  classical
  rcases hcell : T h with g | a
  · have hc : (phase2KTMFlow M).CleanExitStep (.inl v) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨next, .keep, ∅, .stay, hδ (.inl g), rfl,
        fun _ _ h' => by cases h'⟩
    refine .step hlo hhi hc ?_
    rw [KTMFlow.stepAbs_inl hcell (hδ (.inl g)) (fun _ _ h' => by cases h')]
    simpa using hrest
  · have hc : (phase2KTMFlow M).CleanExitStep (.inl v) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨next, .keep, ∅, .stay, hδ (.inr b)⟩
    refine .step hlo hhi hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi' : i = h
      · subst hi'; simp [hcell]
      · simp [hi']
    simpa [hT] using hrest

private noncomputable def bssPosSet (M : BSSMachine K bo) :
    ℕ → BSSConfig K M.numNodes → ℤ → Finset ℤ
  | 0, _, pos => {pos}
  | t + 1, cfg, pos =>
    let d : ℤ := match M.nodes cfg.node with | .shift dir _ => dir.delta | _ => 0
    insert pos (bssPosSet M t (M.step cfg) (pos + d))

private theorem mem_bssPosSet_self (M : BSSMachine K bo) (t : ℕ)
    (cfg : BSSConfig K M.numNodes) (pos : ℤ) : pos ∈ bssPosSet M t cfg pos := by
  cases t <;> simp [bssPosSet]

private theorem bssPosSet_subset_trace (M : BSSMachine K bo) :
    ∀ (t : ℕ) (cfg : BSSConfig K M.numNodes) (pos p : ℤ),
      p ∈ bssPosSet M t cfg pos →
      p = M.tracePos t cfg pos ∨ p ∈ M.traceCoords t cfg pos
  | 0, cfg, pos, p, hp => by
    simp only [bssPosSet, Finset.mem_singleton] at hp
    rw [BSSMachine.tracePos_zero]; exact Or.inl hp
  | t + 1, cfg, pos, p, hp => by
    simp only [bssPosSet, Finset.mem_insert] at hp
    rcases hp with rfl | hp'
    · cases hnode : M.nodes cfg.node with
      | shift dir next =>
        right; rw [BSSMachine.traceCoords_succ]
        refine Finset.mem_union_left _ ?_
        rw [M.nodeCoords_of_shift hnode]; simp
      | input _ | output | compute _ _ | branch _ _ =>
        rcases bssPosSet_subset_trace M t (M.step cfg) p p
          (mem_bssPosSet_self M t (M.step cfg) p) with heq | hmem
        · left; rw [BSSMachine.tracePos_succ, hnode]; simpa using heq
        · right; rw [BSSMachine.traceCoords_succ, hnode]
          exact Finset.mem_union_right _ (by simpa using hmem)
    · rcases bssPosSet_subset_trace M t (M.step cfg) _ p hp' with heq | hmem
      · left; rw [BSSMachine.tracePos_succ]; exact heq
      · right; rw [BSSMachine.traceCoords_succ]; exact Finset.mem_union_right _ hmem

private theorem bssPosSet_interval (M : BSSMachine K bo) :
    ∀ (t : ℕ) (cfg : BSSConfig K M.numNodes) (pos : ℤ),
      ∃ lo hi : ℤ, lo ≤ pos ∧ pos ≤ hi ∧
        (∀ p ∈ bssPosSet M t cfg pos, lo ≤ p ∧ p ≤ hi) ∧
        Finset.Icc lo hi ⊆ bssPosSet M t cfg pos
  | 0, cfg, pos =>
    ⟨pos, pos, le_refl _, le_refl _, fun p hp => by simp [bssPosSet] at hp; omega,
      fun p hp => by simp only [Finset.mem_Icc] at hp; simp [bssPosSet]; omega⟩
  | t + 1, cfg, pos => by
    set d : ℤ := match M.nodes cfg.node with | .shift dir _ => dir.delta | _ => 0
    have hd : -1 ≤ d ∧ d ≤ 1 := by
      dsimp only [d]; cases M.nodes cfg.node with
      | shift dir _ => cases dir <;> simp
      | _ => simp
    obtain ⟨lo, hi, hlo, hhi, hsub, hicc⟩ := bssPosSet_interval M t (M.step cfg) (pos + d)
    refine ⟨min pos lo, max pos hi, min_le_left _ _, le_max_left _ _, ?_, ?_⟩
    · intro p hp
      simp only [bssPosSet, Finset.mem_insert] at hp
      rcases hp with rfl | hp'
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · obtain ⟨h1, h2⟩ := hsub p hp'
        exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_right _ _)⟩
    · intro p hp
      simp only [Finset.mem_Icc] at hp
      simp only [bssPosSet, Finset.mem_insert]
      by_cases hEq : p = pos
      · exact Or.inl hEq
      · right; exact hicc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

private theorem cleanEval_phase2_run (M : BSSMachine K bo) {lo hi : ℤ} :
    ∀ (t : ℕ) (cfg : BSSConfig K M.numNodes) (pos : ℤ)
      (regs : Fin 3 → K) (T : ℤ → BSSToKTMSym ⊕ K),
      TapeRep cfg.tape pos T →
      (∀ p ∈ bssPosSet M t cfg pos,
        lo ≤ p - (bssMaxRadius M : ℤ) ∧ p + (bssMaxRadius M : ℤ) ≤ hi) →
      (M.run t cfg).node = M.haltNode →
      ∃ (regsFin : Fin 3 → K) (TFin : ℤ → BSSToKTMSym ⊕ K) (t' : ℕ),
        (phase2KTMFlow M).CleanEval lo hi (some (.inl cfg.node)) regs T pos
          regsFin TFin (M.tracePos t cfg pos) t' ∧
        TapeRep (M.run t cfg).tape (M.tracePos t cfg pos) TFin := by
  have hRge2 : 2 ≤ bssMaxRadius M := by dsimp only [bssMaxRadius]; omega
  intro t
  induction t with
  | zero =>
    intro cfg pos regs T hrep hband hhalt
    simp only [BSSMachine.run_zero, BSSMachine.tracePos_zero] at hhalt ⊢
    have hposB := hband pos (mem_bssPosSet_self M 0 cfg pos)
    have hout : M.nodes cfg.node = .output := by
      have hh : M.haltNode = ⟨M.numNodes - 1, by have := M.two_le_numNodes; omega⟩ :=
        Fin.ext M.haltNode_val
      rw [hhalt, hh]; exact M.output_node
    refine ⟨regs, T, 1, ?_, hrep⟩
    exact cleanEval_inl_step M cfg.node (next := none)
      (fun sym => by simp [phase2KTMFlow, hout])
      (by omega) (by omega) (KTMFlow.CleanEval.exit regs T pos (by omega) (by omega))
  | succ t ih =>
    intro cfg pos regs T hrep hband hhalt
    have hposB := hband pos (mem_bssPosSet_self M (t + 1) cfg pos)
    have hbandNext : ∀ p ∈ bssPosSet M t (M.step cfg)
        (pos + match M.nodes cfg.node with | .shift dir _ => dir.delta | _ => 0),
        lo ≤ p - (bssMaxRadius M : ℤ) ∧ p + (bssMaxRadius M : ℤ) ≤ hi :=
      fun p hp => hband p (by simp [bssPosSet, hp])
    cases hnode : M.nodes cfg.node with
    | output =>
      have hv : cfg.node = M.haltNode :=
        Fin.ext ((M.unique_output cfg.node hnode).trans M.haltNode_val.symm)
      have hrun : M.run (t + 1) cfg = cfg := by
        have hcfg : cfg = ⟨M.haltNode, cfg.tape⟩ := BSSConfig.ext hv rfl
        rw [hcfg, M.run_halt]
      have htp : ∀ k : ℕ, M.tracePos k cfg pos = pos := by
        intro k; induction k with
        | zero => exact BSSMachine.tracePos_zero M cfg pos
        | succ k ihk =>
          rw [BSSMachine.tracePos_succ, hnode, M.step_of_output cfg hnode]; simpa using ihk
      rw [hrun, htp (t + 1)]
      refine ⟨regs, T, 1, ?_, hrep⟩
      exact cleanEval_inl_step M cfg.node (next := none)
        (fun sym => by simp [phase2KTMFlow, hnode])
        (by omega) (by omega) (KTMFlow.CleanEval.exit regs T pos (by omega) (by omega))
    | input next =>
      have hstep : M.step cfg = ⟨next, cfg.tape⟩ := M.step_of_input cfg hnode
      rw [BSSMachine.run_succ, hstep] at hhalt ⊢
      rw [BSSMachine.tracePos_succ, hnode, hstep]; simp only [add_zero]
      obtain ⟨rF, TF, t', hEv, hrepF⟩ := ih ⟨next, cfg.tape⟩ pos regs T hrep
        (by simpa [hnode, hstep] using hbandNext) hhalt
      exact ⟨rF, TF, t' + 1, cleanEval_inl_step M cfg.node (next := some (.inl next))
        (fun sym => by simp [phase2KTMFlow, hnode]) (by omega) (by omega) hEv, hrepF⟩
    | shift dir next =>
      have hstep : M.step cfg = ⟨next, dir.apply cfg.tape⟩ := M.step_of_shift cfg hnode
      rw [BSSMachine.run_succ, hstep] at hhalt ⊢
      rw [BSSMachine.tracePos_succ, hnode, hstep]
      have hbody : (nodeBodyProg M cfg.node).Runs regs T pos regs T (pos + dir.delta) lo hi 1 := by
        cases dir with
        | left =>
          have hm := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
            (0 : Fin 3) .left regs T pos).mono_band (lo' := lo) (hi' := hi)
            (by simp; omega) (by simp; omega)
          simpa [nodeBodyProg, hnode] using hm
        | right =>
          have hm := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
            (0 : Fin 3) .right regs T pos).mono_band (lo' := lo) (hi' := hi)
            (by simp; omega) (by simp; omega)
          simpa [nodeBodyProg, hnode] using hm
      have hrep' : TapeRep (dir.apply cfg.tape) (pos + dir.delta) T := by
        cases dir with
        | left =>
          simp only [BSSShiftDir.apply_left, BSSShiftDir.delta_left]
          exact tapeRep_shiftLeft hrep
        | right =>
          simp only [BSSShiftDir.apply_right, BSSShiftDir.delta_right, ← sub_eq_add_neg]
          exact tapeRep_shiftRight hrep
      obtain ⟨rF, TF, t', hEv, hrepF⟩ := ih ⟨next, dir.apply cfg.tape⟩ (pos + dir.delta) regs T
        hrep' (by simpa [hnode, hstep] using hbandNext) hhalt
      have hnext : phase2Next M cfg.node = some (.inl next) := by simp [phase2Next, hnode]
      have hEmb := cleanEval_embed_phase2 M cfg.node (KTMFlow.cleanRunsTo_iff.mp hbody)
        (by rw [hnext]; exact hEv)
      refine ⟨rF, TF, 1 + t' + 1, ?_, hrepF⟩
      exact cleanEval_inl_step M cfg.node (fun sym => by simp [phase2KTMFlow, hnode])
        (by omega) (by omega) hEmb
    | compute op next =>
      have hstep : M.step cfg = ⟨next, op.apply cfg.tape⟩ := M.step_of_compute cfg hnode
      rw [BSSMachine.run_succ, hstep] at hhalt ⊢
      rw [BSSMachine.tracePos_succ, hnode, hstep]; simp only [add_zero]
      have hcoord : ∀ c ∈ op.coords, c.natAbs + 2 ≤ bssMaxRadius M := fun c hc =>
        coord_natAbs_le_radius M cfg.node (by rw [M.nodeCoords_of_compute hnode]; exact hc)
      have hbodyEx : ∃ (rM : Fin 3 → K) (TM : ℤ → BSSToKTMSym ⊕ K) (tb : ℕ),
          (nodeBodyProg M cfg.node).Runs regs T pos rM TM pos lo hi tb ∧
          TapeRep (op.apply cfg.tape) pos TM := by
        cases op with
        | const i c =>
          have hiR : i.natAbs + 2 ≤ bssMaxRadius M := hcoord i (by simp)
          have h1 := (runs_shiftHeadBy (K := K) (bo := bo) i regs T pos).mono_band (lo' := lo)
            (hi' := hi) (by omega) (by omega)
          have h2 := (KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := BSSToKTMSym)
            (blank := .blank) (0 : Fin 3) c .stay regs T (pos + i)).mono_band
            (lo' := lo) (hi' := hi) (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_stay, add_zero] at h2
          have h3 := (runs_shiftHeadBy (K := K) (bo := bo) (-i) regs
            (Function.update T (pos + i) (.inr c)) (pos + i)).mono_band (lo' := lo) (hi' := hi)
            (by omega) (by omega)
          rw [show pos + i + -i = pos by omega] at h3
          refine ⟨regs, Function.update T (pos + i) (.inr c), i.natAbs + (1 + (-i).natAbs),
            by simpa [nodeBodyProg, hnode] using h1.seq (h2.seq h3),
            by rw [BSSCompOp.apply_const]; exact tapeRep_update_const hrep i c⟩
        | add i j k =>
          have hiR : i.natAbs + 2 ≤ bssMaxRadius M := hcoord i (by simp)
          have hjR : j.natAbs + 2 ≤ bssMaxRadius M := hcoord j (by simp)
          have hkR : k.natAbs + 2 ≤ bssMaxRadius M := hcoord k (by simp)
          have h1 := (runs_shiftHeadBy (K := K) (bo := bo) j regs T pos).mono_band (lo' := lo)
            (hi' := hi) (by omega) (by omega)
          obtain ⟨T1, t1, h2, hrep1⟩ := runs_readToReg (K := K) (bo := bo) 1 j hrep regs
          have h2' := h2.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
          set r1 := Function.update regs 1 (cfg.tape j)
          have h3 := (runs_shiftHeadBy (K := K) (bo := bo) (k - j) r1 T1 (pos + j)).mono_band
            (lo' := lo) (hi' := hi) (by omega) (by omega)
          rw [show pos + j + (k - j) = pos + k by omega] at h3
          obtain ⟨T2, t2, h4, hrep2⟩ := runs_readToReg (K := K) (bo := bo) 2 k hrep1 r1
          have h4' := h4.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
          set r2 := Function.update r1 2 (cfg.tape k)
          have h5 := (runs_shiftHeadBy (K := K) (bo := bo) (i - k) r2 T2 (pos + k)).mono_band
            (lo' := lo) (hi' := hi) (by omega) (by omega)
          rw [show pos + k + (i - k) = pos + i by omega] at h5
          have h6 := (KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := BSSToKTMSym)
            (blank := .blank) (0 : Fin 3) (0 : K) .stay r2 T2 (pos + i)).mono_band
            (lo' := lo) (hi' := hi) (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_stay, add_zero] at h6
          have h7 := (KTMProg.runs_arithK (K := K) (bo := bo) (Γ := BSSToKTMSym)
            (blank := .blank) .add 1 .stay r2
            (Function.update T2 (pos + i) (.inr 0)) (pos + i)
            (Function.update_self _ _ _)).mono_band (lo' := lo) (hi' := hi)
            (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_stay, add_zero, KTMArithOp.apply_add, zero_add,
            Function.update_idem] at h7
          have h8 := (KTMProg.runs_arithK (K := K) (bo := bo) (Γ := BSSToKTMSym)
            (blank := .blank) .add 2 .stay r2
            (Function.update T2 (pos + i) (.inr (r2 1))) (pos + i)
            (Function.update_self _ _ _)).mono_band (lo' := lo) (hi' := hi)
            (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_stay, add_zero, KTMArithOp.apply_add,
            Function.update_idem] at h8
          have hval : r2 1 + r2 2 = cfg.tape j + cfg.tape k := by simp [r2, r1]
          rw [hval] at h8
          have h9 := (runs_shiftHeadBy (K := K) (bo := bo) (-i) r2
            (Function.update T2 (pos + i) (.inr (cfg.tape j + cfg.tape k))) (pos + i)).mono_band
            (lo' := lo) (hi' := hi) (by omega) (by omega)
          rw [show pos + i + -i = pos by omega] at h9
          refine ⟨r2, Function.update T2 (pos + i) (.inr (cfg.tape j + cfg.tape k)),
            j.natAbs + (t1 + ((k - j).natAbs + (t2 + ((i - k).natAbs +
              (1 + (1 + (1 + (-i).natAbs))))))),
            by simpa [nodeBodyProg, hnode] using
              h1.seq (h2'.seq (h3.seq (h4'.seq (h5.seq (h6.seq (h7.seq (h8.seq h9))))))),
            by rw [BSSCompOp.apply_add]
               exact tapeRep_update_const hrep2 i (cfg.tape j + cfg.tape k)⟩
        | mul i j k =>
          have hiR : i.natAbs + 2 ≤ bssMaxRadius M := hcoord i (by simp)
          have hjR : j.natAbs + 2 ≤ bssMaxRadius M := hcoord j (by simp)
          have hkR : k.natAbs + 2 ≤ bssMaxRadius M := hcoord k (by simp)
          have h1 := (runs_shiftHeadBy (K := K) (bo := bo) j regs T pos).mono_band (lo' := lo)
            (hi' := hi) (by omega) (by omega)
          obtain ⟨T1, t1, h2, hrep1⟩ := runs_readToReg (K := K) (bo := bo) 1 j hrep regs
          have h2' := h2.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
          set r1 := Function.update regs 1 (cfg.tape j)
          have h3 := (runs_shiftHeadBy (K := K) (bo := bo) (k - j) r1 T1 (pos + j)).mono_band
            (lo' := lo) (hi' := hi) (by omega) (by omega)
          rw [show pos + j + (k - j) = pos + k by omega] at h3
          obtain ⟨T2, t2, h4, hrep2⟩ := runs_readToReg (K := K) (bo := bo) 2 k hrep1 r1
          have h4' := h4.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
          set r2 := Function.update r1 2 (cfg.tape k)
          have h5 := (runs_shiftHeadBy (K := K) (bo := bo) (i - k) r2 T2 (pos + k)).mono_band
            (lo' := lo) (hi' := hi) (by omega) (by omega)
          rw [show pos + k + (i - k) = pos + i by omega] at h5
          have h6 := (KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := BSSToKTMSym)
            (blank := .blank) (0 : Fin 3) (0 : K) .stay r2 T2 (pos + i)).mono_band
            (lo' := lo) (hi' := hi) (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_stay, add_zero] at h6
          have h7 := (KTMProg.runs_arithK (K := K) (bo := bo) (Γ := BSSToKTMSym)
            (blank := .blank) .add 1 .stay r2
            (Function.update T2 (pos + i) (.inr 0)) (pos + i)
            (Function.update_self _ _ _)).mono_band (lo' := lo) (hi' := hi)
            (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_stay, add_zero, KTMArithOp.apply_add, zero_add,
            Function.update_idem] at h7
          have h8 := (KTMProg.runs_arithK (K := K) (bo := bo) (Γ := BSSToKTMSym)
            (blank := .blank) .mul 2 .stay r2
            (Function.update T2 (pos + i) (.inr (r2 1))) (pos + i)
            (Function.update_self _ _ _)).mono_band (lo' := lo) (hi' := hi)
            (by simp; omega) (by simp; omega)
          simp only [KTMShift.delta_stay, add_zero, KTMArithOp.apply_mul,
            Function.update_idem] at h8
          have hval : r2 1 * r2 2 = cfg.tape j * cfg.tape k := by simp [r2, r1]
          rw [hval] at h8
          have h9 := (runs_shiftHeadBy (K := K) (bo := bo) (-i) r2
            (Function.update T2 (pos + i) (.inr (cfg.tape j * cfg.tape k))) (pos + i)).mono_band
            (lo' := lo) (hi' := hi) (by omega) (by omega)
          rw [show pos + i + -i = pos by omega] at h9
          refine ⟨r2, Function.update T2 (pos + i) (.inr (cfg.tape j * cfg.tape k)),
            j.natAbs + (t1 + ((k - j).natAbs + (t2 + ((i - k).natAbs +
              (1 + (1 + (1 + (-i).natAbs))))))),
            by simpa [nodeBodyProg, hnode] using
              h1.seq (h2'.seq (h3.seq (h4'.seq (h5.seq (h6.seq (h7.seq (h8.seq h9))))))),
            by rw [BSSCompOp.apply_mul]
               exact tapeRep_update_const hrep2 i (cfg.tape j * cfg.tape k)⟩
      obtain ⟨rM, TM, tb, hbody, hrepM⟩ := hbodyEx
      obtain ⟨rF, TF, t', hEv, hrepF⟩ := ih ⟨next, op.apply cfg.tape⟩ pos rM TM hrepM
        (by simpa [hnode, hstep] using hbandNext) hhalt
      have hnext : phase2Next M cfg.node = some (.inl next) := by simp [phase2Next, hnode]
      have hEmb := cleanEval_embed_phase2 M cfg.node (KTMFlow.cleanRunsTo_iff.mp hbody)
        (by rw [hnext]; exact hEv)
      refine ⟨rF, TF, tb + t' + 1, ?_, hrepF⟩
      exact cleanEval_inl_step M cfg.node (fun sym => by simp [phase2KTMFlow, hnode])
        (by omega) (by omega) hEmb
    | branch negNext posNext =>
      classical
      have hstep : M.step cfg =
          if bo.branchCond (cfg.tape 1) (cfg.tape 2) then ⟨negNext, cfg.tape⟩
          else ⟨posNext, cfg.tape⟩ := M.step_of_branch cfg hnode
      rw [BSSMachine.run_succ, hstep] at hhalt ⊢
      rw [BSSMachine.tracePos_succ, hnode, hstep]; simp only [add_zero]
      have h1 := (runs_shiftHeadBy (K := K) (bo := bo) 2 regs T pos).mono_band (lo' := lo)
        (hi' := hi) (by omega) (by omega)
      obtain ⟨T1, t1, h2, hrep1⟩ := runs_readToReg (K := K) (bo := bo) 2 2 hrep regs
      have h2' := h2.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
      set r1 := Function.update regs 2 (cfg.tape 2)
      have h3 := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
        (0 : Fin 3) .right r1 T1 (pos + 2)).mono_band
        (lo' := lo) (hi' := hi) (by simp; omega) (by simp; omega)
      simp only [KTMShift.delta_right, show pos + 2 + -1 = pos + 1 by omega] at h3
      obtain ⟨T2, t2, h4, hrep2, hcell2⟩ := runs_bEnsureK (K := K) (bo := bo) (c := 1) hrep1 r1
      have h4' := h4.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
      have hbody : (nodeBodyProg M cfg.node).Runs regs T pos r1 T2 (pos + 1) lo hi
          (2 + (t1 + (1 + t2))) := by
        simpa [nodeBodyProg, hnode] using h1.seq (h2'.seq (h3.seq h4'))
      set b : Bool := decide (bo.branchCond (cfg.tape 1) (cfg.tape 2))
      set nextNode : Fin M.numNodes := if b then negNext else posNext
      have hstepEq : (if bo.branchCond (cfg.tape 1) (cfg.tape 2) then
          (⟨negNext, cfg.tape⟩ : BSSConfig K M.numNodes) else ⟨posNext, cfg.tape⟩) =
          ⟨nextNode, cfg.tape⟩ := by
        dsimp only [nextNode, b]; split_ifs <;> simp_all
      rw [hstepEq] at hhalt ⊢
      obtain ⟨rF, TF, t', hEv, hrepF⟩ := ih ⟨nextNode, cfg.tape⟩ pos r1 T2 hrep2
        (by simpa [hnode, hstep, hstepEq] using hbandNext) hhalt
      have hBranchStep : (phase2KTMFlow M).CleanEval lo hi (some (.inr (.inr cfg.node)))
          r1 T2 (pos + 1) rF TF (M.tracePos t ⟨nextNode, cfg.tape⟩ pos) (t' + 1) := by
        have hc : (phase2KTMFlow M).CleanExitStep (.inr (.inr cfg.node)) r1 T2 (pos + 1) :=
          (KTMFlow.cleanExitStep_inr_iff hcell2).mpr fun b' _ =>
            ⟨some (.inl (if b' then negNext else posNext)), .keep, ∅, .right,
              by simp [phase2KTMFlow, hnode]⟩
        refine .step (by omega) (by omega) hc ?_
        have hb : b = true ↔ bo.evalRel ((phase2KTMFlow M).branchPred
            (.inr (.inr cfg.node))).1.toRelOp (cfg.tape 1)
            (r1 ((phase2KTMFlow M).branchPred (.inr (.inr cfg.node))).2) := by
          simp only [phase2KTMFlow, r1, Function.update_self, evalRel_ktmBranchOp, b,
            decide_eq_true_iff]
        have hδ : (phase2KTMFlow M).delta (.inr (.inr cfg.node)) (.inr b) =
            some (some (.inl nextNode), .keep, ∅, .right) := by
          simp [phase2KTMFlow, hnode, nextNode]
        rw [KTMFlow.stepAbs_inr hcell2 hb hδ]
        have hT2 : Function.update T2 (pos + 1) (.inr (cfg.tape 1)) = T2 := by
          funext i; by_cases hi' : i = pos + 1
          · subst hi'; simp [hcell2]
          · simp [hi']
        simpa [hT2, show pos + 1 + -1 = pos by omega] using hEv
      have hnext : phase2Next M cfg.node = some (.inr (.inr cfg.node)) := by
        simp [phase2Next, hnode]
      have hEmb := cleanEval_embed_phase2 M cfg.node (KTMFlow.cleanRunsTo_iff.mp hbody)
        (by rw [hnext]; exact hBranchStep)
      refine ⟨rF, TF, 2 + (t1 + (1 + t2)) + (t' + 1) + 1, ?_, hrepF⟩
      exact cleanEval_inl_step M cfg.node (fun sym => by simp [phase2KTMFlow, hnode])
        (by omega) (by omega) hEmb

/-! ### Phase 3: Extract Single-Element Output `[y]` and Main Simulation Theorem -/

private def phase3OutputOne : BProg K bo :=
  (KTMProg.move 0 .left).seq <|
  bEnsureK.seq <|
  (KTMProg.move 0 .left).seq <|
  KTMProg.writeSym 0 .blank .right

/-- Complete `KTMProg` simulating single-output `BSSMachine K bo` on a `K`-TM. -/
def bssToKTMProg (M : BSSMachine K bo) : BProg K bo :=
  phase1Init.seq <| (phase2Prog M).seq phase3OutputOne

/-- **Linear-space simulation of a single-output `BSS_K` machine by a `K`-Turing machine**:
for every `M : BSSMachine K bo`, there exist a `KTuringMachine K bo` `M'` and constant `c` such
that whenever `M.HaltsWith xs [y] t`, `M'` halts on `xs` with output `[y]` using space at most
`c * M.spaceUsed xs t + c`. -/
theorem exists_ktm_simulating_bss_one [Nontrivial K] (M : BSSMachine K bo) :
    ∃ (M' : KTuringMachine K bo) (c : ℕ),
      ∀ (xs : List K) (y : K) (t : ℕ),
        M.HaltsWith xs [y] t →
        ∃ t' : ℕ, M'.HaltsWith xs [y] t' ∧ M'.spaceUsed xs t' ≤ c * M.spaceUsed xs t + c := by
  let P := bssToKTMProg M
  let M' := P.toMachine (0 : Fin 3)
  refine ⟨M', 4 + 2 * bssMaxRadius M + 20, fun xs y t hhalt => ?_⟩
  obtain ⟨loP, hiP, hloP0, hhiP0, hsubP, hiccP⟩ := bssPosSet_interval M t (M.initConfig xs) 0
  set R := bssMaxRadius M
  set lo : ℤ := min (loP - (R : ℤ)) (-(xs.length : ℤ) - 1)
  set hi : ℤ := max (hiP + (R : ℤ)) ((xs.length : ℤ) + 2)
  have hT_in : ∀ i : ℤ, M'.inputTape xs i =
      if h : 1 ≤ i ∧ i ≤ (xs.length : ℤ) then .inr (xs[(i - 1).toNat]'(by omega))
      else .inl .blank := fun i => by
    by_cases h : 1 ≤ i ∧ i ≤ (xs.length : ℤ)
    · simp only [h]
      have hk : (i - 1).toNat < xs.length := by omega
      have hEq : ((i - 1).toNat : ℤ) + 1 = i := by omega
      have hp := M'.inputTape_apply_pos xs hk
      rwa [hEq] at hp
    · simp only [h, ↓reduceDIte]
      by_cases hle : i ≤ 0
      · exact M'.inputTape_apply_le_zero xs hle
      · exact M'.inputTape_apply_gt xs (by omega)
  obtain ⟨r1, T1, t1, h1, hrep1⟩ := runs_phase1Init (K := K) (bo := bo) xs (M'.inputTape xs) hT_in
  have h1' := h1.mono_band (lo' := lo) (hi' := hi)
    (le_trans (min_le_right _ _) (le_refl _))
    (le_trans (by omega) (le_max_right _ _))
  have hbandP : ∀ p ∈ bssPosSet M t (M.initConfig xs) 0,
      lo ≤ p - (R : ℤ) ∧ p + (R : ℤ) ≤ hi := fun p hp => by
    obtain ⟨h1p, h2p⟩ := hsubP p hp
    exact ⟨le_trans (min_le_left _ _) (by omega), le_trans (by omega) (le_max_left _ _)⟩
  obtain ⟨hHaltNode, hHaltOut⟩ := BSSMachine.haltsWith_iff.mp hhalt
  obtain ⟨r2, T2, t2, h2Ev, hrep2⟩ := cleanEval_phase2_run M t (M.initConfig xs) 0 r1 T1
    (by rw [BSSMachine.initConfig_tape]; exact hrep1) hbandP hHaltNode
  rw [BSSMachine.initConfig_node] at h2Ev
  have h2 : (phase2Prog M).Runs r1 T1 0 r2 T2 (M.tracePos t (M.initConfig xs) 0) lo hi t2 :=
    KTMProg.runs_ofKTMFlow ((KTMFlow.cleanRunsTo_iff).mpr h2Ev)
  set posF := M.tracePos t (M.initConfig xs) 0
  have hposF_mem : posF ∈ bssPosSet M t (M.initConfig xs) 0 := by
    have hgen : ∀ (k : ℕ) (cfg : BSSConfig K M.numNodes) (pos : ℤ),
        M.tracePos k cfg pos ∈ bssPosSet M k cfg pos := by
      intro k; induction k with
      | zero => intro cfg pos; simp [bssPosSet]
      | succ k ihk =>
        intro cfg pos; simp only [BSSMachine.tracePos_succ, bssPosSet, Finset.mem_insert]
        exact Or.inr (ihk _ _)
    exact hgen t (M.initConfig xs) 0
  have hposF_B := hbandP posF hposF_mem
  have hRge2 : 2 ≤ R := by dsimp only [R, bssMaxRadius]; omega
  -- Phase 3
  have h3a := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
    (0 : Fin 3) .left r2 T2 posF).mono_band (lo' := lo) (hi' := hi)
    (by simp; omega) (by simp; omega)
  simp only [KTMShift.delta_left] at h3a
  obtain ⟨T3, t3b, h3b, _, hcell3⟩ := runs_bEnsureK (K := K) (bo := bo) (c := 1) hrep2 r2
  have h3b' := h3b.mono_band (lo' := lo) (hi' := hi) (by omega) (by omega)
  have h3c := (KTMProg.runs_move (K := K) (bo := bo) (Γ := BSSToKTMSym) (blank := .blank)
    (0 : Fin 3) .left r2 T3 (posF + 1)).mono_band (lo' := lo) (hi' := hi)
    (by simp; omega) (by simp; omega)
  simp only [KTMShift.delta_left, show posF + 1 + 1 = posF + 2 by omega] at h3c
  have h3d := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := BSSToKTMSym.blank)
    (0 : Fin 3) .blank .right r2 T3 (posF + 2)).mono_band (lo' := lo) (hi' := hi)
    (by simp; omega) (by simp; omega)
  simp only [KTMShift.delta_right, show posF + 2 + -1 = posF + 1 by omega] at h3d
  set TFin := Function.update T3 (posF + 2) (.inl BSSToKTMSym.blank)
  have hFull : P.Runs (fun _ => 0) (M'.inputTape xs) 1 r2 TFin (posF + 1) lo hi
      (t1 + (t2 + (1 + (t3b + (1 + 1))))) :=
    h1'.seq (h2.seq (h3a.seq (h3b'.seq (h3c.seq h3d))))
  have hyEq : (M.run t (M.initConfig xs)).tape 1 = y := by
    have hlen : (outputMap (M.run t (M.initConfig xs)).tape).length = 1 := by rw [hHaltOut]; rfl
    have hg := outputMap_getElem (M.run t (M.initConfig xs)).tape 0 (by omega)
    simp only [Nat.cast_zero, zero_add] at hg
    rw [← hg]; simp [hHaltOut]
  obtain ⟨hHaltM', hSpaceM'⟩ := P.toMachine_halts_and_space (0 : Fin 3) xs [y] hFull
    (fun k hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero, TFin]
      rw [Function.update_of_ne (by omega), hcell3, hyEq])
    (by simp only [List.length_cons, List.length_nil, zero_add, Nat.cast_one,
          show posF + 1 + 1 = posF + 2 by omega, TFin, Function.update_self])
  refine ⟨_, hHaltM', hSpaceM'.trans ?_⟩
  have hPSet_sub : bssPosSet M t (M.initConfig xs) 0 ⊆ M.usedCoords xs t := by
    intro p hp
    rcases bssPosSet_subset_trace M t (M.initConfig xs) 0 p hp with rfl | hmem
    · exact M.tracePos_mem_usedCoords xs t
    · exact M.traceCoords_subset_usedCoords xs t hmem
  have hPwidth : (hiP - loP + 1).toNat ≤ M.spaceUsed xs t := by
    rw [M.spaceUsed_eq_card_usedCoords]
    have hc : (Finset.Icc loP hiP).card ≤ (M.usedCoords xs t).card :=
      Finset.card_le_card (hiccP.trans hPSet_sub)
    rw [Int.card_Icc] at hc; omega
  have hxsLeS : 2 * xs.length + 1 ≤ M.spaceUsed xs t := by
    rw [M.spaceUsed_eq_card_usedCoords]
    have hc := Finset.card_le_card (M.input_Icc_subset_usedCoords xs t)
    rw [Int.card_Icc] at hc; omega
  have hSpan : max hi (max (xs.length : ℤ) (posF + 1 + (1 : ℤ) - 1)) - min lo 1 + 1 ≤
      ((hiP - loP + 1) + (2 * (xs.length : ℤ) + 1) + 2 * (R : ℤ) + 6) := by
    dsimp only [lo, hi]; omega
  have hFinal : (max hi (max (xs.length : ℤ) (posF + 1 + ((1 : ℕ) : ℤ) - 1)) - min lo 1 + 1).toNat ≤
      (4 + 2 * R + 20) * M.spaceUsed xs t + (4 + 2 * R + 20) := by
    have h1 : (max hi (max (xs.length : ℤ) (posF + 1 + (([y] : List K).length : ℤ) - 1)) -
        min lo 1 + 1).toNat ≤ M.spaceUsed xs t + M.spaceUsed xs t + 2 * R + 6 := by
      simp only [List.length_cons, List.length_nil, zero_add, Nat.cast_one]
      omega
    have h2 : 2 * M.spaceUsed xs t ≤ (4 + 2 * R + 20) * M.spaceUsed xs t :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  simpa only [List.length_cons, List.length_nil, zero_add] using hFinal

end BSSToKTMSim

end Papers.arxiv_2502_12939
