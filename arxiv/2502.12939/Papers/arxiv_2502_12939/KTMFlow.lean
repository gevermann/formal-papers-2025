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

public import Papers.arxiv_2502_12939.KTuringMachine
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Compositional `K`-Turing Machine Flowcharts (`KTMFlow`)

This module provides a compositional flowchart builder `KTMFlow` over a fixed finite tape alphabet
`Γ` and finite register set `R`, compiling directly to `KTuringMachine K bo` with exact time and
space bounds (`KTMFlow.toMachine_halts_and_space`).

Crucially, `KTMFlow.Eval` tracks the tape in **absolute coordinates** `(T : ℤ → Γ ⊕ K, h : ℤ)`
related to `KTuringMachine`'s head-centered tape via `tapeView h T i = T (i + (h - 1))`. This
eliminates tape-shifting index arithmetic from higher-level `K`-TM correctness proofs.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Absolute-Coordinate Tape View -/

/-- Head-centered view of an absolute `K`-TM tape `T : ℤ → Γ ⊕ K` when the head sits at absolute
coordinate `h : ℤ`: relative coordinate `1` maps to absolute coordinate `h`. -/
@[expose]
def tapeView {Γ : Type} {K : Type u} (h : ℤ) (T : ℤ → Γ ⊕ K) : ℤ → Γ ⊕ K :=
  fun i => T (i + (h - 1))

@[simp]
theorem tapeView_apply {Γ : Type} {K : Type u} (h : ℤ) (T : ℤ → Γ ⊕ K) (i : ℤ) :
    tapeView h T i = T (i + (h - 1)) := rfl

theorem tapeView_one {Γ : Type} {K : Type u} (h : ℤ) (T : ℤ → Γ ⊕ K) :
    tapeView h T 1 = T h := by
  simp [tapeView]

@[simp]
theorem tapeView_at_one {Γ : Type} {K : Type u} (T : ℤ → Γ ⊕ K) :
    tapeView 1 T = T := by
  funext i; simp [tapeView]

theorem shift_tapeView {Γ : Type} {K : Type u} (sh : KTMShift) (h : ℤ) (T : ℤ → Γ ⊕ K) :
    sh.apply (tapeView h T) = tapeView (h + sh.delta) T := by
  funext i
  simp only [KTMShift.apply_apply, tapeView_apply]
  congr 1; omega

theorem shift_update_tapeView {Γ : Type} {K : Type u} (sh : KTMShift) (h : ℤ) (T : ℤ → Γ ⊕ K)
    (v : Γ ⊕ K) :
    sh.apply (Function.update (tapeView h T) 1 v) =
      tapeView (h + sh.delta) (Function.update T h v) := by
  funext i
  simp only [KTMShift.apply_apply, tapeView_apply]
  have hiff : i + sh.delta = 1 ↔ i + (h + sh.delta - 1) = h := by omega
  by_cases hi : i + sh.delta = 1
  · rw [hi, hiff.mp hi, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hi, Function.update_of_ne (mt hiff.mpr hi)]
    simp only [tapeView_apply]; congr 1; omega

/-! ### `KTMFlow` Structure and Absolute-Coordinate Semantics -/

/-- A compositional `K`-TM flowchart over alphabet `Γ`, registers `R`, and finite control state
type `S`. Returning `none` as the next state exits the flowchart cleanly (or halts once compiled
via `toMachine`). -/
structure KTMFlow (K : Type u) [Semiring K] (bo : BranchOrder K)
    (Γ : Type) [Fintype Γ] [DecidableEq Γ] (blank : Γ)
    (R : Type) [Fintype R] [DecidableEq R]
    (S : Type) [Fintype S] [DecidableEq S] : Type u where
  /-- Entry state (`none` exits immediately). -/
  entry : Option S
  /-- Branch predicate `(op, r)` for each state `s : S`. -/
  branchPred : S → KTMRelOp × R
  /-- Every branch predicate operator is permitted by `bo`. -/
  branchPred_allowed : ∀ s : S, bo.AllowsOp (branchPred s).1.toRelOp
  /-- Partial transition function returning `none` to halt or `some (next, write, regSet, shift)`
  where `next = none` exits the sub-flowchart. -/
  delta : S → (Γ ⊕ Bool) → Option (Option S × KTMWrite Γ K R × Finset R × KTMShift)

namespace KTMFlow

variable {K : Type u} [Semiring K] {bo : BranchOrder K}
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
variable {R : Type} [Fintype R] [DecidableEq R]
variable {S S₁ S₂ : Type} [Fintype S] [DecidableEq S]
variable [Fintype S₁] [DecidableEq S₁] [Fintype S₂] [DecidableEq S₂]

/-- Single-step transition in absolute coordinates `(regs, T, h)` from active state `s : S`.
Returns `none` as the next state when exiting or halting. -/
noncomputable def stepAbs (F : KTMFlow K bo Γ blank R S) (s : S) (regs : R → K)
    (T : ℤ → Γ ⊕ K) (h : ℤ) : Option S × (R → K) × (ℤ → Γ ⊕ K) × ℤ := by
  classical
  exact match T h with
  | .inl g =>
    match F.delta s (.inl g) with
    | none => (none, regs, T, h)
    | some (ns, wr, regSet, sh) =>
      if regSet ≠ ∅ then
        (none, regs, T, h)
      else
        match wr with
        | .arith _ _ => (none, regs, T, h)
        | .sym g' => (ns, regs, Function.update T h (.inl g'), h + sh.delta)
        | .val c => (ns, regs, Function.update T h (.inr c), h + sh.delta)
        | .keep => (ns, regs, T, h + sh.delta)
  | .inr a =>
    let (op, rPred) := F.branchPred s
    let cond : Bool := decide (bo.evalRel op.toRelOp a (regs rPred))
    match F.delta s (.inr cond) with
    | none => (none, regs, T, h)
    | some (ns, wr, regSet, sh) =>
      let newCell : Γ ⊕ K :=
        match wr with
        | .sym g' => .inl g'
        | .val c => .inr c
        | .keep => .inr a
        | .arith aop rArg => .inr (aop.apply a (regs rArg))
      let newRegs : R → K := fun r => if r ∈ regSet then a else regs r
      (ns, newRegs, Function.update T h newCell, h + sh.delta)

/-- Inductive big-step evaluation relation for `F` in absolute coordinates, certifying both the
exact step count `t` and that the head `h` remains inside `[lo, hi]` at every step and exit. -/
inductive Eval (F : KTMFlow K bo Γ blank R S) (lo hi : ℤ) :
    Option S → (R → K) → (ℤ → Γ ⊕ K) → ℤ → (R → K) → (ℤ → Γ ⊕ K) → ℤ → ℕ → Prop
  | exit (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (hlo : lo ≤ h) (hhi : h ≤ hi) :
      Eval F lo hi none regs T h regs T h 0
  | step {s : S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
      (hlo : lo ≤ h) (hhi : h ≤ hi)
      (hnext :
        let res := F.stepAbs s regs T h
        Eval F lo hi res.1 res.2.1 res.2.2.1 res.2.2.2 regsFin TFin hFin t) :
      Eval F lo hi (some s) regs T h regsFin TFin hFin (t + 1)

/-- Convenience predicate for a full run of `F` from `F.entry` to exit `none`. -/
def RunsTo (F : KTMFlow K bo Γ blank R S) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (regsFin : R → K) (TFin : ℤ → Γ ⊕ K) (hFin lo hi : ℤ) (t : ℕ) : Prop :=
  F.Eval lo hi F.entry regs T h regsFin TFin hFin t

/-- Widen the coordinate band `[lo, hi] ⊆ [lo', hi']` of an `Eval` derivation. -/
theorem Eval.mono_band {F : KTMFlow K bo Γ blank R S} {lo hi lo' hi' : ℤ}
    {s : Option S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F.Eval lo hi s regs T h regsFin TFin hFin t)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    F.Eval lo' hi' s regs T h regsFin TFin hFin t := by
  induction he with
  | exit regs T h h1 h2 => exact .exit regs T h (hlo.trans h1) (h2.trans hhi)
  | step h1 h2 _ ih => exact .step (hlo.trans h1) (h2.trans hhi) ih

theorem RunsTo.mono_band {F : KTMFlow K bo Γ blank R S}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi lo' hi' : ℤ} {t : ℕ}
    (hr : F.RunsTo regs T h regsFin TFin hFin lo hi t) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    F.RunsTo regs T h regsFin TFin hFin lo' hi' t :=
  Eval.mono_band hr hlo hhi

/-- Exact exit head is always within `[lo, hi]`. -/
theorem Eval.end_in_band {F : KTMFlow K bo Γ blank R S} {lo hi : ℤ}
    {s : Option S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F.Eval lo hi s regs T h regsFin TFin hFin t) : lo ≤ hFin ∧ hFin ≤ hi := by
  induction he with
  | exit _ _ _ h1 h2 => exact ⟨h1, h2⟩
  | step _ _ _ ih => exact ih

/-! ### Sequential Composition -/

/-- Sequential composition `F₁.seq F₂`: runs `F₁` until exit (`none`), then enters `F₂.entry`.
Note that if `F₁` hits an undefined transition (`none` in `delta`, or invalid `regSet`/`arith` on
a `Γ`-cell), `seq` treats it as exiting `F₁` only when `F₁.delta` returned `some (none, ...)`;
explicit halts remain halts by mapping `none` to `none`. -/
def seq (F₁ : KTMFlow K bo Γ blank R S₁) (F₂ : KTMFlow K bo Γ blank R S₂) :
    KTMFlow K bo Γ blank R (S₁ ⊕ S₂) where
  entry :=
    match F₁.entry with
    | some s₁ => some (.inl s₁)
    | none => F₂.entry.map .inr
  branchPred
    | .inl s₁ => F₁.branchPred s₁
    | .inr s₂ => F₂.branchPred s₂
  branchPred_allowed
    | .inl s₁ => F₁.branchPred_allowed s₁
    | .inr s₂ => F₂.branchPred_allowed s₂
  delta
    | .inl s₁, sym =>
      match F₁.delta s₁ sym with
      | none => none
      | some (some s₁', wr, rs, sh) => some (some (.inl s₁'), wr, rs, sh)
      | some (none, wr, rs, sh) => some (F₂.entry.map .inr, wr, rs, sh)
    | .inr s₂, sym =>
      match F₂.delta s₂ sym with
      | none => none
      | some (ns₂, wr, rs, sh) => some (ns₂.map .inr, wr, rs, sh)

private theorem eval_inr_seq {F₁ : KTMFlow K bo Γ blank R S₁} {F₂ : KTMFlow K bo Γ blank R S₂}
    {lo hi : ℤ} {s₂ : Option S₂} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ}
    {t : ℕ} (he : F₂.Eval lo hi s₂ regs T h regsFin TFin hFin t) :
    (F₁.seq F₂).Eval lo hi (s₂.map .inr) regs T h regsFin TFin hFin t := by
  induction he with
  | exit regs T h h1 h2 => exact .exit regs T h h1 h2
  | @step s regs regsFin T TFin h hFin t h1 h2 _ ih =>
    refine .step h1 h2 ?_
    have hEq : (F₁.seq F₂).stepAbs (.inr s) regs T h =
        ((F₂.stepAbs s regs T h).1.map .inr, (F₂.stepAbs s regs T h).2) := by
      classical
      unfold stepAbs seq
      dsimp only
      rcases hcell : T h with g | a
      · dsimp only
        rcases hδ : F₂.delta s (.inl g) with _ | ⟨ns, wr, rs, sh⟩
        · rfl
        · dsimp only
          split_ifs
          · rfl
          · cases wr <;> rfl
      · dsimp only
        rcases hδ : F₂.delta s (.inr (decide (bo.evalRel (F₂.branchPred s).1.toRelOp a
            (regs (F₂.branchPred s).2)))) with _ | ⟨ns, wr, rs, sh⟩
        · rfl
        · rfl
    simpa only [hEq] using ih

/-- Predicate that a single step of `F₁` does not abruptly halt (only exits cleanly via
`some (none, ...)`). -/
def CleanExitStep (F₁ : KTMFlow K bo Γ blank R S₁) (s : S₁) (regs : R → K)
    (T : ℤ → Γ ⊕ K) (h : ℤ) : Prop :=
  match T h with
  | .inl g =>
    ∃ ns wr rs sh, F₁.delta s (.inl g) = some (ns, wr, rs, sh) ∧
      rs = ∅ ∧ ∀ op r, wr ≠ .arith op r
  | .inr a =>
    ∀ b : Bool, (b = true ↔ bo.evalRel (F₁.branchPred s).1.toRelOp a (regs (F₁.branchPred s).2)) →
      ∃ ns wr rs sh, F₁.delta s (.inr b) = some (ns, wr, rs, sh)

/-- Clean big-step evaluation where every step uses a defined transition (no abrupt halts),
ensuring sequential composition `F₁.seq F₂` always transfers control to `F₂` upon exit. -/
inductive CleanEval (F : KTMFlow K bo Γ blank R S) (lo hi : ℤ) :
    Option S → (R → K) → (ℤ → Γ ⊕ K) → ℤ → (R → K) → (ℤ → Γ ⊕ K) → ℤ → ℕ → Prop
  | exit (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (hlo : lo ≤ h) (hhi : h ≤ hi) :
      CleanEval F lo hi none regs T h regs T h 0
  | step {s : S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
      (hlo : lo ≤ h) (hhi : h ≤ hi)
      (hclean : F.CleanExitStep s regs T h)
      (hnext :
        let res := F.stepAbs s regs T h
        CleanEval F lo hi res.1 res.2.1 res.2.2.1 res.2.2.2 regsFin TFin hFin t) :
      CleanEval F lo hi (some s) regs T h regsFin TFin hFin (t + 1)

theorem CleanEval.toEval {F : KTMFlow K bo Γ blank R S} {lo hi : ℤ}
    {s : Option S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F.CleanEval lo hi s regs T h regsFin TFin hFin t) :
    F.Eval lo hi s regs T h regsFin TFin hFin t := by
  induction he with
  | exit regs T h h1 h2 => exact .exit regs T h h1 h2
  | step h1 h2 _ _ ih => exact .step h1 h2 ih

theorem CleanEval.mono_band {F : KTMFlow K bo Γ blank R S} {lo hi lo' hi' : ℤ}
    {s : Option S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F.CleanEval lo hi s regs T h regsFin TFin hFin t)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    F.CleanEval lo' hi' s regs T h regsFin TFin hFin t := by
  induction he with
  | exit regs T h h1 h2 => exact .exit regs T h (hlo.trans h1) (h2.trans hhi)
  | step h1 h2 hc _ ih => exact .step (hlo.trans h1) (h2.trans hhi) hc ih

private theorem cleanEval_inr_seq {F₁ : KTMFlow K bo Γ blank R S₁}
    {F₂ : KTMFlow K bo Γ blank R S₂} {lo hi : ℤ} {s₂ : Option S₂}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F₂.CleanEval lo hi s₂ regs T h regsFin TFin hFin t) :
    (F₁.seq F₂).CleanEval lo hi (s₂.map .inr) regs T h regsFin TFin hFin t := by
  classical
  induction he with
  | exit regs T h h1 h2 => exact .exit regs T h h1 h2
  | @step s regs regsFin T TFin h hFin t h1 h2 hc _ ih =>
    have hc' : (F₁.seq F₂).CleanExitStep (.inr s) regs T h := by
      unfold CleanExitStep at hc ⊢
      rcases hcell : T h with g | a
      · rw [hcell] at hc
        obtain ⟨ns, wr, rs, sh, hδ, hrs, hwr⟩ := hc
        exact ⟨ns.map .inr, wr, rs, sh, by simp [KTMFlow.seq, hδ], hrs, hwr⟩
      · rw [hcell] at hc
        intro b hb
        obtain ⟨ns, wr, rs, sh, hδ⟩ := hc b hb
        exact ⟨ns.map .inr, wr, rs, sh, by simp [KTMFlow.seq, hδ]⟩
    refine .step h1 h2 hc' ?_
    have hEq : (F₁.seq F₂).stepAbs (.inr s) regs T h =
        ((F₂.stepAbs s regs T h).1.map .inr, (F₂.stepAbs s regs T h).2) := by
      unfold stepAbs KTMFlow.seq
      dsimp only
      rcases hcell : T h with g | a
      · dsimp only
        rcases hδ : F₂.delta s (.inl g) with _ | ⟨ns, wr, rs, sh⟩
        · rfl
        · dsimp only
          split_ifs
          · rfl
          · cases wr <;> rfl
      · dsimp only
        rcases hδ : F₂.delta s (.inr (decide (bo.evalRel (F₂.branchPred s).1.toRelOp a
            (regs (F₂.branchPred s).2)))) with _ | ⟨ns, wr, rs, sh⟩
        · rfl
        · rfl
    simpa only [hEq] using ih

theorem CleanEval.seq {F₁ : KTMFlow K bo Γ blank R S₁} {F₂ : KTMFlow K bo Γ blank R S₂}
    {lo hi : ℤ} {s₁ : Option S₁} {regs regsMid regsFin : R → K}
    {T TMid TFin : ℤ → Γ ⊕ K} {h hMid hFin : ℤ} {t₁ t₂ : ℕ}
    (he₁ : F₁.CleanEval lo hi s₁ regs T h regsMid TMid hMid t₁)
    (he₂ : F₂.CleanEval lo hi F₂.entry regsMid TMid hMid regsFin TFin hFin t₂) :
    (F₁.seq F₂).CleanEval lo hi
      (s₁.elim (F₂.entry.map .inr) (fun s => some (.inl s)))
      regs T h regsFin TFin hFin (t₁ + t₂) := by
  classical
  induction he₁ with
  | exit regs T h _ _ =>
    simpa only [Option.elim_none, Nat.zero_add] using cleanEval_inr_seq (F₁ := F₁) he₂
  | @step s regs regsMid T TMid h hMid t₁ h1 h2 hc _ ih =>
    have hc' : (F₁.seq F₂).CleanExitStep (.inl s) regs T h := by
      unfold CleanExitStep at hc ⊢
      rcases hcell : T h with g | a
      · rw [hcell] at hc
        obtain ⟨ns, wr, rs, sh, hδ, hrs, hwr⟩ := hc
        cases ns with
        | none => exact ⟨F₂.entry.map .inr, wr, rs, sh, by simp [KTMFlow.seq, hδ], hrs, hwr⟩
        | some s' => exact ⟨some (.inl s'), wr, rs, sh, by simp [KTMFlow.seq, hδ], hrs, hwr⟩
      · rw [hcell] at hc
        intro b hb
        obtain ⟨ns, wr, rs, sh, hδ⟩ := hc b hb
        cases ns with
        | none => exact ⟨F₂.entry.map .inr, wr, rs, sh, by simp [KTMFlow.seq, hδ]⟩
        | some s' => exact ⟨some (.inl s'), wr, rs, sh, by simp [KTMFlow.seq, hδ]⟩
    rw [show t₁ + 1 + t₂ = (t₁ + t₂) + 1 by omega]
    refine .step h1 h2 hc' ?_
    have hEq : (F₁.seq F₂).stepAbs (.inl s) regs T h =
        ((F₁.stepAbs s regs T h).1.elim (F₂.entry.map .inr) (fun s' => some (.inl s')),
         (F₁.stepAbs s regs T h).2) := by
      unfold CleanExitStep at hc
      unfold stepAbs KTMFlow.seq
      dsimp only
      rcases hcell : T h with g | a
      · rw [hcell] at hc
        obtain ⟨ns, wr, rs, sh, hδ, hrs, hwr⟩ := hc
        simp only [hδ, hrs, ne_eq, not_true_eq_false, ↓reduceIte]
        cases wr with
        | arith op r => exact False.elim (hwr op r rfl)
        | sym g' => cases ns <;> rfl
        | val c => cases ns <;> rfl
        | keep => cases ns <;> rfl
      · rw [hcell] at hc
        obtain ⟨ns, wr, rs, sh, hδ⟩ := hc (decide (bo.evalRel (F₁.branchPred s).1.toRelOp a
          (regs (F₁.branchPred s).2))) decide_eq_true_iff
        simp only [hδ]
        cases ns <;> rfl
    simpa only [hEq] using ih he₂

/-- Clean full run of `F` from `F.entry` to exit `none`. -/
def CleanRunsTo (F : KTMFlow K bo Γ blank R S) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (regsFin : R → K) (TFin : ℤ → Γ ⊕ K) (hFin lo hi : ℤ) (t : ℕ) : Prop :=
  F.CleanEval lo hi F.entry regs T h regsFin TFin hFin t

/-- Semantic expansion of `CleanRunsTo`. -/
theorem cleanRunsTo_iff {F : KTMFlow K bo Γ blank R S}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ} :
    F.CleanRunsTo regs T h regsFin TFin hFin lo hi t ↔
      F.CleanEval lo hi F.entry regs T h regsFin TFin hFin t := Iff.rfl

/-- Semantic characterization of `CleanExitStep` on a `Γ`-valued cell. -/
theorem cleanExitStep_inl_iff {F : KTMFlow K bo Γ blank R S} {s : S} {regs : R → K}
    {T : ℤ → Γ ⊕ K} {h : ℤ} {g : Γ} (hg : T h = .inl g) :
    F.CleanExitStep s regs T h ↔
      ∃ ns wr rs sh, F.delta s (.inl g) = some (ns, wr, rs, sh) ∧
        rs = ∅ ∧ ∀ op r, wr ≠ .arith op r := by
  unfold CleanExitStep; rw [hg]

/-- Semantic characterization of `CleanExitStep` on a `K`-valued cell. -/
theorem cleanExitStep_inr_iff {F : KTMFlow K bo Γ blank R S} {s : S} {regs : R → K}
    {T : ℤ → Γ ⊕ K} {h : ℤ} {a : K} (ha : T h = .inr a) :
    F.CleanExitStep s regs T h ↔
      ∀ b : Bool, (b = true ↔ bo.evalRel (F.branchPred s).1.toRelOp a (regs (F.branchPred s).2)) →
        ∃ ns wr rs sh, F.delta s (.inr b) = some (ns, wr, rs, sh) := by
  unfold CleanExitStep; rw [ha]

/-- Apply a non-arithmetic `KTMWrite` to a `Γ`-valued cell at `h`. -/
@[expose] def writeSymTape {Γ : Type} {K : Type u} {R : Type}
    (wr : KTMWrite Γ K R) (T : ℤ → Γ ⊕ K) (h : ℤ) : ℤ → Γ ⊕ K :=
  match wr with
  | .sym g' => Function.update T h (.inl g')
  | .val c => Function.update T h (.inr c)
  | .keep => T
  | .arith _ _ => T

@[simp] theorem writeSymTape_sym {Γ : Type} {K : Type u} {R : Type}
    (g' : Γ) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    writeSymTape (R := R) (.sym g') T h = Function.update T h (.inl g') := rfl
@[simp] theorem writeSymTape_val {Γ : Type} {K : Type u} {R : Type}
    (c : K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    writeSymTape (R := R) (.val c) T h = Function.update T h (.inr c) := rfl
@[simp] theorem writeSymTape_keep {Γ : Type} {K : Type u} {R : Type}
    (T : ℤ → Γ ⊕ K) (h : ℤ) :
    writeSymTape (R := R) .keep T h = T := rfl
@[simp] theorem writeSymTape_arith {Γ : Type} {K : Type u} {R : Type}
    (aop : KTMArithOp) (r : R) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    writeSymTape (.arith aop r) T h = T := rfl

theorem writeSymTape_eq {Γ : Type} {K : Type u} {R : Type}
    (wr : KTMWrite Γ K R) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    writeSymTape wr T h =
      match wr with
      | .sym g' => Function.update T h (.inl g')
      | .val c => Function.update T h (.inr c)
      | .keep => T
      | .arith _ _ => T := rfl

/-- Apply a `KTMWrite` to a `K`-valued cell holding `a`. -/
@[expose] def writeKCell {Γ : Type} {R : Type}
    (wr : KTMWrite Γ K R) (regs : R → K) (a : K) : Γ ⊕ K :=
  match wr with
  | .sym g' => .inl g'
  | .val c => .inr c
  | .keep => .inr a
  | .arith aop rArg => .inr (aop.apply a (regs rArg))

@[simp] theorem writeKCell_sym {Γ : Type} {R : Type} (g' : Γ) (regs : R → K) (a : K) :
    writeKCell (.sym g') regs a = .inl g' := rfl
@[simp] theorem writeKCell_val {Γ : Type} {R : Type} (c : K) (regs : R → K) (a : K) :
    writeKCell (Γ := Γ) (.val c) regs a = .inr c := rfl
@[simp] theorem writeKCell_keep {Γ : Type} {R : Type} (regs : R → K) (a : K) :
    writeKCell (Γ := Γ) .keep regs a = .inr a := rfl
@[simp] theorem writeKCell_arith {Γ : Type} {R : Type}
    (aop : KTMArithOp) (rArg : R) (regs : R → K) (a : K) :
    writeKCell (Γ := Γ) (.arith aop rArg) regs a = .inr (aop.apply a (regs rArg)) := rfl

theorem writeKCell_eq {Γ : Type} {R : Type}
    (wr : KTMWrite Γ K R) (regs : R → K) (a : K) :
    writeKCell wr regs a =
      match wr with
      | .sym g' => .inl g'
      | .val c => .inr c
      | .keep => .inr a
      | .arith aop rArg => .inr (aop.apply a (regs rArg)) := rfl

/-- Single-step reduction of `stepAbs` on a `Γ`-valued cell with a valid clean transition. -/
theorem stepAbs_inl {F : KTMFlow K bo Γ blank R S} {s : S} {regs : R → K}
    {T : ℤ → Γ ⊕ K} {h : ℤ} {g : Γ} {ns : Option S} {wr : KTMWrite Γ K R} {sh : KTMShift}
    (hg : T h = .inl g) (hδ : F.delta s (.inl g) = some (ns, wr, ∅, sh))
    (hwr : ∀ op r, wr ≠ .arith op r) :
    F.stepAbs s regs T h = (ns, regs, writeSymTape wr T h, h + sh.delta) := by
  unfold stepAbs; simp only [hg, hδ, ne_eq, not_true_eq_false, ↓reduceIte]
  cases wr with
  | arith op r => exact False.elim (hwr op r rfl)
  | sym g' => rfl
  | val c => rfl
  | keep => rfl

/-- Single-step reduction of `stepAbs` on a `K`-valued cell. -/
theorem stepAbs_inr {F : KTMFlow K bo Γ blank R S} {s : S} {regs : R → K}
    {T : ℤ → Γ ⊕ K} {h : ℤ} {a : K} {b : Bool} {ns : Option S} {wr : KTMWrite Γ K R}
    {rs : Finset R} {sh : KTMShift}
    (ha : T h = .inr a)
    (hb : b = true ↔ bo.evalRel (F.branchPred s).1.toRelOp a (regs (F.branchPred s).2))
    (hδ : F.delta s (.inr b) = some (ns, wr, rs, sh)) :
    F.stepAbs s regs T h =
      (ns, fun r => if r ∈ rs then a else regs r,
       Function.update T h (writeKCell wr regs a), h + sh.delta) := by
  classical
  unfold stepAbs; rw [ha]
  have hdec : decide (bo.evalRel (F.branchPred s).1.toRelOp a (regs (F.branchPred s).2)) = b := by
    cases b <;> simp_all
  dsimp only
  simp only [hdec, hδ]
  cases wr <;> rfl

theorem CleanRunsTo.seq {F₁ : KTMFlow K bo Γ blank R S₁} {F₂ : KTMFlow K bo Γ blank R S₂}
    {regs regsMid regsFin : R → K} {T TMid TFin : ℤ → Γ ⊕ K} {h hMid hFin lo hi : ℤ}
    {t₁ t₂ : ℕ}
    (hr₁ : F₁.CleanRunsTo regs T h regsMid TMid hMid lo hi t₁)
    (hr₂ : F₂.CleanRunsTo regsMid TMid hMid regsFin TFin hFin lo hi t₂) :
    (F₁.seq F₂).CleanRunsTo regs T h regsFin TFin hFin lo hi (t₁ + t₂) := by
  have hseq := CleanEval.seq hr₁ hr₂
  unfold CleanRunsTo
  have hEntryEq : (F₁.seq F₂).entry =
      F₁.entry.elim (F₂.entry.map .inr) (fun s => some (.inl s)) := by
    unfold KTMFlow.seq; cases F₁.entry <;> rfl
  rwa [hEntryEq]

theorem CleanRunsTo.mono_band {F : KTMFlow K bo Γ blank R S}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi lo' hi' : ℤ} {t : ℕ}
    (hr : F.CleanRunsTo regs T h regsFin TFin hFin lo hi t) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    F.CleanRunsTo regs T h regsFin TFin hFin lo' hi' t :=
  CleanEval.mono_band hr hlo hhi

theorem CleanRunsTo.toRunsTo {F : KTMFlow K bo Γ blank R S}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hr : F.CleanRunsTo regs T h regsFin TFin hFin lo hi t) :
    F.RunsTo regs T h regsFin TFin hFin lo hi t :=
  hr.toEval

/-! ### Compilation to `KTuringMachine` -/

/-- Compile a `KTMFlow` into a `KTuringMachine K bo` with state type `Option S`, where `none` is
a dedicated halting state (`delta none _ = none`). -/
@[expose]
def toMachine (F : KTMFlow K bo Γ blank R S) (rDefault : R) : KTuringMachine K bo where
  Q := Option S
  q₀ := F.entry
  R := R
  branchPred
    | some s => F.branchPred s
    | none => (.eq, rDefault)
  branchPred_allowed
    | some s => F.branchPred_allowed s
    | none => bo.allowsOp_eq
  Γ := Γ
  blank := blank
  delta
    | none, _ => none
    | some s, sym => F.delta s sym

private theorem step_toMachine_clean (F : KTMFlow K bo Γ blank R S) (rDefault : R)
    (s : S) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (hclean : F.CleanExitStep s regs T h) :
    let res := F.stepAbs s regs T h
    (F.toMachine rDefault).step ⟨some (some s), regs, tapeView h T⟩ =
      ⟨some res.1, res.2.1, tapeView res.2.2.2 res.2.2.1⟩ ∧
    (F.toMachine rDefault).stepDelta ⟨some (some s), regs, tapeView h T⟩ = res.2.2.2 - h := by
  classical
  dsimp only
  unfold CleanExitStep at hclean
  rcases hcell : T h with g | a
  · have hcell1 : tapeView h T 1 = .inl g := by simp [hcell]
    rw [(F.toMachine rDefault).step_some_inl _ rfl hcell1,
      (F.toMachine rDefault).stepDelta_some_inl _ rfl hcell1]
    unfold stepAbs
    dsimp only [toMachine]
    rw [hcell] at hclean ⊢
    obtain ⟨ns, wr, regSet, sh, hδ, hrs, hwr⟩ := hclean
    subst hrs
    simp only [hδ, ne_eq, not_true_eq_false, ↓reduceIte]
    cases wr with
    | arith op r => exact False.elim (hwr op r rfl)
    | sym g' =>
      refine ⟨?_, ?_⟩
      · split_ifs with hne
        · simp only [hne, not_true_eq_false, ↓reduceIte]
          congr 1; exact shift_update_tapeView sh h T (.inl g')
        · exact False.elim (hne rfl)
      · split_ifs with hne
        · simp
        · exact False.elim (hne rfl)
    | val c =>
      refine ⟨?_, ?_⟩
      · split_ifs with hne
        · simp only [hne, not_true_eq_false, ↓reduceIte]
          congr 1; exact shift_update_tapeView sh h T (.inr c)
        · exact False.elim (hne rfl)
      · split_ifs with hne
        · simp
        · exact False.elim (hne rfl)
    | keep =>
      refine ⟨?_, ?_⟩
      · split_ifs with hne
        · simp only [hne, not_true_eq_false, ↓reduceIte]
          congr 1; exact shift_tapeView sh h T
        · exact False.elim (hne rfl)
      · split_ifs with hne
        · simp
        · exact False.elim (hne rfl)
  · have hcell1 : tapeView h T 1 = .inr a := by simp [hcell]
    rw [(F.toMachine rDefault).step_some_inr _ rfl hcell1,
      (F.toMachine rDefault).stepDelta_some_inr _ rfl hcell1]
    unfold stepAbs
    dsimp only [toMachine]
    rw [hcell] at hclean ⊢
    by_cases hP : bo.evalRel (F.branchPred s).1.toRelOp a (regs (F.branchPred s).2)
    · obtain ⟨ns, wr, regSet, sh, hδ⟩ := hclean true (by simp [hP])
      dsimp only
      simp only [hP, decide_true, hδ]
      refine ⟨?_, by simp⟩
      congr 1
      cases wr <;> exact shift_update_tapeView sh h T _
    · obtain ⟨ns, wr, regSet, sh, hδ⟩ := hclean false (by simp [hP])
      dsimp only
      simp only [hP, decide_false, hδ]
      refine ⟨?_, by simp⟩
      congr 1
      cases wr <;> exact shift_update_tapeView sh h T _

private theorem run_toMachine_of_cleanEval (F : KTMFlow K bo Γ blank R S) (rDefault : R)
    {lo hi : ℤ} {s : Option S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F.CleanEval lo hi s regs T h regsFin TFin hFin t) :
    (F.toMachine rDefault).run t ⟨some s, regs, tapeView h T⟩ =
      ⟨some none, regsFin, tapeView hFin TFin⟩ ∧
    (F.toMachine rDefault).tracePos t ⟨some s, regs, tapeView h T⟩ (h - 1) = hFin - 1 ∧
    (F.toMachine rDefault).traceCells t ⟨some s, regs, tapeView h T⟩ (h -
      1) ⊆ Finset.Icc lo hi := by
  induction he with
  | exit regs T h h1 h2 =>
    refine ⟨KTuringMachine.run_zero _ _, KTuringMachine.tracePos_zero _ _ _, ?_⟩
    intro x hx
    simp only [KTuringMachine.traceCells_zero, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  | @step s regs regsFin T TFin h hFin t h1 h2 hc _ ih =>
    obtain ⟨hstep, hdelta⟩ := step_toMachine_clean F rDefault s regs T h hc
    obtain ⟨hrun, hpos, hcells⟩ := ih
    have hposEq : (h - 1) + ((F.stepAbs s regs T h).2.2.2 - h) =
        (F.stepAbs s regs T h).2.2.2 - 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [KTuringMachine.run_succ, hstep]; exact hrun
    · rw [KTuringMachine.tracePos_succ, hstep, hdelta, hposEq]; exact hpos
    · intro x hx
      rw [KTuringMachine.traceCells_succ, hstep, hdelta, hposEq] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact hcells hx'

private theorem tracePos_add_one (M : KTuringMachine K bo) (k : ℕ) (cfg : M.Config) (p : ℤ) :
    M.tracePos (k + 1) cfg p = M.tracePos 1 (M.run k cfg) (M.tracePos k cfg p) := by
  induction k generalizing cfg p with
  | zero => simp [KTuringMachine.tracePos_zero, KTuringMachine.run_zero]
  | succ k ihk =>
    have h1 := KTuringMachine.tracePos_succ M k cfg p
    rw [Nat.succ_add, KTuringMachine.tracePos_succ, KTuringMachine.run_succ, h1]
    exact ihk (M.step cfg) (p + M.stepDelta cfg)

private theorem traceCells_add_one (M : KTuringMachine K bo) (k : ℕ) (cfg : M.Config) (p : ℤ) :
    M.traceCells (k + 1) cfg p =
      M.traceCells k cfg p ∪ M.traceCells 1 (M.run k cfg) (M.tracePos k cfg p) := by
  induction k generalizing cfg p with
  | zero =>
    rw [Nat.zero_add, KTuringMachine.traceCells_zero, KTuringMachine.run_zero,
      KTuringMachine.tracePos_zero, KTuringMachine.traceCells_succ]
    ext x; simp
  | succ k ihk =>
    have h1 := KTuringMachine.tracePos_succ M k cfg p
    have h2 := KTuringMachine.traceCells_succ M k cfg p
    rw [Nat.succ_add, KTuringMachine.traceCells_succ, KTuringMachine.run_succ, h1, h2,
      ihk (M.step cfg) (p + M.stepDelta cfg)]
    ext x; simp

/-- Compilation correctness & space bound: any `CleanRunsTo` execution of `F` on `inputTape xs`
halts `F.toMachine rDefault` in `t + 1` steps with `K`-valued output `ys` and space bounded by the
covering interval `[min lo 1, max hi (max |xs| (hFin + |ys| - 1))]`. -/
theorem toMachine_halts_and_space (F : KTMFlow K bo Γ blank R S) (rDefault : R)
    (xs ys : List K) {regsFin : R → K} {TFin : ℤ → Γ ⊕ K} {hFin lo hi : ℤ} {t : ℕ}
    (hrun : F.CleanRunsTo (fun _ => 0) ((F.toMachine rDefault).inputTape xs) 1
      regsFin TFin hFin lo hi t)
    (hout : ∀ k : ℕ, (hk : k < ys.length) → TFin (hFin + (k : ℤ)) = .inr (ys[k]'hk))
    (hblank : TFin (hFin + (ys.length : ℤ)) = .inl blank) :
    (F.toMachine rDefault).HaltsWith xs ys (t + 1) ∧
    (F.toMachine rDefault).spaceUsed xs (t + 1) ≤
      (max hi (max (xs.length : ℤ) (hFin + (ys.length : ℤ) - 1)) - min lo 1 + 1).toNat := by
  obtain ⟨hR0, hP0, hC0⟩ := run_toMachine_of_cleanEval F rDefault hrun
  have hinit : (F.toMachine rDefault).initConfig xs =
      ⟨some F.entry, fun _ => 0, tapeView 1 ((F.toMachine rDefault).inputTape xs)⟩ := by
    ext <;> simp [toMachine]
  have hR : (F.toMachine rDefault).run t ((F.toMachine rDefault).initConfig xs) =
      ⟨some none, regsFin, tapeView hFin TFin⟩ := by rw [hinit]; exact hR0
  have hP : (F.toMachine rDefault).tracePos t ((F.toMachine rDefault).initConfig xs) 0 =
      hFin - 1 := by rw [hinit, show (0 : ℤ) = 1 - 1 by decide]; exact hP0
  have hC : (F.toMachine rDefault).traceCells t ((F.toMachine rDefault).initConfig xs) 0 ⊆
      Finset.Icc lo hi := by rw [hinit, show (0 : ℤ) = 1 - 1 by decide]; exact hC0
  have hstepHalt : (F.toMachine rDefault).step ⟨some none, regsFin, tapeView hFin TFin⟩ =
      ⟨none, regsFin, tapeView hFin TFin⟩ ∧
      (F.toMachine rDefault).stepDelta ⟨some none, regsFin, tapeView hFin TFin⟩ = 0 := by
    rcases hcell : tapeView hFin TFin 1 with g | a
    · rw [(F.toMachine rDefault).step_some_inl _ rfl hcell,
        (F.toMachine rDefault).stepDelta_some_inl _ rfl hcell]
      exact ⟨rfl, rfl⟩
    · rw [(F.toMachine rDefault).step_some_inr _ rfl hcell,
        (F.toMachine rDefault).stepDelta_some_inr _ rfl hcell]
      exact ⟨rfl, rfl⟩
  have hrun1 : (F.toMachine rDefault).run (t + 1) ((F.toMachine rDefault).initConfig xs) =
      ⟨none, regsFin, tapeView hFin TFin⟩ := by
    rw [KTuringMachine.run_add, hR, KTuringMachine.run_succ, KTuringMachine.run_zero, hstepHalt.1]
  have hpos1 : (F.toMachine rDefault).tracePos (t + 1) ((F.toMachine rDefault).initConfig xs) 0 =
      hFin - 1 := by
    rw [tracePos_add_one, hR, hP, KTuringMachine.tracePos_succ, hstepHalt.2,
      KTuringMachine.tracePos_zero, add_zero]
  have hcells1 : (F.toMachine rDefault).traceCells (t + 1)
      ((F.toMachine rDefault).initConfig xs) 0 ⊆ Finset.Icc lo hi := by
    rw [traceCells_add_one, hR, hP]
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hC hx1
    · rw [KTuringMachine.traceCells_succ, hstepHalt.1, hstepHalt.2, add_zero,
        KTuringMachine.traceCells_zero] at hx2
      have hFinB := hrun.toEval.end_in_band
      rcases Finset.mem_insert.mp hx2 with rfl | hx3
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [Finset.mem_singleton] at hx3; subst hx3
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hKOut : (F.toMachine rDefault).HasKOutput (tapeView hFin TFin) ys :=
    (F.toMachine rDefault).hasKOutput_iff.mpr ⟨fun k hk => by
      change TFin ((k : ℤ) + 1 + (hFin - 1)) = .inr (ys[k]'hk)
      have heq : (k : ℤ) + 1 + (hFin - 1) = hFin + (k : ℤ) := by omega
      rw [heq]; exact hout k hk, by
      change TFin ((ys.length : ℤ) + 1 + (hFin - 1)) = .inl blank
      have heq : (ys.length : ℤ) + 1 + (hFin - 1) = hFin + (ys.length : ℤ) := by omega
      rw [heq]; exact hblank⟩
  refine ⟨(F.toMachine rDefault).haltsWith_iff.mpr
    ⟨by rw [hrun1], by rw [hrun1]; exact hKOut⟩, ?_⟩
  have hsp := (F.toMachine rDefault).spaceUsed_le_of_traceCells_subset xs hcells1
  rw [hrun1, hpos1, (F.toMachine rDefault).outputLength_of_hasKOutput hKOut] at hsp
  have heqHI : hFin - 1 + (ys.length : ℤ) = hFin + (ys.length : ℤ) - 1 := by omega
  rwa [heqHI] at hsp

/-! ### Reusable Scan Combinators -/

/-- One-state directional scanner: walks in direction `dir` (`.left` = head moves `+1`,
`.right` = head moves `-1`) until `stop` holds on the current cell (`.inl g` for a `Γ` cell,
`.inr ()` for any `K` cell), exiting in place without modifying the tape or registers. -/
def scanUntil (rDefault : R) (dir : KTMShift) (stop : Γ ⊕ Unit → Bool) :
    KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred _ := (.eq, rDefault)
  branchPred_allowed _ := bo.allowsOp_eq
  delta _ sym :=
    let hit : Bool := match sym with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())
    if hit then some (none, .keep, ∅, .stay)
    else some (some (), .keep, ∅, dir)

private theorem cleanExitStep_scanUntil (rDefault : R) (dir : KTMShift)
    (stop : Γ ⊕ Unit → Bool) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (scanUntil (K := K) (bo := bo) (blank := blank) rDefault dir stop).CleanExitStep
      () regs T h := by
  unfold CleanExitStep scanUntil
  rcases hcell : T h with g | a
  · dsimp only; split_ifs
    · exact ⟨_, _, _, _, rfl, rfl, fun _ _ h' => by cases h'⟩
    · exact ⟨_, _, _, _, rfl, rfl, fun _ _ h' => by cases h'⟩
  · intro b _; dsimp only; split_ifs
    · exact ⟨_, _, _, _, rfl⟩
    · exact ⟨_, _, _, _, rfl⟩

/-- Scanning right (`dir = .left`) for `d` non-stopping cells then hitting a stopping cell at
`h + d` takes `d + 1` steps inside `[h, h + d]` with unchanged registers and tape. -/
theorem cleanRunsTo_scanRightUntil (rDefault : R) (stop : Γ ⊕ Unit → Bool)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d →
      (match T (h + (k : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = false)
    (hhit :
      (match T (h + (d : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = true) :
    (scanUntil (K := K) (bo := bo) (blank := blank) rDefault .left stop).CleanRunsTo
      regs T h regs T (h + (d : ℤ)) h (h + (d : ℤ)) (d + 1) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hhit ⊢
    have hc := cleanExitStep_scanUntil (K := K) (bo := bo) (blank := blank) rDefault .left stop
      regs T h
    refine .step (le_refl h) (le_refl h) hc ?_
    have hstep : (scanUntil (K := K) (bo := bo) (blank := blank) rDefault .left stop).stepAbs
        () regs T h = (none, regs, T, h) := by
      classical
      unfold stepAbs scanUntil
      rcases hcell : T h with g | a
      · rw [hcell] at hhit; simp [hhit]
      · rw [hcell] at hhit
        simp only [hhit, ↓reduceIte, KTMShift.delta_stay, add_zero, Finset.notMem_empty]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        funext i; by_cases hi : i = h
        · subst hi; simp [hcell]
        · simp [hi]
    rw [hstep]; exact .exit regs T h (le_refl h) (le_refl h)
  | succ d ih =>
    have hm0 := hmiss 0 (Nat.zero_lt_succ d)
    simp only [Nat.cast_zero, add_zero] at hm0
    have hc := cleanExitStep_scanUntil (K := K) (bo := bo) (blank := blank) rDefault .left stop
      regs T h
    have hstep : (scanUntil (K := K) (bo := bo) (blank := blank) rDefault .left stop).stepAbs
        () regs T h = (some (), regs, T, h + 1) := by
      classical
      unfold stepAbs scanUntil
      rcases hcell : T h with g | a
      · rw [hcell] at hm0; simp [hm0]
      · rw [hcell] at hm0
        simp only [hm0, Bool.false_eq_true, ↓reduceIte, KTMShift.delta_left, Finset.notMem_empty]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        funext i; by_cases hi : i = h
        · subst hi; simp [hcell]
        · simp [hi]
    have hrec := ih (h + 1)
      (fun k hk => by
        have := hmiss (k + 1) (by omega)
        have heq : h + ((k + 1 : ℕ) : ℤ) = h + 1 + (k : ℤ) := by omega
        rwa [← heq])
      (by
        have heq : h + ((d + 1 : ℕ) : ℤ) = h + 1 + (d : ℤ) := by omega
        rwa [← heq])
    have hpos : h + 1 + (d : ℤ) = h + ((d + 1 : ℕ) : ℤ) := by omega
    rw [hpos] at hrec
    refine .step (le_refl h) (by omega) hc ?_
    rw [hstep]
    exact hrec.mono_band (by omega) (le_refl _)

/-- Scanning left (`dir = .right`) for `d` non-stopping cells then hitting a stopping cell at
`h - d` takes `d + 1` steps inside `[h - d, h]` with unchanged registers and tape. -/
theorem cleanRunsTo_scanLeftUntil (rDefault : R) (stop : Γ ⊕ Unit → Bool)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d →
      (match T (h - (k : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = false)
    (hhit :
      (match T (h - (d : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = true) :
    (scanUntil (K := K) (bo := bo) (blank := blank) rDefault .right stop).CleanRunsTo
      regs T h regs T (h - (d : ℤ)) (h - (d : ℤ)) h (d + 1) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.cast_zero, sub_zero] at hhit ⊢
    have hc := cleanExitStep_scanUntil (K := K) (bo := bo) (blank := blank) rDefault .right stop
      regs T h
    refine .step (le_refl h) (le_refl h) hc ?_
    have hstep : (scanUntil (K := K) (bo := bo) (blank := blank) rDefault .right stop).stepAbs
        () regs T h = (none, regs, T, h) := by
      classical
      unfold stepAbs scanUntil
      rcases hcell : T h with g | a
      · rw [hcell] at hhit; simp [hhit]
      · rw [hcell] at hhit
        simp only [hhit, ↓reduceIte, KTMShift.delta_stay, add_zero, Finset.notMem_empty]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
        funext i; by_cases hi : i = h
        · subst hi; simp [hcell]
        · simp [hi]
    rw [hstep]; exact .exit regs T h (le_refl h) (le_refl h)
  | succ d ih =>
    have hm0 := hmiss 0 (Nat.zero_lt_succ d)
    simp only [Nat.cast_zero, sub_zero] at hm0
    have hc := cleanExitStep_scanUntil (K := K) (bo := bo) (blank := blank) rDefault .right stop
      regs T h
    have hstep : (scanUntil (K := K) (bo := bo) (blank := blank) rDefault .right stop).stepAbs
        () regs T h = (some (), regs, T, h - 1) := by
      classical
      unfold stepAbs scanUntil
      rcases hcell : T h with g | a
      · rw [hcell] at hm0; simp [hm0, sub_eq_add_neg]
      · rw [hcell] at hm0
        simp only [hm0, Bool.false_eq_true, ↓reduceIte, KTMShift.delta_right, Finset.notMem_empty]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (by simp [sub_eq_add_neg])))
        funext i; by_cases hi : i = h
        · subst hi; simp [hcell]
        · simp [hi]
    have hrec := ih (h - 1)
      (fun k hk => by
        have := hmiss (k + 1) (by omega)
        have heq : h - ((k + 1 : ℕ) : ℤ) = h - 1 - (k : ℤ) := by omega
        rwa [← heq])
      (by
        have heq : h - ((d + 1 : ℕ) : ℤ) = h - 1 - (d : ℤ) := by omega
        rwa [← heq])
    have hpos : h - 1 - (d : ℤ) = h - ((d + 1 : ℕ) : ℤ) := by omega
    rw [hpos] at hrec
    refine .step (by omega) (le_refl h) hc ?_
    rw [hstep]
    exact hrec.mono_band (le_refl _) (by omega)

end KTMFlow

end Papers.arxiv_2502_12939

