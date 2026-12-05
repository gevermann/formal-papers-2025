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

public import Papers.arxiv_2502_12939.KTMFlow
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Bundled `K`-TM Combinators (`FlowProg`), `tapePatch`, and Pure Symbolic Machines (`SymTM`)

This module provides reusable, universe-polymorphic `K`-Turing machine construction combinators:

* `FlowProg`: existentially bundled `KTMFlow` hiding its finite control state type `S` so deep
  compositions avoid typeclass and `Sum`-type blowup. Includes `nop`, `writeSym`, `writeConst`,
  `move`, `loadReg`, `arithK`, `restoreFromReg`, `scanRight`, `scanLeft`, `seq`, `iteCell`,
  `iteK`, `switchΓ`, `whileCell`, `seqList`, and existential time-bound execution `RunsLe`.
* `tapePatch`: contiguous list-segment tape updates with exact lookup and preservation lemmas.
* `SymTM`: pure finite-alphabet Turing machines over `Γ`, independent of `K` and registers,
  compiling directly into `FlowProg` while preserving all cells outside `[lo, hi]` and all
  registers untouched.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Part 1: Bundled `FlowProg` Combinators -/

/-- Existentially bundled `KTMFlow` hiding its finite control state type `S` to prevent typeclass
and `Sum`-type blowup across deep sequential, branching, and loop compositions. -/
structure FlowProg (K : Type u) [Semiring K] (bo : BranchOrder K)
    (Γ : Type) [Fintype Γ] [DecidableEq Γ] (blank : Γ)
    (R : Type) [Fintype R] [DecidableEq R] where
  /-- Control state type. -/
  S : Type
  /-- Finiteness of control states. -/
  instFin : Fintype S
  /-- Decidable equality on control states. -/
  instDec : DecidableEq S
  /-- Underlying `KTMFlow`. -/
  flow : @KTMFlow K _ bo Γ _ _ blank R _ _ S instFin instDec

namespace FlowProg

variable {K : Type u} [Semiring K] {bo : BranchOrder K}
variable {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
variable {R : Type} [Fintype R] [DecidableEq R]

/-- Finiteness of the bundled control-state type of a `FlowProg`. -/
local instance instFintypeS (P : FlowProg K bo Γ blank R) : Fintype P.S := P.instFin
/-- Decidable equality on the bundled control-state type of a `FlowProg`. -/
local instance instDecidableEqS (P : FlowProg K bo Γ blank R) : DecidableEq P.S := P.instDec

/-- Clean execution of a bundled `FlowProg` in absolute tape coordinates. -/
def Runs (P : FlowProg K bo Γ blank R) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (regsFin : R → K) (TFin : ℤ → Γ ⊕ K) (hFin lo hi : ℤ) (t : ℕ) : Prop :=
  P.flow.CleanRunsTo regs T h regsFin TFin hFin lo hi t

theorem Runs.mono_band {P : FlowProg K bo Γ blank R}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi lo' hi' : ℤ} {t : ℕ}
    (hr : P.Runs regs T h regsFin TFin hFin lo hi t) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    P.Runs regs T h regsFin TFin hFin lo' hi' t :=
  KTMFlow.CleanRunsTo.mono_band hr hlo hhi

/-- Existential-time-bound execution predicate for `FlowProg`. -/
def RunsLe (P : FlowProg K bo Γ blank R) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (regsFin : R → K) (TFin : ℤ → Γ ⊕ K) (hFin lo hi : ℤ) (bound : ℕ) : Prop :=
  ∃ t ≤ bound, P.Runs regs T h regsFin TFin hFin lo hi t

theorem RunsLe.of_runs {P : FlowProg K bo Γ blank R}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hr : P.Runs regs T h regsFin TFin hFin lo hi t) :
    P.RunsLe regs T h regsFin TFin hFin lo hi t :=
  ⟨t, le_refl t, hr⟩

theorem RunsLe.mono {P : FlowProg K bo Γ blank R}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi lo' hi' : ℤ} {b b' : ℕ}
    (hr : P.RunsLe regs T h regsFin TFin hFin lo hi b)
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') (hb : b ≤ b') :
    P.RunsLe regs T h regsFin TFin hFin lo' hi' b' := by
  obtain ⟨t, ht, hrun⟩ := hr
  exact ⟨t, ht.trans hb, hrun.mono_band hlo hhi⟩

/-- Compile a `FlowProg` to a `KTuringMachine K bo`. -/
@[expose]
def toMachine (P : FlowProg K bo Γ blank R) (rDefault : R) : KTuringMachine K bo :=
  @KTMFlow.toMachine K _ bo Γ _ _ blank R _ _ P.S P.instFin P.instDec P.flow rDefault

theorem toMachine_halts_and_space (P : FlowProg K bo Γ blank R) (rDefault : R)
    (xs ys : List K) {regsFin : R → K} {TFin : ℤ → Γ ⊕ K} {hFin lo hi : ℤ} {t : ℕ}
    (hrun : P.Runs (fun _ => 0) ((P.toMachine rDefault).inputTape xs) 1
      regsFin TFin hFin lo hi t)
    (hout : ∀ k : ℕ, (hk : k < ys.length) → TFin (hFin + (k : ℤ)) = .inr (ys[k]'hk))
    (hblank : TFin (hFin + (ys.length : ℤ)) = .inl blank) :
    (P.toMachine rDefault).HaltsWith xs ys (t + 1) ∧
    (P.toMachine rDefault).spaceUsed xs (t + 1) ≤
      (max hi (max (xs.length : ℤ) (hFin + (ys.length : ℤ) - 1)) - min lo 1 + 1).toNat :=
  KTMFlow.toMachine_halts_and_space P.flow rDefault xs ys hrun hout hblank

/-- Generic state-embedding simulation lemma lifting `CleanEval` along `emb : S₁ → S₂`. -/
private theorem cleanEval_embed {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂]
    (F₁ : KTMFlow K bo Γ blank R S₁) (F₂ : KTMFlow K bo Γ blank R S₂)
    (emb : S₁ → S₂)
    (hbp : ∀ s, F₂.branchPred (emb s) = F₁.branchPred s)
    (hδ : ∀ s sym, F₂.delta (emb s) sym =
      (F₁.delta s sym).map fun t => (t.1.map emb, t.2))
    {lo hi : ℤ} {s : Option S₁} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F₁.CleanEval lo hi s regs T h regsFin TFin hFin t) :
    F₂.CleanEval lo hi (s.map emb) regs T h regsFin TFin hFin t := by
  classical
  induction he with
  | exit regs T h h1 h2 => exact .exit regs T h h1 h2
  | @step s regs regsFin T TFin h hFin t h1 h2 hc _ ih =>
    rcases hcell : T h with g | a
    · obtain ⟨ns, wr, rs, sh, hd, hrs, hwr⟩ := (KTMFlow.cleanExitStep_inl_iff hcell).mp hc
      subst hrs
      have hd2 : F₂.delta (emb s) (.inl g) = some (ns.map emb, wr, ∅, sh) := by simp [hδ, hd]
      have hc' : F₂.CleanExitStep (emb s) regs T h :=
        (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨ns.map emb, wr, ∅, sh, hd2, rfl, hwr⟩
      refine .step h1 h2 hc' ?_
      rw [KTMFlow.stepAbs_inl hcell hd hwr] at ih
      rw [KTMFlow.stepAbs_inl hcell hd2 hwr]
      exact ih
    · have hc0 := (KTMFlow.cleanExitStep_inr_iff hcell).mp hc
      have hc' : F₂.CleanExitStep (emb s) regs T h :=
        (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b hb => by
          rw [hbp] at hb
          obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb
          exact ⟨ns.map emb, wr, rs, sh, by simp [hδ, hd]⟩
      refine .step h1 h2 hc' ?_
      set b : Bool := decide (bo.evalRel (F₁.branchPred s).1.toRelOp a (regs (F₁.branchPred s).2))
      have hb1 : b = true ↔ bo.evalRel (F₁.branchPred s).1.toRelOp a (regs (F₁.branchPred s).2) :=
        decide_eq_true_iff
      have hb2 : b = true ↔ bo.evalRel (F₂.branchPred (emb s)).1.toRelOp a
          (regs (F₂.branchPred (emb s)).2) := by rw [hbp]; exact hb1
      obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb1
      have hd2 : F₂.delta (emb s) (.inr b) = some (ns.map emb, wr, rs, sh) := by simp [hδ, hd]
      rw [KTMFlow.stepAbs_inr hcell hb1 hd] at ih
      rw [KTMFlow.stepAbs_inr hcell hb2 hd2]
      exact ih

/-- Underlying `KTMFlow` for `nop`. -/
private def nopFlow : KTMFlow K bo Γ blank R PEmpty where
  entry := none
  branchPred := fun s => PEmpty.elim s
  branchPred_allowed := fun s => PEmpty.elim s
  delta := fun s => PEmpty.elim s

/-- Zero-step identity program. -/
def nop : FlowProg K bo Γ blank R := ⟨PEmpty, inferInstance, inferInstance, nopFlow⟩

theorem runs_nop (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (nop (K := K) (bo := bo) (Γ := Γ) (blank := blank) (R := R)).Runs
      regs T h regs T h h h 0 := by
  change (nopFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) (R := R)).CleanRunsTo
    regs T h regs T h h h 0
  rw [KTMFlow.cleanRunsTo_iff]
  exact KTMFlow.CleanEval.exit regs T h (le_refl h) (le_refl h)

private def singleStepFlow (rDefault : R) (wr : KTMWrite Γ K R) (sh : KTMShift) :
    KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, rDefault)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ _ => some (none, wr, ∅, sh)

private theorem runs_singleStep (rDefault : R) (wr : KTMWrite Γ K R) (sh : KTMShift)
    (hwr : ∀ op r, wr ≠ .arith op r) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (T' : ℤ → Γ ⊕ K) (hSym : KTMFlow.writeSymTape wr T h = T')
    (hK : ∀ a, T h = .inr a → Function.update T h (KTMFlow.writeKCell wr regs a) = T') :
    (singleStepFlow (K := K) (bo := bo) (blank := blank) rDefault wr sh).CleanRunsTo
      regs T h regs T' (h + sh.delta) (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  rw [KTMFlow.cleanRunsTo_iff]
  rcases hcell : T h with g | a
  · have hδ : (singleStepFlow (K := K) (bo := bo) (blank := blank) rDefault wr sh).delta ()
        (.inl g) = some (none, wr, ∅, sh) := rfl
    have hc : (singleStepFlow (K := K) (bo := bo) (blank := blank) rDefault wr sh).CleanExitStep
        () regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨none, wr, ∅, sh, hδ, rfl, hwr⟩
    refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ hwr, hSym]
    exact KTMFlow.CleanEval.exit _ _ _ (min_le_right _ _) (le_max_right _ _)
  · have hδ (b : Bool) :
        (singleStepFlow (K := K) (bo := bo) (blank := blank) rDefault wr sh).delta () (.inr b) =
          some (none, wr, ∅, sh) := rfl
    have hc : (singleStepFlow (K := K) (bo := bo) (blank := blank) rDefault wr sh).CleanExitStep
        () regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨none, wr, ∅, sh, hδ b⟩
    refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    simp only [Finset.notMem_empty, ↓reduceIte, hK a hcell]
    exact KTMFlow.CleanEval.exit _ _ _ (min_le_right _ _) (le_max_right _ _)

/-- Single-step program writing `Γ`-symbol `g'` on any cell and shifting `sh`. -/
def writeSym (rDefault : R) (g' : Γ) (sh : KTMShift) : FlowProg K bo Γ blank R :=
  ⟨Unit, inferInstance, inferInstance, singleStepFlow rDefault (.sym g') sh⟩

theorem runs_writeSym (rDefault : R) (g' : Γ) (sh : KTMShift)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (writeSym (K := K) (bo := bo) (blank := blank) rDefault g' sh).Runs
      regs T h regs (Function.update T h (.inl g')) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 :=
  runs_singleStep rDefault (.sym g') sh (fun _ _ h' => by cases h') regs T h _ rfl (fun _ _ => rfl)

/-- Single-step program writing `K`-constant `c` on any cell and shifting `sh`. -/
def writeConst (rDefault : R) (c : K) (sh : KTMShift) : FlowProg K bo Γ blank R :=
  ⟨Unit, inferInstance, inferInstance, singleStepFlow rDefault (.val c) sh⟩

theorem runs_writeConst (rDefault : R) (c : K) (sh : KTMShift)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (writeConst (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault c sh).Runs
      regs T h regs (Function.update T h (.inr c)) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 :=
  runs_singleStep rDefault (.val c) sh (fun _ _ h' => by cases h') regs T h _ rfl (fun _ _ => rfl)

/-- Single-step head shift leaving the tape and registers unchanged. -/
def move (rDefault : R) (sh : KTMShift) : FlowProg K bo Γ blank R :=
  ⟨Unit, inferInstance, inferInstance, singleStepFlow rDefault .keep sh⟩

theorem runs_move (rDefault : R) (sh : KTMShift)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (move (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault sh).Runs
      regs T h regs T (h + sh.delta) (min h (h + sh.delta)) (max h (h + sh.delta)) 1 :=
  runs_singleStep rDefault .keep sh (fun _ _ h' => by cases h') regs T h T rfl fun a hcell => by
    simp only [KTMFlow.writeKCell_keep, ← hcell, Function.update_eq_self]

private def loadRegFlow (r : R) (sh : KTMShift) : KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, r)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ sym =>
    match sym with
    | .inl _ => some (none, .keep, ∅, .stay)
    | .inr _ => some (none, .keep, {r}, sh)

/-- Single-step register load from a `K`-valued tape cell, preserving the tape and shifting `sh`. -/
def loadReg (r : R) (sh : KTMShift) : FlowProg K bo Γ blank R :=
  ⟨Unit, inferInstance, inferInstance, loadRegFlow r sh⟩

theorem runs_loadReg (r : R) (sh : KTMShift)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) {a : K} (ha : T h = .inr a) :
    (loadReg (K := K) (bo := bo) (Γ := Γ) (blank := blank) r sh).Runs
      regs T h (Function.update regs r a) T (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  change (loadRegFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) r sh).CleanRunsTo
    _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hδ (b : Bool) :
      (loadRegFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) r sh).delta () (.inr b) =
        some (none, .keep, {r}, sh) := rfl
  have hc : (loadRegFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) r sh).CleanExitStep
      () regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun b _ => ⟨none, .keep, {r}, sh, hδ b⟩
  refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
  rw [KTMFlow.stepAbs_inr ha decide_eq_true_iff (hδ _)]
  dsimp only [KTMFlow.writeKCell_eq]
  have hregs : (fun r' => if r' ∈ ({r} : Finset R) then a else regs r') =
      Function.update regs r a := by
    funext r'; by_cases hr : r' = r <;> simp [hr]
  have hT : Function.update T h (.inr a) = T := by
    funext i; by_cases hi : i = h
    · subst hi; simp [ha]
    · simp [hi]
  rw [hregs, hT]
  exact KTMFlow.CleanEval.exit _ _ _ (min_le_right _ _) (le_max_right _ _)

private def arithKFlow (aop : KTMArithOp) (rArg : R) (sh : KTMShift) :
    KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, rArg)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ sym =>
    match sym with
    | .inl _ => some (none, .keep, ∅, .stay)
    | .inr _ => some (none, .arith aop rArg, ∅, sh)

/-- Single-step in-place semiring operation on a `K`-valued tape cell with register `rArg`. -/
def arithK (aop : KTMArithOp) (rArg : R) (sh : KTMShift) : FlowProg K bo Γ blank R :=
  ⟨Unit, inferInstance, inferInstance, arithKFlow aop rArg sh⟩

theorem runs_arithK (aop : KTMArithOp) (rArg : R) (sh : KTMShift)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) {a : K} (ha : T h = .inr a) :
    (arithK (K := K) (bo := bo) (Γ := Γ) (blank := blank) aop rArg sh).Runs
      regs T h regs (Function.update T h (.inr (aop.apply a (regs rArg)))) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  change (arithKFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) aop rArg sh).CleanRunsTo
    _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hδ (b : Bool) :
      (arithKFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) aop rArg sh).delta () (.inr b) =
        some (none, .arith aop rArg, ∅, sh) := rfl
  have hc : (arithKFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) aop rArg sh).CleanExitStep
      () regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun b _ => ⟨none, .arith aop rArg, ∅, sh, hδ b⟩
  refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
  rw [KTMFlow.stepAbs_inr ha decide_eq_true_iff (hδ _)]
  simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq]
  exact KTMFlow.CleanEval.exit _ _ _ (min_le_right _ _) (le_max_right _ _)

/-- Sequential composition of two bundled `FlowProg`s. -/
def seq (P₁ P₂ : FlowProg K bo Γ blank R) : FlowProg K bo Γ blank R where
  S := P₁.S ⊕ P₂.S
  instFin := inferInstance
  instDec := inferInstance
  flow := KTMFlow.seq P₁.flow P₂.flow

theorem Runs.seq {P₁ P₂ : FlowProg K bo Γ blank R}
    {regs regsMid regsFin : R → K} {T TMid TFin : ℤ → Γ ⊕ K} {h hMid hFin lo hi : ℤ} {t₁ t₂ : ℕ}
    (hr₁ : P₁.Runs regs T h regsMid TMid hMid lo hi t₁)
    (hr₂ : P₂.Runs regsMid TMid hMid regsFin TFin hFin lo hi t₂) :
    (P₁.seq P₂).Runs regs T h regsFin TFin hFin lo hi (t₁ + t₂) :=
  KTMFlow.CleanRunsTo.seq hr₁ hr₂

theorem Runs.seq_band {P₁ P₂ : FlowProg K bo Γ blank R}
    {regs regsMid regsFin : R → K} {T TMid TFin : ℤ → Γ ⊕ K}
    {h hMid hFin lo₁ hi₁ lo₂ hi₂ : ℤ} {t₁ t₂ : ℕ}
    (hr₁ : P₁.Runs regs T h regsMid TMid hMid lo₁ hi₁ t₁)
    (hr₂ : P₂.Runs regsMid TMid hMid regsFin TFin hFin lo₂ hi₂ t₂) :
    (P₁.seq P₂).Runs regs T h regsFin TFin hFin (min lo₁ lo₂) (max hi₁ hi₂) (t₁ + t₂) :=
  (hr₁.mono_band (min_le_left _ _) (le_max_left _ _)).seq
    (hr₂.mono_band (min_le_right _ _) (le_max_right _ _))

theorem RunsLe.seq {P₁ P₂ : FlowProg K bo Γ blank R}
    {regs regsMid regsFin : R → K} {T TMid TFin : ℤ → Γ ⊕ K}
    {h hMid hFin lo hi : ℤ} {b₁ b₂ : ℕ}
    (hr₁ : P₁.RunsLe regs T h regsMid TMid hMid lo hi b₁)
    (hr₂ : P₂.RunsLe regsMid TMid hMid regsFin TFin hFin lo hi b₂) :
    (P₁.seq P₂).RunsLe regs T h regsFin TFin hFin lo hi (b₁ + b₂) := by
  obtain ⟨t₁, ht₁, h₁⟩ := hr₁
  obtain ⟨t₂, ht₂, h₂⟩ := hr₂
  exact ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, h₁.seq h₂⟩

/-- Two-step program writing `regs r` onto ANY tape cell (`Γ` or `K`) using `0 + regs r = regs r`,
then shifting `sh`. -/
def restoreFromReg (rDefault r : R) (sh : KTMShift) : FlowProg K bo Γ blank R :=
  (writeConst rDefault 0 .stay).seq (arithK .add r sh)

theorem runs_restoreFromReg (rDefault r : R) (sh : KTMShift)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (restoreFromReg (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault r sh).Runs
      regs T h regs (Function.update T h (.inr (regs r))) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 2 := by
  have h1 := runs_writeConst (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault (0 : K) .stay
    regs T h
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h1
  have h2 := runs_arithK (K := K) (bo := bo) (Γ := Γ) (blank := blank) .add r sh
    regs (Function.update T h (.inr (0 : K))) h (Function.update_self h _ T)
  have hupd : Function.update (Function.update T h (.inr (0 : K))) h
      (.inr (KTMArithOp.add.apply 0 (regs r))) = Function.update T h (.inr (regs r)) := by
    simp
  rw [hupd] at h2
  exact (h1.mono_band (min_le_left _ _) (le_max_left _ _)).seq h2

/-- Scan right (`+1`) until `stop` holds on the current cell. -/
def scanRight (rDefault : R) (stop : Γ ⊕ Unit → Bool) : FlowProg K bo Γ blank R :=
  ⟨Unit, inferInstance, inferInstance, KTMFlow.scanUntil rDefault .left stop⟩

theorem runs_scanRight (rDefault : R) (stop : Γ ⊕ Unit → Bool)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d →
      (match T (h + (k : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = false)
    (hhit :
      (match T (h + (d : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = true) :
    (scanRight (K := K) (bo := bo) (blank := blank) rDefault stop).Runs
      regs T h regs T (h + (d : ℤ)) h (h + (d : ℤ)) (d + 1) :=
  KTMFlow.cleanRunsTo_scanRightUntil rDefault stop regs T h d hmiss hhit

/-- Scan left (`-1`) until `stop` holds on the current cell. -/
def scanLeft (rDefault : R) (stop : Γ ⊕ Unit → Bool) : FlowProg K bo Γ blank R :=
  ⟨Unit, inferInstance, inferInstance, KTMFlow.scanUntil rDefault .right stop⟩

theorem runs_scanLeft (rDefault : R) (stop : Γ ⊕ Unit → Bool)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d →
      (match T (h - (k : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = false)
    (hhit :
      (match T (h - (d : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = true) :
    (scanLeft (K := K) (bo := bo) (blank := blank) rDefault stop).Runs
      regs T h regs T (h - (d : ℤ)) (h - (d : ℤ)) h (d + 1) :=
  KTMFlow.cleanRunsTo_scanLeftUntil rDefault stop regs T h d hmiss hhit

private def iteCellFlow (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (P₁ P₂ : FlowProg K bo Γ blank R) : KTMFlow K bo Γ blank R (Unit ⊕ (P₁.S ⊕ P₂.S)) where
  entry := some (.inl ())
  branchPred
    | .inl () => (.eq, rDefault)
    | .inr (.inl s₁) => P₁.flow.branchPred s₁
    | .inr (.inr s₂) => P₂.flow.branchPred s₂
  branchPred_allowed
    | .inl () => bo.allowsOp_eq
    | .inr (.inl s₁) => P₁.flow.branchPred_allowed s₁
    | .inr (.inr s₂) => P₂.flow.branchPred_allowed s₂
  delta
    | .inl (), sym =>
      let hit : Bool := match sym with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())
      let next := if hit then P₁.flow.entry.map (.inr ∘ .inl)
        else P₂.flow.entry.map (.inr ∘ .inr)
      some (next, .keep, ∅, .stay)
    | .inr (.inl s₁), sym =>
      (P₁.flow.delta s₁ sym).map fun t => (t.1.map (.inr ∘ .inl), t.2)
    | .inr (.inr s₂), sym =>
      (P₂.flow.delta s₂ sym).map fun t => (t.1.map (.inr ∘ .inr), t.2)

/-- One-step branch on the current cell's symbolic predicate `cond : Γ ⊕ Unit → Bool`. -/
def iteCell (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (P₁ P₂ : FlowProg K bo Γ blank R) : FlowProg K bo Γ blank R :=
  ⟨Unit ⊕ (P₁.S ⊕ P₂.S), inferInstance, inferInstance, iteCellFlow rDefault cond P₁ P₂⟩

theorem runs_iteCell_true (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (P₁ P₂ : FlowProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = true)
    (hrun : P₁.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteCell rDefault cond P₁ P₂).Runs regs T h regsFin TFin hFin (min h lo) (max h hi) (t +
      1) := by
  classical
  change (iteCellFlow rDefault cond P₁ P₂).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let F := iteCellFlow rDefault cond P₁ P₂
  have hsub := cleanEval_embed P₁.flow F (.inr ∘ .inl) (fun _ => rfl) (fun _ _ => rfl)
    (KTMFlow.cleanRunsTo_iff.mp hrun)
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : F.delta (.inl ()) (.inl g) =
        some (P₁.flow.entry.map (.inr ∘ .inl), .keep, ∅, .stay) := by
      simp [F, iteCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, .keep, ∅, .stay, hδ, rfl,
        fun _ _ h' => by cases h'⟩
    refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    dsimp only [KTMFlow.writeSymTape_eq]
    simpa only [KTMShift.delta_stay, add_zero] using
      hsub.mono_band (min_le_right _ _) (le_max_right _ _)
  · rw [hcell] at hcond
    have hδ (b : Bool) : F.delta (.inl ()) (.inr b) =
        some (P₁.flow.entry.map (.inr ∘ .inl), .keep, ∅, .stay) := by
      simp [F, iteCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨_, .keep, ∅, .stay, hδ b⟩
    refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi' : i = h
      · subst hi'; simp [hcell]
      · simp [hi']
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq, hT, KTMShift.delta_stay,
      add_zero]
    exact hsub.mono_band (min_le_right _ _) (le_max_right _ _)

theorem runs_iteCell_false (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (P₁ P₂ : FlowProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = false)
    (hrun : P₂.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteCell rDefault cond P₁ P₂).Runs regs T h regsFin TFin hFin (min h lo) (max h hi) (t +
      1) := by
  classical
  change (iteCellFlow rDefault cond P₁ P₂).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let F := iteCellFlow rDefault cond P₁ P₂
  have hsub := cleanEval_embed P₂.flow F (.inr ∘ .inr) (fun _ => rfl) (fun _ _ => rfl)
    (KTMFlow.cleanRunsTo_iff.mp hrun)
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : F.delta (.inl ()) (.inl g) =
        some (P₂.flow.entry.map (.inr ∘ .inr), .keep, ∅, .stay) := by
      simp [F, iteCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, .keep, ∅, .stay, hδ, rfl,
        fun _ _ h' => by cases h'⟩
    refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    dsimp only [KTMFlow.writeSymTape_eq]
    simpa only [KTMShift.delta_stay, add_zero] using
      hsub.mono_band (min_le_right _ _) (le_max_right _ _)
  · rw [hcell] at hcond
    have hδ (b : Bool) : F.delta (.inl ()) (.inr b) =
        some (P₂.flow.entry.map (.inr ∘ .inr), .keep, ∅, .stay) := by
      simp [F, iteCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨_, .keep, ∅, .stay, hδ b⟩
    refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi' : i = h
      · subst hi'; simp [hcell]
      · simp [hi']
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq, hT, KTMShift.delta_stay,
      add_zero]
    exact hsub.mono_band (min_le_right _ _) (le_max_right _ _)

private def iteKFlow (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (rPred : R)
    (P₁ P₂ : FlowProg K bo Γ blank R) : KTMFlow K bo Γ blank R (Unit ⊕ (P₁.S ⊕ P₂.S)) where
  entry := some (.inl ())
  branchPred
    | .inl () => (op, rPred)
    | .inr (.inl s₁) => P₁.flow.branchPred s₁
    | .inr (.inr s₂) => P₂.flow.branchPred s₂
  branchPred_allowed
    | .inl () => hop
    | .inr (.inl s₁) => P₁.flow.branchPred_allowed s₁
    | .inr (.inr s₂) => P₂.flow.branchPred_allowed s₂
  delta
    | .inl (), .inl _ => some (none, .keep, ∅, .stay)
    | .inl (), .inr true => some (P₁.flow.entry.map (.inr ∘ .inl), .keep, ∅, .stay)
    | .inl (), .inr false => some (P₂.flow.entry.map (.inr ∘ .inr), .keep, ∅, .stay)
    | .inr (.inl s₁), sym =>
      (P₁.flow.delta s₁ sym).map fun t => (t.1.map (.inr ∘ .inl), t.2)
    | .inr (.inr s₂), sym =>
      (P₂.flow.delta s₂ sym).map fun t => (t.1.map (.inr ∘ .inr), t.2)

/-- One-step branch on a `K`-valued tape cell comparing `T h` against `regs rPred` via `op`. -/
def iteK (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (rPred : R)
    (P₁ P₂ : FlowProg K bo Γ blank R) : FlowProg K bo Γ blank R :=
  ⟨Unit ⊕ (P₁.S ⊕ P₂.S), inferInstance, inferInstance, iteKFlow op hop rPred P₁ P₂⟩

theorem runs_iteK_true (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (rPred : R)
    (P₁ P₂ : FlowProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    {a : K} (ha : T h = .inr a) (hrel : bo.evalRel op.toRelOp a (regs rPred))
    (hrun : P₁.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteK op hop rPred P₁ P₂).Runs regs T h regsFin TFin hFin
      (min h lo) (max h hi) (t + 1) := by
  classical
  change (iteKFlow op hop rPred P₁ P₂).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let F := iteKFlow op hop rPred P₁ P₂
  have hsub := cleanEval_embed P₁.flow F (.inr ∘ .inl) (fun _ => rfl) (fun _ _ => rfl)
    (KTMFlow.cleanRunsTo_iff.mp hrun)
  have hc : F.CleanExitStep (.inl ()) regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun b _ => by
      cases b <;> exact ⟨_, .keep, ∅, .stay, rfl⟩
  refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
  have hb : (true : Bool) = true ↔ bo.evalRel (F.branchPred (.inl ())).1.toRelOp a
      (regs (F.branchPred (.inl ())).2) := by simpa [F, iteKFlow] using hrel
  have hδ : F.delta (.inl ()) (.inr true) =
      some (P₁.flow.entry.map (.inr ∘ .inl), .keep, ∅, .stay) := rfl
  rw [KTMFlow.stepAbs_inr ha hb hδ]
  have hT : Function.update T h (.inr a) = T := by
    funext i; by_cases hi' : i = h
    · subst hi'; simp [ha]
    · simp [hi']
  simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq, hT, KTMShift.delta_stay,
    add_zero]
  exact hsub.mono_band (min_le_right _ _) (le_max_right _ _)

theorem runs_iteK_false (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (rPred : R)
    (P₁ P₂ : FlowProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    {a : K} (ha : T h = .inr a) (hrel : ¬ bo.evalRel op.toRelOp a (regs rPred))
    (hrun : P₂.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteK op hop rPred P₁ P₂).Runs regs T h regsFin TFin hFin
      (min h lo) (max h hi) (t + 1) := by
  classical
  change (iteKFlow op hop rPred P₁ P₂).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let F := iteKFlow op hop rPred P₁ P₂
  have hsub := cleanEval_embed P₂.flow F (.inr ∘ .inr) (fun _ => rfl) (fun _ _ => rfl)
    (KTMFlow.cleanRunsTo_iff.mp hrun)
  have hc : F.CleanExitStep (.inl ()) regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun b _ => by
      cases b <;> exact ⟨_, .keep, ∅, .stay, rfl⟩
  refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
  have hb : (false : Bool) = true ↔ bo.evalRel (F.branchPred (.inl ())).1.toRelOp a
      (regs (F.branchPred (.inl ())).2) := by simpa [F, iteKFlow] using hrel
  have hδ : F.delta (.inl ()) (.inr false) =
      some (P₂.flow.entry.map (.inr ∘ .inr), .keep, ∅, .stay) := rfl
  rw [KTMFlow.stepAbs_inr ha hb hδ]
  have hT : Function.update T h (.inr a) = T := by
    funext i; by_cases hi' : i = h
    · subst hi'; simp [ha]
    · simp [hi']
  simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq, hT, KTMShift.delta_stay,
    add_zero]
  exact hsub.mono_band (min_le_right _ _) (le_max_right _ _)

private def switchΓFlow {ι : Type} [Fintype ι] [DecidableEq ι] (rDefault : R)
    (tag : Γ → ι) (branches : ι → FlowProg K bo Γ blank R) :
    KTMFlow K bo Γ blank R (Unit ⊕ ((i : ι) × (branches i).S)) where
  entry := some (.inl ())
  branchPred
    | .inl () => (.eq, rDefault)
    | .inr ⟨i, s⟩ => (branches i).flow.branchPred s
  branchPred_allowed
    | .inl () => bo.allowsOp_eq
    | .inr ⟨i, s⟩ => (branches i).flow.branchPred_allowed s
  delta
    | .inl (), .inl g =>
      let i := tag g
      some ((branches i).flow.entry.map (fun s => .inr ⟨i, s⟩), .keep, ∅, .stay)
    | .inl (), .inr _ => some (none, .keep, ∅, .stay)
    | .inr ⟨i, s⟩, sym =>
      ((branches i).flow.delta s sym).map fun t => (t.1.map (fun s' => .inr ⟨i, s'⟩), t.2)

/-- Multi-way dispatch on a `Γ` cell indexed by any finite type `ι`. -/
def switchΓ {ι : Type} [Fintype ι] [DecidableEq ι] (rDefault : R)
    (tag : Γ → ι) (branches : ι → FlowProg K bo Γ blank R) :
    FlowProg K bo Γ blank R :=
  ⟨Unit ⊕ ((i : ι) × (branches i).S), inferInstance, inferInstance,
    switchΓFlow rDefault tag branches⟩

theorem runs_switchΓ {ι : Type} [Fintype ι] [DecidableEq ι] (rDefault : R)
    (tag : Γ → ι) (branches : ι → FlowProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    {g : Γ} (hg : T h = .inl g)
    (hrun : (branches (tag g)).Runs regs T h regsFin TFin hFin lo hi t) :
    (switchΓ rDefault tag branches).Runs regs T h regsFin TFin hFin
      (min h lo) (max h hi) (t + 1) := by
  classical
  change (switchΓFlow rDefault tag branches).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let F := switchΓFlow rDefault tag branches
  have hsub := cleanEval_embed (branches (tag g)).flow F (fun s => .inr ⟨tag g, s⟩)
    (fun _ => rfl) (fun _ _ => rfl) (KTMFlow.cleanRunsTo_iff.mp hrun)
  have hδ : F.delta (.inl ()) (.inl g) =
      some ((branches (tag g)).flow.entry.map (fun s => .inr ⟨tag g, s⟩), .keep, ∅, .stay) := rfl
  have hc : F.CleanExitStep (.inl ()) regs T h :=
    (KTMFlow.cleanExitStep_inl_iff hg).mpr
      ⟨_, .keep, ∅, .stay, hδ, rfl, fun _ _ h' => by cases h'⟩
  refine KTMFlow.CleanEval.step (min_le_left _ _) (le_max_left _ _) hc ?_
  rw [KTMFlow.stepAbs_inl hg hδ (fun _ _ h' => by cases h')]
  dsimp only [KTMFlow.writeSymTape_eq]
  simpa only [KTMShift.delta_stay, add_zero] using
    hsub.mono_band (min_le_right _ _) (le_max_right _ _)

private def whileCellFlow (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : FlowProg K bo Γ blank R) : KTMFlow K bo Γ blank R (Unit ⊕ body.S) where
  entry := some (.inl ())
  branchPred
    | .inl () => (.eq, rDefault)
    | .inr s => body.flow.branchPred s
  branchPred_allowed
    | .inl () => bo.allowsOp_eq
    | .inr s => body.flow.branchPred_allowed s
  delta
    | .inl (), sym =>
      let hit : Bool := match sym with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())
      let next := if hit then body.flow.entry.elim (some (.inl ())) (fun s => some (.inr s))
        else none
      some (next, .keep, ∅, .stay)
    | .inr s, sym =>
      (body.flow.delta s sym).map fun t =>
        (t.1.elim (some (.inl ())) (fun s' => some (.inr s')), t.2)

/-- While-loop repeating `body` as long as `cond` holds on the current tape cell. -/
def whileCell (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : FlowProg K bo Γ blank R) : FlowProg K bo Γ blank R :=
  ⟨Unit ⊕ body.S, inferInstance, inferInstance, whileCellFlow rDefault cond body⟩

theorem runs_whileCell_stop (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : FlowProg K bo Γ blank R) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = false) :
    (whileCell rDefault cond body).Runs regs T h regs T h h h 1 := by
  classical
  change (whileCellFlow rDefault cond body).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let F := whileCellFlow rDefault cond body
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : F.delta (.inl ()) (.inl g) = some (none, .keep, ∅, .stay) := by
      simp [F, whileCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, .keep, ∅, .stay, hδ, rfl,
        fun _ _ h' => by cases h'⟩
    refine KTMFlow.CleanEval.step (le_refl h) (le_refl h) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    dsimp only [KTMFlow.writeSymTape_eq]
    simpa only [KTMShift.delta_stay, add_zero] using
      KTMFlow.CleanEval.exit regs T h (le_refl h) (le_refl h)
  · rw [hcell] at hcond
    have hδ (b : Bool) : F.delta (.inl ()) (.inr b) = some (none, .keep, ∅, .stay) := by
      simp [F, whileCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨_, .keep, ∅, .stay, hδ b⟩
    refine KTMFlow.CleanEval.step (le_refl h) (le_refl h) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi' : i = h
      · subst hi'; simp [hcell]
      · simp [hi']
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq, hT, KTMShift.delta_stay,
      add_zero]
    exact KTMFlow.CleanEval.exit regs T h (le_refl h) (le_refl h)

private theorem cleanEval_while_body (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : FlowProg K bo Γ blank R) {lo hi : ℤ} {s : Option body.S}
    {regs regsMid regsFin : R → K} {T TMid TFin : ℤ → Γ ⊕ K} {h hMid hFin : ℤ} {t₁ t₂ : ℕ}
    (he₁ : body.flow.CleanEval lo hi s regs T h regsMid TMid hMid t₁)
    (he₂ : (whileCellFlow rDefault cond body).CleanEval lo hi (some (.inl ()))
      regsMid TMid hMid regsFin TFin hFin t₂) :
    (whileCellFlow rDefault cond body).CleanEval lo hi
      (s.elim (some (.inl ())) (fun s' => some (.inr s')))
      regs T h regsFin TFin hFin (t₁ + t₂) := by
  classical
  let F := whileCellFlow rDefault cond body
  induction he₁ with
  | exit regs T h _ _ => simpa only [Option.elim_none, Nat.zero_add] using he₂
  | @step s regs regsMid T TMid h hMid t₁ h1 h2 hc _ ih =>
    rw [show t₁ + 1 + t₂ = (t₁ + t₂) + 1 by omega]
    rcases hcell : T h with g | a
    · obtain ⟨ns, wr, rs, sh, hd, hrs, hwr⟩ := (KTMFlow.cleanExitStep_inl_iff hcell).mp hc
      subst hrs
      have hδ' : F.delta (.inr s) (.inl g) =
          some (ns.elim (some (.inl ())) (fun s' => some (.inr s')), wr, ∅, sh) := by
        simp [F, whileCellFlow, hd]
      have hc' : F.CleanExitStep (.inr s) regs T h :=
        (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, wr, ∅, sh, hδ', rfl, hwr⟩
      refine KTMFlow.CleanEval.step h1 h2 hc' ?_
      rw [KTMFlow.stepAbs_inl hcell hd hwr] at ih
      rw [KTMFlow.stepAbs_inl hcell hδ' hwr]
      exact ih he₂
    · have hc0 := (KTMFlow.cleanExitStep_inr_iff hcell).mp hc
      have hc' : F.CleanExitStep (.inr s) regs T h :=
        (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b hb => by
          obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb
          exact ⟨ns.elim (some (.inl ())) (fun s' => some (.inr s')), wr, rs, sh,
            by simp [F, whileCellFlow, hd]⟩
      refine KTMFlow.CleanEval.step h1 h2 hc' ?_
      set b : Bool :=
        decide (bo.evalRel (body.flow.branchPred s).1.toRelOp a (regs (body.flow.branchPred s).2))
      have hb : b = true ↔
          bo.evalRel (body.flow.branchPred s).1.toRelOp a (regs (body.flow.branchPred s).2) :=
        decide_eq_true_iff
      obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb
      have hd2 : F.delta (.inr s) (.inr b) =
          some (ns.elim (some (.inl ())) (fun s' => some (.inr s')), wr, rs, sh) := by
        simp [F, whileCellFlow, hd]
      have hb2 : b = true ↔
          bo.evalRel (F.branchPred (.inr s)).1.toRelOp a (regs (F.branchPred (.inr s)).2) := hb
      rw [KTMFlow.stepAbs_inr hcell hb hd] at ih
      rw [KTMFlow.stepAbs_inr hcell hb2 hd2]
      exact ih he₂

theorem runs_whileCell_step (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : FlowProg K bo Γ blank R)
    {regs regsMid regsFin : R → K} {T TMid TFin : ℤ → Γ ⊕ K}
    {h hMid hFin lo₁ hi₁ lo₂ hi₂ : ℤ} {t₁ t₂ : ℕ}
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = true)
    (hbody : body.Runs regs T h regsMid TMid hMid lo₁ hi₁ t₁)
    (hrest : (whileCell rDefault cond body).Runs regsMid TMid hMid regsFin TFin hFin lo₂ hi₂ t₂) :
    (whileCell rDefault cond body).Runs regs T h regsFin TFin hFin
      (min (min h lo₁) lo₂) (max (max h hi₁) hi₂) (t₁ + t₂ + 1) := by
  classical
  change (whileCellFlow rDefault cond body).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let lo := min (min h lo₁) lo₂
  let hi := max (max h hi₁) hi₂
  let F := whileCellFlow rDefault cond body
  have hbodyE : body.flow.CleanEval lo hi body.flow.entry regs T h regsMid TMid hMid t₁ :=
    (KTMFlow.cleanRunsTo_iff.mp hbody).mono_band
      (le_trans (min_le_left _ _) (min_le_right _ _))
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have hrestE : F.CleanEval lo hi (some (.inl ())) regsMid TMid hMid regsFin TFin hFin t₂ :=
    (KTMFlow.cleanRunsTo_iff.mp hrest).mono_band (min_le_right _ _) (le_max_right _ _)
  have hnext := cleanEval_while_body rDefault cond body hbodyE hrestE
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : F.delta (.inl ()) (.inl g) =
        some (body.flow.entry.elim (some (.inl ())) (fun s => some (.inr s)), .keep, ∅, .stay) := by
      simp [F, whileCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, .keep, ∅, .stay, hδ, rfl,
        fun _ _ h' => by cases h'⟩
    refine KTMFlow.CleanEval.step (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    dsimp only [KTMFlow.writeSymTape_eq]
    simpa only [KTMShift.delta_stay, add_zero] using hnext
  · rw [hcell] at hcond
    have hδ (b : Bool) : F.delta (.inl ()) (.inr b) =
        some (body.flow.entry.elim (some (.inl ())) (fun s => some (.inr s)), .keep, ∅, .stay) := by
      simp [F, whileCellFlow, hcond]
    have hc : F.CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨_, .keep, ∅, .stay, hδ b⟩
    refine KTMFlow.CleanEval.step (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi' : i = h
      · subst hi'; simp [hcell]
      · simp [hi']
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq, hT, KTMShift.delta_stay,
      add_zero]
    exact hnext

/-- Sequential composition of a finite list of `FlowProg`s. -/
def seqList : List (FlowProg K bo Γ blank R) → FlowProg K bo Γ blank R
  | [] => nop
  | P :: Ps => P.seq (seqList Ps)

end FlowProg

/-! ### Part 2: List-Segment Tape Patching (`tapePatch`) -/

/-- Overwrite a contiguous segment `[p, p + l.length)` of a tape `T : ℤ → α` with `l`. -/
def tapePatch {α : Type*} (T : ℤ → α) (p : ℤ) : List α → ℤ → α
  | [], i => T i
  | v :: vs, i => tapePatch (Function.update T p v) (p + 1) vs i

@[simp]
theorem tapePatch_nil {α : Type*} (T : ℤ → α) (p : ℤ) : tapePatch T p [] = T := by
  funext i; rfl

theorem tapePatch_cons {α : Type*} (T : ℤ → α) (p : ℤ) (v : α) (vs : List α) :
    tapePatch T p (v :: vs) = tapePatch (Function.update T p v) (p + 1) vs := by
  funext i; rfl

theorem tapePatch_append {α : Type*} (T : ℤ → α) (p : ℤ) (l₁ l₂ : List α) :
    tapePatch T p (l₁ ++ l₂) = tapePatch (tapePatch T p l₁) (p + (l₁.length : ℤ)) l₂ := by
  induction l₁ generalizing T p with
  | nil => simp
  | cons v vs ih =>
    simp only [List.cons_append, tapePatch_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih, add_assoc, add_comm (1 : ℤ) (vs.length : ℤ)]

theorem tapePatch_apply_of_lt {α : Type*} (T : ℤ → α) (p : ℤ) (l : List α) {i : ℤ} (hi : i < p) :
    tapePatch T p l i = T i := by
  induction l generalizing T p with
  | nil => simp
  | cons v vs ih =>
    rw [tapePatch_cons, ih _ (p + 1) (by omega), Function.update_of_ne (by omega)]

theorem tapePatch_apply_of_ge {α : Type*} (T : ℤ → α) (p : ℤ) (l : List α) {i : ℤ}
    (hi : p + (l.length : ℤ) ≤ i) : tapePatch T p l i = T i := by
  induction l generalizing T p with
  | nil => simp
  | cons v vs ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hi
    rw [tapePatch_cons, ih _ (p + 1) (by omega), Function.update_of_ne (by omega)]

theorem tapePatch_apply_of_mem {α : Type*} (T : ℤ → α) (p : ℤ) (l : List α) {k : ℕ}
    (hk : k < l.length) : tapePatch T p l (p + (k : ℤ)) = l[k]'hk := by
  induction l generalizing T p k with
  | nil => cases hk
  | cons v vs ih =>
    cases k with
    | zero =>
      simp only [Nat.cast_zero, add_zero, tapePatch_cons, List.getElem_cons_zero]
      rw [tapePatch_apply_of_lt _ (p + 1) vs (by omega), Function.update_self]
    | succ k =>
      simp only [tapePatch_cons, List.getElem_cons_succ]
      have hpos : p + ((k + 1 : ℕ) : ℤ) = (p + 1) + (k : ℤ) := by omega
      rw [hpos]
      exact ih _ (p + 1) (Nat.lt_of_succ_lt_succ hk)

theorem tapePatch_update_eq {α : Type*} (T : ℤ → α) (p : ℤ) (l : List α) (k : ℕ)
    (hk : k < l.length) (v : α) :
    Function.update (tapePatch T p l) (p + (k : ℤ)) v = tapePatch T p (l.set k v) := by
  funext i
  by_cases hi : i = p + (k : ℤ)
  · subst hi
    rw [Function.update_self]
    have hk' : k < (l.set k v).length := by simp [hk]
    rw [tapePatch_apply_of_mem T p (l.set k v) hk', List.getElem_set_self]
  · rw [Function.update_of_ne hi]
    by_cases hlt : i < p
    · rw [tapePatch_apply_of_lt T p l hlt, tapePatch_apply_of_lt T p (l.set k v) hlt]
    · by_cases hge : p + (l.length : ℤ) ≤ i
      · rw [tapePatch_apply_of_ge T p l hge,
          tapePatch_apply_of_ge T p (l.set k v) (by simpa using hge)]
      · set j := (i - p).toNat
        have hj : j < l.length := by omega
        have hij : i = p + (j : ℤ) := by omega
        have hjk : k ≠ j := by intro h; apply hi; rw [hij, h]
        rw [hij, tapePatch_apply_of_mem T p l hj,
          tapePatch_apply_of_mem T p (l.set k v) (by simpa using hj), List.getElem_set_ne hjk]

/-! ### Part 3: Pure Finite-Alphabet Sub-Machines (`SymTM`) -/

/-- A pure finite-alphabet Turing machine over `Γ`, independent of `K` and registers. Compiles
directly into `FlowProg K bo Γ blank R` while preserving registers and every tape cell outside
`[lo, hi]` strictly unchanged. -/
structure SymTM (Γ : Type) (S : Type) [Fintype S] [DecidableEq S] : Type where
  /-- Entry state (`none` exits immediately). -/
  entry : Option S
  /-- Total transition returning `(nextState, writeSym, shift)`. -/
  delta : S → Γ → Option S × Γ × KTMShift

namespace SymTM

/-- Big-step evaluation of a `SymTM` on a pure symbolic tape `A : ℤ → Γ` within `[lo, hi]`. -/
inductive Eval {Γ S : Type} [Fintype S] [DecidableEq S] (M : SymTM Γ S) (lo hi : ℤ) :
    Option S → (ℤ → Γ) → ℤ → (ℤ → Γ) → ℤ → ℕ → Prop
  | exit (A : ℤ → Γ) (h : ℤ) (h1 : lo ≤ h) (h2 : h ≤ hi) :
      Eval M lo hi none A h A h 0
  | step {s : S} {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
      (h1 : lo ≤ h) (h2 : h ≤ hi)
      (hnext :
        let r := M.delta s (A h)
        Eval M lo hi r.1 (Function.update A h r.2.1) (h + r.2.2.delta) AFin hFin t) :
      Eval M lo hi (some s) A h AFin hFin (t + 1)

theorem Eval.mono_band {Γ S : Type} [Fintype S] [DecidableEq S] {M : SymTM Γ S}
    {lo hi lo' hi' : ℤ} {s : Option S} {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : M.Eval lo hi s A h AFin hFin t) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    M.Eval lo' hi' s A h AFin hFin t := by
  induction he with
  | exit A h h1 h2 => exact .exit A h (hlo.trans h1) (h2.trans hhi)
  | step h1 h2 _ ih => exact .step (hlo.trans h1) (h2.trans hhi) ih

/-- Underlying `KTMFlow` of a `SymTM Γ S`. -/
def toKTMFlow {K : Type u} [Semiring K] {bo : BranchOrder K}
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
    {R : Type} [Fintype R] [DecidableEq R] (rDefault : R)
    {S : Type} [Fintype S] [DecidableEq S] (M : SymTM Γ S) :
    KTMFlow K bo Γ blank R S where
  entry := M.entry
  branchPred := fun _ => (.eq, rDefault)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun s sym =>
    match sym with
    | .inl g =>
      let r := M.delta s g
      some (r.1, .sym r.2.1, ∅, r.2.2)
    | .inr _ => some (none, .keep, ∅, .stay)

/-- Compile a `SymTM Γ S` into a `FlowProg K bo Γ blank R`. -/
def toFlowProg {K : Type u} [Semiring K] {bo : BranchOrder K}
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
    {R : Type} [Fintype R] [DecidableEq R] (rDefault : R)
    {S : Type} [Fintype S] [DecidableEq S] (M : SymTM Γ S) : FlowProg K bo Γ blank R :=
  ⟨S, inferInstance, inferInstance, M.toKTMFlow rDefault⟩

private theorem cleanEval_toKTMFlow {K : Type u} [Semiring K] {bo : BranchOrder K}
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
    {R : Type} [Fintype R] [DecidableEq R] (rDefault : R)
    {S : Type} [Fintype S] [DecidableEq S] (M : SymTM Γ S)
    {lo hi : ℤ} {s : Option S} {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : M.Eval lo hi s A h AFin hFin t) (regs : R → K) (T : ℤ → Γ ⊕ K)
    (hag : ∀ i : ℤ, lo ≤ i → i ≤ hi → T i = .inl (A i)) :
    (M.toKTMFlow (K := K) (bo := bo) (blank := blank) rDefault).CleanEval lo hi s regs T h
      regs (fun i => if lo ≤ i ∧ i ≤ hi then .inl (AFin i) else T i) hFin t := by
  classical
  induction he generalizing T with
  | exit A h h1 h2 =>
    have hTeq : (fun i => if lo ≤ i ∧ i ≤ hi then .inl (A i) else T i) = T := by
      funext i; split_ifs with hi'
      · exact (hag i hi'.1 hi'.2).symm
      · rfl
    rw [hTeq]
    exact .exit regs T h h1 h2
  | @step s A AFin h hFin t h1 h2 _ ih =>
    have hTh : T h = .inl (A h) := hag h h1 h2
    have hδ : (M.toKTMFlow (K := K) (bo := bo) (blank := blank) rDefault).delta s (.inl (A h)) =
        some ((M.delta s (A h)).1, .sym (M.delta s (A h)).2.1, ∅, (M.delta s (A h)).2.2) := rfl
    have hc : (M.toKTMFlow (K := K) (bo := bo) (blank := blank) rDefault).CleanExitStep
        s regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hTh).mpr
        ⟨_, .sym _, ∅, _, hδ, rfl, fun _ _ h' => by cases h'⟩
    refine .step h1 h2 hc ?_
    rw [KTMFlow.stepAbs_inl hTh hδ (fun _ _ h' => by cases h')]
    dsimp only [KTMFlow.writeSymTape_eq]
    have hrec := ih (Function.update T h (.inl (M.delta s (A h)).2.1)) (fun i hi1 hi2 => by
      by_cases hih : i = h
      · subst hih; simp
      · rw [Function.update_of_ne hih, Function.update_of_ne hih]; exact hag i hi1 hi2)
    have hTfinEq :
        (fun i => if lo ≤ i ∧ i ≤ hi then .inl (AFin i)
          else Function.update T h (.inl (M.delta s (A h)).2.1) i) =
        (fun i => if lo ≤ i ∧ i ≤ hi then .inl (AFin i) else T i) := by
      funext i; split_ifs with hi'
      · rfl
      · exact Function.update_of_ne (fun hih => hi' (by subst hih; exact ⟨h1, h2⟩)) _ _
    rwa [hTfinEq] at hrec

/-- Lift any `SymTM.Eval` derivation to `FlowProg.Runs` on `M.toFlowProg`, leaving registers and
every tape cell outside `[lo, hi]` strictly unchanged. -/
theorem runs_toFlowProg {K : Type u} [Semiring K] {bo : BranchOrder K}
    {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
    {R : Type} [Fintype R] [DecidableEq R] (rDefault : R)
    {S : Type} [Fintype S] [DecidableEq S] (M : SymTM Γ S)
    {lo hi : ℤ} {A AFin : ℤ → Γ} {h hFin : ℤ} {t : ℕ}
    (he : M.Eval lo hi M.entry A h AFin hFin t) (regs : R → K) (T : ℤ → Γ ⊕ K)
    (hag : ∀ i : ℤ, lo ≤ i → i ≤ hi → T i = .inl (A i)) :
    (M.toFlowProg (K := K) (bo := bo) (blank := blank) rDefault).Runs regs T h regs
      (fun i => if lo ≤ i ∧ i ≤ hi then .inl (AFin i) else T i) hFin lo hi t := by
  change (M.toKTMFlow (K := K) (bo := bo) (blank := blank) rDefault).CleanRunsTo _ _ _ _ _ _ _ _ _
  exact KTMFlow.cleanRunsTo_iff.mpr (cleanEval_toKTMFlow rDefault M he regs T hag)

end SymTM

end Papers.arxiv_2502_12939
