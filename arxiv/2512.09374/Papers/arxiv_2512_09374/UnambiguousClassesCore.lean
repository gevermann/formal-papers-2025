module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticExecOp
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.HaltingTime
import CslibFrontier.Foundations.Data.Nat.AffineBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unambiguous Time-Space Classes (`UTISP`) and Projections

Core unambiguous complexity classes (`UTISP`), stack-free `CountingAuxPDA → MultiTapeCTM`
projection, and zero-catalytic `CatalyticOracleTM → MultiTapeTM` projection (`execReadInputTM`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Simultaneous Unambiguous Time-Space (`UTISP`) -/

section UTISPClass

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- A binary `MultiTapeCTM` realizes accepting branch count `f` within simultaneous all-branches
clock `t` and work-tape space `s`. -/
@[expose] def ctmCountsInTimeAndSpace {k : ℕ} {State : Type*}
    (M : MultiTapeCTM k Bool State) (enc : α ↪ List Bool) (f : α → ℕ) (t s : α → ℕ) : Prop :=
  ∀ a, M.toNTM.RunsInSpace (enc a) (s a) ∧
    M.HaltsWithin (t a) (Cfg.init M.initial (enc a)) ∧
    f a = M.acceptCount (t a) (Cfg.init M.initial (enc a))

theorem ctmCountsInTimeAndSpace_mono {k : ℕ} {State : Type*}
    {M : MultiTapeCTM k Bool State} {f : α → ℕ} {t t' s s' : α → ℕ}
    (h : ctmCountsInTimeAndSpace M enc f t s) (ht : ∀ a, t a ≤ t' a) (hs : ∀ a, s a ≤ s' a) :
    ctmCountsInTimeAndSpace M enc f t' s' := fun a => by
  obtain ⟨hspace, hclock, hcount⟩ := h a
  exact ⟨hspace.mono (hs a), hclock.mono (ht a),
    hcount.trans (hclock.branchCount_eq (ht a) (· == [true])).symm⟩

/-- **`UTISP[t(n), s(n)]`** (`prelims.tex:47`): problems decided unambiguously by one finite-state
binary `MultiTapeCTM` within simultaneous all-branches time `O(t n)` and work space `O(s n)` on
encoded instances of length `n` (one accepting branch on members, zero on nonmembers). -/
@[expose] def UTISP (enc : α ↪ List Bool) (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapeCTM k Bool State)
    (ct₁ ct₂ cs₁ cs₂ : ℕ) (f : α → ℕ),
    ctmCountsInTimeAndSpace M enc f
      (fun a => ct₁ * t (enc a).length + ct₂)
      (fun a => cs₁ * s (enc a).length + cs₂) ∧
    (∀ a, f a ≤ 1) ∧ ∀ a, a ∈ A ↔ 0 < f a}

theorem UTISP_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {Ct Cs : ℕ}
    (ht : ∀ n, t₁ n ≤ Ct * t₂ n + Ct) (hs : ∀ n, s₁ n ≤ Cs * s₂ n + Cs) :
    UTISP enc t₁ s₁ ⊆ UTISP enc t₂ s₂ := by
  rintro A ⟨k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, f, hM, hle, hA⟩
  exact ⟨k, State, hfin, M, ct₁ * Ct, ct₁ * Ct + ct₂, cs₁ * Cs, cs₁ * Cs + cs₂, f,
    ctmCountsInTimeAndSpace_mono hM
      (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (ht _) ct₁ ct₂)
      (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (hs _) cs₁ cs₂), hle, hA⟩

theorem UTISP_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    UTISP enc t₁ s₁ ⊆ UTISP enc t₂ s₂ :=
  UTISP_mono_of_le_mul_add (Ct := 1) (Cs := 1)
    (fun n => by have := ht n; omega) (fun n => by have := hs n; omega)

/-- Forgetting the explicit time bound places `UTISP[t, s]` inside `USPACE(s)`. -/
theorem UTISP_subset_USPACE {t s : ℕ → ℕ} : UTISP enc t s ⊆ USPACE enc s := by
  rintro A ⟨k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, f, hM, hle, hA⟩
  exact ⟨k, State, hfin, M, cs₁, cs₂, f, fun a => by
    obtain ⟨hs, hcl, hc⟩ := hM a
    exact ⟨hs, ct₁ * t (enc a).length + ct₂, hcl, hc⟩, hle, hA⟩

/-- Embedding with an unused stack places `UTISP[t, s]` inside `UAuxPDATimeSpace enc s t`. -/
theorem UTISP_subset_UAuxPDATimeSpace {t s : ℕ → ℕ} :
    UTISP enc t s ⊆ UAuxPDATimeSpace enc s t := by
  rintro A ⟨k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, f, hM, hle, hA⟩
  refine ⟨k, PUnit, State, inferInstance, hfin, CountingAuxPDA.ofMultiTapeCTM M,
    cs₁, cs₂, ct₁, ct₂, f, fun a => ?_, hle, hA⟩
  obtain ⟨hs, hcl, hc⟩ := hM a
  refine ⟨CountingAuxPDA.ofMultiTapeCTM_toAuxPDA M ▸
      AuxPDA.ofMultiTapeNTM_runsInSpace_iff.mpr hs,
    (CountingAuxPDA.ofMultiTapeCTM_haltsWithin_iff M _ _ []).mpr hcl, ?_⟩
  change f a = (CountingAuxPDA.ofMultiTapeCTM M).acceptCount (ct₁ * t (enc a).length + ct₂)
    ⟨Cfg.init M.initial (enc a), []⟩
  rw [CountingAuxPDA.ofMultiTapeCTM_acceptCount]
  exact hc

/-- Every `UL` language belongs to `UTISP[poly(n), log n]`. -/
theorem UL_subset_UTISP_poly :
    ∀ A ∈ UL enc, ∃ p : Polynomial ℕ, A ∈ UTISP enc (fun n => p.eval n) Nat.log2 := by
  rintro A ⟨f, ⟨k, State, hfin, M, c, hM⟩, hle1, hA⟩
  let _ : Finite State := hfin
  obtain ⟨d, hd⟩ := MultiTapeNTM.exists_runsInTime_polynomial_of_runsInSpace_log M.toNTM c
  let p : Polynomial ℕ := Polynomial.C (2 * 2 ^ d) * (Polynomial.X + Polynomial.C 1) ^ d
  refine ⟨p, k, State, hfin, M, 1, 0, c, c, f, fun a => ?_, hle1, hA⟩
  obtain ⟨hspace, t, hclock, hcount⟩ := hM a
  have hpolyPaths := hd hspace fun q => hclock.paths_halted q.toRunPath q.head_eq
  have hpolyClock := M.haltsWithin_of_paths_of_haltsWithin hclock fun q hq => hpolyPaths ⟨q, hq⟩
  have hpe : p.eval (enc a).length = polyClock d (enc a).length := by
    simp only [p, polyClock, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, mul_pow]
    ring
  have hpe' : 1 * p.eval (enc a).length + 0 = polyClock d (enc a).length := by omega
  have hclock' : M.HaltsWithin (1 * p.eval (enc a).length + 0) (Cfg.init M.initial (enc a)) := by
    rw [hpe']; exact hpolyClock
  refine ⟨hspace.mono (by dsimp only; rw [Nat.mul_add, Nat.mul_one]), hclock', ?_⟩
  have h1 := hpolyClock.branchCount_eq (le_max_left (polyClock d (enc a).length) t) (· == [true])
  have h2 := hclock.branchCount_eq (le_max_right (polyClock d (enc a).length) t) (· == [true])
  dsimp only
  rw [hpe']
  exact hcount.trans (h2.symm.trans h1)

/-- **`UL = UTISP[poly(n), log n]`**: exact equivalence between `Cslib.Complexity.UL` and
polynomial-time logarithmic-space `UTISP`. -/
theorem mem_UL_iff_exists_mem_UTISP_poly :
    A ∈ UL enc ↔ ∃ p : Polynomial ℕ, A ∈ UTISP enc (fun n => p.eval n) Nat.log2 :=
  ⟨UL_subset_UTISP_poly A, fun ⟨_, hA⟩ => UL_eq_USPACE.symm ▸ UTISP_subset_USPACE hA⟩

end UTISPClass

/-! ### 2. Stack-Free `CountingAuxPDA → MultiTapeCTM` Projection -/

section StackFreeProjection

variable {k : ℕ} {Symbol StackSym State : Type*} {input : List Symbol}

/-- A `CountingAuxPDA` is globally stack-free if its transition list never inspects the top of the
stack and every listed action leaves the stack unchanged (`StackOp.stay`). -/
@[expose] def auxPDAIsStackFree (M : CountingAuxPDA k Symbol StackSym State) : Prop :=
  ∀ q inp work top,
    M.tr q inp work top = M.tr q inp work none ∧
    ∀ act ∈ M.tr q inp work none, act.stackOp = .stay

/-- Project a stack-free `CountingAuxPDA` to a native `MultiTapeCTM`. -/
@[expose] def auxPDAToMultiTapeCTM (M : CountingAuxPDA k Symbol StackSym State) :
    MultiTapeCTM k Symbol State where
  initial := M.q₀
  tr q inp work _ :=
    (M.tr q inp work none).map fun act => MultiTapeMachine.Action.emptyOracleEquiv.symm act.tape

private lemma toMultiTapeCTM_actions {M : CountingAuxPDA k Symbol StackSym State}
    (hsf : auxPDAIsStackFree M) (c : AuxPDA.Cfg k Symbol StackSym State input) :
    (auxPDAToMultiTapeCTM M).actions c.tapes = (M.actions c).map (·.tape) := by
  cases hs : c.tapes.state with
  | none => simp [MultiTapeCTM.actions, CountingAuxPDA.actions, hs]
  | some q =>
    simp only [MultiTapeCTM.actions, CountingAuxPDA.actions, auxPDAToMultiTapeCTM, hs,
      List.map_map, Function.comp_def, Equiv.apply_symm_apply]
    rw [(hsf q c.tapes.inputSymbol c.tapes.workTapeSymbols c.topSym).1]

private lemma toMultiTapeCTM_step? {M : CountingAuxPDA k Symbol StackSym State}
    (hsf : auxPDAIsStackFree M) (c : AuxPDA.Cfg k Symbol StackSym State input) (idx : ℕ) :
    M.step? c idx = ((auxPDAToMultiTapeCTM M).step? c.tapes idx).map (fun t' => ⟨t', c.stack⟩) := by
  cases hs : c.tapes.state with
  | none =>
    simp [CountingAuxPDA.step?, MultiTapeCTM.step?, CountingAuxPDA.actions,
      MultiTapeCTM.actions, hs]
  | some q =>
    have hact_eq := (hsf q c.tapes.inputSymbol c.tapes.workTapeSymbols c.topSym).1
    have hstay := (hsf q c.tapes.inputSymbol c.tapes.workTapeSymbols c.topSym).2
    simp only [CountingAuxPDA.step?, MultiTapeCTM.step?, toMultiTapeCTM_actions hsf,
      List.getElem?_map, Option.map_map]
    cases hget : (M.actions c)[idx]? with
    | none => rfl
    | some act =>
      have hmem : act ∈ M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols none := by
        have hm := List.mem_of_getElem? hget
        simpa [CountingAuxPDA.actions, hs, hact_eq] using hm
      have hst : act.stackOp = .stay := hstay act hmem
      simp [AuxPDA.Action.apply?, hst]

private lemma toMultiTapeCTM_runBranch {M : CountingAuxPDA k Symbol StackSym State}
    (hsf : auxPDAIsStackFree M) (c : AuxPDA.Cfg k Symbol StackSym State input) (choices : List ℕ) :
    M.runBranch c choices =
      ((auxPDAToMultiTapeCTM M).runBranch c.tapes choices).map (fun t' => ⟨t', c.stack⟩) := by
  induction choices generalizing c with
  | nil => rfl
  | cons i rest ih =>
    simp only [CountingAuxPDA.runBranch_cons, MultiTapeCTM.runBranch_cons,
      toMultiTapeCTM_step? hsf]
    cases (auxPDAToMultiTapeCTM M).step? c.tapes i with
    | none => rfl
    | some t' => exact ih ⟨t', c.stack⟩

theorem auxPDAToMultiTapeCTM_branches {M : CountingAuxPDA k Symbol StackSym State}
    (hsf : auxPDAIsStackFree M) (fuel : ℕ) (c : AuxPDA.Cfg k Symbol StackSym State input) :
    (auxPDAToMultiTapeCTM M).branches fuel c.tapes = M.branches fuel c := by
  ext choices
  simp only [CountingAuxPDA.mem_branches_iff, MultiTapeCTM.mem_branches_iff,
    toMultiTapeCTM_runBranch hsf, Option.map_eq_some_iff]
  exact ⟨fun ⟨hlen, t', ht', hh⟩ => ⟨hlen, ⟨t', c.stack⟩, ⟨t', ht', rfl⟩, hh⟩,
    fun ⟨hlen, _, ⟨t', ht', rfl⟩, hh⟩ => ⟨hlen, t', ht', hh⟩⟩

theorem auxPDAToMultiTapeCTM_haltsWithin {M : CountingAuxPDA k Symbol StackSym State}
    (hsf : auxPDAIsStackFree M) {fuel : ℕ} {c : AuxPDA.Cfg k Symbol StackSym State input}
    (h : M.HaltsWithin fuel c) : (auxPDAToMultiTapeCTM M).HaltsWithin fuel c.tapes := by
  induction h with
  | halt hh => exact .halt hh
  | @step fuel cfg hne _ _ ih =>
    have hact := toMultiTapeCTM_actions hsf cfg
    refine .step (by rw [hact]; simpa using hne) fun idx => ?_
    have hidx : idx.val < (M.actions cfg).length := by
      have hlen := congrArg List.length hact
      rw [List.length_map] at hlen
      have := idx.isLt
      omega
    have hst : (M.actions cfg)[idx.val].stackOp = .stay := by
      cases hs : cfg.tapes.state with
      | none => simp [CountingAuxPDA.actions, hs] at hne
      | some q =>
        have h1 := (hsf q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym).1
        have h2 := (hsf q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.topSym).2
        have hmem : (M.actions cfg)[idx.val] ∈
            M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols none := by
          have hm : (M.actions cfg)[idx.val] ∈ M.actions cfg := List.getElem_mem hidx
          have heq : M.actions cfg =
              M.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols none := by
            simp [CountingAuxPDA.actions, hs, h1]
          exact heq ▸ hm
        exact h2 _ hmem
    have happ : (M.actions cfg)[idx.val].apply? cfg =
        some ⟨((M.actions cfg)[idx.val].tape).apply cfg.tapes, cfg.stack⟩ := by
      simp [AuxPDA.Action.apply?, hst]
    have hget : ((auxPDAToMultiTapeCTM M).actions cfg.tapes)[idx] =
        (M.actions cfg)[idx.val].tape := by
      simp [hact]
    rw [hget]
    exact ih ⟨idx.val, hidx⟩ _ happ

theorem auxPDAToMultiTapeCTM_acceptCount {M : CountingAuxPDA k Bool StackSym State}
    (hsf : auxPDAIsStackFree M) {input : List Bool} (fuel : ℕ)
    (c : AuxPDA.Cfg k Bool StackSym State input) :
    (auxPDAToMultiTapeCTM M).acceptCount fuel c.tapes = M.acceptCount fuel c := by
  simp only [CountingAuxPDA.acceptCount, MultiTapeCTM.acceptCount,
    CountingAuxPDA.branchCount, MultiTapeCTM.branchCount,
    auxPDAToMultiTapeCTM_branches hsf, toMultiTapeCTM_runBranch hsf]
  exact congrArg Finset.card (Finset.filter_congr fun choices _ => by
    cases (auxPDAToMultiTapeCTM M).runBranch c.tapes choices <;> rfl)

theorem auxPDAToMultiTapeCTM_runsInSpace {M : CountingAuxPDA k Symbol StackSym State}
    (hsf : auxPDAIsStackFree M) {s : ℕ} (h : M.toAuxPDA.RunsInSpace input s) :
    (auxPDAToMultiTapeCTM M).toNTM.RunsInSpace input s := by
  intro p
  let liftCfg : Turing.Cfg k Symbol State input → AuxPDA.Cfg k Symbol StackSym State input :=
    fun t => ⟨t, []⟩
  have hstep : ∀ c₁ c₂, (auxPDAToMultiTapeCTM M).toNTM.Step c₁ c₂ →
      M.toAuxPDA.Step (liftCfg c₁) (liftCfg c₂) := by
    intro c₁ c₂ hs1
    cases hst : c₁.state with
    | none =>
      have : c₂ = c₁ := by simpa [MultiTapeNTM.Step, hst] using hs1
      subst this; simp [AuxPDA.Step, liftCfg, hst]
    | some q =>
      simp only [MultiTapeNTM.Step, hst, MultiTapeCTM.toNTM, auxPDAToMultiTapeCTM,
        List.mem_map] at hs1
      obtain ⟨tapeAct, ⟨act, hact, hta⟩, rfl⟩ := hs1
      have hta' : act.tape = tapeAct :=
        MultiTapeMachine.Action.emptyOracleEquiv.symm.injective hta
      have hstOp : act.stackOp = .stay := (hsf q c₁.inputSymbol c₁.workTapeSymbols none).2 act hact
      simp only [AuxPDA.Step, liftCfg, hst, CountingAuxPDA.toAuxPDA, AuxPDA.Cfg.topSym,
        List.head?_nil]
      exact ⟨act, hact, by simp [AuxPDA.Action.apply?, hstOp, hta']⟩
  let q : M.toAuxPDA.ComputationPath input :=
    ⟨p.toRunPath.map ⟨liftCfg, fun {a b} hab => hstep a b hab⟩,
      by
        change liftCfg p.toRunPath.head = M.toAuxPDA.initCfg input
        rw [p.head_eq]
        rfl⟩
  have hsp : p.space = q.space := by
    simp only [MultiTapeNTM.ComputationPath.space, MultiTapeNTM.RunPath.space,
      MultiTapeNTM.RunPath.spaceUsedByTape, MultiTapeNTM.RunPath.visitedByTapeHead,
      AuxPDA.ComputationPath.space, AuxPDA.RunPath.space,
      AuxPDA.RunPath.spaceUsedByTape, AuxPDA.RunPath.visitedByTapeHead, q, liftCfg]
    rfl
  rw [hsp]
  exact h q

end StackFreeProjection

/-! ### 3. Zero-Catalytic Projection (`CatalyticOracleTM.toMultiTapeTM`) -/

section ZeroCatProjection

/-- Forget the catalytic and oracle layers of a `CatalyticOracleTM` by fixing `catSymbol = none`
(exact simulation at `catLen = 0` for oracle-free machines). -/
@[expose] def CatalyticOracleTM.toMultiTapeTM {k : ℕ} {State : Type*}
    (M : CatalyticOracleTM k State) : MultiTapeTM k Bool State :=
  MultiTapeTM.ofTr M.q₀ fun q inp work =>
    match M.tr q inp work none with
    | .step act _ => act.base
    | .query _ _ =>
      { inputTape := 0, workTapes := fun _ => (none, 0), output := none, state := none }

private lemma catSymbol_zero_catLen {k : ℕ} {State : Type*} {input : List Bool}
    (cfg : CatalyticCfg k State input 0) : cfg.catSymbol = none := by
  dsimp only [CatalyticCfg.catSymbol_eq]
  have hlt := cfg.catPos.isLt
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

theorem CatalyticOracleTM.runFrom_toMultiTapeTM {k : ℕ} {State : Type*} {input : List Bool}
    {M : CatalyticOracleTM k State} (hfree : M.IsOracleFree)
    (cfg : CatalyticOracleCfg k State input 0) (t : ℕ) :
    (M.runFrom ∅ cfg t).base.tapes = M.toMultiTapeTM.runFrom cfg.base.tapes t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CatalyticOracleTM.runFrom_succ, MultiTapeTM.runFrom_succ]
    set c := M.runFrom ∅ cfg t
    rw [← ih]
    cases hst : c.base.tapes.state with
    | none =>
      have hM : (M.step ∅ c).base.tapes = c.base.tapes := by
        dsimp only [CatalyticOracleTM.step_eq]; simp [hst]
      have hT : M.toMultiTapeTM.step c.base.tapes = c.base.tapes :=
        (MultiTapeTM.step_iff (c := c.base.tapes) (c' := c.base.tapes)).mp
          (by simp [MultiTapeNTM.Step, hst])
      rw [hM, hT]
    | some q =>
      have hcs : c.base.catSymbol = none := catSymbol_zero_catLen c.base
      rw [MultiTapeTM.step_of_state hst]
      dsimp only [CatalyticOracleTM.step_eq]
      simp only [hst, hcs, toMultiTapeTM, MultiTapeTM.tr_ofTr]
      cases htr : M.tr q c.base.tapes.inputSymbol c.base.tapes.workTapeSymbols none with
      | step act qb => rfl
      | query n y => exact (hfree q _ _ none n y htr).elim

/-- Native 2-work-tape `MultiTapeTM` for random-access input reads, obtained by projecting
`execCatOpTM false` at `catLen = 0`. -/
@[expose] def execReadInputTM : MultiTapeTM 2 Bool ExecState :=
  (execCatOpTM false).toMultiTapeTM

/-- Exact specification of `execReadInputTM`: given `encCatOp (.readInput pos)` on tape `0` and
blank tape `1`, halts with tape `0` blank and `(input[pos]?).toList` on tape `1`, restoring
`inputPos := 1` and both work heads to `0` within work-head window
`(encCatOp (.readInput pos)).length + 4`. -/
theorem execReadInputTM_spec (input : List Bool) (pos : ℕ) (out : List Bool) :
    ∃ t ≤ (pos + 1) * (2 * (encCatOp (.readInput pos)).length + 4) + input.length + 20,
      execReadInputTM.runFrom
          (wordsCfg input (some execReadInputTM.q₀) ![encCatOp (.readInput pos), []] out) t =
        wordsCfg input none ![[], (input[pos]?).toList] out ∧
      ∀ j ≤ t, ∀ i : Fin 2,
        ((execReadInputTM.runFrom
          (wordsCfg input (some execReadInputTM.q₀)
            ![encCatOp (.readInput pos), []] out) j).workTapePos
          i).natAbs ≤ (encCatOp (.readInput pos)).length + 4 := by
  have hspec := execCatOpTM_spec (input := input) (catLen := 0) ∅ false (.readInput pos)
    (Or.inr trivial) Fin.elim0 [] out
  obtain ⟨t, ht, hconf⟩ := hspec
  refine ⟨t, by simpa [CatOp.scanPos_eq] using ht, ?_, ?_⟩
  · have hr := congrArg (fun c => c.base.tapes) hconf.reaches
    rw [CatalyticOracleTM.runFrom_toMultiTapeTM (isOracleFree_execCatOpTM_false)] at hr
    exact hr
  · intro j hj i
    have hcj := hconf.confined j hj i
    rwa [CatalyticOracleTM.runFrom_toMultiTapeTM (isOracleFree_execCatOpTM_false)] at hcj

end ZeroCatProjection

end Papers.arxiv_2512_09374
