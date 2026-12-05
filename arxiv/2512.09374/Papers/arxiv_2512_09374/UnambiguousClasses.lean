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

public import Papers.arxiv_2512_09374.UnambiguousClassesCore
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Foundations.Data.Fin.Embedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Segment Framework and Stack-Nondeterministic Compiler

Defines the deterministic segment lifting framework (`DetSeg`) and high-level `StackNondetQM`
compiler into native `CountingAuxPDA` and `MultiTapeCTM` machines.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 4. Deterministic Segment & Sub-TM Embedding Framework on `CountingAuxPDA` -/

section DetSegFramework

variable {K : ℕ} {State : Type*}

/-- A deterministic `t`-step segment inside a `CountingAuxPDA`: every intermediate configuration
`seq j` (`j < t`) has a singleton transition list whose unique action applies without stack
underflow to `seq (j + 1)`, and every visited configuration keeps all work-tape heads in
`[-R, R]`. -/
def DetSeg (P : CountingAuxPDA K Bool Bool State) {input : List Bool}
    (c0 c1 : AuxPDA.Cfg K Bool Bool State input) (t R : ℕ) : Prop :=
  ∃ seq : ℕ → AuxPDA.Cfg K Bool Bool State input,
    seq 0 = c0 ∧ seq t = c1 ∧
    (∀ j < t, ∃ act, P.actions (seq j) = [act] ∧ act.apply? (seq j) = some (seq (j + 1))) ∧
    (∀ j ≤ t, ∀ i : Fin K, ((seq j).tapes.workTapePos i).natAbs ≤ R)

namespace DetSeg

theorem end_confined {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    {c0 c1 : AuxPDA.Cfg K Bool Bool State input} {t R : ℕ}
    (h : DetSeg P c0 c1 t R) : ∀ i : Fin K, (c1.tapes.workTapePos i).natAbs ≤ R := by
  obtain ⟨seq, -, ht, -, hconf⟩ := h
  exact ht ▸ hconf t le_rfl

theorem mono {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    {c0 c1 : AuxPDA.Cfg K Bool Bool State input} {t R R' : ℕ}
    (h : DetSeg P c0 c1 t R) (hR : R ≤ R') : DetSeg P c0 c1 t R' := by
  obtain ⟨seq, h0, ht, hstep, hconf⟩ := h
  exact ⟨seq, h0, ht, hstep, fun j hj i => (hconf j hj i).trans hR⟩

theorem refl {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    (c : AuxPDA.Cfg K Bool Bool State input) {R : ℕ}
    (hc : ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ R) : DetSeg P c c 0 R :=
  ⟨fun _ => c, rfl, rfl, fun _ hj => by omega, fun _ _ i => hc i⟩

theorem single {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    {c0 c1 : AuxPDA.Cfg K Bool Bool State input} {R : ℕ} {act : AuxPDA.Action K Bool Bool State}
    (hact : P.actions c0 = [act]) (happ : act.apply? c0 = some c1)
    (h0 : ∀ i : Fin K, (c0.tapes.workTapePos i).natAbs ≤ R)
    (h1 : ∀ i : Fin K, (c1.tapes.workTapePos i).natAbs ≤ R) : DetSeg P c0 c1 1 R :=
  ⟨fun j => if j = 0 then c0 else c1, rfl, rfl,
    fun j hj => by
      obtain rfl : j = 0 := by omega
      exact ⟨act, hact, happ⟩,
    fun j hj i => by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl <;> simp [h0, h1]⟩

theorem trans {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    {c0 c1 c2 : AuxPDA.Cfg K Bool Bool State input} {t1 t2 R : ℕ}
    (h1 : DetSeg P c0 c1 t1 R) (h2 : DetSeg P c1 c2 t2 R) : DetSeg P c0 c2 (t1 + t2) R := by
  obtain ⟨seq1, h10, h1t, h1step, h1conf⟩ := h1
  obtain ⟨seq2, h20, h2t, h2step, h2conf⟩ := h2
  refine ⟨fun j => if j ≤ t1 then seq1 j else seq2 (j - t1), ?_, ?_, ?_, ?_⟩
  · simp [h10]
  · by_cases ht2 : t2 = 0
    · subst ht2; simp [h1t, ← h20, h2t]
    · have : ¬ (t1 + t2 ≤ t1) := by omega
      simp [this, h2t]
  · intro j hj
    by_cases hlt : j < t1
    · have hle1 : j ≤ t1 := hlt.le
      have hle2 : j + 1 ≤ t1 := hlt
      simp only [hle1, hle2, ↓reduceIte]
      exact h1step j hlt
    · have hgt : ¬ (j + 1 ≤ t1) := by omega
      have hsub : j + 1 - t1 = (j - t1) + 1 := by omega
      have hcur : (if j ≤ t1 then seq1 j else seq2 (j - t1)) = seq2 (j - t1) := by
        split_ifs with hle
        · have heq : j = t1 := by omega
          subst heq; simp [h1t, h20]
        · rfl
      dsimp only
      rw [hcur]
      simp only [hgt, ↓reduceIte, hsub]
      exact h2step (j - t1) (by omega)
  · intro j hj i
    dsimp only
    split_ifs with hle
    · exact h1conf j hle i
    · exact h2conf (j - t1) (by omega) i

theorem prepend_haltsWithin {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    {c0 c1 : AuxPDA.Cfg K Bool Bool State input} {t R fuel : ℕ}
    (h : DetSeg P c0 c1 t R) (hf : P.HaltsWithin fuel c1) :
    P.HaltsWithin (t + fuel) c0 := by
  obtain ⟨seq, h0, ht, hstep, -⟩ := h
  have haux : ∀ m ≤ t, P.HaltsWithin (m + fuel) (seq (t - m)) := by
    intro m hm
    induction m with
    | zero => simpa [ht] using hf
    | succ m ih =>
      obtain ⟨act, hact, happ⟩ := hstep (t - (m + 1)) (by omega)
      have hnext_idx : t - (m + 1) + 1 = t - m := by omega
      rw [hnext_idx] at happ
      rw [show m + 1 + fuel = (m + fuel) + 1 by omega]
      have hlen1 : (P.actions (seq (t - (m + 1)))).length = 1 := by rw [hact]; rfl
      refine .step (by rw [hact]; simp) (fun idx => ?_) (fun idx nc hnc => ?_)
      · have hi0 : idx.val = 0 := by have := idx.isLt; omega
        simp [hact, hi0, happ]
      · have hi0 : idx.val = 0 := by have := idx.isLt; omega
        simp only [hact, hi0, List.getElem_cons_zero] at hnc
        rw [happ, Option.some.injEq] at hnc
        exact hnc ▸ ih (by omega)
  simpa [h0] using haux t le_rfl

theorem prepend_acceptCount {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    {c0 c1 : AuxPDA.Cfg K Bool Bool State input} {t R fuel : ℕ}
    (h : DetSeg P c0 c1 t R) :
    P.acceptCount (t + fuel) c0 = P.acceptCount fuel c1 := by
  obtain ⟨seq, h0, ht, hstep, -⟩ := h
  have haux : ∀ m ≤ t, P.acceptCount (m + fuel) (seq (t - m)) = P.acceptCount fuel c1 := by
    intro m hm
    induction m with
    | zero => simp [ht]
    | succ m ih =>
      obtain ⟨act, hact, happ⟩ := hstep (t - (m + 1)) (by omega)
      have hnext_idx : t - (m + 1) + 1 = t - m := by omega
      rw [hnext_idx] at happ
      have hrun : ∃ q, (seq (t - (m + 1))).tapes.state = some q := by
        cases hs : (seq (t - (m + 1))).tapes.state with
        | none =>
          have := P.actions_of_halted (cfg := seq (t - (m + 1))) hs
          rw [hact] at this; simp at this
        | some q => exact ⟨q, rfl⟩
      obtain ⟨q, hq⟩ := hrun
      rw [show m + 1 + fuel = (m + fuel) + 1 by omega]
      unfold CountingAuxPDA.acceptCount
      rw [P.branchCount_succ (· == [true]) _ _ q hq]
      have hlen : (P.actions (seq (t - (m + 1)))).length = 1 := by rw [hact]; rfl
      have hsing : (Finset.univ : Finset (Fin (P.actions (seq (t - (m + 1)))).length)) =
          {⟨0, by omega⟩} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; omega
      rw [hsing, Finset.sum_singleton]
      simp only [hact, List.getElem_cons_zero, happ]
      exact ih (by omega)
  simpa [h0] using haux t le_rfl

theorem prepend_confined {P : CountingAuxPDA K Bool Bool State} {input : List Bool}
    {c0 c1 : AuxPDA.Cfg K Bool Bool State input} {t R : ℕ}
    (h : DetSeg P c0 c1 t R)
    (hc1 : ∀ p : P.toAuxPDA.RunPath input, p.head = c1 →
      ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ R) :
    ∀ p : P.toAuxPDA.RunPath input, p.head = c0 →
      ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ R := by
  obtain ⟨seq, h0, ht, hstep, hconf⟩ := h
  have haux : ∀ m ≤ t, ∀ p : P.toAuxPDA.RunPath input, p.head = seq (t - m) →
      ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ R := by
    intro m hm
    induction m with
    | zero =>
      intro p hp
      rw [Nat.sub_zero, ht] at hp
      exact hc1 p hp
    | succ m ih =>
      intro p hp c hc i
      obtain ⟨idx, rfl⟩ := hc
      by_cases hi0 : idx.val = 0
      · have hhead : p idx = p.head := congrArg p (Fin.ext hi0)
        rw [hhead, hp]
        exact hconf (t - (m + 1)) (by omega) i
      · have hpos : 0 < p.length := by omega
        obtain ⟨act, hact, happ⟩ := hstep (t - (m + 1)) (by omega)
        have hnext_idx : t - (m + 1) + 1 = t - m := by omega
        rw [hnext_idx] at happ
        have hstep0 : P.toAuxPDA.Step (seq (t - (m + 1))) (p ⟨1, by omega⟩) := by
          have hs0 : P.toAuxPDA.Step p.head (p ⟨1, by omega⟩) := p.step ⟨0, hpos⟩
          rwa [hp] at hs0
        have hlive : ¬ (seq (t - (m + 1))).Halted := by
          intro hh; have := P.actions_of_halted hh; rw [hact] at this; simp at this
        obtain ⟨j, hj⟩ := (P.step_toAuxPDA_iff hlive).mp hstep0
        obtain ⟨hjlt, hjapp⟩ := (P.step?_eq_some_iff _ _ _).mp hj
        have hj0 : j = 0 := by rw [hact] at hjlt; simp at hjlt; omega
        subst hj0
        simp only [hact, List.getElem_cons_zero] at hjapp
        rw [happ, Option.some.injEq] at hjapp
        have hdrop := ih (by omega) (p.drop ⟨1, by omega⟩) (by simpa using hjapp.symm)
        have hmem : p idx ∈ p.drop ⟨1, by omega⟩ :=
          ⟨⟨idx.val - 1, by simp only [RelSeries.drop_length]; omega⟩,
            congrArg p (Fin.ext (by dsimp only; omega))⟩
        exact hdrop (p idx) hmem i
  intro p hp
  exact haux t le_rfl p (by simpa [h0] using hp)

end DetSeg

/-- Universal lifting theorem for embedding any deterministic `MultiTapeTM` into a `CountingAuxPDA`
with state constructor `embed` and continuation state `exitQ`. -/
theorem detSeg_of_subTM {S : Type*} {input : List Bool}
    (P : CountingAuxPDA K Bool Bool State) (tm : MultiTapeTM K Bool S)
    (embed : S → State) (exitQ : State)
    (htr : ∀ q inp work top, P.tr (embed q) inp work top =
      let a := tm.tr q inp work
      [{ tape := { a with state := some (a.state.elim exitQ embed) }, stackOp := .stay }])
    {c0 c1 : Turing.Cfg K Bool S input} {q0 : S} {t R : ℕ}
    (hq0 : c0.state = some q0) (hc1 : c1.state = none)
    (hrun : tm.runFrom c0 t = c1)
    (hconf : ∀ j ≤ t, ∀ i : Fin K, ((tm.runFrom c0 j).workTapePos i).natAbs ≤ R)
    (stk : List Bool) :
    ∃ t' ≤ t, DetSeg P
      ⟨c0.mapState (Option.map embed), stk⟩
      ⟨c1.mapState (fun _ => some exitQ), stk⟩ t' R := by
  classical
  have hex : ∃ j, (tm.runFrom c0 j).state = none := ⟨t, hrun ▸ hc1⟩
  let t0 := Nat.find hex
  have ht0_halt : (tm.runFrom c0 t0).state = none := Nat.find_spec hex
  have ht0_le : t0 ≤ t := Nat.find_min' hex (hrun ▸ hc1)
  have ht0_pos : 0 < t0 := by
    by_contra h0
    have hz : t0 = 0 := by omega
    rw [hz] at ht0_halt
    dsimp [MultiTapeTM.runFrom] at ht0_halt
    rw [hq0] at ht0_halt; cases ht0_halt
  have ht0_eq : tm.runFrom c0 t0 = c1 := by
    rw [← hrun]
    exact (MultiTapeTM.runFrom_eq_of_halt tm c0 ht0_le ht0_halt).symm
  refine ⟨t0, ht0_le, ?_⟩
  let seqCfg : ℕ → AuxPDA.Cfg K Bool Bool State input := fun j =>
    let cj := tm.runFrom c0 j
    if j < t0 then ⟨cj.mapState (Option.map embed), stk⟩
    else ⟨cj.mapState (fun _ => some exitQ), stk⟩
  refine ⟨seqCfg, ?_, ?_, ?_, ?_⟩
  · simp [seqCfg, ht0_pos, MultiTapeTM.runFrom]
  · simp [seqCfg, ht0_eq]
  · intro j hj
    have hj_run : (tm.runFrom c0 j).state ≠ none := Nat.find_min hex hj
    cases hstj : (tm.runFrom c0 j).state with
    | none => exact (hj_run hstj).elim
    | some qj =>
      let cj := tm.runFrom c0 j
      let a := tm.tr qj cj.inputSymbol cj.workTapeSymbols
      let act : AuxPDA.Action K Bool Bool State :=
        { tape := { a with state := some (a.state.elim exitQ embed) }, stackOp := .stay }
      refine ⟨act, ?_, ?_⟩
      · have hseqj : seqCfg j = ⟨cj.mapState (Option.map embed), stk⟩ := by simp [seqCfg, hj, cj]
        rw [hseqj]
        have hst_map : (cj.mapState (Option.map embed)).state = some (embed qj) := by
          simp [Cfg.mapState, cj, hstj]
        simp only [CountingAuxPDA.actions, hst_map]
        exact htr qj cj.inputSymbol cj.workTapeSymbols stk.head?
      · have hseqj : seqCfg j = ⟨cj.mapState (Option.map embed), stk⟩ := by simp [seqCfg, hj, cj]
        have hstep_eq : tm.runFrom c0 (j + 1) = a.apply cj := by
          rw [MultiTapeTM.runFrom_succ]
          exact MultiTapeTM.step_of_state hstj
        have hnext_st : (if j + 1 < t0 then
            (a.apply cj).mapState (Option.map embed)
            else (a.apply cj).mapState (fun _ => some exitQ)) =
            act.tape.apply (cj.mapState (Option.map embed)) := by
          split_ifs with hlt1
          · have hne1 : (tm.runFrom c0 (j + 1)).state ≠ none := Nat.find_min hex hlt1
            rw [hstep_eq] at hne1
            cases ha : a.state with
            | none => simp [Action.apply, ha] at hne1
            | some qn =>
              ext <;> simp [Action.apply, Cfg.mapState, act, ha]
          · have heq1 : j + 1 = t0 := by omega
            have hh1 : (a.apply cj).state = none := by rw [← hstep_eq, heq1]; exact ht0_halt
            have ha : a.state = none := by simpa [Action.apply] using hh1
            ext <;> simp [Action.apply, Cfg.mapState, act, ha]
        rw [hseqj]
        simp only [AuxPDA.Action.apply?, act, AuxPDA.StackOp.apply?_stay, Option.map_some,
          Option.some.injEq, seqCfg, hstep_eq]
        split_ifs with hlt1
        · simp only [hlt1, ↓reduceIte] at hnext_st
          exact AuxPDA.Cfg.ext hnext_st.symm rfl
        · simp only [hlt1, ↓reduceIte] at hnext_st
          exact AuxPDA.Cfg.ext hnext_st.symm rfl
  · intro j hj i
    have hcj := hconf j (hj.trans ht0_le) i
    dsimp only [seqCfg]
    split_ifs <;> exact hcj

/-- Converting a `TransformsTapes` specification of a `MultiTapeTM` directly into `DetSeg` via
`detSeg_of_subTM`. -/
theorem detSeg_of_transformsTapes {S : Type*} {input : List Bool}
    (P : CountingAuxPDA K Bool Bool State) (tm : MultiTapeTM K Bool S)
    (embed : S → State) (exitQ : State)
    (htr : ∀ q inp work top, P.tr (embed q) inp work top =
      let a := tm.tr q inp work
      [{ tape := { a with state := some (a.state.elim exitQ embed) }, stackOp := .stay }])
    {Pr : List Bool → (Fin K → List Bool) → Prop}
    {Q : List Bool → (Fin K → List Bool) → (Fin K → List Bool) → List Bool → Prop}
    {t s : ℕ} (h : TransformsTapes tm Pr Q t s)
    (ws : Fin K → List Bool) (out : List Bool) (hPr : Pr input ws) (stk : List Bool) :
    ∃ ws' emitted, Q input ws ws' emitted ∧ ∃ t' ≤ t,
      DetSeg P
        ⟨wordsCfg input (some (embed tm.q₀)) ws out, stk⟩
        ⟨wordsCfg input (some exitQ) ws' (out ++ emitted), stk⟩ t' s := by
  obtain ⟨ws', emitted, hQ, steps, hsteps, hconf⟩ :=
    catConfined_of_transformsTapes h ∅ input ws out hPr Fin.elim0 0 []
  have hrun : tm.runFrom (wordsCfg input (some tm.q₀) ws out) steps =
      wordsCfg input none ws' (out ++ emitted) := by
    have := congrArg (fun c => c.base.tapes) hconf.reaches
    simpa [runFrom_liftMultiTapeTM] using this
  have hcb : ∀ j ≤ steps, ∀ i : Fin K,
      ((tm.runFrom (wordsCfg input (some tm.q₀) ws out) j).workTapePos i).natAbs ≤ s := by
    intro j hj i
    have := hconf.confined j hj i
    simpa [runFrom_liftMultiTapeTM] using this
  obtain ⟨t', ht', hseg⟩ := detSeg_of_subTM P tm embed exitQ htr rfl rfl hrun hcb stk
  refine ⟨ws', emitted, hQ, t', ht'.trans hsteps, ?_⟩
  simpa [Cfg.mapState, wordsCfg] using hseg

/-- Uniform head confinement on all `RunPath`s from `M.initCfg input` implies `RunsInSpace`. -/
theorem runsInSpace_of_confined {M : AuxPDA K Bool Bool State} {input : List Bool} {R : ℕ}
    (h : ∀ p : M.RunPath input, p.head = M.initCfg input →
      ∀ c ∈ p, ∀ i : Fin K, (c.tapes.workTapePos i).natAbs ≤ R) :
    M.RunsInSpace input (K * (2 * R + 1)) := by
  intro p
  have hsub : ∀ i : Fin K,
      AuxPDA.RunPath.visitedByTapeHead p.toRunPath i ⊆ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    intro i z hz
    obtain ⟨c, hc, rfl⟩ := (AuxPDA.RunPath.mem_visitedByTapeHead p.toRunPath).mp hz
    have hb := h p.toRunPath p.head_eq c hc i
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : ∀ i : Fin K, AuxPDA.RunPath.spaceUsedByTape p.toRunPath i ≤ 2 * R + 1 := by
    intro i
    calc (AuxPDA.RunPath.visitedByTapeHead p.toRunPath i).card
        ≤ (Finset.Icc (-(R : ℤ)) (R : ℤ)).card := Finset.card_le_card (hsub i)
      _ = 2 * R + 1 := by rw [Int.card_Icc]; omega
  calc p.space = ∑ i : Fin K, AuxPDA.RunPath.spaceUsedByTape p.toRunPath i := rfl
    _ ≤ ∑ _i : Fin K, (2 * R + 1) := Finset.sum_le_sum fun i _ => hcard i
    _ = K * (2 * R + 1) := by simp

end DetSegFramework

/-! ### 5. High-Level Stack Nondeterministic Query Machine (`StackNondetQM`) -/

section StackNondetDefs

/-- Primitive operations of a high-level nondeterministic stack query machine. -/
inductive StackAct where
  /-- Do nothing; reply is `none`. -/
  | nop
  /-- Emit `[true]` and halt immediately (accepting branch). -/
  | emitAccept
  /-- Emit `[false]` and halt immediately (rejecting branch). -/
  | emitReject
  /-- Nondeterministic binary branch: branch `0` receives `some false`, branch `1` receives
  `some true`. -/
  | branch
  /-- Random-access input read at `pos`; reply is `input[pos]?`. -/
  | readInput (pos : ℕ)
  /-- Pop the top bit of the stack (`some b` if nonempty, `none` if empty without underflow). -/
  | pop
  /-- Push `b` onto the stack; reply is `none`. -/
  | push (b : Bool)
  deriving DecidableEq

/-- Prefix-free binary encoding of `StackAct`, deliberately matching `encCatOp (.readInput pos)`
for `.readInput pos` so `execReadInputTM` executes it directly. -/
@[expose] def encStackAct : StackAct ↪ List Bool where
  toFun
    | .nop => [false, false, false]
    | .emitAccept => [false, false, true]
    | .emitReject => [false, true, false]
    | .branch => [false, true, true]
    | .readInput pos => [true, false, false] ++ encNat pos
    | .pop => [true, false, true]
    | .push b => [true, true, b]
  inj' a b h := by
    cases a <;> cases b <;> simp only [List.cons_append, List.nil_append, List.cons.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, true_and, and_true] at h
    all_goals first
      | rfl
      | (subst h; rfl)
      | (exact congrArg _ (encNat.injective h))

@[simp]
theorem encStackAct_readInput (pos : ℕ) :
    encStackAct (.readInput pos) = encCatOp (.readInput pos) := rfl

namespace ComputableInO

variable {α : Type} {encIn : α ↪ List Bool} {T S : α → ℕ}

theorem stackAct_const (a : StackAct) :
    ComputableInO (fun _ : α => a) encIn encStackAct
      (fun x => (encIn x).length) (fun _ => 0) :=
  ComputableInO.constZero a

theorem stackAct_push {b : α → Bool} (hb : ComputableInO b encIn encBool T S) :
    ComputableInO (fun x => StackAct.push (b x)) encIn encStackAct
      (fun x => (encIn x).length + T x) S := by
  have h := ComputableInO.append (encMid := encBits) (enc₂ := encBool) (encOut := encStackAct)
    (f₁ := fun _ : α => [true, true]) (f₂ := b) (g := fun x => StackAct.push (b x))
    (ComputableInO.constZero [true, true]) hb (fun _ => rfl)
  simpa using h

theorem stackAct_readInput {pos : α → ℕ} (hpos : ComputableInO pos encIn encNat T S) :
    ComputableInO (fun x => StackAct.readInput (pos x)) encIn encStackAct
      (fun x => (encIn x).length + T x) S := by
  have h := ComputableInO.append (encMid := encBits) (enc₂ := encNat) (encOut := encStackAct)
    (f₁ := fun _ : α => [true, false, false]) (f₂ := pos)
    (g := fun x => StackAct.readInput (pos x))
    (ComputableInO.constZero [true, false, false]) hpos (fun _ => rfl)
  simpa using h

end ComputableInO

/-- A high-level nondeterministic (and optionally stack-equipped) query machine over state type `σ`.
Every step issues `action s : StackAct` and, unless halting via `.emitAccept`/`.emitReject`, moves
to `next (s, reply)`. -/
structure StackNondetQM (σ : Type*) where
  /-- Initial abstract state. -/
  init : σ
  /-- Action requested in state `s`. -/
  action : σ → StackAct
  /-- Transition function given current state and 1-bit `Option Bool` reply. -/
  next : σ × Option Bool → σ

namespace StackNondetQM

/-- Exact accepting-branch count of `M` on `input` from `(s, stk)` within `fuel` abstract steps. -/
@[expose] def acceptCount {σ : Type*} (M : StackNondetQM σ) (input : List Bool) :
    ℕ → σ → List Bool → ℕ
  | 0, _, _ => 0
  | fuel + 1, s, stk =>
    match M.action s with
    | .nop => M.acceptCount input fuel (M.next (s, none)) stk
    | .emitAccept => 1
    | .emitReject => 0
    | .branch =>
      M.acceptCount input fuel (M.next (s, some false)) stk +
      M.acceptCount input fuel (M.next (s, some true)) stk
    | .readInput pos => M.acceptCount input fuel (M.next (s, input[pos]?)) stk
    | .push b => M.acceptCount input fuel (M.next (s, none)) (b :: stk)
    | .pop =>
      match stk with
      | [] => M.acceptCount input fuel (M.next (s, none)) []
      | b :: rest => M.acceptCount input fuel (M.next (s, some b)) rest

/-- Certified all-branches execution bound on `M` from `(s, stk)` within `fuel` abstract steps,
state encoding length `≤ Smax`, input read indices `≤ PosMax`, and stack usage permitted only
when `useStack = true`. -/
inductive BoundedExec {σ : Type*} (M : StackNondetQM σ) (encS : σ ↪ List Bool) (input : List Bool)
    (Smax PosMax : ℕ) (useStack : Bool) : ℕ → σ → List Bool → Prop
  | emitAccept {fuel s stk} (hs : (encS s).length ≤ Smax) (hact : M.action s = .emitAccept) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s stk
  | emitReject {fuel s stk} (hs : (encS s).length ≤ Smax) (hact : M.action s = .emitReject) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s stk
  | nop {fuel s stk} (hs : (encS s).length ≤ Smax) (hact : M.action s = .nop)
      (hnext : BoundedExec M encS input Smax PosMax useStack fuel (M.next (s, none)) stk) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s stk
  | branch {fuel s stk} (hs : (encS s).length ≤ Smax) (hact : M.action s = .branch)
      (hF : BoundedExec M encS input Smax PosMax useStack fuel (M.next (s, some false)) stk)
      (hT : BoundedExec M encS input Smax PosMax useStack fuel (M.next (s, some true)) stk) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s stk
  | readInput {fuel s stk pos} (hs : (encS s).length ≤ Smax) (hact : M.action s = .readInput pos)
      (hpos : pos ≤ PosMax)
      (hnext : BoundedExec M encS input Smax PosMax useStack fuel (M.next (s, input[pos]?)) stk) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s stk
  | push {fuel s stk b} (hs : (encS s).length ≤ Smax) (hact : M.action s = .push b)
      (huse : useStack = true)
      (hnext : BoundedExec M encS input Smax PosMax useStack fuel (M.next (s, none)) (b :: stk)) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s stk
  | popNil {fuel s} (hs : (encS s).length ≤ Smax) (hact : M.action s = .pop)
      (huse : useStack = true)
      (hnext : BoundedExec M encS input Smax PosMax useStack fuel (M.next (s, none)) []) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s []
  | popCons {fuel s b rest} (hs : (encS s).length ≤ Smax) (hact : M.action s = .pop)
      (huse : useStack = true)
      (hnext : BoundedExec M encS input Smax PosMax useStack fuel (M.next (s, some b)) rest) :
      BoundedExec M encS input Smax PosMax useStack (fuel + 1) s (b :: rest)

theorem BoundedExec.mono_fuel {σ : Type*} {M : StackNondetQM σ} {encS : σ ↪ List Bool}
    {input : List Bool} {Smax PosMax : ℕ} {useStack : Bool} {fuel fuel' : ℕ}
    {s : σ} {stk : List Bool}
    (h : M.BoundedExec encS input Smax PosMax useStack fuel s stk) (hle : fuel ≤ fuel') :
    M.BoundedExec encS input Smax PosMax useStack fuel' s stk := by
  induction h generalizing fuel' with
  | emitAccept hs ha =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .emitAccept hs ha
  | emitReject hs ha =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .emitReject hs ha
  | nop hs ha _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .nop hs ha (ih (by omega))
  | branch hs ha _ _ ihF ihT =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .branch hs ha (ihF (by omega)) (ihT (by omega))
  | readInput hs ha hp _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .readInput hs ha hp (ih (by omega))
  | push hs ha hu _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .push hs ha hu (ih (by omega))
  | popNil hs ha hu _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .popNil hs ha hu (ih (by omega))
  | popCons hs ha hu _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    exact .popCons hs ha hu (ih (by omega))

theorem BoundedExec.acceptCount_eq_of_le {σ : Type*} {M : StackNondetQM σ} {encS : σ ↪ List Bool}
    {input : List Bool} {Smax PosMax : ℕ} {useStack : Bool} {fuel fuel' : ℕ}
    {s : σ} {stk : List Bool}
    (h : M.BoundedExec encS input Smax PosMax useStack fuel s stk) (hle : fuel ≤ fuel') :
    M.acceptCount input fuel' s stk = M.acceptCount input fuel s stk := by
  induction h generalizing fuel' with
  | emitAccept _ ha =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    simp [acceptCount, ha]
  | emitReject _ ha =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    simp [acceptCount, ha]
  | nop _ ha _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    simp only [acceptCount, ha]; exact ih (by omega)
  | branch _ ha _ _ ihF ihT =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    have hF := ihF (by omega : _ ≤ k)
    have hT := ihT (by omega : _ ≤ k)
    simp only [acceptCount, ha, hF, hT]
  | readInput _ ha _ _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    simp only [acceptCount, ha]; exact ih (by omega)
  | push _ ha _ _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    simp only [acceptCount, ha]; exact ih (by omega)
  | popNil _ ha _ _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    simp only [acceptCount, ha]; exact ih (by omega)
  | popCons _ ha _ _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k, fuel' = k + 1 := ⟨fuel' - 1, by omega⟩
    simp only [acceptCount, ha]; exact ih (by omega)

end StackNondetQM

end StackNondetDefs

/-! ### 6. Native Hardware Compiler for `StackNondetQM` -/

section CompilerCore

/-- Control states of the compiled `CountingAuxPDA` for a `StackNondetQM`. -/
inductive CompState (SI SA S0 SF ST SClV SCp SClN : Type*) where
  | init (q : SI)
  | act (q : SA)
  | disp0
  | disp1 (b0 : Bool)
  | disp2 (b0 b1 : Bool)
  | rewRead1
  | erase1 (tag : Fin 5)
  | erase0 (tag : Fin 5)
  | readIn (q : ExecState)
  | readReply
  | branchFork
  | doPush (b : Bool)
  | doPop
  | next0 (q : S0)
  | nextF (q : SF)
  | nextT (q : ST)
  | clearV (q : SClV)
  | copyNV (q : SCp)
  | clearN (q : SClN)

theorem finite_compState {SI SA S0 SF ST SClV SCp SClN : Type*}
    [Finite SI] [Finite SA] [Finite S0] [Finite SF] [Finite ST]
    [Finite SClV] [Finite SCp] [Finite SClN] :
    Finite (CompState SI SA S0 SF ST SClV SCp SClN) := by
  let g : CompState SI SA S0 SF ST SClV SCp SClN →
      ((((SI ⊕ SA) ⊕ (S0 ⊕ SF)) ⊕ ((ST ⊕ SClV) ⊕ (SCp ⊕ SClN))) ⊕
        ((ExecState ⊕ Bool) ⊕ ((Bool × Bool) ⊕ (Fin 5 ⊕ Fin 5 ⊕ Fin 7)))) := fun
    | .init q => .inl (.inl (.inl (.inl q)))
    | .act q => .inl (.inl (.inl (.inr q)))
    | .next0 q => .inl (.inl (.inr (.inl q)))
    | .nextF q => .inl (.inl (.inr (.inr q)))
    | .nextT q => .inl (.inr (.inl (.inl q)))
    | .clearV q => .inl (.inr (.inl (.inr q)))
    | .copyNV q => .inl (.inr (.inr (.inl q)))
    | .clearN q => .inl (.inr (.inr (.inr q)))
    | .readIn q => .inr (.inl (.inl q))
    | .disp1 b0 => .inr (.inl (.inr b0))
    | .disp2 b0 b1 => .inr (.inr (.inl (b0, b1)))
    | .erase1 tag => .inr (.inr (.inr (.inl tag)))
    | .erase0 tag => .inr (.inr (.inr (.inr (.inl tag))))
    | .disp0 => .inr (.inr (.inr (.inr (.inr 0))))
    | .rewRead1 => .inr (.inr (.inr (.inr (.inr 1))))
    | .readReply => .inr (.inr (.inr (.inr (.inr 2))))
    | .branchFork => .inr (.inr (.inr (.inr (.inr 3))))
    | .doPush false => .inr (.inr (.inr (.inr (.inr 4))))
    | .doPush true => .inr (.inr (.inr (.inr (.inr 5))))
    | .doPop => .inr (.inr (.inr (.inr (.inr 6))))
  let gInv : ((((SI ⊕ SA) ⊕ (S0 ⊕ SF)) ⊕ ((ST ⊕ SClV) ⊕ (SCp ⊕ SClN))) ⊕
        ((ExecState ⊕ Bool) ⊕ ((Bool × Bool) ⊕ (Fin 5 ⊕ Fin 5 ⊕ Fin 7)))) →
      CompState SI SA S0 SF ST SClV SCp SClN := fun
    | .inl (.inl (.inl (.inl q))) => .init q
    | .inl (.inl (.inl (.inr q))) => .act q
    | .inl (.inl (.inr (.inl q))) => .next0 q
    | .inl (.inl (.inr (.inr q))) => .nextF q
    | .inl (.inr (.inl (.inl q))) => .nextT q
    | .inl (.inr (.inl (.inr q))) => .clearV q
    | .inl (.inr (.inr (.inl q))) => .copyNV q
    | .inl (.inr (.inr (.inr q))) => .clearN q
    | .inr (.inl (.inl q)) => .readIn q
    | .inr (.inl (.inr b0)) => .disp1 b0
    | .inr (.inr (.inl (b0, b1))) => .disp2 b0 b1
    | .inr (.inr (.inr (.inl tag))) => .erase1 tag
    | .inr (.inr (.inr (.inr (.inl tag)))) => .erase0 tag
    | .inr (.inr (.inr (.inr (.inr ⟨0, _⟩)))) => .disp0
    | .inr (.inr (.inr (.inr (.inr ⟨1, _⟩)))) => .rewRead1
    | .inr (.inr (.inr (.inr (.inr ⟨2, _⟩)))) => .readReply
    | .inr (.inr (.inr (.inr (.inr ⟨3, _⟩)))) => .branchFork
    | .inr (.inr (.inr (.inr (.inr ⟨4, _⟩)))) => .doPush false
    | .inr (.inr (.inr (.inr (.inr ⟨5, _⟩)))) => .doPush true
    | .inr (.inr (.inr (.inr (.inr ⟨6, _⟩)))) => .doPop
  refine Finite.of_injective g (Function.LeftInverse.injective (g := gInv) fun x => ?_)
  cases x with
  | doPush b => cases b <;> rfl
  | _ => rfl

/-- Helper: build a single `AuxPDA.Action` that optionally edits/moves one work tape `t`, leaves
all other tapes stationary, emits `out`, changes state to `st'`, and applies `sop`. -/
@[expose] def mkAct1 {K : ℕ} {St : Type*} (t : Fin K) (op : Option (Option Bool) × SignType)
    (out : Option Bool) (st' : Option St) (sop : AuxPDA.StackOp Bool) :
    AuxPDA.Action K Bool Bool St :=
  { tape :=
      { inputTape := 0
        workTapes := fun i => if i = t then op else (none, 0)
        output := out
        state := st' }
    stackOp := sop }

/-- Helper: build a pure control/stack transition leaving all tapes untouched. -/
@[expose] def mkCtrl {K : ℕ} {St : Type*} (out : Option Bool) (st' : Option St)
    (sop : AuxPDA.StackOp Bool) : AuxPDA.Action K Bool Bool St :=
  { tape :=
      { inputTape := 0
        workTapes := fun _ => (none, 0)
        output := out
        state := st' }
    stackOp := sop }

/-- Lift a deterministic `MultiTapeTM` action into a singleton `CountingAuxPDA` transition list. -/
@[expose] def liftSubAct {K : ℕ} {S St : Type*} (embed : S → St) (exitQ : St)
    (a : Turing.Action K Bool S) : List (AuxPDA.Action K Bool Bool St) :=
  [{ tape := { a with state := some (a.state.elim exitQ embed) }, stackOp := .stay }]

/-- Build the compiled `CountingAuxPDA` from its deterministic sub-machines. -/
@[expose] noncomputable def buildCompiledAuxPDA {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (useStack : Bool) (OP R : Fin K)
    (mInit : MultiTapeTM K Bool SI) (mAct : MultiTapeTM K Bool SA)
    (mRead : MultiTapeTM K Bool ExecState)
    (mNext0 : MultiTapeTM K Bool S0) (mNextF : MultiTapeTM K Bool SF)
    (mNextT : MultiTapeTM K Bool ST)
    (mClearV : MultiTapeTM K Bool SClV) (mCopy : MultiTapeTM K Bool SCp)
    (mClearN : MultiTapeTM K Bool SClN) :
    CountingAuxPDA K Bool Bool (CompState SI SA S0 SF ST SClV SCp SClN) where
  q₀ := .init mInit.q₀
  tr q inp work top :=
    match q with
    | .init s => liftSubAct .init (.act mAct.q₀) (mInit.tr s inp work)
    | .act s => liftSubAct .act .disp0 (mAct.tr s inp work)
    | .disp0 =>
      [mkAct1 OP (none, 1) none (some (.disp1 ((work OP).getD false))) .stay]
    | .disp1 b0 =>
      [mkAct1 OP (none, 1) none (some (.disp2 b0 ((work OP).getD false))) .stay]
    | .disp2 b0 b1 =>
      let b2 := (work OP).getD false
      match b0, b1, b2 with
      | false, false, false => [mkAct1 OP (some none, -1) none (some (.erase1 0)) .stay]
      | false, false, true => [mkCtrl (some true) none .stay]
      | false, true, false => [mkCtrl (some false) none .stay]
      | false, true, true => [mkAct1 OP (some none, -1) none (some (.erase1 1)) .stay]
      | true, false, false => [mkAct1 OP (none, -1) none (some .rewRead1) .stay]
      | true, false, true => [mkAct1 OP (some none, -1) none (some (.erase1 2)) .stay]
      | true, true, false => [mkAct1 OP (some none, -1) none (some (.erase1 3)) .stay]
      | true, true, true => [mkAct1 OP (some none, -1) none (some (.erase1 4)) .stay]
    | .rewRead1 =>
      [mkAct1 OP (none, -1) none (some (.readIn mRead.q₀)) .stay]
    | .erase1 tag =>
      [mkAct1 OP (some none, -1) none (some (.erase0 tag)) .stay]
    | .erase0 tag =>
      let tgt : CompState SI SA S0 SF ST SClV SCp SClN :=
        match tag with
        | ⟨0, _⟩ => .next0 mNext0.q₀
        | ⟨1, _⟩ => .branchFork
        | ⟨2, _⟩ => .doPop
        | ⟨3, _⟩ => .doPush false
        | ⟨4, _⟩ => .doPush true
      [mkAct1 OP (some none, 0) none (some tgt) .stay]
    | .readIn s => liftSubAct .readIn .readReply (mRead.tr s inp work)
    | .readReply =>
      match work R with
      | none => [mkAct1 R (some none, 0) none (some (.next0 mNext0.q₀)) .stay]
      | some false => [mkAct1 R (some none, 0) none (some (.nextF mNextF.q₀)) .stay]
      | some true => [mkAct1 R (some none, 0) none (some (.nextT mNextT.q₀)) .stay]
    | .branchFork =>
      [mkCtrl none (some (.nextF mNextF.q₀)) .stay,
       mkCtrl none (some (.nextT mNextT.q₀)) .stay]
    | .doPush b =>
      if useStack then [mkCtrl none (some (.next0 mNext0.q₀)) (.push b)]
      else [mkCtrl (some false) none .stay]
    | .doPop =>
      if useStack then
        match top with
        | none => [mkCtrl none (some (.next0 mNext0.q₀)) .stay]
        | some false => [mkCtrl none (some (.nextF mNextF.q₀)) .pop]
        | some true => [mkCtrl none (some (.nextT mNextT.q₀)) .pop]
      else [mkCtrl (some false) none .stay]
    | .next0 s => liftSubAct .next0 (.clearV mClearV.q₀) (mNext0.tr s inp work)
    | .nextF s => liftSubAct .nextF (.clearV mClearV.q₀) (mNextF.tr s inp work)
    | .nextT s => liftSubAct .nextT (.clearV mClearV.q₀) (mNextT.tr s inp work)
    | .clearV s => liftSubAct .clearV (.copyNV mCopy.q₀) (mClearV.tr s inp work)
    | .copyNV s => liftSubAct .copyNV (.clearN mClearN.q₀) (mCopy.tr s inp work)
    | .clearN s => liftSubAct .clearN (.act mAct.q₀) (mClearN.tr s inp work)

theorem isStackFree_buildCompiledAuxPDA_false {K : ℕ}
    {SI SA S0 SF ST SClV SCp SClN : Type*} (OP R : Fin K)
    (mInit : MultiTapeTM K Bool SI) (mAct : MultiTapeTM K Bool SA)
    (mRead : MultiTapeTM K Bool ExecState)
    (mNext0 : MultiTapeTM K Bool S0) (mNextF : MultiTapeTM K Bool SF)
    (mNextT : MultiTapeTM K Bool ST)
    (mClearV : MultiTapeTM K Bool SClV) (mCopy : MultiTapeTM K Bool SCp)
    (mClearN : MultiTapeTM K Bool SClN) :
    auxPDAIsStackFree (buildCompiledAuxPDA false OP R mInit mAct mRead mNext0 mNextF mNextT
      mClearV mCopy mClearN) := by
  intro q inp work top
  cases q with
  | init _ | act _ | disp0 | disp1 _ | rewRead1 | erase1 _ | erase0 _
  | readIn _ | branchFork | doPush _ | doPop | next0 _ | nextF _ | nextT _
  | clearV _ | copyNV _ | clearN _ =>
    simp [buildCompiledAuxPDA, liftSubAct, mkAct1, mkCtrl]
  | disp2 b0 b1 =>
    refine ⟨rfl, ?_⟩
    dsimp only [buildCompiledAuxPDA]
    cases b0 <;> cases b1 <;> cases (work OP).getD false <;> simp [mkAct1, mkCtrl]
  | readReply =>
    refine ⟨rfl, ?_⟩
    dsimp only [buildCompiledAuxPDA]
    cases work R with
    | none => simp [mkAct1]
    | some b => cases b <;> simp [mkAct1]

/-- Clear a 3-bit word `[b0, b1, b2]` at cells `0, 1, 2` of tape `OP` back to blank. -/
private lemma erase_three_bits_eq (b0 b1 b2 : Bool) :
    Function.update (Function.update (Function.update (tapeOfList [b0, b1, b2]) 2 none) 1 none)
      0 none = tapeOfList ([] : List Bool) := by
  funext z
  cases z with
  | negSucc n =>
    have h0 : (Int.negSucc n : ℤ) ≠ 0 := by omega
    have h1 : (Int.negSucc n : ℤ) ≠ 1 := by omega
    have h2 : (Int.negSucc n : ℤ) ≠ 2 := by omega
    rw [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
    rfl
  | ofNat n =>
    match n with
    | 0 => simp [tapeOfList]
    | 1 => simp [tapeOfList]
    | 2 => simp [tapeOfList]
    | n + 3 =>
      have h0 : ((n + 3 : ℕ) : ℤ) ≠ 0 := by omega
      have h1 : ((n + 3 : ℕ) : ℤ) ≠ 1 := by omega
      have h2 : ((n + 3 : ℕ) : ℤ) ≠ 2 := by omega
      change Function.update (Function.update (Function.update (tapeOfList [b0, b1, b2]) 2 none)
        1 none) 0 none ((n + 3 : ℕ) : ℤ) = tapeOfList [] ((n + 3 : ℕ) : ℤ)
      rw [Function.update_of_ne h0, Function.update_of_ne h1, Function.update_of_ne h2]
      rfl

lemma erase_one_bit_eq (r : Option Bool) :
    Function.update (tapeOfList r.toList) 0 none = tapeOfList ([] : List Bool) := by
  funext z
  cases z with
  | negSucc n =>
    have h0 : (Int.negSucc n : ℤ) ≠ 0 := by omega
    rw [Function.update_of_ne h0]; rfl
  | ofNat n =>
    match n with
    | 0 => simp [tapeOfList]
    | n + 1 =>
      have h0 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      change Function.update (tapeOfList r.toList) 0 none ((n + 1 : ℕ) : ℤ) =
        tapeOfList [] ((n + 1 : ℕ) : ℤ)
      rw [Function.update_of_ne h0]
      cases r <;> rfl

/-- Helper: 5-step deterministic dispatch for any 3-bit opcode `[b0, b1, b2]` (`nop`, `branch`,
`pop`, `push b`) erasing tape `OP` back to `[]` and jumping to `tgt`. -/
private theorem workTapePos_update_natAbs_le {K : ℕ} (OP : Fin K) {v : ℤ} {Rn : ℕ}
    (hv : v.natAbs ≤ Rn) (i : Fin K) :
    (Function.update (fun _ : Fin K => (0 : ℤ)) OP v i).natAbs ≤ Rn := by
  by_cases hi : i = OP <;> simp [hi, hv]

private theorem detSeg_disp012 {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (useStack : Bool) (OP R : Fin K)
    (mInit : MultiTapeTM K Bool SI) (mAct : MultiTapeTM K Bool SA)
    (mRead : MultiTapeTM K Bool ExecState)
    (mNext0 : MultiTapeTM K Bool S0) (mNextF : MultiTapeTM K Bool SF)
    (mNextT : MultiTapeTM K Bool ST)
    (mClearV : MultiTapeTM K Bool SClV) (mCopy : MultiTapeTM K Bool SCp)
    (mClearN : MultiTapeTM K Bool SClN)
    {input : List Bool} (ws : Fin K → List Bool) (w : List Bool) (stk : List Bool)
    {Rn : ℕ} (hR : 2 ≤ Rn) (b0 b1 : Bool)
    (hb0 : tapeOfList w 0 = some b0) (hb1 : tapeOfList w 1 = some b1) :
    let P := buildCompiledAuxPDA useStack OP R mInit mAct mRead mNext0 mNextF mNextT
      mClearV mCopy mClearN
    let St := CompState SI SA S0 SF ST SClV SCp SClN
    let tOP := fun i => tapeOfList (Function.update ws OP w i)
    let c0 : AuxPDA.Cfg K Bool Bool St input :=
      ⟨wordsCfg input (some CompState.disp0) (Function.update ws OP w) [], stk⟩
    let c1 : AuxPDA.Cfg K Bool Bool St input :=
      ⟨⟨some (.disp1 b0), 1, tOP, Function.update (fun _ => 0) OP 1, []⟩, stk⟩
    let c2 : AuxPDA.Cfg K Bool Bool St input :=
      ⟨⟨some (.disp2 b0 b1), 1, tOP, Function.update (fun _ => 0) OP 2, []⟩, stk⟩
    DetSeg P c0 c1 1 Rn ∧ DetSeg P c1 c2 1 Rn := by
  intro P St tOP c0 c1 c2
  have hpos0 : ∀ i : Fin K, (c0.tapes.workTapePos i).natAbs ≤ Rn := fun _ => by simp [c0, wordsCfg]
  have hpos1 : ∀ i, (c1.tapes.workTapePos i).natAbs ≤ Rn :=
    workTapePos_update_natAbs_le OP (by omega)
  have hpos2 : ∀ i, (c2.tapes.workTapePos i).natAbs ≤ Rn :=
    workTapePos_update_natAbs_le OP (by omega)
  refine ⟨?_, ?_⟩
  · have hw0 : c0.tapes.workTapeSymbols OP = some b0 := by
      simp [c0, wordsCfg, Cfg.workTapeSymbols, hb0]
    refine DetSeg.single (act := mkAct1 OP (none, 1) none (some (.disp1 b0)) .stay)
      (by change P.tr CompState.disp0 _ c0.tapes.workTapeSymbols _ = _
          simp [P, buildCompiledAuxPDA, hw0]) ?_ hpos0 hpos1
    simp only [AuxPDA.Action.apply?, mkAct1, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c0, c1, wordsCfg, Action.apply]) ?_ ?_
      (by simp [c0, c1, wordsCfg, Action.apply])) rfl
    · funext i; by_cases hi : i = OP <;> simp [c0, c1, tOP, wordsCfg, Action.apply, hi]
    · funext i; by_cases hi : i = OP <;> simp [c0, c1, wordsCfg, Action.apply, hi]
  · have hw1 : c1.tapes.workTapeSymbols OP = some b1 := by
      simp [c1, tOP, Cfg.workTapeSymbols, hb1]
    refine DetSeg.single (act := mkAct1 OP (none, 1) none (some (.disp2 b0 b1)) .stay)
      (by simp [P, buildCompiledAuxPDA, CountingAuxPDA.actions, c1, hw1]) ?_ hpos1 hpos2
    simp only [AuxPDA.Action.apply?, mkAct1, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c1, c2, Action.apply]) ?_ ?_
      (by simp [c1, c2, Action.apply])) rfl
    · funext i; by_cases hi : i = OP <;> simp [c1, c2, Action.apply, hi]
    · funext i; by_cases hi : i = OP <;> simp [c1, c2, Action.apply, hi]

theorem detSeg_disp3_erase {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (useStack : Bool) (OP R : Fin K)
    (mInit : MultiTapeTM K Bool SI) (mAct : MultiTapeTM K Bool SA)
    (mRead : MultiTapeTM K Bool ExecState)
    (mNext0 : MultiTapeTM K Bool S0) (mNextF : MultiTapeTM K Bool SF)
    (mNextT : MultiTapeTM K Bool ST)
    (mClearV : MultiTapeTM K Bool SClV) (mCopy : MultiTapeTM K Bool SCp)
    (mClearN : MultiTapeTM K Bool SClN)
    {input : List Bool} (ws : Fin K → List Bool) (stk : List Bool) {Rn : ℕ} (hR : 2 ≤ Rn)
    (b0 b1 b2 : Bool) (tag : Fin 5) (tgt : CompState SI SA S0 SF ST SClV SCp SClN)
    (hcase :
      (b0 = false ∧ b1 = false ∧ b2 = false ∧ tag = 0 ∧ tgt = .next0 mNext0.q₀) ∨
      (b0 = false ∧ b1 = true ∧ b2 = true ∧ tag = 1 ∧ tgt = .branchFork) ∨
      (b0 = true ∧ b1 = false ∧ b2 = true ∧ tag = 2 ∧ tgt = .doPop) ∨
      (b0 = true ∧ b1 = true ∧ b2 = false ∧ tag = 3 ∧ tgt = .doPush false) ∨
      (b0 = true ∧ b1 = true ∧ b2 = true ∧ tag = 4 ∧ tgt = .doPush true)) :
    let P := buildCompiledAuxPDA useStack OP R mInit mAct mRead mNext0 mNextF mNextT
      mClearV mCopy mClearN
    DetSeg P
      ⟨wordsCfg input (some CompState.disp0) (Function.update ws OP [b0, b1, b2]) [], stk⟩
      ⟨wordsCfg input (some tgt) (Function.update ws OP []) [], stk⟩ 5 Rn := by
  intro P
  let St := CompState SI SA S0 SF ST SClV SCp SClN
  let tOP := fun i => tapeOfList (Function.update ws OP [b0, b1, b2] i)
  let c0 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨wordsCfg input (some CompState.disp0) (Function.update ws OP [b0, b1, b2]) [], stk⟩
  let c1 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.disp1 b0), 1, tOP, Function.update (fun _ => 0) OP 1, []⟩, stk⟩
  let c2 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.disp2 b0 b1), 1, tOP, Function.update (fun _ => 0) OP 2, []⟩, stk⟩
  let tOP1 := Function.update tOP OP (Function.update (tapeOfList [b0, b1, b2]) 2 none)
  let c3 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.erase1 tag), 1, tOP1, Function.update (fun _ => 0) OP 1, []⟩, stk⟩
  let tOP2 := Function.update tOP OP
    (Function.update (Function.update (tapeOfList [b0, b1, b2]) 2 none) 1 none)
  let c4 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.erase0 tag), 1, tOP2, fun _ => 0, []⟩, stk⟩
  let c5 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨wordsCfg input (some tgt) (Function.update ws OP []) [], stk⟩
  have hpos2 : ∀ i, (c2.tapes.workTapePos i).natAbs ≤ Rn :=
    workTapePos_update_natAbs_le OP (by omega)
  have hpos3 : ∀ i : Fin K, (c3.tapes.workTapePos i).natAbs ≤ Rn := fun i => by
    dsimp [c3]; by_cases hi : i = OP <;> simp [hi]; omega
  have hpos4 : ∀ i : Fin K, (c4.tapes.workTapePos i).natAbs ≤ Rn := fun _ => by simp [c4]
  have hpos5 : ∀ i : Fin K, (c5.tapes.workTapePos i).natAbs ≤ Rn := fun _ => by simp [c5, wordsCfg]
  obtain ⟨hs0, hs1⟩ := detSeg_disp012 useStack OP R mInit mAct mRead mNext0 mNextF mNextT
    mClearV mCopy mClearN ws [b0, b1, b2] stk hR b0 b1 (by simp [tapeOfList]) (by simp [tapeOfList])
  change DetSeg P c0 c1 1 Rn at hs0
  change DetSeg P c1 c2 1 Rn at hs1
  have hs2 : DetSeg P c2 c3 1 Rn := by
    have hw2 : c2.tapes.workTapeSymbols OP = some b2 := by
      simp [c2, tOP, Cfg.workTapeSymbols, tapeOfList]
    have hact2 : P.actions c2 = [mkAct1 OP (some none, -1) none (some (.erase1 tag)) .stay] := by
      rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp [P, buildCompiledAuxPDA, CountingAuxPDA.actions, c2, hw2]
    refine DetSeg.single hact2 ?_ hpos2 hpos3
    simp only [AuxPDA.Action.apply?, mkAct1, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c2, c3, Action.apply]) ?_ ?_
      (by simp [c2, c3, Action.apply])) rfl
    · funext i; by_cases hi : i = OP
      · subst hi; simp [c2, c3, tOP1, tOP, Action.apply]
      · simp [c2, c3, tOP1, Action.apply, hi]
    · funext i; by_cases hi : i = OP <;> simp [c2, c3, Action.apply, hi]
  have hs3 : DetSeg P c3 c4 1 Rn := by
    refine DetSeg.single (act := mkAct1 OP (some none, -1) none (some (.erase0 tag)) .stay)
      (by simp [P, buildCompiledAuxPDA, CountingAuxPDA.actions, c3]) ?_ hpos3 hpos4
    simp only [AuxPDA.Action.apply?, mkAct1, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c3, c4, Action.apply]) ?_ ?_
      (by simp [c3, c4, Action.apply])) rfl
    · funext i; by_cases hi : i = OP
      · subst hi; simp [c3, c4, tOP1, tOP2, Action.apply]
      · simp [c3, c4, tOP1, tOP2, Action.apply, hi]
    · funext i; by_cases hi : i = OP <;> simp [c3, c4, Action.apply, hi]
  have hs4 : DetSeg P c4 c5 1 Rn := by
    have hact4 : P.actions c4 = [mkAct1 OP (some none, 0) none (some tgt) .stay] := by
      rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp [P, buildCompiledAuxPDA, CountingAuxPDA.actions, c4]
    refine DetSeg.single hact4 ?_ hpos4 hpos5
    simp only [AuxPDA.Action.apply?, mkAct1, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c4, c5, wordsCfg, Action.apply]) ?_ ?_
      (by simp [c4, c5, wordsCfg, Action.apply])) rfl
    · funext i; by_cases hi : i = OP
      · subst hi; simp [c4, c5, wordsCfg, tOP2, Action.apply, erase_three_bits_eq]
      · simp [c4, c5, wordsCfg, tOP2, tOP, Action.apply, hi]
    · funext i; by_cases hi : i = OP <;> simp [c4, c5, wordsCfg, Action.apply, hi]
  exact (((hs0.trans hs1).trans hs2).trans hs3).trans hs4

/-- Helper: 3-step deterministic dispatch for `.emitAccept` (`[false, false, true]`, emits `true`)
and `.emitReject` (`[false, true, false]`, emits `false`), halting immediately. -/
theorem detSeg_disp3_halt {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (useStack : Bool) (OP R : Fin K)
    (mInit : MultiTapeTM K Bool SI) (mAct : MultiTapeTM K Bool SA)
    (mRead : MultiTapeTM K Bool ExecState)
    (mNext0 : MultiTapeTM K Bool S0) (mNextF : MultiTapeTM K Bool SF)
    (mNextT : MultiTapeTM K Bool ST)
    (mClearV : MultiTapeTM K Bool SClV) (mCopy : MultiTapeTM K Bool SCp)
    (mClearN : MultiTapeTM K Bool SClN)
    {input : List Bool} (ws : Fin K → List Bool) (stk : List Bool) {Rn : ℕ} (hR : 2 ≤ Rn)
    (acc : Bool) :
    let P := buildCompiledAuxPDA useStack OP R mInit mAct mRead mNext0 mNextF mNextT
      mClearV mCopy mClearN
    let bits : List Bool := if acc then [false, false, true] else [false, true, false]
    ∃ hCfg : AuxPDA.Cfg K Bool Bool _ input,
      hCfg.Halted ∧ hCfg.tapes.output = [acc] ∧
      DetSeg P ⟨wordsCfg input (some CompState.disp0) (Function.update ws OP bits) [], stk⟩
        hCfg 3 Rn := by
  intro P bits
  let St := CompState SI SA S0 SF ST SClV SCp SClN
  let b1 : Bool := !acc
  let b2 : Bool := acc
  have hbits : bits = [false, b1, b2] := by cases acc <;> rfl
  let tOP := fun i => tapeOfList (Function.update ws OP [false, b1, b2] i)
  let c0 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨wordsCfg input (some CompState.disp0) (Function.update ws OP [false, b1, b2]) [], stk⟩
  let c1 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.disp1 false), 1, tOP, Function.update (fun _ => 0) OP 1, []⟩, stk⟩
  let c2 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.disp2 false b1), 1, tOP, Function.update (fun _ => 0) OP 2, []⟩, stk⟩
  let c3 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨none, 1, tOP, Function.update (fun _ => 0) OP 2, [acc]⟩, stk⟩
  have hpos2 : ∀ i, (c2.tapes.workTapePos i).natAbs ≤ Rn :=
    workTapePos_update_natAbs_le OP (by omega)
  obtain ⟨hs0, hs1⟩ := detSeg_disp012 useStack OP R mInit mAct mRead mNext0 mNextF mNextT
    mClearV mCopy mClearN ws [false, b1, b2] stk hR false b1
    (by simp [tapeOfList]) (by simp [tapeOfList])
  have hs2 : DetSeg P c2 c3 1 Rn := by
    have hw2 : c2.tapes.workTapeSymbols OP = some b2 := by
      simp [c2, tOP, Cfg.workTapeSymbols, tapeOfList]
    have hact2 : P.actions c2 = [mkCtrl (some acc) none .stay] := by
      change P.tr (CompState.disp2 false b1) _ c2.tapes.workTapeSymbols _ = _
      cases acc <;> simp [P, buildCompiledAuxPDA, b1, b2, hw2]
    refine DetSeg.single hact2 ?_ hpos2 hpos2
    simp only [AuxPDA.Action.apply?, mkCtrl, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c2, c3, Action.apply]) ?_ ?_
      (by simp [c2, c3, Action.apply])) rfl
    · funext i; simp [c2, c3, Action.apply]
    · funext i; simp [c2, c3, Action.apply]
  refine ⟨c3, rfl, rfl, ?_⟩
  rw [hbits]
  exact (hs0.trans hs1).trans hs2

/-- 4-step deterministic dispatch for `.readInput pos` (`[true, false, false] ++ encNat pos`),
leaving tape `OP` untouched and jumping to `.readIn mRead.q₀` with head `OP` restored to `0`. -/
theorem detSeg_disp_readInput {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (useStack : Bool) (OP R : Fin K)
    (mInit : MultiTapeTM K Bool SI) (mAct : MultiTapeTM K Bool SA)
    (mRead : MultiTapeTM K Bool ExecState)
    (mNext0 : MultiTapeTM K Bool S0) (mNextF : MultiTapeTM K Bool SF)
    (mNextT : MultiTapeTM K Bool ST)
    (mClearV : MultiTapeTM K Bool SClV) (mCopy : MultiTapeTM K Bool SCp)
    (mClearN : MultiTapeTM K Bool SClN)
    {input : List Bool} (ws : Fin K → List Bool) (stk : List Bool) {Rn : ℕ} (hR : 2 ≤ Rn)
    (pos : ℕ) :
    let P := buildCompiledAuxPDA useStack OP R mInit mAct mRead mNext0 mNextF mNextT
      mClearV mCopy mClearN
    DetSeg P
      ⟨wordsCfg input (some CompState.disp0)
          (Function.update ws OP (encCatOp (.readInput pos))) [], stk⟩
      ⟨wordsCfg input (some (.readIn mRead.q₀))
          (Function.update ws OP (encCatOp (.readInput pos))) [], stk⟩ 4 Rn := by
  intro P
  let St := CompState SI SA S0 SF ST SClV SCp SClN
  let w := encCatOp (.readInput pos)
  let tOP := fun i => tapeOfList (Function.update ws OP w i)
  let c0 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨wordsCfg input (some CompState.disp0) (Function.update ws OP w) [], stk⟩
  let c1 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.disp1 true), 1, tOP, Function.update (fun _ => 0) OP 1, []⟩, stk⟩
  let c2 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some (.disp2 true false), 1, tOP, Function.update (fun _ => 0) OP 2, []⟩, stk⟩
  let c3 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨⟨some .rewRead1, 1, tOP, Function.update (fun _ => 0) OP 1, []⟩, stk⟩
  let c4 : AuxPDA.Cfg K Bool Bool St input :=
    ⟨wordsCfg input (some (.readIn mRead.q₀)) (Function.update ws OP w) [], stk⟩
  have hpos1 : ∀ i, (c1.tapes.workTapePos i).natAbs ≤ Rn :=
    workTapePos_update_natAbs_le OP (by omega)
  have hpos2 : ∀ i, (c2.tapes.workTapePos i).natAbs ≤ Rn :=
    workTapePos_update_natAbs_le OP (by omega)
  have hpos4 : ∀ i : Fin K, (c4.tapes.workTapePos i).natAbs ≤ Rn := fun _ => by simp [c4, wordsCfg]
  obtain ⟨hs0, hs1⟩ := detSeg_disp012 useStack OP R mInit mAct mRead mNext0 mNextF mNextT
    mClearV mCopy mClearN ws w stk hR true false
    (by simp [w, encCatOp_apply, tapeOfList]) (by simp [w, encCatOp_apply, tapeOfList])
  have hs2 : DetSeg P c2 c3 1 Rn := by
    have hw2 : c2.tapes.workTapeSymbols OP = some false := by
      simp [c2, tOP, w, encCatOp_apply, Cfg.workTapeSymbols, tapeOfList]
    refine DetSeg.single (act := mkAct1 OP (none, -1) none (some .rewRead1) .stay)
      (by simp [P, buildCompiledAuxPDA, CountingAuxPDA.actions, c2, hw2]) ?_ hpos2 hpos1
    simp only [AuxPDA.Action.apply?, mkAct1, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c2, c3, Action.apply]) ?_ ?_
      (by simp [c2, c3, Action.apply])) rfl
    · funext i; by_cases hi : i = OP <;> simp [c2, c3, Action.apply, hi]
    · funext i; by_cases hi : i = OP <;> simp [c2, c3, Action.apply, hi]
  have hs3 : DetSeg P c3 c4 1 Rn := by
    refine DetSeg.single (act := mkAct1 OP (none, -1) none (some (.readIn mRead.q₀)) .stay)
      (by simp [P, buildCompiledAuxPDA, CountingAuxPDA.actions, c3]) ?_ hpos1 hpos4
    simp only [AuxPDA.Action.apply?, mkAct1, AuxPDA.StackOp.apply?_stay, Option.map_some,
      Option.some.injEq]
    refine AuxPDA.Cfg.ext (Cfg.ext rfl (by simp [c3, c4, wordsCfg, Action.apply]) ?_ ?_
      (by simp [c3, c4, wordsCfg, Action.apply])) rfl
    · funext i; by_cases hi : i = OP <;> simp [c3, c4, tOP, wordsCfg, Action.apply, hi]
    · funext i; by_cases hi : i = OP <;> simp [c3, c4, wordsCfg, Action.apply, hi]
  exact ((hs0.trans hs1).trans hs2).trans hs3

end CompilerCore

theorem StackNondetQM.acceptCount_zero {σ : Type*} (M : StackNondetQM σ) (input : List Bool)
    (s : σ) (stk : List Bool) : M.acceptCount input 0 s stk = 0 := rfl

theorem StackNondetQM.acceptCount_succ {σ : Type*} (M : StackNondetQM σ) (input : List Bool)
    (fuel : ℕ) (s : σ) (stk : List Bool) :
    M.acceptCount input (fuel + 1) s stk =
      match M.action s with
      | .nop => M.acceptCount input fuel (M.next (s, none)) stk
      | .emitAccept => 1
      | .emitReject => 0
      | .branch =>
        M.acceptCount input fuel (M.next (s, some false)) stk +
        M.acceptCount input fuel (M.next (s, some true)) stk
      | .readInput pos => M.acceptCount input fuel (M.next (s, input[pos]?)) stk
      | .push b => M.acceptCount input fuel (M.next (s, none)) (b :: stk)
      | .pop => match stk with
        | [] => M.acceptCount input fuel (M.next (s, none)) []
        | b :: rest => M.acceptCount input fuel (M.next (s, some b)) rest := rfl

theorem mkAct1_eq {K : ℕ} {St : Type*} (t : Fin K) (op : Option (Option Bool) × SignType)
    (out : Option Bool) (st' : Option St) (sop : AuxPDA.StackOp Bool) :
    mkAct1 t op out st' sop =
      { tape := { inputTape := 0, workTapes := fun i => if i = t then op else (none, 0),
                  output := out, state := st' }, stackOp := sop } := rfl

theorem mkCtrl_eq {K : ℕ} {St : Type*} (out : Option Bool) (st' : Option St)
    (sop : AuxPDA.StackOp Bool) :
    mkCtrl (K := K) out st' sop =
      { tape := { inputTape := 0, workTapes := fun _ => (none, 0), output := out, state := st' },
        stackOp := sop } := rfl

theorem buildCompiledAuxPDA_tr_readReply {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (u : Bool) (OP R : Fin K) (mI : MultiTapeTM K Bool SI) (mA : MultiTapeTM K Bool SA)
    (mR : MultiTapeTM K Bool ExecState) (m0 : MultiTapeTM K Bool S0) (mF : MultiTapeTM K Bool SF)
    (mT : MultiTapeTM K Bool ST) (mV : MultiTapeTM K Bool SClV) (mC : MultiTapeTM K Bool SCp)
    (mN : MultiTapeTM K Bool SClN) (inp : Option Bool) (w : Fin K → Option Bool)
    (top : Option Bool) :
    (buildCompiledAuxPDA u OP R mI mA mR m0 mF mT mV mC mN).tr .readReply inp w top =
      match w R with
      | none => [mkAct1 R (some none, 0) none (some (.next0 m0.q₀)) .stay]
      | some false => [mkAct1 R (some none, 0) none (some (.nextF mF.q₀)) .stay]
      | some true => [mkAct1 R (some none, 0) none (some (.nextT mT.q₀)) .stay] := rfl

theorem buildCompiledAuxPDA_tr_doPush {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (u : Bool) (OP R : Fin K) (mI : MultiTapeTM K Bool SI) (mA : MultiTapeTM K Bool SA)
    (mR : MultiTapeTM K Bool ExecState) (m0 : MultiTapeTM K Bool S0) (mF : MultiTapeTM K Bool SF)
    (mT : MultiTapeTM K Bool ST) (mV : MultiTapeTM K Bool SClV) (mC : MultiTapeTM K Bool SCp)
    (mN : MultiTapeTM K Bool SClN) (b : Bool) (inp : Option Bool) (w : Fin K → Option Bool)
    (top : Option Bool) :
    (buildCompiledAuxPDA u OP R mI mA mR m0 mF mT mV mC mN).tr (.doPush b) inp w top =
      if u then [mkCtrl none (some (.next0 m0.q₀)) (.push b)]
      else [mkCtrl (some false) none .stay] := rfl

theorem buildCompiledAuxPDA_tr_doPop {K : ℕ} {SI SA S0 SF ST SClV SCp SClN : Type*}
    (u : Bool) (OP R : Fin K) (mI : MultiTapeTM K Bool SI) (mA : MultiTapeTM K Bool SA)
    (mR : MultiTapeTM K Bool ExecState) (m0 : MultiTapeTM K Bool S0) (mF : MultiTapeTM K Bool SF)
    (mT : MultiTapeTM K Bool ST) (mV : MultiTapeTM K Bool SClV) (mC : MultiTapeTM K Bool SCp)
    (mN : MultiTapeTM K Bool SClN) (inp : Option Bool) (w : Fin K → Option Bool)
    (top : Option Bool) :
    (buildCompiledAuxPDA u OP R mI mA mR m0 mF mT mV mC mN).tr .doPop inp w top =
      if u then match top with
        | none => [mkCtrl none (some (.next0 m0.q₀)) .stay]
        | some false => [mkCtrl none (some (.nextF mF.q₀)) .pop]
        | some true => [mkCtrl none (some (.nextT mT.q₀)) .pop]
      else [mkCtrl (some false) none .stay] := rfl

end Papers.arxiv_2512_09374
