module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémy Thibault, Joseph Lenormand, Catalin
   Hritcu, "Nanopass Back-Translation of Call-Return Trees for Mechanized Secure Compilation
   Proofs", arXiv:2503.19609, https://arxiv.org/abs/2503.19609. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2503_19609.EventsAndTrees
public import Papers.arxiv_2503_19609.Flattened
public import Papers.arxiv_2503_19609.ForwardSimulation
public import Papers.arxiv_2503_19609.SecureCompilation
public import Papers.arxiv_2503_19609.SourceLang
public import Papers.arxiv_2503_19609.TreeLevels

/-!
# End-to-End Nanopass Back-Translation and Intended-Domain Witnesses

Composes passes `(a)–(e)` into the complete call-return tree back-translation (`↑_{(a-e)}`),
proves Theorem 1 (`thm:correct-bt`) and the multi-trace `RFrSP` back-translation corollary
(Figure 1, `fig:proof-technique`), and provides concrete non-degenerate intended-domain
witnesses including the 3-trace Figure 2 (`fig:ex-tree`) example, a 3-compartment multi-caller
multi-procedure witness, and a concrete `CS`-based `CompilationChain` satisfying `RFrSP` and
`RSP`.

## Main definitions

- `compileUnitTree`, `backTranslateCtx`, `backTranslateProg`, `backTranslate`: end-to-end
  nanopass back-translation `↑_{(a-e)}` and its decomposition into a shared partial source
  context `ℂ_S` and per-trace partial source programs `ℙ'_m`.

## Main results

- `backTranslate_eq_linkSource`: proves that the composed pipeline `(a)–(e)` equals linking
  `backTranslateProg` with the trace-independent `backTranslateCtx`.
- `correct_back_translation` (Theorem 1, `thm:correct-bt`): for every well-formed set of
  traces `S` and `m ∈ S`, `backTranslate ... S m` produces visible trace `m` in `CS`.
- `multi_trace_back_translation`: Figure 1 (`fig:proof-technique`) multi-trace back-translation
  yielding a single shared source context `ℂ_S` and disjoint partial programs `ℙ'_i`.
- `fig2_witness`, `threeComp_multiCaller_witness`, `treePassBChain_satisfiesRFrSP_and_RSP`:
  concrete non-degenerate joint non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2503_19609

universe u v

/-! ### Full Nanopass Pipeline `(a)–(e)` and Partial Decomposition -/

section Pipeline

variable {CompId : Type u} {ProcId : Type v}

/-- Compiles a single compartment's Level (1) call-return tree through passes `(b)–(e)` into
executable `CS` procedure bodies. -/
@[expose] def compileUnitTree [DecidableEq ProcId] (C : CompId) (defaultProc : ProcId)
    (t : Tree (LocalEvent CompId ProcId) Unit) : ProcId → Stmt CompId ProcId :=
  codegenComp C defaultProc (flattenTree (annotateStackTree [] (assignIdsTree 0 t).1))

/-- Partial source context `ℂ_S` produced by back-translating a trace set `S`: defined strictly
on context compartments (`ctx C = true`) and completely independent of any single trace `m`. -/
@[expose] def backTranslateCtx [DecidableEq CompId] [DecidableEq ProcId]
    (defaultProc : ProcId) (ctx : CompId → Bool) (S : List (Trace CompId ProcId)) :
    PartialSourceProg CompId ProcId :=
  fun C ↦
    if ctx C then some (compileUnitTree C defaultProc (treeOfTraceList (S.map (projectTrace C))))
    else none

/-- Partial source program `ℙ'_m` produced for a single trace `m`: defined strictly on program
compartments (`ctx C = false`). -/
@[expose] def backTranslateProg [DecidableEq CompId] [DecidableEq ProcId]
    (defaultProc : ProcId) (ctx : CompId → Bool) (m : Trace CompId ProcId) :
    PartialSourceProg CompId ProcId :=
  fun C ↦
    if ctx C then none
    else some (compileUnitTree C defaultProc (treeOfTrace (projectTrace C m)))

/-- End-to-end nanopass back-translation `↑_{(a-e)}`: composes passes `(a)`, `(b)`, `(c)`,
`(d)`, and `(e)`. -/
@[expose] def backTranslate [DecidableEq CompId] [DecidableEq ProcId]
    (mainComp : CompId) (defaultProc : ProcId) (ctx : CompId → Bool)
    (S : List (Trace CompId ProcId)) (m : Trace CompId ProcId) :
    SourceProg CompId ProcId :=
  passE defaultProc (passD (passC (passB (passA mainComp ctx S m))))

/-- The composed nanopass pipeline `backTranslate` equals linking the per-trace partial program
`backTranslateProg` with the shared partial context `backTranslateCtx`. -/
theorem backTranslate_eq_linkSource [DecidableEq CompId] [DecidableEq ProcId]
    (mainComp : CompId) (defaultProc : ProcId) (ctx : CompId → Bool)
    (S : List (Trace CompId ProcId)) (m : Trace CompId ProcId) :
    backTranslate mainComp defaultProc ctx S m =
      linkSource mainComp defaultProc
        (backTranslateProg defaultProc ctx m)
        (backTranslateCtx defaultProc ctx S) := by
  ext C p
  · simp [backTranslate]
  · simp [backTranslate]
  · rw [backTranslate, passE_code, passD_rules, passC_trees, passB_trees, passA_trees]
    cases hctx : ctx C with
    | true =>
      have hP : backTranslateProg defaultProc ctx m C = none := by
        simp [backTranslateProg, hctx]
      have hC : backTranslateCtx defaultProc ctx S C =
          some (compileUnitTree C defaultProc (treeOfTraceList (S.map (projectTrace C)))) := by
        simp [backTranslateCtx, hctx]
      rw [passATree_of_ctx_true _ _ hctx,
        linkSource_code_of_right mainComp defaultProc hP hC p]
      rfl
    | false =>
      have hP : backTranslateProg defaultProc ctx m C =
          some (compileUnitTree C defaultProc (treeOfTrace (projectTrace C m))) := by
        simp [backTranslateProg, hctx]
      rw [passATree_of_ctx_false _ _ hctx,
        linkSource_code_of_left mainComp defaultProc hP p]
      rfl

/-- The domains of `backTranslateProg` and `backTranslateCtx` are disjoint. -/
theorem backTranslate_disjoint [DecidableEq CompId] [DecidableEq ProcId]
    (defaultProc : ProcId) (ctx : CompId → Bool)
    (S : List (Trace CompId ProcId)) (m : Trace CompId ProcId) (C : CompId) :
    (backTranslateProg defaultProc ctx m C).isSome →
    (backTranslateCtx defaultProc ctx S C).isSome → False := by
  dsimp only [backTranslateProg, backTranslateCtx]
  cases ctx C <;> simp

/-- **Theorem 1 (`thm:correct-bt`, Section 3.3)**: *Correctness of call-return tree
back-translation*. For any well-formed set of traces `S` and any trace `m ∈ S`, the whole
source program produced by nanopass back-translation `↑_{(a-e)}` emits the visible trace `m`
in the Level (5) source semantics `lts5`. -/
theorem correct_back_translation [DecidableEq CompId] [DecidableEq ProcId]
    {mainComp : CompId} {defaultProc : ProcId} {ctx : CompId → Bool}
    {S : List (Trace CompId ProcId)} {m : Trace CompId ProcId}
    (hS : WfTraceSet mainComp ctx S) (hm : m ∈ S) :
    ProducesVisibleTrace
      (lts5 (backTranslate mainComp defaultProc ctx S m))
      (initState5 (backTranslate mainComp defaultProc ctx S m)) m := by
  have h1 : ProducesTrace lts1 (initState1 (passA mainComp ctx S m) m) m :=
    correct_init hS hm
  have hwf1 : WfProg1 (passA mainComp ctx S m) := wfProg1_passA hS hm
  have h2 : ProducesTrace lts2 (initState2 (passB (passA mainComp ctx S m)) m) m :=
    correct_step_b h1
  have hwf2 : WfProg2 (passB (passA mainComp ctx S m)) := wfProg2_passB hwf1
  have h3 : ProducesTrace lts3 (initState3 (passC (passB (passA mainComp ctx S m))) m) m :=
    correct_step_c (hS.wf_mem m hm) h2
  have hwf3 : WfProg3 (passC (passB (passA mainComp ctx S m))) := wfProg3_passC hwf2
  have h4 :
      ProducesTrace (lts4 (passD (passC (passB (passA mainComp ctx S m)))))
        (initState4 (passD (passC (passB (passA mainComp ctx S m)))) m) m :=
    correct_step_d hwf3.rootZero h3
  have hwf4 : WfProg4 (passD (passC (passB (passA mainComp ctx S m)))) := wfProg4_passD hwf3
  exact correct_step_e hwf4 defaultProc h4

/-- Explicit concrete-run form of Theorem 1: yields an `lts5.MTr` execution from `initState5`
whose non-`τ` labels equal `m.map StepLabel.event`. -/
theorem exists_concrete_run_backTranslate [DecidableEq CompId] [DecidableEq ProcId]
    {mainComp : CompId} {defaultProc : ProcId} {ctx : CompId → Bool}
    {S : List (Trace CompId ProcId)} {m : Trace CompId ProcId}
    (hS : WfTraceSet mainComp ctx S) (hm : m ∈ S) :
    ∃ (νs : List (StepLabel CompId ProcId)) (s' : CSState CompId ProcId),
      νs.filter (· ≠ Cslib.HasTau.τ) = m.map StepLabel.event ∧
      (lts5 (backTranslate mainComp defaultProc ctx S m)).MTr
        (initState5 (backTranslate mainComp defaultProc ctx S m)) νs s' :=
  (producesVisibleTrace_iff_exists_mTr_filter _ _ _).mp (correct_back_translation hS hm)

/-- **Multi-Trace Back-Translation Corollary (Figure 1, `fig:proof-technique`, Section 3.1)**:
Given any `K` finite trace prefixes `ms : Fin K → Trace` whose list forms a well-formed trace
set with respect to `ctx`, there exists a single shared partial source context `C_S` (supported
on `ctx`) and `K` disjoint partial source programs `P' i` (supported on `!ctx`) such that for
every `i : Fin K`, linking `P' i` with `C_S` produces `ms i` in `CS`. -/
theorem multi_trace_back_translation [DecidableEq CompId]
    {mainComp : CompId} {defaultProc : ProcId} {ctx : CompId → Bool}
    {K : Nat} (ms : Fin K → Trace CompId ProcId)
    (hS : WfTraceSet mainComp ctx (List.ofFn ms)) :
    ∃ (C_S : PartialSourceProg CompId ProcId) (P' : Fin K → PartialSourceProg CompId ProcId),
      (∀ C, ctx C = false → C_S C = none) ∧
      (∀ i C, ctx C = true → P' i C = none) ∧
      ∀ i : Fin K,
        let prog := linkSource mainComp defaultProc (P' i) C_S
        ProducesVisibleTrace (lts5 prog) (initState5 prog) (ms i) := by
  classical
  refine ⟨backTranslateCtx defaultProc ctx (List.ofFn ms),
    fun i ↦ backTranslateProg defaultProc ctx (ms i), ?_, ?_, ?_⟩
  · intro C hfalse
    simp [backTranslateCtx, hfalse]
  · intro i C htrue
    simp [backTranslateProg, htrue]
  · intro i
    have hmem : ms i ∈ List.ofFn ms := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hbt := correct_back_translation (defaultProc := defaultProc) hS hmem
    rwa [backTranslate_eq_linkSource] at hbt

end Pipeline

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Figure 2 (`fig:ex-tree`) trace `m₁` with nested reentrant callback between `C_C = 0` and
`C_P = 1`. -/
@[expose] def fig2Trace1 : Trace Nat Unit :=
  [.call 0 () 40 1, .call 1 () 41 0, .ret 0 42 1, .ret 1 43 0]

/-- Figure 2 (`fig:ex-tree`) trace `m₂` returning `43` directly. -/
@[expose] def fig2Trace2 : Trace Nat Unit :=
  [.call 0 () 40 1, .ret 1 43 0]

/-- Figure 2 (`fig:ex-tree`) trace `m₃` returning `44` directly. -/
@[expose] def fig2Trace3 : Trace Nat Unit :=
  [.call 0 () 40 1, .ret 1 44 0]

/-- Helper selecting one of the three Figure 2 traces by index `Fin 3`. -/
@[expose] def fig2TraceFn : Fin 3 → Trace Nat Unit
  | ⟨0, _⟩ => fig2Trace1
  | ⟨1, _⟩ => fig2Trace2
  | ⟨2, _⟩ => fig2Trace3

/-- Joint non-vacuity witness on the 3-trace Figure 2 (`fig:ex-tree`) example: the trace set
`[m₁, m₂, m₃]` is well-formed for context `C_C = 0`, and back-translation produces a single
shared source context `C_S` reproducing all three traces. -/
theorem fig2_witness :
    WfTraceSet (mainComp := (0 : Nat)) (ctx := fun c ↦ decide (c = 0))
      [fig2Trace1, fig2Trace2, fig2Trace3] ∧
    ∃ (C_S : PartialSourceProg Nat Unit) (P' : Fin 3 → PartialSourceProg Nat Unit),
      ∀ i : Fin 3,
        let prog := linkSource 0 () (P' i) C_S
        ProducesVisibleTrace (lts5 prog) (initState5 prog) (fig2TraceFn i) := by
  have hwf : WfTraceSet (mainComp := (0 : Nat)) (ctx := fun c ↦ decide (c = 0))
      [fig2Trace1, fig2Trace2, fig2Trace3] := by
    refine ⟨?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (wfTrace_iff _ _).mpr rfl
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact (wfTrace_iff _ _).mpr rfl
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact (wfTrace_iff _ _).mpr rfl
          · cases hm
    · intro C hctx m₁ hm₁ m₂ hm₂ p e₁ e₂ hp₁ hp₂ ho₁
      have hC : C = 0 := of_decide_eq_true hctx
      subst hC
      have hsub : ∀ {m}, m ∈ [fig2Trace1, fig2Trace2, fig2Trace3] →
          projectTrace 0 m = [.outCall 1 () 40, .inCall () 41, .outRet 42, .inRet 43] ∨
          projectTrace 0 m = [.outCall 1 () 40, .inRet 43] ∨
          projectTrace 0 m = [.outCall 1 () 40, .inRet 44] := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact Or.inr (Or.inl rfl)
          · rcases List.mem_cons.mp hm with rfl | hm
            · exact Or.inr (Or.inr rfl)
            · cases hm
      rcases hp₁ with ⟨s₁, hs₁⟩
      rcases hp₂ with ⟨s₂, hs₂⟩
      rcases hsub hm₁ with h₁ | h₁ | h₁ <;> rcases hsub hm₂ with h₂ | h₂ | h₂ <;>
        rw [h₁] at hs₁ <;> rw [h₂] at hs₂ <;>
        rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, List.cons_ne_nil,
          List.append_eq_nil_iff, and_false, false_and] at hs₁ hs₂
      all_goals
        first
        | exact hs₁.1.trans hs₂.1.symm
        | (rcases hs₁ with ⟨_, rfl, _⟩; cases ho₁)
        | (rcases hs₁ with ⟨_, _, rfl, _⟩; rcases hs₂ with ⟨_, _, rfl, _⟩; rfl)
        | (rcases hs₁ with ⟨_, _, _, rfl, _⟩; cases ho₁)
  refine ⟨hwf, ?_⟩
  have hofFn : List.ofFn fig2TraceFn = [fig2Trace1, fig2Trace2, fig2Trace3] := rfl
  obtain ⟨C_S, P', _, _, hrun⟩ :=
    multi_trace_back_translation (mainComp := (0 : Nat)) (defaultProc := ())
      (ctx := fun c ↦ decide (c = 0)) fig2TraceFn (hofFn ▸ hwf)
  exact ⟨C_S, P', hrun⟩

/-- 3-compartment trace 1: `M = 0` calls `A = 1`, which calls context `C = 2` on proc `1`
with arg `40`; `C` returns `42` to `A`; `A` returns to `M`; `M` calls `C` with `99`. -/
@[expose] def multiCallerTrace1 : Trace Nat Nat :=
  [.call 0 0 10 1, .call 1 1 40 2, .ret 2 42 1, .ret 1 42 0, .call 0 1 99 2]

/-- 3-compartment trace 2: `M = 0` directly calls context `C = 2` on proc `1` with arg `40`;
`C` returns `42` to `M`; `M` calls `C` with `100`. -/
@[expose] def multiCallerTrace2 : Trace Nat Nat :=
  [.call 0 1 40 2, .ret 2 42 0, .call 0 1 100 2]

/-- Helper selecting one of the two 3-compartment traces by index `Fin 2`. -/
@[expose] def multiCallerTraceFn : Fin 2 → Trace Nat Nat
  | ⟨0, _⟩ => multiCallerTrace1
  | ⟨1, _⟩ => multiCallerTrace2

/-- Joint non-vacuity witness with 3 compartments (`0, 1, 2`), 2 procedures (`0, 1`), distinct
callers (`1` vs `0`) invoking context compartment `2` with the same `(proc, arg) = (1, 40)` at
different global call-stack depths (depth 2 vs depth 1). -/
theorem threeComp_multiCaller_witness :
    WfTraceSet (mainComp := (0 : Nat)) (ctx := fun c ↦ decide (c = 2))
      [multiCallerTrace1, multiCallerTrace2] ∧
    ∃ (C_S : PartialSourceProg Nat Nat) (P' : Fin 2 → PartialSourceProg Nat Nat),
      ∀ i : Fin 2,
        let prog := linkSource 0 0 (P' i) C_S
        ProducesVisibleTrace (lts5 prog) (initState5 prog) (multiCallerTraceFn i) := by
  have hwf : WfTraceSet (mainComp := (0 : Nat)) (ctx := fun c ↦ decide (c = 2))
      [multiCallerTrace1, multiCallerTrace2] := by
    refine ⟨?_, ?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact (wfTrace_iff _ _).mpr rfl
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact (wfTrace_iff _ _).mpr rfl
        · cases hm
    · intro C hctx m₁ hm₁ m₂ hm₂ p e₁ e₂ hp₁ hp₂ ho₁
      have hC : C = 2 := of_decide_eq_true hctx
      subst hC
      have hsub : ∀ {m}, m ∈ [multiCallerTrace1, multiCallerTrace2] →
          projectTrace 2 m = [.inCall 1 40, .outRet 42, .inCall 1 99] ∨
          projectTrace 2 m = [.inCall 1 40, .outRet 42, .inCall 1 100] := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hm with rfl | hm
          · exact Or.inr rfl
          · cases hm
      rcases hp₁ with ⟨s₁, hs₁⟩
      rcases hp₂ with ⟨s₂, hs₂⟩
      rcases hsub hm₁ with h₁ | h₁ <;> rcases hsub hm₂ with h₂ | h₂ <;>
        rw [h₁] at hs₁ <;> rw [h₂] at hs₂ <;>
        rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq, List.cons_ne_nil,
          List.append_eq_nil_iff, and_false, false_and] at hs₁ hs₂
      all_goals
        first
        | (rcases hs₁ with ⟨rfl, _⟩; cases ho₁)
        | (rcases hs₁ with ⟨_, rfl, _⟩; rcases hs₂ with ⟨_, rfl, _⟩; rfl)
        | (rcases hs₁ with ⟨_, _, rfl, _⟩; cases ho₁)
  refine ⟨hwf, ?_⟩
  have hofFn : List.ofFn multiCallerTraceFn = [multiCallerTrace1, multiCallerTrace2] := rfl
  obtain ⟨C_S, P', _, _, hrun⟩ :=
    multi_trace_back_translation (mainComp := (0 : Nat)) (defaultProc := (0 : Nat))
      (ctx := fun c ↦ decide (c = 2)) multiCallerTraceFn (hofFn ▸ hwf)
  exact ⟨C_S, P', hrun⟩

private theorem hasPath_mapInfoTree {E A B : Type*} {f : A → B} {t t' : Tree E A} {es : List E}
    (h : HasPath t es t') : HasPath (mapInfoTree f t) es (mapInfoTree f t') := by
  induction h with
  | nil t₀ => exact .nil (mapInfoTree f t₀)
  | cons hstep _ ih => exact .cons (branchStep_mapInfoTree hstep) ih

private theorem exists_hasPath_of_mapInfoTree {E A B : Type*} {f : A → B} {t₁ : Tree E A}
    {t₂' : Tree E B} {es : List E} (h : HasPath (mapInfoTree f t₁) es t₂') :
    ∃ t₁', HasPath t₁ es t₁' ∧ mapInfoTree f t₁' = t₂' := by
  induction es generalizing t₁ with
  | nil =>
    cases h with
    | nil => exact ⟨t₁, .nil t₁, rfl⟩
  | cons e rest ih =>
    cases h with
    | cons hstep hrest =>
      obtain ⟨t₁mid, hstep₁, rfl⟩ := exists_branchStep_of_mapInfoTree hstep
      obtain ⟨t₁end, hrest₁, heq⟩ := ih hrest
      exact ⟨t₁end, .cons hstep₁ hrest₁, heq⟩

/-- Concrete compartmentalized `CompilationChain` compiling Level (1) call-return trees to
Level (2) uniquely-identified trees via Pass `(b)` (`assignIdsTree 0`), with disjoint
compartment linking (`ctx = (· = 0)`) and genuine recomposition. -/
@[expose] def treePassBChain : CompilationChain where
  SrcPart := Nat → Tree (LocalEvent Nat Nat) Unit
  TrgPart := Nat → Tree (LocalEvent Nat Nat) Nat
  Trace := Trace Nat Nat
  linkSrc P C c := if c = 0 then C c else P c
  linkTrg P C c := if c = 0 then C c else P c
  compile P c := (assignIdsTree 0 (P c)).1
  srcTraces W := { m | WfTrace 0 m ∧ ∀ c, TreeHasPath (W c) (projectTrace c m) }
  trgTraces W := { m | WfTrace 0 m ∧ ∀ c, TreeHasPath (W c) (projectTrace c m) }

/-- Joint non-vacuity witness showing `treePassBChain` satisfies both `RFrSP` (Definition 2)
and `RSP` (Definition 1) via the Figure 1 proof-technique theorem
`satisfiesRFrSP_of_proof_technique`. -/
theorem treePassBChain_satisfiesRFrSP_and_RSP :
    treePassBChain.SatisfiesRFrSP ∧ treePassBChain.SatisfiesRSP := by
  have hrfrsp : treePassBChain.SatisfiesRFrSP := by
    refine treePassBChain.satisfiesRFrSP_of_proof_technique ?_ ?_ ?_ ?_
    · -- Step I: Multi-trace back-translation (erasing target context IDs + linear program trees).
      intro K _ C_T ms hTrg
      refine ⟨fun c ↦ mapInfoTree (fun _ : Nat ↦ ()) (C_T c),
        fun i c ↦ treeOfTrace (projectTrace c (ms i)), fun i ↦ ?_⟩
      refine ⟨(hTrg i).1, fun c ↦ ?_⟩
      dsimp only [treePassBChain]
      split
      · rename_i hc; subst hc
        obtain ⟨t', hp⟩ := treeHasPath_iff.mp ((hTrg i).2 0)
        simp only [treePassBChain, ite_true] at hp
        exact treeHasPath_iff.mpr ⟨_, hasPath_mapInfoTree hp⟩
      · exact treeHasPath_treeOfTrace_iff.mpr ⟨[], List.append_nil _⟩
    · -- Step II: Forward compiler correctness for Pass (b).
      intro P' C_S m ⟨hwf, hpaths⟩
      refine ⟨hwf, fun c ↦ ?_⟩
      obtain ⟨t', hp⟩ := treeHasPath_iff.mp (hpaths c)
      dsimp only [treePassBChain] at hp ⊢
      split
      · rename_i hc; subst hc
        have hp' : HasPath (mapInfoTree (fun _ : Nat ↦ ()) (assignIdsTree 0 (C_S 0)).1)
            (projectTrace 0 m) t' := by
          rw [erase_assignIdsTree]
          simpa using hp
        obtain ⟨u', hu', _⟩ := exists_hasPath_of_mapInfoTree hp'
        exact treeHasPath_iff.mpr ⟨u', hu'⟩
      · rename_i hne
        have hp' : HasPath (mapInfoTree (fun _ : Nat ↦ ()) (assignIdsTree 0 (P' c)).1)
            (projectTrace c m) t' := by
          rw [erase_assignIdsTree]
          simpa [hne] using hp
        obtain ⟨u', hu', _⟩ := exists_hasPath_of_mapInfoTree hp'
        exact treeHasPath_iff.mpr ⟨u', hu'⟩
    · -- Step III: Compartment-splitting recomposition.
      intro P P' C_S C_T m ⟨hwf, hP⟩ ⟨_, hC⟩
      refine ⟨hwf, fun c ↦ ?_⟩
      dsimp only [treePassBChain]
      split
      · rename_i hc; subst hc
        simpa [treePassBChain] using hC 0
      · rename_i hne
        simpa [treePassBChain, hne] using hP c
    · -- Step IV: Backward compiler correctness for Pass (b).
      intro P C_S m ⟨hwf, hpaths⟩
      refine ⟨hwf, fun c ↦ ?_⟩
      obtain ⟨u', hu'⟩ := treeHasPath_iff.mp (hpaths c)
      dsimp only [treePassBChain] at hu' ⊢
      split
      · rename_i hc; subst hc
        have hp := hasPath_mapInfoTree (f := fun _ : Nat ↦ ()) (by simpa using hu')
        rw [erase_assignIdsTree] at hp
        exact treeHasPath_iff.mpr ⟨_, hp⟩
      · rename_i hne
        have hp := hasPath_mapInfoTree (f := fun _ : Nat ↦ ()) (by simpa [hne] using hu')
        rw [erase_assignIdsTree] at hp
        exact treeHasPath_iff.mpr ⟨_, hp⟩
  exact ⟨hrfrsp, hrfrsp.toRSP⟩

end Witnesses

end Papers.arxiv_2503_19609
