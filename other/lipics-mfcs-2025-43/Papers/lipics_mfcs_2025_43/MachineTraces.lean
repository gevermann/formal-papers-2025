module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Egidy, Christian Glaßer, and Fynn
   Godau, "The Complexity of Computing Second Solutions", lipics-mfcs-2025-43, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2025.43. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2025_43.BinaryTraceMaps

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.OutputPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# Trace-Preserving Combinators and Parsimonious Verifier Machines

This module develops trace-level forward and backward execution lemmas for counting Turing machine
combinators (`ofDeterministic`, `guessMachine`, `extendTapes`, `outputToTape`, `inputFromTape`,
`prependOutput`, `seq`, and buffered `comp`) tracking both `MultiTapeCTM.runBranch` and
`extractBitsCfg`, and combines them to prove `exists_verifier_trace_machine`: for every
polynomial-time verifier `V(x, w)` on fixed polynomial witness length `p(|x|)`, there is a
nonblocking fanout-`≤ 2` `MultiTapeCTM` whose accepting computation paths correspond bijectively
(via `extractBinaryBits` and `fillBinaryCert`) to witnesses `w` of length `p(|x|)` accepted by `V`.
-/

public section

namespace Papers.lipics_mfcs_2025_43

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapeMachine

section TraceCombinators

private theorem length_output_le_of_runBranch {k : ℕ} {Symbol State : Type}
    {input : List Symbol} (M : MultiTapeCTM k Symbol State)
    {cfg final : Cfg k Symbol State input} {choices : List ℕ}
    (hrun : M.runBranch cfg choices = some final) :
    final.output.length ≤ cfg.output.length + choices.length := by
  induction choices generalizing cfg with
  | nil =>
    obtain rfl := Option.some.inj hrun
    simp
  | cons idx rest ih =>
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨_, happ⟩ := (M.step?_eq_some_iff cfg next idx).mp hstep
    have hnext_len : next.output.length ≤ cfg.output.length + 1 := by
      rw [← happ]
      simp only [Turing.Action.apply, List.length_append]
      cases ((M.actions cfg)[idx]).output <;> simp
    have hih := ih hrest
    simp only [List.length_cons]
    omega

private theorem ofDeterministic_runBranch_of_halted {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} {T : ℕ}
    (cfg : Cfg k Bool State input) (hhalt : (tm.runFrom cfg T).Halted) :
    ∃ choices, choices.length ≤ T ∧
      (MultiTapeCTM.ofDeterministic tm).runBranch cfg choices = some (tm.runFrom cfg T) ∧
      extractBitsCfg (MultiTapeCTM.ofDeterministic tm) cfg choices = [] := by
  induction T generalizing cfg with
  | zero =>
    refine ⟨[], le_rfl, rfl, rfl⟩
  | succ T ih =>
    cases hs : cfg.state with
    | none =>
      refine ⟨[], Nat.zero_le _, ?_, rfl⟩
      simp [MultiTapeTM.runFrom, Function.iterate_fixed (MultiTapeTM.step_of_halt hs)]
    | some state =>
      have hhalt' : (tm.runFrom (tm.step cfg) T).Halted := by
        simpa [MultiTapeTM.runFrom, Function.iterate_succ_apply] using hhalt
      obtain ⟨choices, hlen, hrun, hext⟩ := ih (tm.step cfg) hhalt'
      have hstep : (MultiTapeCTM.ofDeterministic tm).step? cfg 0 = some (tm.step cfg) := by
        rw [MultiTapeCTM.step?, MultiTapeCTM.actions_ofDeterministic tm cfg state hs]
        simp [MultiTapeTM.step_of_state hs]
      have hlen_act : ((MultiTapeCTM.ofDeterministic tm).actions cfg).length = 1 := by
        simp [MultiTapeCTM.actions_ofDeterministic tm cfg state hs]
      refine ⟨0 :: choices, Nat.succ_le_succ hlen, ?_, ?_⟩
      · rw [MultiTapeCTM.runBranch_cons, hstep]
        simpa [MultiTapeTM.runFrom, Function.iterate_succ_apply] using hrun
      · rw [extractBitsCfg_cons_of_state _ hs, hstep]
        simp [hlen_act, hext]

private theorem ofDeterministic_of_runBranch_halted {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {input : List Bool} {T : ℕ}
    {cfg final : Cfg k Bool State input} {choices : List ℕ}
    (hrun : (MultiTapeCTM.ofDeterministic tm).runBranch cfg choices = some final)
    (hhalt : final.Halted) (hT : (tm.runFrom cfg T).Halted) :
    final = tm.runFrom cfg T ∧
      extractBitsCfg (MultiTapeCTM.ofDeterministic tm) cfg choices = [] := by
  induction choices generalizing cfg T with
  | nil =>
    obtain rfl := Option.some.inj hrun
    refine ⟨?_, rfl⟩
    simp [MultiTapeTM.runFrom, Function.iterate_fixed (MultiTapeTM.step_of_halt hhalt)]
  | cons idx rest ih =>
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hrun
    cases hs : cfg.state with
    | none => simp [(MultiTapeCTM.ofDeterministic tm).step?_of_halted hs] at hstep
    | some state =>
      have hact := MultiTapeCTM.actions_ofDeterministic tm cfg state hs
      cases idx with
      | zero =>
        simp only [MultiTapeCTM.step?, hact, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq] at hstep
        have hnext : next = tm.step cfg := by
          rw [← hstep]
          exact (MultiTapeTM.step_of_state hs).symm
        subst hnext
        cases T with
        | zero =>
          have : cfg.state = none := hT
          simp [hs] at this
        | succ T =>
          have hT' : (tm.runFrom (tm.step cfg) T).Halted := by
            simpa [MultiTapeTM.runFrom, Function.iterate_succ_apply] using hT
          obtain ⟨hfin, hext⟩ := ih hrest hT'
          refine ⟨?_, ?_⟩
          · simpa [MultiTapeTM.runFrom, Function.iterate_succ_apply] using hfin
          · rw [extractBitsCfg_cons_of_state _ hs, MultiTapeCTM.step?, hact]
            simp [hstep, hext]
      | succ idx =>
        simp [MultiTapeCTM.step?, hact] at hstep

private theorem extractBitsCfg_guessMachine_trace (input output word : List Bool) (index : ℕ)
    (hinv : index ≤ input.length) (hlen : index + word.length = input.length) :
    extractBitsCfg MultiTapeCTM.guessMachine
        (MultiTapeCTM.GuessMachine.config input (some ()) index output hinv)
        (MultiTapeCTM.GuessMachine.trace word) = word := by
  induction word generalizing index output with
  | nil =>
    have hind : index = input.length := by omega
    subst hind
    have hstep := MultiTapeCTM.GuessMachine.step?_boundary input output 0
    have hsym := inputSymbol_eq_none_of_boundary
      (cfg := MultiTapeCTM.GuessMachine.config input (some ()) input.length output le_rfl)
      (Or.inr rfl)
    have hact : (MultiTapeCTM.guessMachine.actions
        (MultiTapeCTM.GuessMachine.config input (some ()) input.length output le_rfl)).length =
        1 := by
      have hst0 : (MultiTapeCTM.GuessMachine.config input (some ()) input.length output
          le_rfl).state = some () := rfl
      rw [MultiTapeCTM.actions, hst0, hsym]
      simp [MultiTapeCTM.guessMachine]
    have hst : (MultiTapeCTM.GuessMachine.config input (some ()) input.length output le_rfl).state
        = some () := rfl
    simp only [MultiTapeCTM.GuessMachine.trace_nil]
    rw [extractBitsCfg_cons_of_state _ hst, hstep, hact]
    simp [MultiTapeCTM.GuessMachine.config]
  | cons b rest ih =>
    have hi : index < input.length := by simp only [List.length_cons] at hlen; omega
    have hstep := MultiTapeCTM.GuessMachine.step?_inner (output := output) hi b.toNat
    have hlt : b.toNat < 2 := by cases b <;> decide
    have hbe : (b.toNat == 1) = b := by cases b <;> rfl
    have hactions : (MultiTapeCTM.guessMachine.actions
        (MultiTapeCTM.GuessMachine.config input (some ()) index output hinv)).length = 2 := by
      have hsym := inputSymbolInner (cfg := MultiTapeCTM.GuessMachine.config input (some ()) index
        output hinv) index (by simp [MultiTapeCTM.GuessMachine.config]; omega) hi
      have hst0 : (MultiTapeCTM.GuessMachine.config input (some ()) index output hinv).state =
          some () := rfl
      rw [MultiTapeCTM.actions, hst0, hsym]
      simp [MultiTapeCTM.guessMachine]
    have hst : (MultiTapeCTM.GuessMachine.config input (some ()) index output hinv).state =
        some () := rfl
    simp only [MultiTapeCTM.GuessMachine.trace_cons]
    rw [extractBitsCfg_cons_of_state _ hst, hstep, ite_eq_left_iff.mpr (fun hn => (hn hlt).elim)]
    simp only [hactions, ↓reduceIte, hbe]
    exact congrArg (b :: ·) (ih (output ++ [b]) (index + 1) (by omega) (by simp at hlen; omega))

private theorem actions_extendTapes_map {k k' : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeCTM k Bool State) (e : Fin k ↪ Fin k')
    (cfg : Config k Bool State Empty input) (extraT : Fin k' → ℤ → Option Bool)
    (extraP : Fin k' → ℤ) :
    MultiTapeCTM.actions (M.extendTapes e) (cfg.embed e extraT extraP).tapes =
      (M.actions cfg.tapes).map (extendAction · e) := by
  cases hs : cfg.tapes.state with
  | none =>
    simp [MultiTapeCTM.actions, Config.embed_state, hs]
  | some s =>
    simp only [MultiTapeCTM.actions, Config.embed_state, hs, Config.embed_inputSymbol,
      Config.embed_workTapeSymbols, MultiTapeMachine.extendTapes_tr, Functor.map, List.map_map]
    congr 1
    funext a
    cases a with
    | step act sym mv => rfl
    | query q _ => exact q.elim

private theorem runBranch_extendTapes {k k' : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeCTM k Bool State) (e : Fin k ↪ Fin k')
    (cfg : Config k Bool State Empty input) (extraT : Fin k' → ℤ → Option Bool)
    (extraP : Fin k' → ℤ) (choices : List ℕ) :
    (MultiTapeCTM.runBranch (M.extendTapes e) (cfg.embed e extraT extraP).tapes choices =
      (M.runBranch cfg.tapes choices).map (fun c =>
        ((Config.emptyOracleEquiv.symm c).embed e extraT extraP).tapes)) ∧
      (M.runBranch cfg.tapes choices ≠ none →
        extractBitsCfg (M.extendTapes e) (cfg.embed e extraT extraP).tapes choices =
        extractBitsCfg M cfg.tapes choices) := by
  induction choices generalizing cfg with
  | nil => simp [MultiTapeCTM.runBranch]; rfl
  | cons idx rest ih =>
    have hact := actions_extendTapes_map M e cfg extraT extraP
    have hstep_eq : MultiTapeCTM.step? (M.extendTapes e) (cfg.embed e extraT extraP).tapes idx =
        (M.step? cfg.tapes idx).map fun c =>
          ((Config.emptyOracleEquiv.symm c).embed e extraT extraP).tapes := by
      simp only [MultiTapeCTM.step?, hact, List.getElem?_map, Option.map_map]
      cases hget : (M.actions cfg.tapes)[idx]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        have hstep := Config.step_embed cfg e extraT extraP a Empty.elim (fun _ => default)
        exact congrArg Config.tapes hstep
    cases hst : cfg.tapes.state with
    | none =>
      have hhalt : cfg.tapes.Halted := hst
      have hhalt' : (cfg.embed e extraT extraP).tapes.Halted := by simp [Cfg.Halted, hst]
      simp [MultiTapeCTM.runBranch_cons, M.step?_of_halted hhalt,
        MultiTapeCTM.step?_of_halted (M.extendTapes e) hhalt', extractBitsCfg_halted, hst]
    | some state =>
      have hst' : (cfg.embed e extraT extraP).tapes.state = some state := by
        simp [Config.embed_state, hst]
      cases hm : M.step? cfg.tapes idx with
      | none =>
        constructor
        · simp [MultiTapeCTM.runBranch_cons, hstep_eq, hm]
        · intro hne
          simp [MultiTapeCTM.runBranch_cons, hm] at hne
      | some next =>
        let nextCfg : Config k Bool State Empty input := Config.emptyOracleEquiv.symm next
        have hnext_eq : nextCfg.tapes = next := rfl
        have hstep' : MultiTapeCTM.step? (M.extendTapes e)
            (cfg.embed e extraT extraP).tapes idx =
            some (nextCfg.embed e extraT extraP).tapes := by
          simp [hstep_eq, hm, nextCfg]
        obtain ⟨ih1, ih2⟩ := ih nextCfg
        constructor
        · simpa [MultiTapeCTM.runBranch_cons, hm, hstep', hnext_eq] using ih1
        · intro hne
          have hne' : M.runBranch nextCfg.tapes rest ≠ none := by
            simpa [MultiTapeCTM.runBranch_cons, hm, hnext_eq] using hne
          have hlen : (MultiTapeCTM.actions (M.extendTapes e)
              (cfg.embed e extraT extraP).tapes).length = (M.actions cfg.tapes).length := by
            simp [hact]
          rw [extractBitsCfg_cons_of_state _ hst', extractBitsCfg_cons_of_state _ hst, hstep', hm]
          simp only [hlen]
          split_ifs
          · exact congrArg (_ :: ·) (ih2 hne')
          · exact ih2 hne'

private theorem actions_outputToTape_map {k : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeCTM k Bool State) (cfg : Config k Bool State Empty input) :
    MultiTapeCTM.actions M.outputToTape (OutputToTape.config cfg).tapes =
      (M.actions cfg.tapes).map OutputToTape.action := by
  cases hs : cfg.tapes.state with
  | none => simp [MultiTapeCTM.actions, OutputToTape.config_state, hs]
  | some s =>
    simp only [MultiTapeCTM.actions, OutputToTape.config_state, hs, OutputToTape.config_inputSymbol,
      OutputToTape.config_workTapeSymbols, MultiTapeMachine.outputToTape_tr, Functor.map,
      List.map_map]
    congr 1
    funext a
    cases a with
    | step act sym mv => rfl
    | query q _ => exact q.elim

private theorem runBranch_outputToTape {k : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeCTM k Bool State) (cfg : Config k Bool State Empty input) (choices : List ℕ) :
    (MultiTapeCTM.runBranch M.outputToTape (OutputToTape.config cfg).tapes choices =
      (M.runBranch cfg.tapes choices).map fun c =>
        (OutputToTape.config (Config.emptyOracleEquiv.symm c)).tapes) ∧
      (M.runBranch cfg.tapes choices ≠ none →
        extractBitsCfg M.outputToTape (OutputToTape.config cfg).tapes choices =
        extractBitsCfg M cfg.tapes choices) := by
  induction choices generalizing cfg with
  | nil => simp [MultiTapeCTM.runBranch]; rfl
  | cons idx rest ih =>
    have hact := actions_outputToTape_map M cfg
    have hstep_eq : MultiTapeCTM.step? M.outputToTape (OutputToTape.config cfg).tapes idx =
        (M.step? cfg.tapes idx).map fun c =>
          (OutputToTape.config (Config.emptyOracleEquiv.symm c)).tapes := by
      simp only [MultiTapeCTM.step?, hact, List.getElem?_map, Option.map_map]
      cases hget : (M.actions cfg.tapes)[idx]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        exact congrArg Config.tapes (OutputToTape.step_config cfg a Empty.elim (fun _ => default))
    cases hst : cfg.tapes.state with
    | none =>
      have hhalt : cfg.tapes.Halted := hst
      have hhalt' : (OutputToTape.config cfg).tapes.Halted := by simp [Cfg.Halted, hst]
      simp [MultiTapeCTM.runBranch_cons, M.step?_of_halted hhalt,
        MultiTapeCTM.step?_of_halted M.outputToTape hhalt', extractBitsCfg_halted, hst]
    | some state =>
      have hst' : (OutputToTape.config cfg).tapes.state = some state := by
        simp [OutputToTape.config_state, hst]
      cases hm : M.step? cfg.tapes idx with
      | none =>
        constructor
        · simp [MultiTapeCTM.runBranch_cons, hstep_eq, hm]
        · intro hne
          simp [MultiTapeCTM.runBranch_cons, hm] at hne
      | some next =>
        let nextCfg : Config k Bool State Empty input := Config.emptyOracleEquiv.symm next
        have hnext_eq : nextCfg.tapes = next := rfl
        have hstep' : MultiTapeCTM.step? M.outputToTape (OutputToTape.config cfg).tapes idx =
            some (OutputToTape.config nextCfg).tapes := by simp [hstep_eq, hm, nextCfg]
        obtain ⟨ih1, ih2⟩ := ih nextCfg
        constructor
        · simpa [MultiTapeCTM.runBranch_cons, hm, hstep', hnext_eq] using ih1
        · intro hne
          have hne' : M.runBranch nextCfg.tapes rest ≠ none := by
            simpa [MultiTapeCTM.runBranch_cons, hm, hnext_eq] using hne
          have hlen : (MultiTapeCTM.actions M.outputToTape (OutputToTape.config cfg).tapes).length =
              (M.actions cfg.tapes).length := by simp [hact]
          rw [extractBitsCfg_cons_of_state _ hst', extractBitsCfg_cons_of_state _ hst, hstep', hm]
          simp only [hlen]
          split_ifs
          · exact congrArg (_ :: ·) (ih2 hne')
          · exact ih2 hne'

private theorem actions_inputFromTape_map {k : ℕ} {State : Type} {input outerInput : List Bool}
    (M : MultiTapeCTM k Bool State) (mark : Bool) (cfg : Config k Bool State Empty input)
    (outerPos : Fin (outerInput.length + 2)) :
    MultiTapeCTM.actions M.inputFromTape (InputFromTape.config mark cfg outerInput outerPos).tapes =
      (M.actions cfg.tapes).map (fun a => InputFromTape.action a cfg.tapes.inputSymbol
        (if cfg.tapes.inputPos.val = 0 then some mark else none)) := by
  cases hs : cfg.tapes.state with
  | none => simp [MultiTapeCTM.actions, InputFromTape.config_state, hs]
  | some s =>
    simp only [MultiTapeCTM.actions, InputFromTape.config_state, hs,
      InputFromTape.config_inputSymbol, InputFromTape.config_flagSymbol,
      InputFromTape.config_workTapeSymbols, MultiTapeMachine.inputFromTape_tr,
      Functor.map, List.map_map]
    congr 1
    funext a
    cases a with
    | step act sym mv => rfl
    | query q _ => exact q.elim

private theorem runBranch_inputFromTape {k : ℕ} {State : Type} {input outerInput : List Bool}
    (M : MultiTapeCTM k Bool State) (mark : Bool) (cfg : Config k Bool State Empty input)
    (outerPos : Fin (outerInput.length + 2)) (choices : List ℕ) :
    (MultiTapeCTM.runBranch M.inputFromTape
        (InputFromTape.config mark cfg outerInput outerPos).tapes choices =
      (M.runBranch cfg.tapes choices).map fun c =>
        (InputFromTape.config mark (Config.emptyOracleEquiv.symm c) outerInput outerPos).tapes) ∧
      (M.runBranch cfg.tapes choices ≠ none →
        extractBitsCfg M.inputFromTape
          (InputFromTape.config mark cfg outerInput outerPos).tapes choices =
        extractBitsCfg M cfg.tapes choices) := by
  induction choices generalizing cfg with
  | nil => simp [MultiTapeCTM.runBranch]; rfl
  | cons idx rest ih =>
    have hact := actions_inputFromTape_map M mark cfg outerPos
    have hstep_eq : MultiTapeCTM.step? M.inputFromTape
        (InputFromTape.config mark cfg outerInput outerPos).tapes idx =
        (M.step? cfg.tapes idx).map fun c =>
          (InputFromTape.config mark (Config.emptyOracleEquiv.symm c) outerInput
            outerPos).tapes := by
      simp only [MultiTapeCTM.step?, hact, List.getElem?_map, Option.map_map]
      cases hget : (M.actions cfg.tapes)[idx]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        exact congrArg Config.tapes
          (InputFromTape.step_config mark cfg outerInput outerPos a Empty.elim (fun _ => default))
    cases hst : cfg.tapes.state with
    | none =>
      have hhalt : cfg.tapes.Halted := hst
      have hhalt' : (InputFromTape.config mark cfg outerInput outerPos).tapes.Halted := by
        simp [Cfg.Halted, hst]
      simp [MultiTapeCTM.runBranch_cons, M.step?_of_halted hhalt,
        MultiTapeCTM.step?_of_halted M.inputFromTape hhalt', extractBitsCfg_halted, hst]
    | some state =>
      have hst' :
          (InputFromTape.config mark cfg outerInput outerPos).tapes.state = some state := by
        simp [InputFromTape.config_state, hst]
      cases hm : M.step? cfg.tapes idx with
      | none =>
        constructor
        · simp [MultiTapeCTM.runBranch_cons, hstep_eq, hm]
        · intro hne
          simp [MultiTapeCTM.runBranch_cons, hm] at hne
      | some next =>
        let nextCfg : Config k Bool State Empty input := Config.emptyOracleEquiv.symm next
        have hnext_eq : nextCfg.tapes = next := rfl
        have hstep' : MultiTapeCTM.step? M.inputFromTape
            (InputFromTape.config mark cfg outerInput outerPos).tapes idx =
            some (InputFromTape.config mark nextCfg outerInput outerPos).tapes := by
          simp [hstep_eq, hm, nextCfg]
        obtain ⟨ih1, ih2⟩ := ih nextCfg
        constructor
        · simpa [MultiTapeCTM.runBranch_cons, hm, hstep', hnext_eq] using ih1
        · intro hne
          have hne' : M.runBranch nextCfg.tapes rest ≠ none := by
            simpa [MultiTapeCTM.runBranch_cons, hm, hnext_eq] using hne
          have hlen : (MultiTapeCTM.actions M.inputFromTape
              (InputFromTape.config mark cfg outerInput outerPos).tapes).length =
              (M.actions cfg.tapes).length := by simp [hact]
          rw [extractBitsCfg_cons_of_state _ hst', extractBitsCfg_cons_of_state _ hst, hstep', hm]
          simp only [hlen]
          split_ifs
          · exact congrArg (_ :: ·) (ih2 hne')
          · exact ih2 hne'

private theorem runBranch_prependOutput {k : ℕ} {State : Type} {input : List Bool}
    (M : MultiTapeCTM k Bool State) (cfg : Cfg k Bool State input) (pre : List Bool)
    (choices : List ℕ) :
    (M.runBranch (cfg.prependOutput pre) choices =
      (M.runBranch cfg choices).map fun final => final.prependOutput pre) ∧
      (M.runBranch cfg choices ≠ none →
        extractBitsCfg M (cfg.prependOutput pre) choices = extractBitsCfg M cfg choices) := by
  induction choices generalizing cfg with
  | nil => simp [MultiTapeCTM.runBranch]
  | cons idx rest ih =>
    have hact : M.actions (cfg.prependOutput pre) = M.actions cfg := rfl
    have hstep_eq : M.step? (cfg.prependOutput pre) idx =
        (M.step? cfg idx).map fun next => next.prependOutput pre := by
      simp only [MultiTapeCTM.step?, hact]
      cases hget : (M.actions cfg)[idx]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Option.some.injEq]
        tm_step [Cfg.prependOutput]
    cases hst : cfg.state with
    | none =>
      have hhalt : cfg.Halted := hst
      have hhalt' : (cfg.prependOutput pre).Halted := hst
      simp [MultiTapeCTM.runBranch_cons, M.step?_of_halted hhalt, M.step?_of_halted hhalt',
        extractBitsCfg_halted, hst]
    | some state =>
      have hst' : (cfg.prependOutput pre).state = some state := hst
      cases hm : M.step? cfg idx with
      | none =>
        constructor
        · simp [MultiTapeCTM.runBranch_cons, hstep_eq, hm]
        · intro hne
          simp [MultiTapeCTM.runBranch_cons, hm] at hne
      | some next =>
        have hstep' : M.step? (cfg.prependOutput pre) idx = some (next.prependOutput pre) := by
          simp [hstep_eq, hm]
        obtain ⟨ih1, ih2⟩ := ih next
        constructor
        · simpa [MultiTapeCTM.runBranch_cons, hm, hstep'] using ih1
        · intro hne
          have hne' : M.runBranch next rest ≠ none := by
            simpa [MultiTapeCTM.runBranch_cons, hm] using hne
          rw [extractBitsCfg_cons_of_state _ hst', extractBitsCfg_cons_of_state _ hst, hstep', hm]
          simp only [hact]
          split_ifs
          · exact congrArg (_ :: ·) (ih2 hne')
          · exact ih2 hne'

private theorem seq_actions_left {k : ℕ} {State₀ State₁ : Type} {input : List Bool}
    (M₀ : MultiTapeCTM k Bool State₀) (M₁ : MultiTapeCTM k Bool State₁)
    (cfg : Cfg k Bool State₀ input) (h : cfg.state ≠ none) :
    MultiTapeCTM.actions (M₀.seq M₁)
        (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes =
      (M₀.actions cfg).map (fun a =>
        { a with state := some (a.state.elim (Sum.inr M₁.initial) Sum.inl) }) := by
  cases hs : cfg.state with
  | none => exact (h hs).elim
  | some s₀ =>
    have hst : (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes.state =
        some (Sum.inl s₀) := by
      change some (cfg.state.elim (Sum.inr M₁.initial) Sum.inl) = some (Sum.inl s₀)
      rw [hs]; rfl
    have hsym : (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes.inputSymbol =
        cfg.inputSymbol := rfl
    have hwork : (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes.workTapeSymbols =
        cfg.workTapeSymbols := rfl
    rw [MultiTapeCTM.actions, hst, MultiTapeCTM.actions, hs, hsym, hwork]
    dsimp only [MultiTapeMachine.seq]
    change List.map _ (List.map _ _) = List.map _ (List.map _ _)
    rw [List.map_map, List.map_map]
    congr 1
    funext a
    cases a with
    | step act sym mv => rfl
    | query q _ => exact q.elim

private theorem seq_actions_right {k : ℕ} {State₀ State₁ : Type} {input : List Bool}
    (M₀ : MultiTapeCTM k Bool State₀) (M₁ : MultiTapeCTM k Bool State₁)
    (cfg : Cfg k Bool State₁ input) :
    MultiTapeCTM.actions (M₀.seq M₁) (cfg.mapState (Option.map Sum.inr)) =
      (M₁.actions cfg).map (fun a => { a with state := a.state.map Sum.inr }) := by
  cases hs : cfg.state with
  | none =>
    have hst : (@Cfg.mapState k State₁ Bool input (State₀ ⊕ State₁)
        (Option.map Sum.inr) cfg).state = none := by
      simp only [Cfg.mapState_state, hs, Option.map_none]
    rw [MultiTapeCTM.actions, hst, MultiTapeCTM.actions, hs]; rfl
  | some s₁ =>
    have hst : (@Cfg.mapState k State₁ Bool input (State₀ ⊕ State₁)
        (Option.map Sum.inr) cfg).state = some (Sum.inr s₁) := by
      simp only [Cfg.mapState_state, hs, Option.map_some]
    have hsym : (@Cfg.mapState k State₁ Bool input (State₀ ⊕ State₁)
        (Option.map Sum.inr) cfg).inputSymbol = cfg.inputSymbol := rfl
    have hwork : (@Cfg.mapState k State₁ Bool input (State₀ ⊕ State₁)
        (Option.map Sum.inr) cfg).workTapeSymbols = cfg.workTapeSymbols := rfl
    rw [MultiTapeCTM.actions, hst, MultiTapeCTM.actions, hs, hsym, hwork]
    dsimp only [MultiTapeMachine.seq]
    change List.map _ (List.map _ _) = List.map _ (List.map _ _)
    rw [List.map_map, List.map_map]
    congr 1
    funext a
    cases a with
    | step act sym mv => rfl
    | query q _ => exact q.elim

private theorem runBranch_seq_right {k : ℕ} {State₀ State₁ : Type} {input : List Bool}
    (M₀ : MultiTapeCTM k Bool State₀) (M₁ : MultiTapeCTM k Bool State₁)
    (cfg : Cfg k Bool State₁ input) (choices : List ℕ) :
    (MultiTapeCTM.runBranch (M₀.seq M₁) (cfg.mapState (Option.map Sum.inr)) choices =
      (M₁.runBranch cfg choices).map fun final => final.mapState (Option.map Sum.inr)) ∧
      (M₁.runBranch cfg choices ≠ none →
        extractBitsCfg (M₀.seq M₁) (cfg.mapState (Option.map Sum.inr)) choices =
        extractBitsCfg M₁ cfg choices) := by
  induction choices generalizing cfg with
  | nil => simp [MultiTapeCTM.runBranch]
  | cons idx rest ih =>
    have hact : MultiTapeCTM.actions (M₀.seq M₁) (cfg.mapState (Option.map Sum.inr)) =
        (M₁.actions cfg).map (fun a => { a with state := a.state.map Sum.inr }) :=
      seq_actions_right M₀ M₁ cfg
    have hstep_eq : MultiTapeCTM.step? (M₀.seq M₁) (cfg.mapState (Option.map Sum.inr)) idx =
        (M₁.step? cfg idx).map fun next => next.mapState (Option.map Sum.inr) := by
      simp only [MultiTapeCTM.step?, hact, List.getElem?_map, Option.map_map]
      cases hget : (M₁.actions cfg)[idx]? with
      | none => rfl
      | some a =>
        simp only [Option.map_some, Function.comp_def, Option.some.injEq]
        tm_step [Cfg.mapState]
    cases hst : cfg.state with
    | none =>
      have hhalt : cfg.Halted := hst
      have hhalt' : (@Cfg.Halted k (State₀ ⊕ State₁) Bool input
          (cfg.mapState (Option.map Sum.inr))) := by
        simp [Cfg.Halted, Cfg.mapState, hst]
      have hstp1 : M₁.step? cfg idx = none := M₁.step?_of_halted hhalt idx
      have hstp2 :
          MultiTapeCTM.step? (M₀.seq M₁) (cfg.mapState (Option.map Sum.inr)) idx = none :=
        MultiTapeCTM.step?_of_halted (M₀.seq M₁) hhalt' idx
      have hst' : (cfg.mapState (Option.map Sum.inr)).state = none := hhalt'
      constructor
      · simp [MultiTapeCTM.runBranch_cons, hstp1, hstp2]
      · intro hne
        simp [MultiTapeCTM.runBranch_cons, hstp1] at hne
    | some state =>
      have hst' : (@Cfg.mapState k State₁ Bool input (State₀ ⊕ State₁) (Option.map Sum.inr)
          cfg).state = some (Sum.inr state) := by
        simp [Cfg.mapState, hst]
      cases hm : M₁.step? cfg idx with
      | none =>
        constructor
        · simp [MultiTapeCTM.runBranch_cons, hstep_eq, hm]
        · intro hne
          simp [MultiTapeCTM.runBranch_cons, hm] at hne
      | some next =>
        have hstep' : MultiTapeCTM.step? (M₀.seq M₁) (cfg.mapState (Option.map Sum.inr)) idx =
            some (next.mapState (Option.map Sum.inr)) := by simp [hstep_eq, hm]
        obtain ⟨ih1, ih2⟩ := ih next
        constructor
        · simpa [MultiTapeCTM.runBranch_cons, hm, hstep'] using ih1
        · intro hne
          have hne' : M₁.runBranch next rest ≠ none := by
            simpa [MultiTapeCTM.runBranch_cons, hm] using hne
          have hlen : (MultiTapeCTM.actions (M₀.seq M₁)
              (cfg.mapState (Option.map Sum.inr))).length = (M₁.actions cfg).length := by
            simp [hact]
          rw [extractBitsCfg_cons_of_state _ hst', extractBitsCfg_cons_of_state _ hst, hstep', hm]
          simp only [hlen]
          split_ifs
          · exact congrArg (_ :: ·) (ih2 hne')
          · exact ih2 hne'

private theorem runBranch_seq_forward {k : ℕ} {State₀ State₁ : Type} {input : List Bool}
    (M₀ : MultiTapeCTM k Bool State₀) (M₁ : MultiTapeCTM k Bool State₁)
    (cfg : Cfg k Bool State₀ input) {mid : Cfg k Bool State₀ input}
    {fin : Cfg k Bool State₁ input} {c₁ c₂ : List ℕ}
    (hc₁ : M₀.runBranch cfg c₁ = some mid) (hmid : mid.Halted)
    (hc₂ : M₁.runBranch (mid.withState (some M₁.initial)) c₂ = some fin) :
    MultiTapeCTM.runBranch (M₀.seq M₁)
        (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes (c₁ ++ c₂) =
      some (fin.mapState (Option.map Sum.inr)) ∧
      extractBitsCfg (M₀.seq M₁)
        (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes (c₁ ++ c₂) =
        extractBitsCfg M₀ cfg c₁ ++ extractBitsCfg M₁ (mid.withState (some M₁.initial)) c₂ := by
  induction c₁ generalizing cfg with
  | nil =>
    obtain rfl := Option.some.inj hc₁
    have ht : (Config.emptyOracleEquiv.symm cfg).tapes = cfg := rfl
    have hleft : (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes =
        (cfg.withState (some M₁.initial)).mapState (Option.map Sum.inr) := by
      rw [Sequential.left, ht]
      simp [Cfg.mapState, Cfg.withState, hmid]
    rw [List.nil_append, hleft]
    obtain ⟨hr, hext⟩ := runBranch_seq_right M₀ M₁ (cfg.withState (some M₁.initial)) c₂
    refine ⟨by simpa [hc₂] using hr, ?_⟩
    simpa [extractBitsCfg_nil] using hext (by simp [hc₂])
  | cons idx rest ih =>
    obtain ⟨next, hstep, hrest⟩ := Option.bind_eq_some_iff.mp hc₁
    have hne : cfg.state ≠ none := by
      intro h0
      simp [M₀.step?_of_halted h0] at hstep
    obtain ⟨s₀, hs₀⟩ := Option.ne_none_iff_exists'.mp hne
    have hact := seq_actions_left M₀ M₁ cfg hne
    obtain ⟨hlt, happ⟩ := (M₀.step?_eq_some_iff cfg next idx).mp hstep
    have hstep_seq : MultiTapeCTM.step? (M₀.seq M₁)
        (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes idx =
        some (Sequential.left M₁ (Config.emptyOracleEquiv.symm next)).tapes := by
      rw [MultiTapeCTM.step?, hact, List.getElem?_map,
        (List.getElem?_eq_some_iff.mpr ⟨hlt, rfl⟩)]
      simp only [Option.map_some, Option.some.injEq]
      rw [← happ]
      tm_step [Sequential.left, Cfg.mapState]
    obtain ⟨ih1, ih2⟩ := ih _ hrest
    refine ⟨?_, ?_⟩
    · simpa [List.cons_append, MultiTapeCTM.runBranch_cons, hstep_seq] using ih1
    · have hlen : (MultiTapeCTM.actions (M₀.seq M₁)
          (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes).length =
          (M₀.actions cfg).length := by simp [hact]
      have hlst : (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes.state =
          some (Sum.inl s₀) := by
        change some (cfg.state.elim (Sum.inr M₁.initial) Sum.inl) = some (Sum.inl s₀)
        rw [hs₀]; rfl
      simp only [List.cons_append]
      rw [extractBitsCfg_cons_of_state _ hlst, extractBitsCfg_cons_of_state _ hs₀, hstep_seq, hstep]
      simp only [hlen, ih2]
      split_ifs <;> rfl

private theorem runBranch_seq_backward {k : ℕ} {State₀ State₁ : Type} {input : List Bool}
    (M₀ : MultiTapeCTM k Bool State₀) (M₁ : MultiTapeCTM k Bool State₁)
    (cfg : Cfg k Bool State₀ input) {finalSeq : Cfg k Bool (State₀ ⊕ State₁) input}
    {c : List ℕ}
    (hrun : MultiTapeCTM.runBranch (M₀.seq M₁)
        (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes c = some finalSeq)
    (hhalt : finalSeq.Halted) :
    ∃ (c₁ c₂ : List ℕ) (mid : Cfg k Bool State₀ input) (fin : Cfg k Bool State₁ input),
      c = c₁ ++ c₂ ∧ M₀.runBranch cfg c₁ = some mid ∧ mid.Halted ∧
      M₁.runBranch (mid.withState (some M₁.initial)) c₂ = some fin ∧ fin.Halted ∧
      finalSeq = fin.mapState (Option.map Sum.inr) ∧
      extractBitsCfg (M₀.seq M₁)
        (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes c =
        extractBitsCfg M₀ cfg c₁ ++ extractBitsCfg M₁ (mid.withState (some M₁.initial)) c₂ := by
  induction c generalizing cfg with
  | nil =>
    obtain rfl := Option.some.inj hrun
    have ht : (Config.emptyOracleEquiv.symm cfg).tapes = cfg := rfl
    cases hs : cfg.state with
    | none =>
      have : (@Cfg.Halted k (State₀ ⊕ State₁) Bool input
          (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes) = false := by
        rw [Sequential.left, ht]; simp [Cfg.Halted, Cfg.mapState, hs]
      simp [Sequential.left, ht, Cfg.Halted, Cfg.mapState, hs] at hhalt
    | some s₀ =>
      simp [Sequential.left, ht, Cfg.Halted, Cfg.mapState, hs] at hhalt
  | cons idx rest ih =>
    have ht : (Config.emptyOracleEquiv.symm cfg).tapes = cfg := rfl
    cases hs : cfg.state with
    | none =>
      have hhalt0 : cfg.Halted := hs
      have hleft : (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes =
          (cfg.withState (some M₁.initial)).mapState (Option.map Sum.inr) := by
        rw [Sequential.left, ht]; simp [Cfg.mapState, Cfg.withState, hs]
      rw [hleft] at hrun
      obtain ⟨hr, hext⟩ := runBranch_seq_right M₀ M₁ (cfg.withState (some M₁.initial)) (idx :: rest)
      rw [hr, Option.map_eq_some_iff] at hrun
      obtain ⟨fin, hfin_run, hfin_eq⟩ := hrun
      have hfin_halt : fin.Halted := by
        cases hfs : fin.state with
        | none => exact hfs
        | some s₁ => simp [← hfin_eq, Cfg.Halted, Cfg.mapState, hfs] at hhalt
      refine ⟨[], idx :: rest, cfg, fin, rfl, rfl, hhalt0, hfin_run, hfin_halt, hfin_eq.symm, ?_⟩
      rw [hleft, extractBitsCfg_nil, List.nil_append]
      exact hext (by simp [hfin_run])
    | some s₀ =>
      have hne : cfg.state ≠ none := by simp [hs]
      have hact := seq_actions_left M₀ M₁ cfg hne
      obtain ⟨nextSeq, hstepSeq, hrestSeq⟩ := Option.bind_eq_some_iff.mp hrun
      obtain ⟨hltSeq, happSeq⟩ := (MultiTapeCTM.step?_eq_some_iff (M₀.seq M₁)
        _ nextSeq idx).mp hstepSeq
      have hlt0 : idx < (M₀.actions cfg).length := by simpa [hact] using hltSeq
      have hstep0 : M₀.step? cfg idx = some ((M₀.actions cfg)[idx].apply cfg) := by
        simp [MultiTapeCTM.step?, List.getElem?_eq_some_iff.mpr ⟨hlt0, rfl⟩]
      have hnextSeq_eq : nextSeq = (Sequential.left M₁
          (Config.emptyOracleEquiv.symm ((M₀.actions cfg)[idx].apply cfg))).tapes := by
        rw [← happSeq]
        simp only [hact, List.getElem_map]
        tm_step [Sequential.left, Cfg.mapState]
      rw [hnextSeq_eq] at hrestSeq
      obtain ⟨c₁, c₂, mid, fin, rfl, hc₁, hmid, hc₂, hfin, hfin_eq, hext⟩ := ih _ hrestSeq
      refine ⟨idx :: c₁, c₂, mid, fin, rfl, ?_, hmid, hc₂, hfin, hfin_eq, ?_⟩
      · simpa [MultiTapeCTM.runBranch_cons, hstep0] using hc₁
      · have hlen : (MultiTapeCTM.actions (M₀.seq M₁)
            (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes).length =
            (M₀.actions cfg).length := by simp [hact]
        have hlst : (Sequential.left M₁ (Config.emptyOracleEquiv.symm cfg)).tapes.state =
            some (Sum.inl s₀) := by
          change some (cfg.state.elim (Sum.inr M₁.initial) Sum.inl) = some (Sum.inl s₀)
          rw [hs]; rfl
        rw [extractBitsCfg_cons_of_state _ hlst, extractBitsCfg_cons_of_state _ hs, hstepSeq,
          hnextSeq_eq, hstep0]
        simp only [hlen, hext]
        split_ifs <;> rfl

private theorem runBranch_source {k₀ : ℕ} {State₀ : Type}
    (first : MultiTapeCTM k₀ Bool State₀) (k₁ : ℕ) (input : List Bool) (choices : List ℕ) :
    (MultiTapeCTM.runBranch (Composition.source first k₁)
        ((Composition.source first k₁).initialConfig input).tapes choices =
      (first.runBranch (first.initialConfig input).tapes choices).map fun c =>
        (Composition.buffer k₁ (Config.emptyOracleEquiv.symm c)).tapes) ∧
      (first.runBranch (first.initialConfig input).tapes choices ≠ none →
        extractBitsCfg (Composition.source first k₁)
          ((Composition.source first k₁).initialConfig input).tapes choices =
        extractBitsCfg first (first.initialConfig input).tapes choices) := by
  have h1 := runBranch_extendTapes first (Fin.natAddEmb k₁) (first.initialConfig input)
    (fun _ _ => none) (fun _ => 0) choices
  have h2 := runBranch_outputToTape (first.extendTapes (Fin.natAddEmb k₁))
    (Composition.reserve k₁ (first.initialConfig input)) choices
  have h3 := runBranch_extendTapes ((first.extendTapes (Fin.natAddEmb k₁)).outputToTape)
    Fin.castSuccEmb (OutputToTape.config (Composition.reserve k₁ (first.initialConfig input)))
    (fun _ _ => none) (fun _ => 0) choices
  have hinit1 : ((first.extendTapes (Fin.natAddEmb k₁)).initialConfig input) =
      (Composition.reserve k₁ (first.initialConfig input)) :=
    initialConfig_extendTapes first (Fin.natAddEmb k₁) input
  have hinit2 : ((first.extendTapes (Fin.natAddEmb k₁)).outputToTape.initialConfig input) =
      OutputToTape.config (Composition.reserve k₁ (first.initialConfig input)) := by
    rw [initialConfig_outputToTape, hinit1]
  have hinit : ((Composition.source first k₁).initialConfig input).tapes =
      ((OutputToTape.config (Composition.reserve k₁ (first.initialConfig input))).embed
        Fin.castSuccEmb (fun _ _ => none) (fun _ => 0)).tapes := by
    change (((first.extendTapes (Fin.natAddEmb k₁)).outputToTape.extendTapes
        Fin.castSuccEmb).initialConfig input).tapes = _
    rw [initialConfig_extendTapes, hinit2]
  constructor
  · rw [hinit]
    change MultiTapeCTM.runBranch
        ((first.extendTapes (Fin.natAddEmb k₁)).outputToTape.extendTapes Fin.castSuccEmb)
        ((OutputToTape.config (Composition.reserve k₁ (first.initialConfig input))).embed
          Fin.castSuccEmb (fun _ _ => none) (fun _ => 0)).tapes choices = _
    have h1' : MultiTapeCTM.runBranch (first.extendTapes (Fin.natAddEmb k₁))
        (Composition.reserve k₁ (first.initialConfig input)).tapes choices =
        (first.runBranch (first.initialConfig input).tapes choices).map fun c =>
          ((Config.emptyOracleEquiv.symm c).embed (Fin.natAddEmb k₁)
            (fun _ _ => none) (fun _ => 0)).tapes := h1.1
    rw [h3.1, h2.1, h1', Option.map_map, Option.map_map]
    rfl
  · intro hne
    have hne1 : MultiTapeCTM.runBranch (first.extendTapes (Fin.natAddEmb k₁))
        (Composition.reserve k₁ (first.initialConfig input)).tapes choices ≠ none := by
      dsimp only [Composition.reserve]
      rw [h1.1]; simpa using hne
    have hne2 : MultiTapeCTM.runBranch ((first.extendTapes (Fin.natAddEmb k₁)).outputToTape)
        (OutputToTape.config (Composition.reserve k₁ (first.initialConfig input))).tapes choices ≠
          none := by
      rw [h2.1]; simpa using hne1
    rw [hinit]
    change extractBitsCfg
        ((first.extendTapes (Fin.natAddEmb k₁)).outputToTape.extendTapes Fin.castSuccEmb)
        ((OutputToTape.config (Composition.reserve k₁ (first.initialConfig input))).embed
          Fin.castSuccEmb (fun _ _ => none) (fun _ => 0)).tapes choices = _
    have h1e : extractBitsCfg (first.extendTapes (Fin.natAddEmb k₁))
        (Composition.reserve k₁ (first.initialConfig input)).tapes choices =
        extractBitsCfg first (first.initialConfig input).tapes choices := h1.2 hne
    rw [h3.2 hne2, h2.2 hne1, h1e]

private theorem runBranch_consumer {k₀ k₁ : ℕ} {State₀ State₁ : Type} {input : List Bool}
    (second : MultiTapeCTM k₁ Bool State₁) (mark : Bool)
    (cfg₀ : Config k₀ Bool State₀ Empty input)
    (cfg₁ : Config k₁ Bool State₁ Empty cfg₀.tapes.output) (choices : List ℕ) :
    (MultiTapeCTM.runBranch (Composition.consumer second k₀)
        (Composition.consumerConfig mark cfg₀ cfg₁).tapes choices =
      (second.runBranch cfg₁.tapes choices).map fun c =>
        (Composition.consumerConfig mark cfg₀ (Config.emptyOracleEquiv.symm c)).tapes) ∧
      (second.runBranch cfg₁.tapes choices ≠ none →
        extractBitsCfg (Composition.consumer second k₀)
          (Composition.consumerConfig mark cfg₀ cfg₁).tapes choices =
        extractBitsCfg second cfg₁.tapes choices) := by
  have h1 := runBranch_extendTapes second (Fin.castAddEmb k₀) cfg₁
    (Composition.reserve k₁ cfg₀).tapes.workTapes (Composition.reserve k₁ cfg₀).tapes.workTapePos
    choices
  have h2 := runBranch_inputFromTape (second.extendTapes (Fin.castAddEmb k₀)) mark
    (cfg₁.embed (Fin.castAddEmb k₀)
      (Composition.reserve k₁ cfg₀).tapes.workTapes (Composition.reserve k₁ cfg₀).tapes.workTapePos)
    cfg₀.tapes.inputPos choices
  constructor
  · change MultiTapeCTM.runBranch ((second.extendTapes (Fin.castAddEmb k₀)).inputFromTape)
        (InputFromTape.config mark (cfg₁.embed (Fin.castAddEmb k₀)
          (Composition.reserve k₁ cfg₀).tapes.workTapes
          (Composition.reserve k₁ cfg₀).tapes.workTapePos) input cfg₀.tapes.inputPos).tapes
          choices = _
    rw [h2.1, h1.1, Option.map_map]
    rfl
  · intro hne
    have hne1 : MultiTapeCTM.runBranch (second.extendTapes (Fin.castAddEmb k₀))
        (cfg₁.embed (Fin.castAddEmb k₀) (Composition.reserve k₁ cfg₀).tapes.workTapes
          (Composition.reserve k₁ cfg₀).tapes.workTapePos).tapes choices ≠ none := by
      rw [h1.1]; simpa using hne
    change extractBitsCfg ((second.extendTapes (Fin.castAddEmb k₀)).inputFromTape)
        (InputFromTape.config mark (cfg₁.embed (Fin.castAddEmb k₀)
          (Composition.reserve k₁ cfg₀).tapes.workTapes
          (Composition.reserve k₁ cfg₀).tapes.workTapePos) input cfg₀.tapes.inputPos).tapes
          choices = _
    rw [h2.2 hne1, h1.2 hne]

private theorem runBranch_comp_forward {k₀ k₁ : ℕ} {State₀ State₁ : Type}
    (first : MultiTapeCTM k₀ Bool State₀) (second : MultiTapeCTM k₁ Bool State₁)
    (mark : Bool) (input : List Bool)
    {mid : Cfg k₀ Bool State₀ input} {fin : Cfg k₁ Bool State₁ mid.output} {c₁ c₂ : List ℕ}
    (hc₁ : first.runBranch (first.initialConfig input).tapes c₁ = some mid) (hmid : mid.Halted)
    (hc₂ : second.runBranch (second.initialConfig mid.output).tapes c₂ = some fin)
    (hfin : fin.Halted) :
    ∃ c_prep, c_prep.length ≤ mid.output.length + 4 ∧
      (second.comp first mark).runBranch ((second.comp first mark).initialConfig input).tapes
        (c₁ ++ (c_prep ++ c₂)) =
        some (Composition.finalConfig mark (Config.emptyOracleEquiv.symm mid)
          (Config.emptyOracleEquiv.symm fin)).tapes ∧
      (Composition.finalConfig mark (Config.emptyOracleEquiv.symm mid)
          (Config.emptyOracleEquiv.symm fin)).tapes.Halted ∧
      extractBitsCfg (second.comp first mark) ((second.comp first mark).initialConfig input).tapes
        (c₁ ++ (c_prep ++ c₂)) =
        extractBitsCfg first (first.initialConfig input).tapes c₁ ++
          extractBitsCfg second (second.initialConfig mid.output).tapes c₂ := by
  let midC : Config k₀ Bool State₀ Empty input := Config.emptyOracleEquiv.symm mid
  have hprepRun : (MultiTapeTM.prepareInput (k₁ + k₀) mark).runFrom
      ((Composition.buffer k₁ midC).tapes.withState
        (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)) (mid.output.length + 4) =
      (Composition.ready mark k₁ midC).tapes :=
    Composition.runFrom_prepare mark k₁ midC
  have hprepHalt : ((MultiTapeTM.prepareInput (k₁ + k₀) mark).runFrom
      ((Composition.buffer k₁ midC).tapes.withState
        (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)) (mid.output.length + 4)).Halted := by
    rw [hprepRun]; rfl
  obtain ⟨c_prep, hlen_p, hrun_p, hext_p⟩ := ofDeterministic_runBranch_of_halted
    (MultiTapeTM.prepareInput (k₁ + k₀) mark)
    ((Composition.buffer k₁ midC).tapes.withState
      (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)) hprepHalt
  rw [hprepRun] at hrun_p
  have hsrc := runBranch_source first k₁ input c₁
  have hsrc_run : MultiTapeCTM.runBranch (Composition.source first k₁)
      ((Composition.source first k₁).initialConfig input).tapes c₁ =
      some (Composition.buffer k₁ midC).tapes := by
    rw [hsrc.1, hc₁]; rfl
  have hsrc_ext : extractBitsCfg (Composition.source first k₁)
      ((Composition.source first k₁).initialConfig input).tapes c₁ =
      extractBitsCfg first (first.initialConfig input).tapes c₁ := hsrc.2 (by simp [hc₁])
  have hbuf_halt : (Composition.buffer k₁ midC).tapes.Halted := hmid
  have hready_halt : (Composition.ready mark k₁ midC).tapes.Halted := rfl
  have hstart : (Composition.ready mark k₁ midC).tapes.withState
      (some (Composition.consumer second k₀).initial) =
      (Composition.consumerConfig mark midC (second.initialConfig midC.tapes.output)).tapes :=
    congrArg Config.tapes (Composition.start_ready second mark midC)
  have hcons := runBranch_consumer second mark midC (second.initialConfig midC.tapes.output) c₂
  have hcons_run : MultiTapeCTM.runBranch (Composition.consumer second k₀)
      ((Composition.ready mark k₁ midC).tapes.withState
        (some (Composition.consumer second k₀).initial)) c₂ =
      some (Composition.consumerConfig mark midC (Config.emptyOracleEquiv.symm fin)).tapes := by
    rw [hstart, hcons.1]
    have hc2' : second.runBranch (second.initialConfig midC.tapes.output).tapes c₂ = some fin :=
      hc₂
    rw [hc2']; rfl
  have hcons_ext : extractBitsCfg (Composition.consumer second k₀)
      ((Composition.ready mark k₁ midC).tapes.withState
        (some (Composition.consumer second k₀).initial)) c₂ =
      extractBitsCfg second (second.initialConfig mid.output).tapes c₂ := by
    rw [hstart]
    have hcons2 : extractBitsCfg (Composition.consumer second k₀)
        (Composition.consumerConfig mark midC (second.initialConfig midC.tapes.output)).tapes c₂
        = extractBitsCfg second (second.initialConfig midC.tapes.output).tapes c₂ :=
      hcons.2 (by
        intro hnone
        have hc2' : second.runBranch (second.initialConfig midC.tapes.output).tapes c₂ = some fin :=
          hc₂
        rw [hc2'] at hnone
        cases hnone)
    exact hcons2
  have hcont := runBranch_seq_forward
    (MultiTapeCTM.ofDeterministic (MultiTapeTM.prepareInput (k₁ + k₀) mark))
    (Composition.consumer second k₀)
    ((Composition.buffer k₁ midC).tapes.withState
      (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀))
    hrun_p hready_halt hcons_run
  have hleft_cont : (Sequential.left (Composition.consumer second k₀)
      (Config.emptyOracleEquiv.symm
        ((Composition.buffer k₁ midC).tapes.withState
          (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)))).tapes =
      (Composition.buffer k₁ midC).tapes.withState
        (some (MultiTapeCTM.Composition.continuation second k₀ mark).initial) := rfl
  rw [hleft_cont] at hcont
  have hcomp := runBranch_seq_forward (Composition.source first k₁)
    (MultiTapeCTM.Composition.continuation second k₀ mark)
    ((Composition.source first k₁).initialConfig input).tapes
    hsrc_run hbuf_halt hcont.1
  have hleft_comp : (Sequential.left (MultiTapeCTM.Composition.continuation second k₀ mark)
      (Config.emptyOracleEquiv.symm
        ((Composition.source first k₁).initialConfig input).tapes)).tapes =
      ((second.comp first mark).initialConfig input).tapes := rfl
  rw [hleft_comp] at hcomp
  refine ⟨c_prep, hlen_p, hcomp.1, ?_, ?_⟩
  · change (fin.state.map Sum.inr).map Sum.inr = none
    rw [hfin]; rfl
  · change extractBitsCfg
        ((Composition.source first k₁).seq (MultiTapeCTM.Composition.continuation second k₀ mark))
        ((second.comp first mark).initialConfig input).tapes (c₁ ++ (c_prep ++ c₂)) = _
    have hcomp2 := hcomp.2
    have hcont2 : extractBitsCfg (MultiTapeCTM.Composition.continuation second k₀ mark)
        ((Composition.buffer k₁ midC).tapes.withState
          (some (MultiTapeCTM.Composition.continuation second k₀ mark).initial)) (c_prep ++ c₂) =
        extractBitsCfg (MultiTapeCTM.ofDeterministic (MultiTapeTM.prepareInput (k₁ + k₀) mark))
            ((Composition.buffer k₁ midC).tapes.withState
              (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)) c_prep ++
          extractBitsCfg (Composition.consumer second k₀)
            ((Composition.ready mark k₁ midC).tapes.withState
              (some (Composition.consumer second k₀).initial)) c₂ :=
      hcont.2
    rw [hcomp2, hsrc_ext, hcont2, hext_p, List.nil_append, hcons_ext]

private theorem runBranch_comp_backward {k₀ k₁ : ℕ} {State₀ State₁ : Type}
    (first : MultiTapeCTM k₀ Bool State₀) (second : MultiTapeCTM k₁ Bool State₁)
    (mark : Bool) (input : List Bool) {finalSeq : Cfg (k₁ + k₀ + 2) Bool
      (State₀ ⊕ ((MultiTapeTM.MarkWorkState ⊕ MultiTapeTM.RewindWorkState) ⊕ State₁)) input}
    {c : List ℕ}
    (hrun : (second.comp first mark).runBranch
      ((second.comp first mark).initialConfig input).tapes c = some finalSeq)
    (hhalt : finalSeq.Halted) :
    ∃ (c₁ c₂ : List ℕ) (mid : Cfg k₀ Bool State₀ input) (fin : Cfg k₁ Bool State₁ mid.output),
      first.runBranch (first.initialConfig input).tapes c₁ = some mid ∧ mid.Halted ∧
      second.runBranch (second.initialConfig mid.output).tapes c₂ = some fin ∧ fin.Halted ∧
      finalSeq.output = fin.output ∧
      extractBitsCfg (second.comp first mark)
        ((second.comp first mark).initialConfig input).tapes c =
        extractBitsCfg first (first.initialConfig input).tapes c₁ ++
          extractBitsCfg second (second.initialConfig mid.output).tapes c₂ := by
  have hleft_comp : ((second.comp first mark).initialConfig input).tapes =
      (Sequential.left (MultiTapeCTM.Composition.continuation second k₀ mark)
        (Config.emptyOracleEquiv.symm
          ((Composition.source first k₁).initialConfig input).tapes)).tapes := rfl
  rw [hleft_comp] at hrun
  obtain ⟨c₁, c_rem, midSrc, finCont, rfl, hrunSrc, hmidSrc, hrunCont, hfinCont, hfinEq,
    hextComp⟩ :=
    runBranch_seq_backward (Composition.source first k₁)
      (MultiTapeCTM.Composition.continuation second k₀ mark)
      ((Composition.source first k₁).initialConfig input).tapes hrun hhalt
  have hsrc := runBranch_source first k₁ input c₁
  rw [hsrc.1, Option.map_eq_some_iff] at hrunSrc
  obtain ⟨mid, hmidRun, hmidBuf⟩ := hrunSrc
  subst hmidBuf
  have hmidHalt : mid.Halted := hmidSrc
  let midC : Config k₀ Bool State₀ Empty input := Config.emptyOracleEquiv.symm mid
  have hleft_cont :
      (Composition.buffer k₁ midC).tapes.withState
        (some (MultiTapeCTM.Composition.continuation second k₀ mark).initial) =
      (Sequential.left (Composition.consumer second k₀)
        (Config.emptyOracleEquiv.symm
          ((Composition.buffer k₁ midC).tapes.withState
            (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)))).tapes := rfl
  rw [hleft_cont] at hrunCont
  obtain ⟨c_prep, c₂, midPrep, finCons, rfl, hrunPrep, hmidPrep, hrunCons, hfinCons, hfinContEq,
      hextCont⟩ :=
    runBranch_seq_backward
      (MultiTapeCTM.ofDeterministic (MultiTapeTM.prepareInput (k₁ + k₀) mark))
      (Composition.consumer second k₀)
      ((Composition.buffer k₁ midC).tapes.withState
        (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀))
      hrunCont hfinCont
  have hprepRun : (MultiTapeTM.prepareInput (k₁ + k₀) mark).runFrom
      ((Composition.buffer k₁ midC).tapes.withState
        (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)) (mid.output.length + 4) =
      (Composition.ready mark k₁ midC).tapes :=
    Composition.runFrom_prepare mark k₁ midC
  have hprepHalt : ((MultiTapeTM.prepareInput (k₁ + k₀) mark).runFrom
      ((Composition.buffer k₁ midC).tapes.withState
        (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)) (mid.output.length + 4)).Halted := by
    rw [hprepRun]; rfl
  obtain ⟨hmidPrepEq, hextPrep⟩ := ofDeterministic_of_runBranch_halted
    (MultiTapeTM.prepareInput (k₁ + k₀) mark) hrunPrep hmidPrep hprepHalt
  rw [hprepRun] at hmidPrepEq
  subst hmidPrepEq
  have hstart : (Composition.ready mark k₁ midC).tapes.withState
      (some (Composition.consumer second k₀).initial) =
      (Composition.consumerConfig mark midC (second.initialConfig midC.tapes.output)).tapes :=
    congrArg Config.tapes (Composition.start_ready second mark midC)
  rw [hstart] at hrunCons
  have hcons := runBranch_consumer second mark midC (second.initialConfig midC.tapes.output) c₂
  rw [hcons.1, Option.map_eq_some_iff] at hrunCons
  obtain ⟨fin, hfinRun, hfinConsEq⟩ := hrunCons
  subst hfinConsEq
  have hfinHalt : fin.Halted := hfinCons
  refine ⟨c₁, c₂, mid, fin, hmidRun, hmidHalt, hfinRun, hfinHalt, ?_, ?_⟩
  · rw [hfinEq, hfinContEq]; rfl
  · change extractBitsCfg
        ((Composition.source first k₁).seq (MultiTapeCTM.Composition.continuation second k₀ mark))
        ((second.comp first mark).initialConfig input).tapes _ = _
    have hextCont' : extractBitsCfg (MultiTapeCTM.Composition.continuation second k₀ mark)
        ((Composition.buffer k₁ midC).tapes.withState
          (some (MultiTapeCTM.Composition.continuation second k₀ mark).initial)) (c_prep ++ c₂) =
        extractBitsCfg (MultiTapeCTM.ofDeterministic (MultiTapeTM.prepareInput (k₁ + k₀) mark))
            ((Composition.buffer k₁ midC).tapes.withState
              (some (MultiTapeTM.prepareInput (k₁ + k₀) mark).q₀)) c_prep ++
          extractBitsCfg (Composition.consumer second k₀)
            ((Composition.ready mark k₁ midC).tapes.withState
              (some (Composition.consumer second k₀).initial)) c₂ := by
      change extractBitsCfg
          ((MultiTapeCTM.ofDeterministic (MultiTapeTM.prepareInput (k₁ + k₀) mark)).seq
            (Composition.consumer second k₀)) _ (c_prep ++ c₂) = _
      exact hextCont
    have hcons_ext : extractBitsCfg (Composition.consumer second k₀)
        ((Composition.ready mark k₁ midC).tapes.withState
          (some (Composition.consumer second k₀).initial)) c₂ =
        extractBitsCfg second (second.initialConfig mid.output).tapes c₂ := by
      rw [hstart]
      exact hcons.2 (by
        intro hnone
        have hfinRun' : second.runBranch (second.initialConfig midC.tapes.output).tapes c₂ =
            some fin := hfinRun
        rw [hfinRun'] at hnone
        cases hnone)
    rw [← hleft_comp] at hextComp
    rw [hextComp, hsrc.2 (by simp [hmidRun]), hextCont', hextPrep, List.nil_append, hcons_ext]

private theorem runBranch_seq_prependOutput_forward {k : ℕ} {State₀ State₁ : Type}
    (prepare : MultiTapeTM k Bool State₀) (source : MultiTapeCTM k Bool State₁)
    (input pre : List Bool) (prepareTime : ℕ)
    (hprepare : prepare.runFrom (prepare.initCfg input) prepareTime =
      wordsCfg input none (fun _ => []) pre)
    {fin : Cfg k Bool State₁ input} {c₂ : List ℕ}
    (hc₂ : source.runBranch (source.initialConfig input).tapes c₂ = some fin) (hfin : fin.Halted) :
    ∃ c₁, c₁.length ≤ prepareTime ∧
      MultiTapeCTM.runBranch ((MultiTapeCTM.ofDeterministic prepare).seq source)
        (((MultiTapeCTM.ofDeterministic prepare).seq source).initialConfig input).tapes (c₁ ++ c₂) =
        some ((fin.prependOutput pre).mapState (Option.map Sum.inr)) ∧
      (@Cfg.Halted k (State₀ ⊕ State₁) Bool input
        ((fin.prependOutput pre).mapState (Option.map Sum.inr))) ∧
      extractBitsCfg ((MultiTapeCTM.ofDeterministic prepare).seq source)
        (((MultiTapeCTM.ofDeterministic prepare).seq source).initialConfig input).tapes (c₁ ++ c₂) =
        extractBitsCfg source (source.initialConfig input).tapes c₂ := by
  have hhalt_p : (prepare.runFrom (prepare.initCfg input) prepareTime).Halted := by
    rw [hprepare]; rfl
  obtain ⟨c₁, hlen₁, hrun₁, hext₁⟩ :=
    ofDeterministic_runBranch_of_halted prepare (prepare.initCfg input) hhalt_p
  rw [hprepare] at hrun₁
  have hstart : (wordsCfg input (none : Option State₀) (fun _ => []) pre).withState
      (some source.initial) = (source.initialConfig input).tapes.prependOutput pre := by
    simp [MultiTapeMachine.initialConfig, Cfg.prependOutput, wordsCfg, Cfg.withState]
  have hpre := runBranch_prependOutput source (source.initialConfig input).tapes pre c₂
  have hc₂' : source.runBranch ((wordsCfg input (none : Option State₀) (fun _ => []) pre).withState
      (some source.initial)) c₂ = some (fin.prependOutput pre) := by
    rw [hstart, hpre.1, hc₂]; rfl
  have hseq := runBranch_seq_forward (MultiTapeCTM.ofDeterministic prepare) source
    (prepare.initCfg input) hrun₁ (by rfl) hc₂'
  have hleft : (Sequential.left source
      (Config.emptyOracleEquiv.symm (prepare.initCfg input))).tapes =
      (((MultiTapeCTM.ofDeterministic prepare).seq source).initialConfig input).tapes := rfl
  rw [hleft] at hseq
  refine ⟨c₁, hlen₁, hseq.1, ?_, ?_⟩
  · change fin.state.map Sum.inr = none
    rw [hfin]; rfl
  · rw [hseq.2, hext₁, List.nil_append, hstart, hpre.2 (by simp [hc₂])]

private theorem runBranch_seq_prependOutput_backward {k : ℕ} {State₀ State₁ : Type}
    (prepare : MultiTapeTM k Bool State₀) (source : MultiTapeCTM k Bool State₁)
    (input pre : List Bool) (prepareTime : ℕ)
    (hprepare : prepare.runFrom (prepare.initCfg input) prepareTime =
      wordsCfg input none (fun _ => []) pre)
    {finalSeq : Cfg k Bool (State₀ ⊕ State₁) input} {c : List ℕ}
    (hrun : MultiTapeCTM.runBranch ((MultiTapeCTM.ofDeterministic prepare).seq source)
        (((MultiTapeCTM.ofDeterministic prepare).seq source).initialConfig input).tapes c =
      some finalSeq) (hhalt : finalSeq.Halted) :
    ∃ (c₂ : List ℕ) (fin : Cfg k Bool State₁ input),
      source.runBranch (source.initialConfig input).tapes c₂ = some fin ∧ fin.Halted ∧
      finalSeq.output = pre ++ fin.output ∧
      extractBitsCfg ((MultiTapeCTM.ofDeterministic prepare).seq source)
        (((MultiTapeCTM.ofDeterministic prepare).seq source).initialConfig input).tapes c =
        extractBitsCfg source (source.initialConfig input).tapes c₂ := by
  have hleft : (((MultiTapeCTM.ofDeterministic prepare).seq source).initialConfig input).tapes =
      (Sequential.left source (Config.emptyOracleEquiv.symm (prepare.initCfg input))).tapes := rfl
  rw [hleft] at hrun
  obtain ⟨c₁, c₂, mid, finPre, rfl, hrun₁, hmid, hrun₂, hfinPre, hfinEq, hextSeq⟩ :=
    runBranch_seq_backward (MultiTapeCTM.ofDeterministic prepare) source (prepare.initCfg input)
      hrun hhalt
  have hhalt_p : (prepare.runFrom (prepare.initCfg input) prepareTime).Halted := by
    rw [hprepare]; rfl
  obtain ⟨hmidEq, hext₁⟩ := ofDeterministic_of_runBranch_halted prepare hrun₁ hmid hhalt_p
  rw [hprepare] at hmidEq
  subst hmidEq
  have hstart : (wordsCfg input (none : Option State₀) (fun _ => []) pre).withState
      (some source.initial) = (source.initialConfig input).tapes.prependOutput pre := by
    simp [MultiTapeMachine.initialConfig, Cfg.prependOutput, wordsCfg, Cfg.withState]
  rw [hstart] at hrun₂
  have hpre := runBranch_prependOutput source (source.initialConfig input).tapes pre c₂
  rw [hpre.1, Option.map_eq_some_iff] at hrun₂
  obtain ⟨fin, hfinRun, hfinPreEq⟩ := hrun₂
  subst hfinPreEq
  refine ⟨c₂, fin, hfinRun, hfinPre, ?_, ?_⟩
  · rw [hfinEq]; rfl
  · rw [hleft, hextSeq, hext₁, List.nil_append, hstart, hpre.2 (by simp [hfinRun])]

end TraceCombinators

section VerifierTraceMachine

private theorem exists_runBranch_of_mem_runList {k : ℕ} {Symbol State : Type}
    {input : List Symbol} (M : MultiTapeCTM k Symbol State) (fuel : ℕ)
    (cfg final : Cfg k Symbol State input) (hmem : final ∈ M.runList fuel cfg) :
    ∃ choices, choices.length ≤ fuel ∧ M.runBranch cfg choices = some final := by
  induction fuel generalizing cfg with
  | zero =>
    rw [MultiTapeCTM.runList_zero, List.mem_singleton] at hmem
    subst hmem
    exact ⟨[], le_rfl, rfl⟩
  | succ fuel ih =>
    cases hs : cfg.state with
    | none =>
      rw [M.runList_halted hs, List.mem_singleton] at hmem
      subst hmem
      exact ⟨[], Nat.zero_le _, rfl⟩
    | some s =>
      rw [M.runList_succ cfg fuel s hs, List.mem_flatMap] at hmem
      obtain ⟨action, hact, hrest⟩ := hmem
      obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hact
      obtain ⟨rest, hlen, hrun⟩ := ih _ hrest
      have hstep : M.step? cfg idx = some ((M.actions cfg)[idx].apply cfg) :=
        (M.step?_eq_some_iff cfg _ idx).mpr ⟨hlt, rfl⟩
      exact ⟨idx :: rest, Nat.succ_le_succ hlen, by simpa [MultiTapeCTM.runBranch_cons,
        hstep] using hrun⟩

/-- For any polynomial witness length `p` and polynomial-time verifier `V(x, w)`, there exists a
nonblocking fanout-`≤ 2` counting Turing machine `M` with polynomial clock `clock` such that on
every input `x`, every branch halts within `clock(|x|)` steps, and halting branches correspond
bijectively via `extractBitsCfg` to words `w` of length `p(|x|)` with output `encBool (V(x, w))`. -/
theorem exists_verifier_trace_machine (p : Polynomial ℕ)
    (verifier : List Bool × List Bool → Bool)
    (hverify : ComputableInPolyTime verifier (encPair encBits encBits) encBool) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (machine : MultiTapeCTM k Bool State)
      (clock : Polynomial ℕ), machine.Nonblocking ∧
        (∀ x (cfg : Cfg k Bool State x), (machine.actions cfg).length ≤ 2) ∧
        ∀ x,
          machine.HaltsWithin (clock.eval x.length) (Cfg.init machine.initial x) ∧
          (∀ word : List Bool, word.length = p.eval x.length →
            ∃ choices final, choices.length ≤ clock.eval x.length ∧
              machine.runBranch (Cfg.init machine.initial x) choices = some final ∧
              final.Halted ∧
              extractBitsCfg machine (Cfg.init machine.initial x) choices = word ∧
              final.output = encBool (verifier (x, word))) ∧
          (∀ choices final,
            machine.runBranch (Cfg.init machine.initial x) choices = some final →
            final.Halted →
            let word := extractBitsCfg machine (Cfg.init machine.initial x) choices
            word.length = p.eval x.length ∧ final.output = encBool (verifier (x, word))) := by
  have hprepare : ComputableInPolyTime (fun x : List Bool => p.eval x.length) encBits encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encBits)
  obtain ⟨c₁, d₁, k₁, S₁, _, tm₁, htm₁⟩ := Internal.NormalForm.polyTime hprepare
  let clk₁ : Polynomial ℕ := Polynomial.C c₁ * (Polynomial.X + 1) ^ d₁
  let M₁ := MultiTapeCTM.ofDeterministic tm₁
  let M₂ := MultiTapeCTM.guessMachine.comp M₁ true
  let clk₂ : Polynomial ℕ := clk₁ + (clk₁ + 4 + (p + 1))
  have hframe : ComputableInPolyTime (fun x : List Bool => frame x) encBits encBits :=
    (ComputableInDegree.of_frame (f := fun x : List Bool => frame x)
      (encIn := encBits) (encMid := encBits) fun _ => rfl).computableInPolyTime
  obtain ⟨c₂, d₂, k₂, S₂, _, tm₂, htm₂⟩ := Internal.NormalForm.polyTime hframe
  let clk₂f : Polynomial ℕ := Polynomial.C c₂ * (Polynomial.X + 1) ^ d₂
  let prep2 := tm₂.extendTapes (Fin.castAddEmb (0 + k₁ + 2))
  let runner2 : MultiTapeCTM (k₂ + (0 + k₁ + 2)) Bool _ := M₂.extendTapes (Fin.natAddEmb k₂)
  let M₃ : MultiTapeCTM (k₂ + (0 + k₁ + 2)) Bool _ :=
    (MultiTapeCTM.ofDeterministic prep2).seq runner2
  let clk₃ : Polynomial ℕ := clk₂f + clk₂
  obtain ⟨c₃, d₃, k₃, S₃, _, tm₃, htm₃⟩ := Internal.NormalForm.polyTime hverify
  let M₄ := (MultiTapeCTM.ofDeterministic tm₃).comp M₃ true
  let clk₃v : Polynomial ℕ := Polynomial.C c₃ * (2 * Polynomial.X + 1 + p + 1) ^ d₃
  let clk₄ : Polynomial ℕ := clk₃ + (clk₃ + 4 + clk₃v)
  have hnon1 := MultiTapeCTM.nonblocking_ofDeterministic tm₁
  have hnon2 := hnon1.comp MultiTapeCTM.GuessMachine.nonblocking true
  have hnon3 : MultiTapeCTM.Nonblocking ((MultiTapeCTM.ofDeterministic prep2).seq runner2) :=
    (MultiTapeCTM.nonblocking_ofDeterministic prep2).seq (hnon2.extendTapes (Fin.natAddEmb k₂))
  have hnon4 := hnon3.comp (MultiTapeCTM.nonblocking_ofDeterministic tm₃) true
  have hbd1 : ∀ x (cfg : Cfg k₁ Bool S₁ x), (M₁.actions cfg).length ≤ 2 := fun x cfg =>
    (actions_ofDeterministic_le_one tm₁ x cfg).trans (by decide)
  have hbd2 : ∀ x (cfg : Cfg _ Bool _ x), (M₂.actions cfg).length ≤ 2 :=
    actions_comp_le _ _ true (by decide) hbd1 actions_guessMachine_le_two
  have hbd3 : ∀ x (cfg : Cfg _ Bool _ x), (M₃.actions cfg).length ≤ 2 :=
    actions_seq_le _ _
      (fun x cfg => (actions_ofDeterministic_le_one prep2 x cfg).trans (by decide))
      (actions_extendTapes_le _ _ hbd2)
  have hbd4 : ∀ x (cfg : Cfg _ Bool _ x), (M₄.actions cfg).length ≤ 2 :=
    actions_comp_le _ _ true (by decide) hbd3 fun x cfg =>
      (actions_ofDeterministic_le_one tm₃ x cfg).trans (by decide)
  refine ⟨_, _, inferInstance, M₄, clk₄, hnon4, hbd4, fun x => ?_⟩
  have hinit1 : tm₁.runFrom (tm₁.initCfg x) (clk₁.eval x.length) =
      wordsCfg x none (fun _ => []) (encUnary (p.eval x.length)) := by
    have hrun1 := (htm₁ x).runFrom_initCfg_eq
    simpa only [clk₁, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, encUnary_apply, encBits_apply] using hrun1
  have hhalt1 : M₁.HaltsWithin (clk₁.eval x.length) (Cfg.init M₁.initial x) := by
    rw [MultiTapeCTM.haltsWithin_ofDeterministic_iff]
    change (tm₁.runFrom (tm₁.initCfg x) _).Halted
    rw [hinit1]; rfl
  have hhalt2 : M₂.HaltsWithin (clk₂.eval x.length) (Cfg.init M₂.initial x) := by
    simp only [clk₂, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one]
    refine MultiTapeCTM.HaltsWithin.comp M₁ MultiTapeCTM.guessMachine hnon1
      MultiTapeCTM.GuessMachine.nonblocking true x _ _ hhalt1 fun result hr => ?_
    have hr' : result ∈ M₁.runList (clk₁.eval x.length) (Cfg.init M₁.initial x) := hr
    rw [MultiTapeCTM.runList_ofDeterministic] at hr'
    change result ∈ [tm₁.runFrom (tm₁.initCfg x) (clk₁.eval x.length)] at hr'
    rw [hinit1, List.mem_singleton] at hr'
    subst hr'
    have hw := MultiTapeCTM.GuessMachine.haltsWithin (encUnary (p.eval x.length))
    simpa only [wordsCfg, encUnary_apply, List.length_replicate,
      MultiTapeMachine.initialConfig] using hw
  have hprep2 : prep2.runFrom (prep2.initCfg x) (clk₂f.eval x.length) =
      wordsCfg x none (fun _ => []) (frame x) := by
    have hp := ((htm₂ x).extendTapes (Fin.castAddEmb (0 + k₁ + 2))).runFrom_initCfg_eq
    simpa only [clk₂f, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, encBits_apply] using hp
  have hrunner2 : runner2.HaltsWithin (clk₂.eval x.length) (Cfg.init runner2.initial x) := by
    have h := MultiTapeCTM.HaltsWithin.embed hnon2 (Fin.natAddEmb k₂)
      (M₂.initialConfig x) (fun _ _ => none) (fun _ => 0) _ hhalt2
    have hinit_ext : (runner2.initialConfig x).tapes =
        ((M₂.initialConfig x).embed (Fin.natAddEmb k₂) (fun _ _ => none) (fun _ => 0)).tapes :=
      congrArg MultiTapeMachine.Config.tapes
        (MultiTapeMachine.initialConfig_extendTapes M₂ (Fin.natAddEmb k₂) x)
    rw [← hinit_ext] at h
    exact h
  have hhalt3 : M₃.HaltsWithin (clk₃.eval x.length) (Cfg.init M₃.initial x) := by
    dsimp only [M₃, clk₃]
    rw [Polynomial.eval_add]
    exact MultiTapeCTM.haltsWithin_seq_prependOutput prep2 runner2 (hnon2.extendTapes _) x
      (frame x) _ _ hprep2 hrunner2
  have hnative (word : List Bool) (hword : word.length = p.eval x.length) :
      tm₃.runFrom (tm₃.initCfg (encPair encBits encBits (x, word))) (clk₃v.eval x.length) =
        wordsCfg (encPair encBits encBits (x, word)) none (fun _ => [])
          (encBool (verifier (x, word))) := by
    have htime : c₃ * ((encPair encBits encBits (x, word)).length + 1) ^ d₃ ≤
        clk₃v.eval x.length := by
      have hlen_pair : (encPair encBits encBits (x, word)).length =
          2 * x.length + 1 + word.length := by
        simp [encPair_apply, encBits_apply]
      simp only [clk₃v, hlen_pair, hword, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
        Polynomial.eval_one]
      exact le_rfl
    exact ((htm₃ (x, word)).mono htime le_rfl).runFrom_initCfg_eq
  -- Stage 1: trace spec for M₂
  have hm2_fwd (word : List Bool) (hword : word.length = p.eval x.length) :
      ∃ c final, c.length ≤ clk₂.eval x.length ∧
        M₂.runBranch (Cfg.init M₂.initial x) c = some final ∧ final.Halted ∧
        extractBitsCfg M₂ (Cfg.init M₂.initial x) c = word ∧ final.output = word := by
    have hinit1_halt : (tm₁.runFrom (tm₁.initCfg x) (clk₁.eval x.length)).Halted := by
      rw [hinit1]; rfl
    obtain ⟨c₁, hlen₁, hrun₁, hext₁⟩ :=
      ofDeterministic_runBranch_of_halted tm₁ (tm₁.initCfg x) hinit1_halt
    rw [hinit1] at hrun₁
    have hguess : MultiTapeCTM.guessMachine.runBranch
        (MultiTapeCTM.guessMachine.initialConfig
          (@wordsCfg k₁ S₁ Bool x none (fun _ => []) (encUnary (p.eval x.length))).output).tapes
        (MultiTapeCTM.GuessMachine.trace word) =
        some (MultiTapeCTM.GuessMachine.config (encUnary (p.eval x.length)) none
          (encUnary (p.eval x.length)).length word le_rfl) :=
      ((MultiTapeCTM.GuessMachine.runBranch_halted_iff (encUnary (p.eval x.length))
        (MultiTapeCTM.GuessMachine.trace word) _).mpr ⟨word, by simp [hword], rfl, rfl⟩).1
    have hext_g : extractBitsCfg MultiTapeCTM.guessMachine
        (MultiTapeCTM.guessMachine.initialConfig (encUnary (p.eval x.length))).tapes
        (MultiTapeCTM.GuessMachine.trace word) = word := by
      change extractBitsCfg MultiTapeCTM.guessMachine
        (Cfg.init MultiTapeCTM.guessMachine.initial (encUnary (p.eval x.length))) _ = _
      rw [MultiTapeCTM.GuessMachine.init_eq_config]
      exact extractBitsCfg_guessMachine_trace _ [] word 0 (Nat.zero_le _) (by simp [hword])
    obtain ⟨c_p, hlen_p, hrun2, hhalt2', hext2⟩ :=
      runBranch_comp_forward M₁ MultiTapeCTM.guessMachine true x hrun₁ (by rfl) hguess (by rfl)
    refine ⟨c₁ ++ (c_p ++ MultiTapeCTM.GuessMachine.trace word), _, ?_, hrun2, hhalt2', ?_, rfl⟩
    · simp only [List.length_append, MultiTapeCTM.GuessMachine.length_trace, hword, clk₂,
        Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_one]
      have hlen_out1 := length_output_le_of_runBranch (MultiTapeCTM.ofDeterministic tm₁) hrun₁
      have hinit_out : (tm₁.initCfg x).output = [] := rfl
      simp only [wordsCfg, hinit_out, encUnary_apply, List.length_replicate,
        List.length_nil, Nat.zero_add] at hlen_out1
      simp only [wordsCfg, encUnary_apply, List.length_replicate] at hlen_p
      omega
    · change extractBitsCfg (MultiTapeCTM.guessMachine.comp M₁ true)
          ((MultiTapeCTM.guessMachine.comp M₁ true).initialConfig x).tapes _ = word
      rw [hext2]
      have hext₁' : extractBitsCfg M₁ (M₁.initialConfig x).tapes c₁ = [] := hext₁
      rw [hext₁', List.nil_append]
      exact hext_g
  have hm2_bwd (c : List ℕ) (final : Cfg _ Bool _ x)
      (hrun : M₂.runBranch (Cfg.init M₂.initial x) c = some final) (hhalt : final.Halted) :
      let word := extractBitsCfg M₂ (Cfg.init M₂.initial x) c
      word.length = p.eval x.length ∧ final.output = word := by
    obtain ⟨c₁, c₂, mid, fin, hrun₁, hmid, hrun₂, hfin, hout, hext⟩ :=
      runBranch_comp_backward M₁ MultiTapeCTM.guessMachine true x hrun hhalt
    have hinit1_halt : (tm₁.runFrom (tm₁.initCfg x) (clk₁.eval x.length)).Halted := by
      rw [hinit1]; rfl
    obtain ⟨hmidEq, hext₁⟩ := ofDeterministic_of_runBranch_halted tm₁ hrun₁ hmid hinit1_halt
    change mid = tm₁.runFrom (tm₁.initCfg x) (clk₁.eval x.length) at hmidEq
    rw [hinit1] at hmidEq
    subst hmidEq
    have hgb := (MultiTapeCTM.GuessMachine.runBranch_halted_iff (encUnary (p.eval x.length)) c₂
      fin).mp ⟨hrun₂, hfin⟩
    obtain ⟨w, hwlen, rfl, rfl⟩ := hgb
    have hext_g : extractBitsCfg MultiTapeCTM.guessMachine
        (MultiTapeCTM.guessMachine.initialConfig (encUnary (p.eval x.length))).tapes
        (MultiTapeCTM.GuessMachine.trace w) = w := by
      change extractBitsCfg MultiTapeCTM.guessMachine
        (Cfg.init MultiTapeCTM.guessMachine.initial (encUnary (p.eval x.length))) _ = _
      rw [MultiTapeCTM.GuessMachine.init_eq_config]
      exact extractBitsCfg_guessMachine_trace _ [] w 0 (Nat.zero_le _) (by simpa using hwlen)
    have hword_eq : extractBitsCfg M₂ (Cfg.init M₂.initial x) c = w := by
      change extractBitsCfg (MultiTapeCTM.guessMachine.comp M₁ true)
          ((MultiTapeCTM.guessMachine.comp M₁ true).initialConfig x).tapes c = w
      rw [hext, hext₁, List.nil_append]
      exact hext_g
    rw [hword_eq]
    exact ⟨by simpa [encUnary_apply, List.length_replicate] using hwlen, hout⟩
  -- Stage 2: trace spec for M₃
  have hm3_fwd (word : List Bool) (hword : word.length = p.eval x.length) :
      ∃ c final, c.length ≤ clk₃.eval x.length ∧
        M₃.runBranch (Cfg.init M₃.initial x) c = some final ∧ final.Halted ∧
        extractBitsCfg M₃ (Cfg.init M₃.initial x) c = word ∧
        final.output = encPair encBits encBits (x, word) := by
    obtain ⟨c₂, fin₂, hlen₂, hrun₂, hhalt₂, hext₂, hout₂⟩ := hm2_fwd word hword
    have hrun_ext := runBranch_extendTapes M₂ (Fin.natAddEmb k₂) (M₂.initialConfig x)
      (fun _ _ => none) (fun _ => 0) c₂
    have hinit_ext : (runner2.initialConfig x).tapes =
        ((M₂.initialConfig x).embed (Fin.natAddEmb k₂) (fun _ _ => none) (fun _ => 0)).tapes := by
      have hi := MultiTapeMachine.initialConfig_extendTapes M₂ (Fin.natAddEmb k₂) x
      exact congrArg MultiTapeMachine.Config.tapes hi
    have hrun_r : runner2.runBranch (runner2.initialConfig x).tapes c₂ =
        some ((Config.emptyOracleEquiv.symm fin₂).embed (Fin.natAddEmb k₂)
          (fun _ _ => none) (fun _ => 0)).tapes := by
      change MultiTapeCTM.runBranch (M₂.extendTapes (Fin.natAddEmb k₂))
          (runner2.initialConfig x).tapes c₂ = _
      rw [hinit_ext, hrun_ext.1]
      have hrun2' : M₂.runBranch (M₂.initialConfig x).tapes c₂ = some fin₂ := hrun₂
      rw [hrun2']; rfl
    have hext_r : extractBitsCfg runner2 (runner2.initialConfig x).tapes c₂ = word := by
      change extractBitsCfg (M₂.extendTapes (Fin.natAddEmb k₂))
          (runner2.initialConfig x).tapes c₂ = word
      have hne2 : M₂.runBranch (M₂.initialConfig x).tapes c₂ ≠ none := by
        change M₂.runBranch (Cfg.init M₂.initial x) c₂ ≠ none
        rw [hrun₂]; simp
      rw [hinit_ext, hrun_ext.2 hne2]
      exact hext₂
    obtain ⟨c₁, hlen₁, hrun₃, hhalt₃, hext₃⟩ :=
      runBranch_seq_prependOutput_forward prep2 runner2 x (frame x) (clk₂f.eval x.length) hprep2
        hrun_r hhalt₂
    refine ⟨c₁ ++ c₂, _, ?_, hrun₃, hhalt₃, ?_, ?_⟩
    · simp only [List.length_append, clk₃, Polynomial.eval_add]
      omega
    · change extractBitsCfg ((MultiTapeCTM.ofDeterministic prep2).seq runner2)
          (((MultiTapeCTM.ofDeterministic prep2).seq runner2).initialConfig x).tapes _ = _
      rw [hext₃, hext_r]
    · have hout₂' : (Config.emptyOracleEquiv.symm fin₂).tapes.output = word := hout₂
      simp only [Cfg.mapState_output, Cfg.prependOutput_output, Config.embed_output, hout₂',
        encPair_apply, encBits_apply]
  have hm3_bwd (c : List ℕ) (final : Cfg _ Bool _ x)
      (hrun : M₃.runBranch (Cfg.init M₃.initial x) c = some final) (hhalt : final.Halted) :
      let word := extractBitsCfg M₃ (Cfg.init M₃.initial x) c
      word.length = p.eval x.length ∧ final.output = encPair encBits encBits (x, word) := by
    obtain ⟨c₂, finR, hrunR, hfinR, houtR, hextR⟩ :=
      runBranch_seq_prependOutput_backward prep2 runner2 x (frame x) (clk₂f.eval x.length) hprep2
        hrun hhalt
    have hrun_ext := runBranch_extendTapes M₂ (Fin.natAddEmb k₂) (M₂.initialConfig x)
      (fun _ _ => none) (fun _ => 0) c₂
    have hinit_ext : (runner2.initialConfig x).tapes =
        ((M₂.initialConfig x).embed (Fin.natAddEmb k₂) (fun _ _ => none) (fun _ => 0)).tapes := by
      have hi := MultiTapeMachine.initialConfig_extendTapes M₂ (Fin.natAddEmb k₂) x
      exact congrArg MultiTapeMachine.Config.tapes hi
    change MultiTapeCTM.runBranch (M₂.extendTapes (Fin.natAddEmb k₂))
        (runner2.initialConfig x).tapes c₂ = some finR at hrunR
    rw [hinit_ext, hrun_ext.1, Option.map_eq_some_iff] at hrunR
    obtain ⟨fin₂, hrun₂, hfinEq⟩ := hrunR
    subst hfinEq
    have hfin2_halt : fin₂.Halted := hfinR
    obtain ⟨hlen₂, hout₂⟩ := hm2_bwd c₂ fin₂ hrun₂ hfin2_halt
    have hword_eq : extractBitsCfg M₃ (Cfg.init M₃.initial x) c =
        extractBitsCfg M₂ (Cfg.init M₂.initial x) c₂ := by
      change extractBitsCfg ((MultiTapeCTM.ofDeterministic prep2).seq runner2)
          (((MultiTapeCTM.ofDeterministic prep2).seq runner2).initialConfig x).tapes c = _
      rw [hextR]
      change extractBitsCfg (M₂.extendTapes (Fin.natAddEmb k₂))
          (runner2.initialConfig x).tapes c₂ = _
      have hne2 : M₂.runBranch (M₂.initialConfig x).tapes c₂ ≠ none := by
        have hrun2' : M₂.runBranch (Cfg.init M₂.initial x) c₂ = some fin₂ := hrun₂
        change M₂.runBranch (Cfg.init M₂.initial x) c₂ ≠ none
        rw [hrun2']; simp
      rw [hinit_ext, hrun_ext.2 hne2]
      rfl
    refine ⟨by rw [hword_eq]; exact hlen₂, ?_⟩
    rw [houtR, hword_eq]
    have hout₂' : (Config.emptyOracleEquiv.symm fin₂).tapes.output =
        extractBitsCfg M₂ (Cfg.init M₂.initial x) c₂ := hout₂
    simpa [encPair_apply, encBits_apply] using congrArg (frame x ++ ·) hout₂'
  -- Stage 3: combine HaltsWithin + forward/backward for M₄
  have hhalt4 : M₄.HaltsWithin (clk₄.eval x.length) (Cfg.init M₄.initial x) := by
    simp only [clk₄, Polynomial.eval_add, Polynomial.eval_ofNat]
    refine MultiTapeCTM.HaltsWithin.comp M₃ (MultiTapeCTM.ofDeterministic tm₃) hnon3
      (MultiTapeCTM.nonblocking_ofDeterministic tm₃) true x _ _ hhalt3 fun result hr => ?_
    obtain ⟨c, _, hrun_c⟩ := exists_runBranch_of_mem_runList M₃ (clk₃.eval x.length)
      (Cfg.init M₃.initial x) result hr
    have hres_halt : result.Halted := hhalt3.halted_of_mem_runList hr
    obtain ⟨hwlen, hwout⟩ := hm3_bwd c result hrun_c hres_halt
    rw [hwout, MultiTapeCTM.haltsWithin_ofDeterministic_iff]
    change (tm₃.runFrom (tm₃.initCfg (encPair encBits encBits
      (x, extractBitsCfg M₃ (Cfg.init M₃.initial x) c))) _).Halted
    rw [hnative _ hwlen]; rfl
  refine ⟨hhalt4, ?_, ?_⟩
  · intro word hword
    obtain ⟨c₃, fin₃, hlen₃, hrun₃, hhalt₃, hext₃, hout₃⟩ := hm3_fwd word hword
    have hnat_halt : (tm₃.runFrom (tm₃.initCfg fin₃.output) (clk₃v.eval x.length)).Halted := by
      rw [hout₃, hnative word hword]; rfl
    obtain ⟨cv, hlen_v, hrun_v, hext_v⟩ :=
      ofDeterministic_runBranch_of_halted tm₃ (tm₃.initCfg fin₃.output) hnat_halt
    obtain ⟨c_p, hlen_p, hrun₄, hhalt₄, hext₄⟩ :=
      runBranch_comp_forward M₃ (MultiTapeCTM.ofDeterministic tm₃) true x
        hrun₃ hhalt₃ hrun_v hnat_halt
    refine ⟨c₃ ++ (c_p ++ cv), _, ?_, hrun₄, hhalt₄, ?_, ?_⟩
    · simp only [List.length_append, clk₄, Polynomial.eval_add, Polynomial.eval_ofNat]
      have h3le : c₃.length ≤ clk₃.eval x.length := hlen₃
      have hlen_out3 : fin₃.output.length ≤ clk₃.eval x.length := by
        have hle := length_output_le_of_runBranch M₃ hrun₃
        simp only [Cfg.init, List.length_nil, Nat.zero_add] at hle
        exact hle.trans h3le
      have hp_le : c_p.length ≤ fin₃.output.length + 4 := hlen_p
      omega
    · change extractBitsCfg ((MultiTapeCTM.ofDeterministic tm₃).comp M₃ true)
          (((MultiTapeCTM.ofDeterministic tm₃).comp M₃ true).initialConfig x).tapes _ = word
      rw [hext₄]
      change extractBitsCfg M₃ (Cfg.init M₃.initial x) c₃ ++
          extractBitsCfg (MultiTapeCTM.ofDeterministic tm₃) (tm₃.initCfg fin₃.output) cv = word
      rw [hext₃, hext_v, List.append_nil]
    · change (tm₃.runFrom (tm₃.initCfg fin₃.output) (clk₃v.eval x.length)).output =
        encBool (verifier (x, word))
      rw [hout₃, hnative word hword]
      rfl
  · intro c final hrun hhalt
    obtain ⟨c₃, cv, mid₃, finv, hrun₃, hmid₃, hrunv, hfinv, hout, hext⟩ :=
      runBranch_comp_backward M₃ (MultiTapeCTM.ofDeterministic tm₃) true x hrun hhalt
    obtain ⟨hwlen, hwout⟩ := hm3_bwd c₃ mid₃ hrun₃ hmid₃
    have hnat_halt : (tm₃.runFrom (tm₃.initCfg mid₃.output) (clk₃v.eval x.length)).Halted := by
      rw [hwout, hnative _ hwlen]; rfl
    obtain ⟨hfinvEq, hextv⟩ := ofDeterministic_of_runBranch_halted tm₃ hrunv hfinv hnat_halt
    have hword_eq : extractBitsCfg M₄ (Cfg.init M₄.initial x) c =
        extractBitsCfg M₃ (Cfg.init M₃.initial x) c₃ := by
      change extractBitsCfg ((MultiTapeCTM.ofDeterministic tm₃).comp M₃ true)
          (((MultiTapeCTM.ofDeterministic tm₃).comp M₃ true).initialConfig x).tapes c = _
      rw [hext, hextv, List.append_nil]
      rfl
    refine ⟨by rw [hword_eq]; exact hwlen, ?_⟩
    rw [hout, hfinvEq, hwout]
    change (tm₃.runFrom (tm₃.initCfg (encPair encBits encBits
        (x, extractBitsCfg M₃ (Cfg.init M₃.initial x) c₃))) (clk₃v.eval x.length)).output = _
    rw [hnative _ hwlen, hword_eq]
    rfl

end VerifierTraceMachine

end Papers.lipics_mfcs_2025_43
