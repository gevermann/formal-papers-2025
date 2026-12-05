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

public import Papers.arxiv_2512_09374.OracleCatalyticAuxGen
public import Papers.arxiv_2512_09374.OracleCatalyticFreeSlice
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Streaming Non-Adaptive Oracle Catalytic Logspace and `PSPACE` SAT Solver Core

This module provides the shared foundation for the Unique-SAT Lemma (`oracle.tex:248-254`) and
Theorem `thm:fsat` (`oracle.tex:266-275`):

* `CatalyticNonAdaptiveStreamMachine`, `CLNonAdaptiveRoundsStreamFun`,
  `CLNonAdaptiveRoundsStreamSearch`, `CLNonAdaptiveRoundsStreamSearchNP`: the `k`-round
  non-adaptive `CL^A_{k-round}` model equipped with a persistent one-way write-only output tape
  (matching `oracle.tex:260, 272`), together with `CLNonAdaptiveRoundsFun.toStream`.
* `oracle_uniqueSAT_q3_typo_witness`: compiling witness for the printed `q_3` weight-shift typo in
  `oracle.tex:260` (documented in `README.md` `## Formalization Notes`).
* `satCanonical`, `uniqueExt`, `uniqueUnsat`, `UniqueSatisfyingOnVars`, and
  `length_encCNF_uniqueExt_le`: canonical SAT assignment encoding and `φ ∧ φ'` unique-SAT
  extension.
* `satStage1Out` and `satStage1_inPolySpace`: deterministic polynomial-space brute-force SAT
  witness finder built via `ComputableInSpace.loopWith_of_invariant` for Stage 1 of the two-round
  catalytic algorithms.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Logic.PL

/-! ### 1. Persistent One-Way Write-Only Output-Tape Extension of `CL^A_{k-round}` -/

section StreamingModel

/-- Split a stage output `frame u ++ chunk` into its `O(log n)` handoff state `u` and its
persistent write-only output-tape chunk `chunk`. -/
@[expose] def splitPairBits (w : List Bool) : List Bool × List Bool :=
  (unframe w, dropFrame w)

theorem splitPairBits_encPair (u chunk : List Bool) :
    splitPairBits (encPair encBits encBits (u, chunk)) = (u, chunk) := by
  unfold splitPairBits
  change (unframe (frame u ++ chunk), dropFrame (frame u ++ chunk)) = (u, chunk)
  rw [unframe_frame_append, dropFrame_frame_append]

theorem splitPairBits_nil : splitPairBits [] = ([], []) := rfl

/-- One `1way-inplaceFL` answer-processing step equipped with an `FL` write-only output emitter
(`oracle.tex:260, 272`). -/
structure OneWayInPlaceStreamStep extends OneWayInPlaceRoundStep where
  /-- `FL` write-only output chunk appended during this step (never read back). -/
  emitFn : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool → List Bool
  /-- `FL` witness for `emitFn`. -/
  emit_inLogSpace : ComputableInLogSpace emitFn
    (encPair (encPair (encPair encBits encBits) (encPair encNat encBool)) encBits) encBits

/-- Embed any `OneWayInPlaceRoundStep` with empty output emissions. -/
def OneWayInPlaceRoundStep.toStream (S : OneWayInPlaceRoundStep) : OneWayInPlaceStreamStep :=
  { S with
    emitFn := fun _ => []
    emit_inLogSpace := ComputableInLogSpace.const [] }

/-- One non-adaptive oracle round with persistent one-way write-only output streaming. -/
structure NonAdaptiveStreamRound where
  /-- `FL` query-list generator mapping `((x, u), τ)` to `[q_1, ..., q_m]`. -/
  qGen : (List Bool × List Bool) × List Bool → List (List Bool)
  /-- `FL` witness for `qGen`. -/
  qGen_inLogSpace : ComputableInLogSpace qGen
    (encPair (encPair encBits encBits) encBits) (encList encBits)
  /-- Initial `1way-inplaceFL` step before reading the first answer bit. -/
  initStep : OneWayInPlaceStreamStep
  /-- Per-answer `1way-inplaceFL` step executed once per answer bit left-to-right. -/
  ansStep : OneWayInPlaceStreamStep

/-- Embed any `NonAdaptiveRound` into `NonAdaptiveStreamRound`. -/
def NonAdaptiveRound.toStream (R : NonAdaptiveRound) : NonAdaptiveStreamRound where
  qGen := R.qGen
  qGen_inLogSpace := R.qGen_inLogSpace
  initStep := R.initStep.toStream
  ansStep := R.ansStep.toStream

/-- Apply one `OneWayInPlaceStreamStep` to `(u, τ, out)`. -/
@[expose] def OneWayInPlaceStreamStep.apply (S : OneWayInPlaceStreamStep) (x : List Bool)
    (idx : ℕ) (bit : Bool) (u τ out : List Bool) : List Bool × List Bool × List Bool :=
  let aux := encPair (encPair encBits encBits) (encPair encNat encBool) ((x, u), (idx, bit))
  (S.stateFn (((x, u), (idx, bit)), τ), S.tapeFn (aux, τ),
    out ++ S.emitFn (((x, u), (idx, bit)), τ))

theorem OneWayInPlaceStreamStep.apply_eq (S : OneWayInPlaceStreamStep) (x : List Bool)
    (idx : ℕ) (bit : Bool) (u τ out : List Bool) :
    S.apply x idx bit u τ out =
      (S.stateFn (((x, u), (idx, bit)), τ),
        S.tapeFn (encPair (encPair encBits encBits) (encPair encNat encBool)
          ((x, u), (idx, bit)), τ),
        out ++ S.emitFn (((x, u), (idx, bit)), τ)) := rfl

theorem OneWayInPlaceStreamStep.apply_tape_length (S : OneWayInPlaceStreamStep) (x : List Bool)
    (idx : ℕ) (bit : Bool) (u τ out : List Bool) :
    (S.apply x idx bit u τ out).2.1.length = τ.length :=
  S.tape_oneWay.1 _

/-- Process a list of answer bits left-to-right, accumulating write-only output chunks. -/
@[expose] def NonAdaptiveStreamRound.processAnswers (R : NonAdaptiveStreamRound)
    (x u τ out : List Bool) (ans : List Bool) : List Bool × List Bool × List Bool :=
  let init := R.initStep.apply x 0 false u τ out
  ans.zipIdx.foldl (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init

theorem NonAdaptiveStreamRound.processAnswers_eq (R : NonAdaptiveStreamRound)
    (x u τ out ans : List Bool) :
    R.processAnswers x u τ out ans =
      ans.zipIdx.foldl (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2)
        (R.initStep.apply x 0 false u τ out) := rfl

theorem NonAdaptiveStreamRound.processAnswers_tape_length (R : NonAdaptiveStreamRound)
    (x u τ out ans : List Bool) : (R.processAnswers x u τ out ans).2.1.length = τ.length := by
  unfold processAnswers
  have hfold : ∀ (l : List (Bool × ℕ)) (st : List Bool × List Bool × List Bool),
      st.2.1.length = τ.length →
      (l.foldl (fun s p => R.ansStep.apply x p.2 p.1 s.1 s.2.1 s.2.2) st).2.1.length =
        τ.length := by
    intro l
    induction l with
    | nil => intro st h; exact h
    | cons a l ih =>
      intro st h
      exact ih _ ((R.ansStep.apply_tape_length x a.2 a.1 st.1 st.2.1 st.2.2).trans h)
  exact hfold _ _ (R.initStep.apply_tape_length x 0 false u τ out)

/-- Execute one complete `NonAdaptiveStreamRound` against oracle `A`. -/
@[expose] noncomputable def NonAdaptiveStreamRound.exec (R : NonAdaptiveStreamRound)
    (A : Set (List Bool)) (x u τ out : List Bool) : List Bool × List Bool × List Bool :=
  let _ := Classical.propDecidable
  let qs := R.qGen ((x, u), τ)
  R.processAnswers x u τ out (qs.map fun q => decide (q ∈ A))

theorem NonAdaptiveStreamRound.exec_eq (R : NonAdaptiveStreamRound)
    (A : Set (List Bool)) (x u τ out : List Bool) :
    R.exec A x u τ out =
      R.processAnswers x u τ out
        ((R.qGen ((x, u), τ)).map fun q => @decide (q ∈ A) (Classical.propDecidable _)) := rfl

/-- A `k`-round non-adaptive oracle catalytic logspace machine with a persistent one-way
write-only output tape (`oracle.tex:167-186, 260, 272`). -/
structure CatalyticNonAdaptiveStreamMachine (k kWork : ℕ) (State : Type*) where
  /-- The `k + 1` catalytic stages (`0 .. k`). For `j < k`, stage `j` outputs
  `encPair encBits encBits (u_j, outChunk_j)` (with `|u_j| ≤ uBound`); stage `k` appends its raw
  output onto the write-only output tape. -/
  stage : Fin (k + 1) → CatalyticTM kWork State
  /-- The `k` non-adaptive streaming oracle rounds (`0 .. k - 1`). -/
  round : Fin k → NonAdaptiveStreamRound

/-- Semantics of `CatalyticNonAdaptiveStreamMachine`, returning `(u, τ, out)`. -/
@[expose] noncomputable def CatalyticNonAdaptiveStreamMachine.stageRun {k kWork : ℕ}
    {State : Type*} (M : CatalyticNonAdaptiveStreamMachine k kWork State) (A : Set (List Bool))
    (x : List Bool) (catLen : ℕ) (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ)
    (τ₀ : Fin catLen → Bool) : ∀ j : ℕ, j ≤ k + 1 → List Bool × (Fin catLen → Bool) × List Bool
  | 0, _ => ([], τ₀, [])
  | j + 1, hj =>
    let prev := M.stageRun A x catLen stageTime τ₀ j (by omega)
    let jFin : Fin (k + 1) := ⟨j, by omega⟩
    let inp := encPair encBits encBits (x, prev.1)
    let cfg := (M.stage jFin).run inp prev.2.1 (stageTime jFin τ₀)
    if hlt : j < k then
      let sp := splitPairBits cfg.tapes.output
      let after := (M.round ⟨j, hlt⟩).exec A x sp.1 (List.ofFn cfg.catTape) (prev.2.2 ++ sp.2)
      (after.1, listToTape catLen after.2.1, after.2.2)
    else
      (cfg.tapes.output, cfg.catTape, prev.2.2 ++ cfg.tapes.output)

theorem CatalyticNonAdaptiveStreamMachine.stageRun_zero {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (catLen : ℕ) (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ)
    (τ₀ : Fin catLen → Bool) (h0 : 0 ≤ k + 1) :
    M.stageRun A x catLen stageTime τ₀ 0 h0 = ([], τ₀, []) := rfl

theorem CatalyticNonAdaptiveStreamMachine.stageRun_succ {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (catLen : ℕ) (stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ)
    (τ₀ : Fin catLen → Bool) (j : ℕ) (hj : j + 1 ≤ k + 1) :
    M.stageRun A x catLen stageTime τ₀ (j + 1) hj =
      (let prev := M.stageRun A x catLen stageTime τ₀ j (by omega)
      let jFin : Fin (k + 1) := ⟨j, by omega⟩
      let inp := encPair encBits encBits (x, prev.1)
      let cfg := (M.stage jFin).run inp prev.2.1 (stageTime jFin τ₀)
      if hlt : j < k then
        let sp := splitPairBits cfg.tapes.output
        let after := (M.round ⟨j, hlt⟩).exec A x sp.1 (List.ofFn cfg.catTape) (prev.2.2 ++ sp.2)
        (after.1, listToTape catLen after.2.1, after.2.2)
      else
        (cfg.tapes.output, cfg.catTape, prev.2.2 ++ cfg.tapes.output)) := rfl

/-- Validity predicate for a `CatalyticNonAdaptiveStreamMachine`: every stage halts within work
space `s`, every inter-stage and intra-round handoff state has length `≤ uBound`, the catalytic
tape is restored identically to `τ₀` at the end of stage `k`, and the final persistent output
satisfies `POut`. -/
@[expose] def CatalyticNonAdaptiveStreamMachine.ValidOn {k kWork : ℕ} {State : Type*}
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (A : Set (List Bool)) (x : List Bool)
    (catLen s uBound : ℕ) (POut : List Bool → Prop) : Prop :=
  ∃ stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ,
    ∀ τ₀ : Fin catLen → Bool,
      (∀ (j : Fin (k + 1)),
        let prev := M.stageRun A x catLen stageTime τ₀ j.val (by omega)
        let inp := encPair encBits encBits (x, prev.1)
        let cfg := (M.stage j).run inp prev.2.1 (stageTime j τ₀)
        prev.1.length ≤ uBound ∧
        cfg.tapes.state = none ∧
        (M.stage j).workSpace ((M.stage j).initCfg inp prev.2.1) (stageTime j τ₀) ≤ s ∧
        (∀ hl : j.val < k,
          let sp := splitPairBits cfg.tapes.output
          sp.1.length ≤ uBound ∧
          let R := M.round ⟨j.val, hl⟩
          let qs := R.qGen ((x, sp.1), List.ofFn cfg.catTape)
          let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
          let init := R.initStep.apply x 0 false sp.1 (List.ofFn cfg.catTape) (prev.2.2 ++ sp.2)
          ∀ i ≤ ans.length,
            ((ans.zipIdx.take i).foldl
              (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2.1 st.2.2) init).1.length ≤
                uBound)) ∧
      (M.stageRun A x catLen stageTime τ₀ (k + 1) le_rfl).2.1 = τ₀ ∧
      POut (M.stageRun A x catLen stageTime τ₀ (k + 1) le_rfl).2.2

/-- Functions computable in streaming `CL^A_{k-round}`. -/
@[expose] def CLNonAdaptiveRoundsStreamFun (k : ℕ) (A : Set (List Bool)) {α β : Type} (f : α → β)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ) (kWork : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (cs₁ cs₂ cu₁ cu₂ cc₁ cc₂ : ℕ),
    ∀ a, M.ValidOn A (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)
      (cu₁ * Nat.log2 (enc a).length + cu₂)
      (· = encOut (f a))

/-- Search problems solved in streaming `CL^A_{k-round}` (`oracle.tex:248-275`). -/
@[expose] def CLNonAdaptiveRoundsStreamSearch (k : ℕ) (A : Set (List Bool)) {α β : Type}
    (R : α → β → Prop) (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ) (kWork : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticNonAdaptiveStreamMachine k kWork State) (cs₁ cs₂ cu₁ cu₂ cc₁ cc₂ : ℕ),
    ∀ a, M.ValidOn A (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)
      (cu₁ * Nat.log2 (enc a).length + cu₂)
      (ValidSearchOutput encOut (R a))

/-- Search problems solved in `CL^{NP}_{k-round}` (`⋃ A ∈ NP, CL^A_{k-round}`). -/
@[expose] def CLNonAdaptiveRoundsStreamSearchNP (k : ℕ) {α β : Type} (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ A ∈ NP encBits, CLNonAdaptiveRoundsStreamSearch k A R enc encOut

end StreamingModel

/-! ### 2. Compiling Witness for the Printed `q_3` Typo (`oracle.tex:260`) -/

section Q3TypoWitness

/-- Compiling witness for the printed query `q_3 = query(φ ∧ (x_j = 0), W_i, w* - W_i(j))` in
`oracle.tex:260`:
on `φ = (¬x_0) ∧ (x_1)` with `W(0) = 2, W(1) = 3` and unique satisfying assignment
`y = [false, true]` of weight `w* = 3`, at `j = 0` the printed target weight `w* - W(0) = 1`
makes `q_3` return `false`, whereas the intended target weight `w* = 3` makes `q_3` return `true`
(since setting `x_0 = 0` contributes `0`, not `W(0)`, to `W(S)`). -/
theorem oracle_uniqueSAT_q3_typo_witness :
    let φ : CNF ℕ := [[(0, false)], [(1, true)]]
    let W : List Bool := encFixed 4 2 ++ encFixed 4 3
    let wStar : ℕ := 3
    blockWeightAt 4 W 0 = 2 ∧
    blockWeightAt 4 W 1 = 3 ∧
    (¬ ∃ y : List Bool, y.length = 2 ∧ SAT.verifier (φ, y) = true ∧
      y.getD 0 false = false ∧ weightSum 2 4 W y = wStar - blockWeightAt 4 W 0) ∧
    (∃ y : List Bool, y.length = 2 ∧ SAT.verifier (φ, y) = true ∧
      y.getD 0 false = false ∧ weightSum 2 4 W y = wStar) := by
  intro φ W wStar
  have hW0 : blockWeightAt 4 W 0 = 2 := by decide
  have hW1 : blockWeightAt 4 W 1 = 3 := by decide
  refine ⟨hW0, hW1, ?_, ⟨[false, true], by decide, by decide, by decide, by decide⟩⟩
  rintro ⟨y, hlen, hsat, hy0, hwt⟩
  rcases y with _ | ⟨b0, _ | ⟨b1, _ | t⟩⟩
  · simp at hlen
  · simp at hlen
  · cases b0 <;> cases b1
    · exact absurd hsat (by decide)
    · exact absurd hwt (by decide)
    · exact absurd hy0 (by decide)
    · exact absurd hy0 (by decide)
  · simp at hlen

end Q3TypoWitness

/-! ### 3. Canonical SAT Certificates and Unique-SAT Formula Extensions -/

section UniqueSATCore

/-- Canonical `m`-bit SAT certificate check: `y` satisfies `φ` via `SAT.verifier`, agrees with
`SAT.assignment φ y` on every variable occurrence `j < φ.vars.length`, and sets padding bits
`j ≥ φ.vars.length` to `false`. -/
@[expose] def satCanonical (m : ℕ) (φ : CNF ℕ) (y : List Bool) : Bool :=
  SAT.verifier (φ, y) &&
    (List.range m).all fun j =>
      if j < φ.vars.length then y.getD j false == SAT.assignment φ y (φ.vars.getD j 0)
      else !(y.getD j false)

theorem satCanonical_verifier {m : ℕ} {φ : CNF ℕ} {y : List Bool}
    (h : satCanonical m φ y = true) : SAT.verifier (φ, y) = true := by
  simp only [satCanonical, Bool.and_eq_true] at h
  exact h.1

theorem satCanonical_iff_satisfiable (φ : CNF ℕ) {m : ℕ} (hm : φ.vars.length ≤ m) :
    (∃ y : List Bool, y.length = m ∧ satCanonical m φ y = true) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨y, -, hy⟩
    exact ⟨SAT.assignment φ y, satCanonical_verifier hy⟩
  · rintro ⟨σ, hσ⟩
    let y : List Bool := φ.vars.map σ ++ List.replicate (m - φ.vars.length) false
    refine ⟨y, by simp [y]; omega, ?_⟩
    simp only [satCanonical, Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨?_, fun j hj => ?_⟩
    · exact (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append φ σ _ hv).trans hσ
    · by_cases hlt : j < φ.vars.length
      · simp only [hlt, ↓reduceIte, beq_iff_eq]
        have hv : φ.vars.getD j 0 ∈ φ.vars := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        have hlhs : y.getD j false = σ (φ.vars.getD j 0) := by
          simp only [y, List.getD_eq_getElem?_getD, List.getElem?_append_left
            (by simp [hlt] : j < (φ.vars.map σ).length), List.getElem?_map,
            List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
        rw [hlhs, SAT.assignment_vars_map_append φ σ _ hv]
      · simp only [hlt, ↓reduceIte, Bool.not_eq_true']
        simp only [y, List.getD_eq_getElem?_getD, List.getElem?_append_right
          (by simp; omega : (φ.vars.map σ).length ≤ j), List.length_map,
          List.getElem?_replicate, show j - φ.vars.length < m - φ.vars.length by omega,
          ↓reduceIte, Option.getD_some]

/-- Formula `ψ` has a unique satisfying assignment on its variables (`oracle.tex:251`). -/
@[expose] def UniqueSatisfyingOnVars (ψ : CNF ℕ) : Prop :=
  ψ.Satisfiable ∧
    ∀ σ₁ σ₂ : ℕ → Bool, ψ.eval σ₁ = true → ψ.eval σ₂ = true → ∀ v ∈ ψ.vars, σ₁ v = σ₂ v

/-- Unique-SAT extension `φ ∧ φ'` pinning every variable of `φ` to `SAT.assignment φ y`. -/
@[expose] def uniqueExt (φ : CNF ℕ) (y : List Bool) : CNF ℕ :=
  φ ++ φ.vars.map fun v => [(v, SAT.assignment φ y v)]

/-- Unsatisfiable extension `φ ∧ ⊥` (`φ ++ [[]]`). -/
@[expose] def uniqueUnsat (φ : CNF ℕ) : CNF ℕ :=
  φ ++ [[]]

theorem uniqueExt_spec {φ : CNF ℕ} {y : List Bool} (h : SAT.verifier (φ, y) = true) :
    (∃ φ', uniqueExt φ y = φ ++ φ') ∧ UniqueSatisfyingOnVars (uniqueExt φ y) := by
  refine ⟨⟨φ.vars.map fun v => [(v, SAT.assignment φ y v)], rfl⟩, ?_, ?_⟩
  · refine ⟨SAT.assignment φ y, ?_⟩
    rw [uniqueExt, CNF.eval_eq_true_iff]
    intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact (CNF.eval_eq_true_iff _ _).mp h c hc1
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc2
      simp [Clause.eval, Literal.eval]
  · intro σ₁ σ₂ h1 h2 v hv
    have hv' : v ∈ φ.vars := by
      simp only [uniqueExt, CNF.mem_vars, List.mem_append, List.mem_map] at hv ⊢
      rcases hv with ⟨c, hc | ⟨w, hw, rfl⟩, b, hb⟩
      · exact ⟨c, hc, b, hb⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩
        exact hw
    have hc_mem : [(v, SAT.assignment φ y v)] ∈ uniqueExt φ y :=
      List.mem_append_right φ (List.mem_map.mpr ⟨v, hv', rfl⟩)
    have h1v := (CNF.eval_eq_true_iff _ _).mp h1 _ hc_mem
    have h2v := (CNF.eval_eq_true_iff _ _).mp h2 _ hc_mem
    simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at h1v h2v
    exact h1v.trans h2v.symm

theorem uniqueUnsat_spec (φ : CNF ℕ) :
    (∃ φ', uniqueUnsat φ = φ ++ φ') ∧ ¬ (uniqueUnsat φ).Satisfiable := by
  refine ⟨⟨[[]], rfl⟩, fun ⟨σ, hσ⟩ => ?_⟩
  have hnil := (CNF.eval_eq_true_iff _ _).mp hσ [] (List.mem_append_right φ (by simp))
  simp at hnil

theorem encCNF_uniqueUnsat (φ : CNF ℕ) : encCNF (uniqueUnsat φ) = encCNF φ ++ [false] := by
  unfold uniqueUnsat encCNF
  rw [encList_append]
  rfl

/-- Length bound: `(encCNF (uniqueExt φ y)).length ≤ 3 * (encCNF φ).length`. -/
theorem length_encCNF_uniqueExt_le (φ : CNF ℕ) (y : List Bool) :
    (encCNF (uniqueExt φ y)).length ≤ 3 * (encCNF φ).length := by
  unfold uniqueExt encCNF
  rw [encList_append, List.length_append]
  suffices h : ∀ (ψ : CNF ℕ) (σ : ℕ → Bool),
      (encList (encList (encPair encNat encBool)) (ψ.vars.map fun v => [(v, σ v)])).length ≤
      2 * (encList (encList (encPair encNat encBool)) ψ).length by
    have := h φ (SAT.assignment φ y); omega
  intro ψ σ
  have hclause : ∀ c : Clause ℕ,
      (encList (encList (encPair encNat encBool))
        ((c.map Prod.fst).map fun v => [(v, σ v)])).length ≤
      2 * (frame (encList (encPair encNat encBool) c)).length := by
    intro c
    induction c with
    | nil => simp
    | cons lit c ih =>
      simp only [List.map_cons, encList_cons, encList_nil, List.append_nil, length_frame,
        List.length_append, length_encPair, encNat_apply, encBool_apply, List.length_singleton]
      rw [length_frame] at ih
      omega
  induction ψ with
  | nil => simp [CNF.vars]
  | cons c ψ ih =>
    have hvars : CNF.vars (c :: ψ) = c.map Prod.fst ++ CNF.vars ψ := by simp [CNF.vars]
    rw [hvars, List.map_append, encList_append, List.length_append, encList_cons,
      List.length_append]
    have hc := hclause c
    omega

section PolyTimeSAT

attribute [local irreducible] ComputableInPolyTime

/-- `satCanonical m φ y` is polynomial-time computable in `(m, φ, y)`. -/
theorem computableInPolyTime_satCanonical {γ : Type} {encIn : γ ↪ List Bool}
    {m : γ → ℕ} {φ : γ → CNF ℕ} {y : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => satCanonical (m a) (φ a) (y a)) encIn encBool := by
  unfold satCanonical
  have hver : ComputableInPolyTime (fun a => SAT.verifier (φ a, y a)) encIn encBool :=
    SAT.computableInPolyTime_verifier.comp (hφ.prod hy)
  have hR : ComputableInPolyTime (fun a => List.range (m a)) encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' hm
  have hpred : ComputableInPolyTime
      (fun p : γ × ℕ =>
        if p.2 < (φ p.1).vars.length then
          (y p.1).getD p.2 false == SAT.assignment (φ p.1) (y p.1) ((φ p.1).vars.getD p.2 0)
        else !((y p.1).getD p.2 false))
      (encPair encIn encUnary) encBool := by
    let encP := encPair encIn encUnary
    have hφ1 : ComputableInPolyTime (fun p : γ × ℕ => φ p.1) encP encCNF :=
      hφ.comp (ComputableInPolyTime.fst encIn encUnary)
    have hy1 : ComputableInPolyTime (fun p : γ × ℕ => y p.1) encP encBits :=
      hy.comp (ComputableInPolyTime.fst encIn encUnary)
    have hj : ComputableInPolyTime (fun p : γ × ℕ => p.2) encP encUnary :=
      ComputableInPolyTime.snd encIn encUnary
    have hvars : ComputableInPolyTime (fun p : γ × ℕ => (φ p.1).vars) encP (encList encNat) :=
      SAT.computableInPolyTime_vars.comp hφ1
    have hvlen : ComputableInPolyTime (fun p : γ × ℕ => (φ p.1).vars.length) encP encUnary :=
      SAT.computableInPolyTime_vars_length hφ1
    have hcond : ComputableInPolyTime (fun p : γ × ℕ => decide (p.2 < (φ p.1).vars.length))
        encP encBool := ComputableInPolyTime.unary_lt' hj hvlen
    have hyj : ComputableInPolyTime (fun p : γ × ℕ => (y p.1).getD p.2 false) encP encBool :=
      ComputableInPolyTime.bitsGetDWithInput hy1 hj false
    have hvj : ComputableInPolyTime (fun p : γ × ℕ => (φ p.1).vars.getD p.2 0) encP encNat :=
      ComputableInPolyTime.listGetDWithInput hvars hj 0
    have hass : ComputableInPolyTime
        (fun p : γ × ℕ => SAT.assignment (φ p.1) (y p.1) ((φ p.1).vars.getD p.2 0))
        encP encBool :=
      SAT.computableInPolyTime_assignment.comp ((hφ1.prod hy1).prod hvj)
    have htb : ComputableInPolyTime
        (fun p : γ × ℕ =>
          (y p.1).getD p.2 false == SAT.assignment (φ p.1) (y p.1) ((φ p.1).vars.getD p.2 0))
        encP encBool := ComputableInPolyTime.beq hyj hass
    have hfb : ComputableInPolyTime (fun p : γ × ℕ => !((y p.1).getD p.2 false)) encP encBool :=
      ComputableInPolyTime.bool_not.comp hyj
    exact (ComputableInPolyTime.ite' hcond htb hfb).of_enc_eq fun p => by
      by_cases h : p.2 < (φ p.1).vars.length <;> simp [h]
  have hall : ComputableInPolyTime
      (fun a => (List.range (m a)).all fun j =>
        if j < (φ a).vars.length then (y a).getD j false == SAT.assignment (φ a) (y a)
          ((φ a).vars.getD j 0)
        else !((y a).getD j false)) encIn encBool :=
    ComputableInPolyTime.allWithInput hR hpred
  exact ComputableInPolyTime.bool_and.comp (hver.prod hall)

/-- `uniqueExt φ y` is polynomial-time computable in `(φ, y)`. -/
theorem computableInPolyTime_uniqueExt {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {y : γ → List Bool}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun a => uniqueExt (φ a) (y a)) encIn encCNF := by
  unfold uniqueExt
  have hvars : ComputableInPolyTime (fun a => (φ a).vars) encIn (encList encNat) :=
    SAT.computableInPolyTime_vars.comp hφ
  have hunit : ComputableInPolyTime
      (fun p : γ × ℕ => ([(p.2, SAT.assignment (φ p.1) (y p.1) p.2)] : Clause ℕ))
      (encPair encIn encNat) (encList (encPair encNat encBool)) := by
    let encP := encPair encIn encNat
    have hφ1 := hφ.comp (ComputableInPolyTime.fst encIn encNat)
    have hy1 := hy.comp (ComputableInPolyTime.fst encIn encNat)
    have hv := ComputableInPolyTime.snd encIn encNat
    have hass := SAT.computableInPolyTime_assignment.comp ((hφ1.prod hy1).prod hv)
    exact (ComputableInPolyTime.cons (encPair encNat encBool)).comp
      ((hv.prod hass).prod (ComputableInPolyTime.const []))
  have hmap : ComputableInPolyTime
      (fun a => (φ a).vars.map fun v => [(v, SAT.assignment (φ a) (y a) v)]) encIn encCNF :=
    ComputableInPolyTime.mapWithInput hvars hunit
  exact (ComputableInPolyTime.listAppend (encList (encPair encNat encBool))).comp (hφ.prod hmap)

end PolyTimeSAT

end UniqueSATCore

/-! ### 4. Polynomial-Space Brute-Force SAT Solver for Stage 1 -/

section PSpaceSATSolver

/-- Convert any `ComputableInPolyTime` function into a `ComputableInSpace` witness with polynomial
space budget `((encIn a).length + 1) ^ d`. -/
theorem computableInPolyTime_to_inSpace {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encOut) :
    ∃ d : ℕ, ComputableInSpace f encIn encOut fun a => ((encIn a).length + 1) ^ d := by
  obtain ⟨d, e, ⟨⟨t, s, ⟨ct, ht⟩, ⟨cs, hs⟩, hcomp⟩, ⟨co, ho⟩⟩⟩ := hf.exists_degree
  let D := max d e
  let C := max (cs + 1) (co + 1)
  refine ⟨D, t, C, hcomp.mono (fun _ => le_rfl) fun a => ?_, fun a => ?_⟩
  · calc s a ≤ cs * ((encIn a).length + 1) ^ d := hs a
      _ ≤ cs * ((encIn a).length + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
      _ ≤ C * (((encIn a).length + 1) ^ D + 1) :=
          Nat.mul_le_mul (le_trans (Nat.le_succ _) (le_max_left _ _)) (Nat.le_succ _)
  · calc (encOut (f a)).length ≤ co * ((encIn a).length + 1) ^ e := ho a
      _ ≤ co * ((encIn a).length + 1) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
      _ ≤ C * (((encIn a).length + 1) ^ D + 1) :=
          Nat.mul_le_mul (le_trans (Nat.le_succ _) (le_max_right _ _)) (Nat.le_succ _)

/-- Binary successor of a fixed-length little-endian bitstring `y` (`none` iff all `true`). -/
@[expose] def binSucc (y : List Bool) : Option (List Bool) :=
  if y.all id then none else some (encFixed y.length (decFixed y + 1))

private theorem decFixed_eq_pow_sub_one_of_all_true {y : List Bool} (h : y.all id = true) :
    decFixed y + 1 = 2 ^ y.length := by
  induction y with
  | nil => simp [decFixed_nil]
  | cons b t ih =>
    simp only [List.all_cons, id_eq, Bool.and_eq_true] at h
    rcases h with ⟨rfl, ht⟩
    have := ih ht
    simp only [decFixed_cons, ↓reduceIte, List.length_cons, pow_succ]
    omega

private theorem decFixed_succ_lt_of_all_false {y : List Bool} (h : y.all id = false) :
    decFixed y + 1 < 2 ^ y.length := by
  induction y with
  | nil => simp at h
  | cons b t ih =>
    simp only [List.all_cons, id_eq, Bool.and_eq_false_iff] at h
    have hlt := decFixed_lt t
    cases b with
    | false =>
      simp only [decFixed_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, pow_succ]
      omega
    | true =>
      have ht : t.all id = false := by
        rcases h with h0 | ht
        · exact Bool.noConfusion h0
        · exact ht
      have := ih ht
      simp only [decFixed_cons, ↓reduceIte, List.length_cons, pow_succ]
      omega

theorem binSucc_none_iff (y : List Bool) : binSucc y = none ↔ decFixed y + 1 = 2 ^ y.length := by
  unfold binSucc
  cases h : y.all id with
  | true => simp [decFixed_eq_pow_sub_one_of_all_true h]
  | false =>
    have := decFixed_succ_lt_of_all_false h
    simp [show decFixed y + 1 ≠ 2 ^ y.length by omega]

theorem binSucc_some_spec {y y' : List Bool} (h : binSucc y = some y') :
    y'.length = y.length ∧ decFixed y' = decFixed y + 1 := by
  unfold binSucc at h
  cases ha : y.all id with
  | true => rw [ha] at h; simp at h
  | false =>
    rw [ha] at h; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨length_encFixed _ _, decFixed_encFixed (decFixed_succ_lt_of_all_false ha)⟩

/-- `encFixed B v` is polynomial-time computable in unary `B` and binary `v`. -/
theorem computableInPolyTime_encFixed {γ : Type} {encIn : γ ↪ List Bool}
    {B v : γ → ℕ} (hB : ComputableInPolyTime B encIn encUnary)
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun a => encFixed (B a) (v a)) encIn encBits := by
  have hbits : ComputableInPolyTime (fun a => Nat.bits (v a)) encIn encBits :=
    ComputableInPolyTime.encoding_comp hv
  have htake : ComputableInPolyTime (fun a => (Nat.bits (v a)).take (B a)) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hbits hB
  have hblen : ComputableInPolyTime (fun a => (Nat.bits (v a)).length) encIn encUnary :=
    ComputableInPolyTime.length_bits.comp hbits
  have hsub : ComputableInPolyTime (fun a => B a - (Nat.bits (v a)).length) encIn encUnary :=
    ComputableInPolyTime.unary_sub' hB hblen
  have hrep : ComputableInPolyTime
      (fun a => List.replicate (B a - (Nat.bits (v a)).length) false) encIn encBits :=
    (ComputableInPolyTime.bitsReplicate false).comp hsub
  exact (ComputableInPolyTime.bitsAppend htake hrep).of_enc_eq fun a => by
    simp [encFixed_eq_take_append_replicate]

/-- `binSucc` is computable in polynomial time (hence polynomial space). -/
private theorem computableInPolyTime_binSucc :
    ComputableInPolyTime binSucc encBits (encOption encBits) := by
  have hall : ComputableInPolyTime (fun y : List Bool => y.all id) encBits encBool :=
    (ComputableInPolyTime.allWithInput (bits_encList_polyTime encBool).1
      (ComputableInPolyTime.snd encBits encBool)).of_enc_eq fun _ => rfl
  have hdec : ComputableInPolyTime decFixed encBits encNat :=
    computableInPolyTime_decFixed (ComputableInPolyTime.id' (encIn := encBits))
  have hlen : ComputableInPolyTime (fun y : List Bool => y.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hsucc : ComputableInPolyTime (fun y : List Bool => decFixed y + 1) encBits encNat :=
    ComputableInPolyTime.binary_add' hdec (ComputableInPolyTime.const 1)
  have henc : ComputableInPolyTime (fun y : List Bool => encFixed y.length (decFixed y + 1))
      encBits encBits :=
    computableInPolyTime_encFixed hlen hsucc
  have hsome : ComputableInPolyTime
      (fun y : List Bool => some (encFixed y.length (decFixed y + 1))) encBits
      (encOption encBits) :=
    (ComputableInPolyTime.optionSome encBits).comp henc
  exact (ComputableInPolyTime.ite' hall (ComputableInPolyTime.const none) hsome).of_enc_eq
    fun y => by unfold binSucc; cases y.all id <;> rfl

/-- Recursive canonical assignment search loop over `rem` remaining `m`-bit candidates. -/
@[expose] def satFindReg.go (φ : CNF ℕ) (m : ℕ) : ℕ → List Bool → List Bool × Bool
  | rem, y =>
    if satCanonical m φ y then (y, true)
    else
      match rem with
      | 0 => (y, false)
      | rem' + 1 =>
        match binSucc y with
        | none => (y, false)
        | some y' => satFindReg.go φ m rem' y'

/-- Deterministic canonical brute-force search over `(x.length + 1)`-bit assignments for `x`,
returning the least (by `decFixed`) canonical satisfying assignment of `cnfDecoder.decode x`. -/
@[expose] def satFindReg (x : List Bool) : List Bool × Bool :=
  satFindReg.go (cnfDecoder.decode x) (x.length + 1) (2 ^ (x.length + 1))
    (List.replicate (x.length + 1) false)

/-- Stage 1 output of the two-round `CL^{NP}_{2-round}` SAT algorithms:
`encPair encBits encBits ([true], out)` where `out` is `encCNF (uniqueExt φ y)` (when
`modeUnique = true`) or `encOption encBits (some y)` (when `modeUnique = false`). -/
@[expose] def satStage1Out (modeUnique : Bool) (x : List Bool) : List Bool :=
  let φ := cnfDecoder.decode x
  let r := satFindReg x
  let body :=
    if r.2 then
      if modeUnique then encCNF (uniqueExt φ r.1) else encOption encBits (some r.1)
    else
      if modeUnique then encCNF (uniqueUnsat φ) else encOption encBits none
  encPair encBits encBits ([true], body)

theorem satStage1Out_eq (modeUnique : Bool) (x : List Bool) :
    satStage1Out modeUnique x =
      (let φ := cnfDecoder.decode x
      let r := satFindReg x
      let body :=
        if r.2 then
          if modeUnique then encCNF (uniqueExt φ r.1) else encOption encBits (some r.1)
        else
          if modeUnique then encCNF (uniqueUnsat φ) else encOption encBits none
      encPair encBits encBits ([true], body)) := rfl

private theorem satFindReg_go_spec (m : ℕ) (φ : CNF ℕ) :
    ∀ (rem : ℕ) (y : List Bool),
      y.length = m → decFixed y + rem = 2 ^ m →
      let res := satFindReg.go φ m rem y
      (res.2 = true → res.1.length = m ∧ satCanonical m φ res.1 = true) ∧
      (res.2 = false → ∀ z : List Bool, z.length = m → decFixed y ≤ decFixed z →
        satCanonical m φ z = false) := by
  intro rem
  induction rem with
  | zero =>
    intro y hy hsum
    have := decFixed_lt y; rw [hy] at this; omega
  | succ rem ih =>
    intro y hy hsum
    unfold satFindReg.go
    by_cases hsat : satCanonical m φ y = true
    · simp [hsat, hy]
    · have hsf : satCanonical m φ y = false := Bool.eq_false_iff.mpr hsat
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      cases hnext : binSucc y with
      | none =>
        have htop := (binSucc_none_iff y).mp hnext
        refine ⟨by simp, fun _ z hz hle => ?_⟩
        have hlt := decFixed_lt z
        rw [hz] at hlt; rw [hy] at htop
        have heq : decFixed z = decFixed y := by omega
        have hz_eq : z = y := by
          rw [← encFixed_decFixed z, ← encFixed_decFixed y, hz, hy, heq]
        rwa [hz_eq]
      | some y' =>
        obtain ⟨hy', hd'⟩ := binSucc_some_spec hnext
        obtain ⟨h1, h2⟩ := ih y' (hy'.trans hy) (by omega)
        refine ⟨h1, fun hf z hz hle => ?_⟩
        by_cases heq : decFixed y = decFixed z
        · have hz_eq : z = y := by
            rw [← encFixed_decFixed z, ← encFixed_decFixed y, hz, hy, ← heq]
          rwa [hz_eq]
        · exact h2 hf z hz (by omega)

theorem satFindReg_spec (φ : CNF ℕ) :
    let x := encCNF φ
    let res := satFindReg x
    (res.2 = true → res.1.length = x.length + 1 ∧ satCanonical (x.length + 1) φ res.1 = true) ∧
    (φ.Satisfiable → res.2 = true) := by
  intro x res
  have hdec : cnfDecoder.decode x = φ := cnfDecoder.decode_enc φ
  have hgo := satFindReg_go_spec (x.length + 1) φ (2 ^ (x.length + 1))
    (List.replicate (x.length + 1) false) (List.length_replicate)
    (by rw [decFixed_replicate_false, zero_add])
  have hres : res = satFindReg.go φ (x.length + 1) (2 ^ (x.length + 1))
      (List.replicate (x.length + 1) false) := by
    simp only [res, satFindReg, hdec]
  rw [hres]
  refine ⟨hgo.1, fun hsat => ?_⟩
  by_contra hne
  have hf : (satFindReg.go φ (x.length + 1) (2 ^ (x.length + 1))
      (List.replicate (x.length + 1) false)).2 = false := Bool.eq_false_iff.mpr hne
  have hm : φ.vars.length ≤ x.length + 1 :=
    (SAT.length_vars_le φ).trans (Nat.le_succ _)
  obtain ⟨z, hz, hzc⟩ := (satCanonical_iff_satisfiable φ hm).mpr hsat
  have hfalse := hgo.2 hf z hz (by rw [decFixed_replicate_false]; exact Nat.zero_le _)
  exact Bool.noConfusion (hzc.symm.trans hfalse)

/-- `satFindReg` is computable in polynomial space via `ComputableInSpace.loopWith_of_invariant`. -/
theorem satFindReg_inPolySpace :
    ∃ pS : Polynomial ℕ,
      ComputableInSpace satFindReg encBits (encPair encBits encBool) fun x => pS.eval x.length := by
  let step : (List Bool × Bool) × List Bool → Option (List Bool × Bool) := fun p =>
    let y := p.1.1
    let done := p.1.2
    let x := p.2
    if done then none
    else if satCanonical (x.length + 1) (cnfDecoder.decode x) y then some (y, true)
    else (binSucc y).map fun y' => (y', false)
  have hstep_poly : ComputableInPolyTime step
      (encPair (encPair encBits encBool) encBits) (encOption (encPair encBits encBool)) := by
    let encI := encPair (encPair encBits encBool) encBits
    let encR := encPair encBits encBool
    have hy : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => p.1.1) encI encBits :=
      (ComputableInPolyTime.fst encBits encBool).comp (ComputableInPolyTime.fst encR encBits)
    have hdone : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => p.1.2)
        encI encBool :=
      (ComputableInPolyTime.snd encBits encBool).comp (ComputableInPolyTime.fst encR encBits)
    have hx : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => p.2) encI encBits :=
      ComputableInPolyTime.snd encR encBits
    have hm : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => p.2.length + 1)
        encI encUnary :=
      ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.length_bits.comp hx).prod (ComputableInPolyTime.const 1))
    have hφ : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => cnfDecoder.decode p.2)
        encI encCNF :=
      cnfDecoder.computableInPolyTime.comp hx
    have hsat : ComputableInPolyTime
        (fun p : (List Bool × Bool) × List Bool =>
          satCanonical (p.2.length + 1) (cnfDecoder.decode p.2) p.1.1) encI encBool :=
      computableInPolyTime_satCanonical hm hφ hy
    have hnext : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => binSucc p.1.1)
        encI (encOption encBits) := computableInPolyTime_binSucc.comp hy
    have hmap : ComputableInPolyTime
        (fun o : Option (List Bool) => o.map fun y' => (y', false))
        (encOption encBits) (encOption encR) := by
      have his : ComputableInPolyTime (fun o : Option (List Bool) => o.isSome)
          (encOption encBits) encBool := by fun_prop
      have hval : ComputableInPolyTime (fun o : Option (List Bool) => o.getD [])
          (encOption encBits) encBits := by fun_prop
      have hsome := (ComputableInPolyTime.optionSome encR).comp
        (hval.prod (ComputableInPolyTime.const false))
      exact (ComputableInPolyTime.ite' his hsome (ComputableInPolyTime.const none)).of_enc_eq
        fun o => by cases o <;> rfl
    have hbranch : ComputableInPolyTime
        (fun p : (List Bool × Bool) × List Bool =>
          if satCanonical (p.2.length + 1) (cnfDecoder.decode p.2) p.1.1 then some (p.1.1, true)
          else (binSucc p.1.1).map fun y' => (y', false))
        encI (encOption encR) :=
      ComputableInPolyTime.ite' hsat
        ((ComputableInPolyTime.optionSome encR).comp (hy.prod (ComputableInPolyTime.const true)))
        (hmap.comp hnext)
    exact (ComputableInPolyTime.ite' hdone (ComputableInPolyTime.const none) hbranch).of_enc_eq
      fun _ => rfl
  obtain ⟨d, hstep_sp⟩ := computableInPolyTime_to_inSpace hstep_poly
  let init : List Bool → List Bool × Bool := fun x => (List.replicate (x.length + 1) false, false)
  have hinit_poly : ComputableInPolyTime init encBits (encPair encBits encBool) := by
    have hm : ComputableInPolyTime (fun x : List Bool => x.length + 1) encBits encUnary :=
      ComputableInPolyTime.unary_add.comp
        (ComputableInPolyTime.length_bits.prod (ComputableInPolyTime.const 1))
    have hrep : ComputableInPolyTime (fun x : List Bool => List.replicate (x.length + 1) false)
        encBits encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hm
    exact hrep.prod (ComputableInPolyTime.const false)
  obtain ⟨d0, hinit_sp⟩ := computableInPolyTime_to_inSpace hinit_poly
  let Inv : List Bool → ℕ → List Bool × Bool → Prop := fun x m r =>
    r.1.length = x.length + 1 ∧
    if r.2 then
      m = 0 ∧ satFindReg x = r
    else
      m = 2 ^ (x.length + 1) - decFixed r.1 ∧
      satFindReg x = satFindReg.go (cnfDecoder.decode x) (x.length + 1)
        (2 ^ (x.length + 1) - decFixed r.1) r.1
  have h0 : ∀ x, ∃ m, Inv x m (init x) := fun x => by
    refine ⟨2 ^ (x.length + 1), List.length_replicate, ?_⟩
    simp only [init, Bool.false_eq_true, ↓reduceIte, decFixed_replicate_false, Nat.sub_zero,
      true_and]
    rfl
  have hround : ∀ x m r r', Inv x m r → step (r, x) = some r' → ∃ m' < m, Inv x m' r' := by
    intro x m r r' ⟨hrlen, hinv⟩ hst
    rcases r with ⟨y, done⟩
    cases done with
    | true => simp [step] at hst
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv
      rcases hinv with ⟨rfl, hgo⟩
      have hlt : decFixed y < 2 ^ (x.length + 1) := by rw [← hrlen]; exact decFixed_lt y
      have hrem_eq : 2 ^ (x.length + 1) - decFixed y = (2 ^ (x.length + 1) - decFixed y - 1) + 1 :=
        by omega
      dsimp only [step] at hst
      simp only [Bool.false_eq_true, ↓reduceIte] at hst
      by_cases hsat : satCanonical (x.length + 1) (cnfDecoder.decode x) y = true
      · rw [ite_eq_left hsat] at hst
        cases hst
        refine ⟨0, by omega, hrlen, ?_⟩
        simp only [↓reduceIte, true_and]
        rw [hgo, hrem_eq]; unfold satFindReg.go; simp [hsat]
      · rw [ite_eq_right hsat] at hst
        cases hnb : binSucc y with
        | none => rw [hnb] at hst; simp at hst
        | some y' =>
          rw [hnb] at hst; simp only [Option.map_some, Option.some.injEq] at hst
          subst hst
          obtain ⟨hy', hd'⟩ := binSucc_some_spec hnb
          have hdec_lt : decFixed y' < 2 ^ (x.length + 1) := by
            rw [← hrlen, ← hy']; exact decFixed_lt y'
          refine ⟨2 ^ (x.length + 1) - decFixed y', by omega, hy'.trans hrlen, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, true_and]
          conv_lhs => rw [hgo, hrem_eq]; unfold satFindReg.go
          rw [ite_eq_right hsat, hnb]; dsimp only
          exact congrArg (fun k => satFindReg.go (cnfDecoder.decode x) (x.length + 1) k y')
            (by omega)
  have hstop : ∀ x m r, Inv x m r → step (r, x) = none → r = satFindReg x := by
    intro x m r ⟨hrlen, hinv⟩ hst
    rcases r with ⟨y, done⟩
    cases done with
    | true =>
      simp only [↓reduceIte] at hinv
      exact hinv.2.symm
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hinv
      rcases hinv with ⟨rfl, hgo⟩
      have hlt : decFixed y < 2 ^ (x.length + 1) := by rw [← hrlen]; exact decFixed_lt y
      have hrem_eq : 2 ^ (x.length + 1) - decFixed y = (2 ^ (x.length + 1) - decFixed y - 1) + 1 :=
        by omega
      dsimp only [step] at hst
      simp only [Bool.false_eq_true, ↓reduceIte] at hst
      by_cases hsat : satCanonical (x.length + 1) (cnfDecoder.decode x) y = true
      · rw [ite_eq_left hsat] at hst; cases hst
      · rw [ite_eq_right hsat] at hst
        cases hnb : binSucc y with
        | none =>
          rw [hgo, hrem_eq]; unfold satFindReg.go; rw [ite_eq_right hsat, hnb]
        | some y' => rw [hnb] at hst; simp at hst
  let B : List Bool → ℕ := fun x => (6 * x.length + 12) ^ d
  have hT : ∀ x m r, Inv x m r →
      ((encPair (encPair encBits encBool) encBits (r, x)).length + 1) ^ d ≤ B x := by
    intro x m r ⟨hrlen, _⟩
    refine Nat.pow_le_pow_left ?_ d
    simp only [length_encPair, encBits_apply, encBool_apply, List.length_singleton, hrlen]
    omega
  have hloop := ComputableInSpace.loopWith_of_invariant Inv hinit_sp hstep_sp h0 hround hstop hT
  let pS : Polynomial ℕ :=
    (Polynomial.X + Polynomial.C 1) ^ d0 + (Polynomial.C 6 * Polynomial.X + Polynomial.C 12) ^ d +
      Polynomial.X + Polynomial.C 1
  refine ⟨pS, hloop.mono_le fun x => ?_⟩
  have hlog : Nat.log2 x.length ≤ x.length := Nat.log2_le_self x.length
  simp only [pS, B, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, encBits_apply]
  omega

/-- `satStage1Out modeUnique` is computable in polynomial space as a raw `List Bool → List Bool`
function, ready to plug directly into `pspaceInFreeSlice_stageTM`. -/
theorem satStage1Out_inPolySpace (modeUnique : Bool) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (tm : MultiTapeTM k Bool Q) (pS : Polynomial ℕ),
      ∀ x : List Bool, ∃ t : ℕ, tm.ComputesInTimeAndSpace x (satStage1Out modeUnique x) t
        (pS.eval x.length) := by
  obtain ⟨pFind, hfind⟩ := satFindReg_inPolySpace
  let post : (List Bool × Bool) × List Bool → List Bool := fun p =>
    let φ := cnfDecoder.decode p.2
    let body :=
      if p.1.2 then
        if modeUnique then encCNF (uniqueExt φ p.1.1) else encOption encBits (some p.1.1)
      else
        if modeUnique then encCNF (uniqueUnsat φ) else encOption encBits none
    encPair encBits encBits ([true], body)
  have hpost_poly :
      ComputableInPolyTime post (encPair (encPair encBits encBool) encBits) encBits := by
    let encI := encPair (encPair encBits encBool) encBits
    have hy : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => p.1.1) encI encBits :=
      (ComputableInPolyTime.fst encBits encBool).comp
        (ComputableInPolyTime.fst (encPair encBits encBool) encBits)
    have hfound : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => p.1.2)
        encI encBool :=
      (ComputableInPolyTime.snd encBits encBool).comp
        (ComputableInPolyTime.fst (encPair encBits encBool) encBits)
    have hx : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => p.2) encI encBits :=
      ComputableInPolyTime.snd (encPair encBits encBool) encBits
    have hφ : ComputableInPolyTime (fun p : (List Bool × Bool) × List Bool => cnfDecoder.decode p.2)
        encI encCNF := cnfDecoder.computableInPolyTime.comp hx
    have hbody : ComputableInPolyTime
        (fun p : (List Bool × Bool) × List Bool =>
          if p.1.2 then
            if modeUnique then encCNF (uniqueExt (cnfDecoder.decode p.2) p.1.1)
            else encOption encBits (some p.1.1)
          else
            if modeUnique then encCNF (uniqueUnsat (cnfDecoder.decode p.2))
            else encOption encBits none) encI encBits := by
      cases modeUnique with
      | true =>
        have ht : ComputableInPolyTime
            (fun p : (List Bool × Bool) × List Bool =>
              encCNF (uniqueExt (cnfDecoder.decode p.2) p.1.1)) encI encBits :=
          ComputableInPolyTime.encoding_comp (computableInPolyTime_uniqueExt hφ hy)
        have hf : ComputableInPolyTime
            (fun p : (List Bool × Bool) × List Bool =>
              encCNF (uniqueUnsat (cnfDecoder.decode p.2))) encI encBits :=
          (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.encoding_comp hφ)
            (ComputableInPolyTime.const [false])).of_enc_eq fun p => by
              simp [encCNF_uniqueUnsat]
        exact (ComputableInPolyTime.ite' hfound ht hf).of_enc_eq fun _ => rfl
      | false =>
        have ht : ComputableInPolyTime
            (fun p : (List Bool × Bool) × List Bool => encOption encBits (some p.1.1))
            encI encBits :=
          ComputableInPolyTime.encoding_comp ((ComputableInPolyTime.optionSome encBits).comp hy)
        have hf : ComputableInPolyTime
            (fun _ : (List Bool × Bool) × List Bool => encOption encBits none) encI encBits :=
          ComputableInPolyTime.const (encOption encBits none)
        exact (ComputableInPolyTime.ite' hfound ht hf).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.encoding_comp
      ((ComputableInPolyTime.const [true]).prod hbody)).of_enc_eq fun _ => rfl
  obtain ⟨dp, hpost_sp⟩ := computableInPolyTime_to_inSpace hpost_poly
  have hid : ComputableInSpace (fun x : List Bool => x) encBits encBits fun x => x.length :=
    ComputableInSpace.budget_id (.refl _)
  have hpair := hfind.prod hid
  have hcomp : ComputableInSpace (satStage1Out modeUnique) encBits encBits
      (fun x => (pFind.eval x.length + x.length) +
        ((encPair (encPair encBits encBool) encBits (satFindReg x, x)).length + 1) ^ dp) :=
    (hpost_sp.comp hpair).of_enc_eq fun _ => rfl
  obtain ⟨cF, hcF⟩ := hfind.length_le
  let pIn : Polynomial ℕ :=
    Polynomial.C (2 * cF) * (pFind + Polynomial.C 1) + Polynomial.X + Polynomial.C 2
  let pTot : Polynomial ℕ := pFind + Polynomial.X + pIn ^ dp
  have hsp_poly : ComputableInSpace (satStage1Out modeUnique) encBits encBits
      fun x => pTot.eval x.length := by
    refine hcomp.mono_le fun x => ?_
    have hlenF : (encPair encBits encBool (satFindReg x)).length ≤ cF * (pFind.eval x.length + 1) :=
      hcF x
    have hlenP : (encPair (encPair encBits encBool) encBits (satFindReg x, x)).length + 1 ≤
        pIn.eval x.length := by
      have h1 : (encPair (encPair encBits encBool) encBits (satFindReg x, x)).length =
          2 * (encPair encBits encBool (satFindReg x)).length + 1 + x.length := by
        rw [length_encPair]; rfl
      rw [h1]
      simp only [pIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      nlinarith
    have hpow := Nat.pow_le_pow_left hlenP dp
    simp only [pTot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    omega
  obtain ⟨tFn, cS, ⟨k, Q, hFin, tm, htm⟩, _⟩ := hsp_poly
  exact ⟨k, Q, hFin, tm, Polynomial.C cS * (pTot + Polynomial.C 1), fun x =>
    ⟨tFn x, by
      simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, encBits_apply] using
        htm x⟩⟩

end PSpaceSATSolver

/-! ### 5. Fixed-Width Packed `O(log n)`-Bit Registers for `FL` / `1way-inplaceFL` Rounds -/

section PackedRegs

open _root_.Turing.MultiTapeTM.ComputableInSpace

/-- Pack a list of `ℕ` registers into fixed-width `w`-bit little-endian slots. -/
@[expose] def packRegs (w : ℕ) (vs : List ℕ) : List Bool :=
  vs.flatMap (encFixed w)

theorem packRegs_eq (w : ℕ) (vs : List ℕ) : packRegs w vs = vs.flatMap (encFixed w) := rfl

/-- Read slot `slot` from a packed `w`-bit register vector `u`. -/
@[expose] def getReg (w : ℕ) (u : List Bool) (slot : ℕ) : ℕ :=
  decFixed ((u.drop (slot * w)).take w)

theorem length_packRegs (w : ℕ) (vs : List ℕ) : (packRegs w vs).length = vs.length * w := by
  induction vs with
  | nil => simp [packRegs]
  | cons v vs ih =>
    simp only [packRegs, List.flatMap_cons, List.length_append, length_encFixed, List.length_cons]
    unfold packRegs at ih
    rw [ih]; ring

theorem getReg_packRegs {w : ℕ} {vs : List ℕ} {slot : ℕ} (hslot : slot < vs.length)
    (hv : vs[slot] < 2 ^ w) : getReg w (packRegs w vs) slot = vs[slot] := by
  induction vs generalizing slot with
  | nil => simp at hslot
  | cons v vs ih =>
    cases slot with
    | zero =>
      simp only [getReg, packRegs, List.flatMap_cons, zero_mul, List.drop_zero]
      rw [List.take_append_of_le_length (by rw [length_encFixed]),
        List.take_of_length_le (by rw [length_encFixed])]
      exact decFixed_encFixed hv
    | succ slot =>
      simp only [getReg, packRegs, List.flatMap_cons]
      have hdrop : (encFixed w v ++ packRegs w vs).drop ((slot + 1) * w) =
          (packRegs w vs).drop (slot * w) := by
        rw [List.drop_append, List.drop_of_length_le (by rw [length_encFixed]; nlinarith),
          List.nil_append, length_encFixed]
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      change decFixed (((encFixed w v ++ packRegs w vs).drop ((slot + 1) * w)).take w) = _
      rw [hdrop]
      exact ih (by simp at hslot; omega) hv

theorem budget_getReg {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} (slot : ℕ)
    {w : α → ℕ} {u : α → List Bool}
    (hw : ComputableInSpace w encIn encNat Bs) (hu : ComputableInSpace u encIn encBits Bs) :
    ComputableInSpace (fun a => getReg (w a) (u a) slot) encIn encNat Bs :=
  budget_decFixed (budget_bitsTake (budget_bitsDrop hu (budget_natMul (budget_const slot) hw)) hw)

/-- Any polynomial `P : Polynomial ℕ` is strictly bounded by `2 ^ (cW * (Nat.size (n + 1) + 1))`
for a uniform constant `cW`. -/
theorem exists_cW_poly (P : Polynomial ℕ) :
    ∃ cW : ℕ, ∀ n : ℕ, P.eval n < 2 ^ (cW * (Nat.size (n + 1) + 1)) := by
  have hpb : PolynomiallyBounded (fun n => P.eval n) := by fun_prop
  obtain ⟨C, d, hC⟩ := polynomiallyBounded_iff_le.mp hpb
  refine ⟨C + d + 2, fun n => ?_⟩
  have h1 : n + 1 < 2 ^ Nat.size (n + 1) := Nat.lt_size_self (n + 1)
  have h2 : 2 * (n + 1) ≤ 2 ^ (Nat.size (n + 1) + 1) := by rw [pow_succ]; omega
  have h3 : 2 ^ (C + 1) * (n + 1) ^ d ≤ (2 ^ (Nat.size (n + 1) + 1)) ^ (C + d + 2) := by
    have hge2 : 2 ≤ 2 ^ (Nat.size (n + 1) + 1) := by omega
    have hpow1 : 2 ^ (C + 1) ≤ (2 ^ (Nat.size (n + 1) + 1)) ^ (C + 1) :=
      Nat.pow_le_pow_left hge2 (C + 1)
    have hpow2 : (n + 1) ^ d ≤ (2 ^ (Nat.size (n + 1) + 1)) ^ d :=
      Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 ^ (Nat.size (n + 1) + 1)) d
    calc 2 ^ (C + 1) * (n + 1) ^ d
        ≤ (2 ^ (Nat.size (n + 1) + 1)) ^ (C + 1) * (2 ^ (Nat.size (n + 1) + 1)) ^ d :=
          Nat.mul_le_mul hpow1 hpow2
      _ = (2 ^ (Nat.size (n + 1) + 1)) ^ (C + 1 + d) := (pow_add _ _ _).symm
      _ ≤ (2 ^ (Nat.size (n + 1) + 1)) ^ (C + d + 2) :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
  have hC_lt : C < 2 ^ (C + 1) := by
    have := Nat.lt_two_pow_self (n := C); rw [pow_succ]; omega
  have hpos : 0 < (n + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
  calc P.eval n ≤ C * (n + 1) ^ d := hC n
    _ < 2 ^ (C + 1) * (n + 1) ^ d := Nat.mul_lt_mul_of_pos_right hC_lt hpos
    _ ≤ (2 ^ (Nat.size (n + 1) + 1)) ^ (C + d + 2) := h3
    _ = 2 ^ ((C + d + 2) * (Nat.size (n + 1) + 1)) := by rw [← pow_mul, Nat.mul_comm]

theorem size_succ_le_size_add_one (n : ℕ) : Nat.size (n + 1) ≤ Nat.size n + 1 := by
  refine Nat.size_le.mpr ?_
  have h := Nat.lt_size_self n
  rw [pow_succ]
  have hpos : 1 ≤ 2 ^ Nat.size n := Nat.one_le_two_pow
  omega

theorem two_pow_size_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.size m ≤ 2 * m := by
  have hpos : 0 < Nat.size m := Nat.size_pos.mpr hm
  have hprev : 2 ^ (Nat.size m - 1) ≤ m := by
    by_contra hlt
    have hle : Nat.size m ≤ Nat.size m - 1 := Nat.size_le.mpr (by omega)
    omega
  rw [show Nat.size m = (Nat.size m - 1) + 1 by omega, pow_succ]
  omega

end PackedRegs

end Papers.arxiv_2512_09374
