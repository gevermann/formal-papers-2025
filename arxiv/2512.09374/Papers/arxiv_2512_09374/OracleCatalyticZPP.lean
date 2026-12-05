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

public import Papers.arxiv_2512_09374.OracleCatalyticZPPBase
public import Papers.arxiv_2512_09374.OracleCatalyticSim
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-Error Relativized Simulation of `CL^A_{k-round}` (`lem:cltoz`, Remark 1)

This module proves:

* `guardedProcessAnswers`, `sum_stageHaltTime_le`, `nonAdaptivePTime`, `nonAdaptiveSimStage`:
  shared guarded answer-processing, stage-halting-time counting, and deterministic flat-stage
  simulation machinery for `k`-round non-adaptive oracle catalytic machines.
* `CLNonAdaptiveRoundsStrong_subset_ZPPWithOracle` (Remark 1, `oracle.tex:226`) and
  `CLNonAdaptiveRounds_subset_ZPPWithOracle` (`lem:cltoz`, `oracle.tex:188-221`):
  `CL^A_{k-round} ⊆ ZPP^A` for every `k` and oracle `A`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability

/-! ### 1. Guarded Answer Processing and Stage-Time Counting -/

section NonAdaptiveShared

attribute [local irreducible] ComputableInPolyTime

/-- Guarded `processAnswers` fold keeping `|u| ≤ uBound` at every intermediate step even on
arbitrary inputs (setting `ok := false` if `|u|` ever exceeds `uBound`). -/
@[expose] def guardedAnsStep (R : NonAdaptiveStrongRound) (x : List Bool) (uBound : ℕ)
    (st : Bool × List Bool × List Bool) (p : Bool × ℕ) : Bool × List Bool × List Bool :=
  if !st.1 then st
  else
    let next := R.ansStep.apply x p.2 p.1 st.2.1 st.2.2
    if next.1.length ≤ uBound then (true, next) else (false, [], st.2.2)

/-- Execute `R.initStep` followed by `guardedAnsStep` across `ans.zipIdx`. -/
@[expose] def guardedProcessAnswers (R : NonAdaptiveStrongRound) (x : List Bool) (uBound : ℕ)
    (u τ ans : List Bool) : Bool × List Bool × List Bool :=
  let init := R.initStep.apply x 0 false u τ
  let initSt : Bool × List Bool × List Bool :=
    if init.1.length ≤ uBound then (true, init) else (false, [], τ)
  ans.zipIdx.foldl (guardedAnsStep R x uBound) initSt

theorem guardedProcessAnswers_eq_of_bounded (R : NonAdaptiveStrongRound)
    (x u τ ans : List Bool) (uBound : ℕ)
    (hbd : ∀ i ≤ ans.length,
      ((ans.zipIdx.take i).foldl (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2)
        (R.initStep.apply x 0 false u τ)).1.length ≤ uBound) :
    guardedProcessAnswers R x uBound u τ ans = (true, R.processAnswers x u τ ans) := by
  unfold guardedProcessAnswers; rw [NonAdaptiveStrongRound.processAnswers_eq]
  dsimp only
  have h0 : (R.initStep.apply x 0 false u τ).1.length ≤ uBound := by
    simpa using hbd 0 (Nat.zero_le _)
  rw [ite_eq_left_iff.mpr fun h => (h h0).elim]
  have hind : ∀ i ≤ ans.length,
      (ans.zipIdx.take i).foldl (guardedAnsStep R x uBound)
        (true, R.initStep.apply x 0 false u τ) =
      (true, (ans.zipIdx.take i).foldl (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2)
        (R.initStep.apply x 0 false u τ)) := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have hi' : i < ans.zipIdx.length := by simp; omega
      rw [List.take_succ_eq_append_getElem hi', List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      unfold guardedAnsStep
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hle := hbd (i + 1) hi
      rw [List.take_succ_eq_append_getElem hi', List.foldl_append, List.foldl_cons, List.foldl_nil]
        at hle
      rw [ite_eq_left_iff.mpr fun h => (h hle).elim]
  have htake : ans.zipIdx.take ans.length = ans.zipIdx :=
    List.take_of_length_le (by simp)
  simpa only [htake] using hind ans.length le_rfl

private theorem computableInPolyTime_inPlaceRoundStep_apply (S : InPlaceRoundStep) :
    ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        S.apply p.1.1.1 p.1.2.1 p.1.2.2 p.1.1.2 p.2)
      (encPair (encPair (encPair encBits encBits) (encPair encUnary encBool)) encBits)
      (encPair encBits encBits) := by
  simp_rw [InPlaceRoundStep.apply_eq]
  let encDom := encPair (encPair (encPair encBits encBits) (encPair encUnary encBool)) encBits
  have hnat : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool => p.1.2.1) encDom encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
  have hconv : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool => p) encDom
      (encPair (encPair (encPair encBits encBits) (encPair encNat encBool)) encBits) := by
    have h11 : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool => p.1.1) encDom
        (encPair encBits encBits) := by fun_prop
    have h122 : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool => p.1.2.2) encDom encBool :=
      by fun_prop
    have h2 : ComputableInPolyTime
        (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool => p.2) encDom encBits :=
      by fun_prop
    exact (h11.prod (hnat.prod h122)).prod h2
  have hst : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        S.stateFn (((p.1.1.1, p.1.1.2), (p.1.2.1, p.1.2.2)), p.2))
      (encPair (encPair (encPair encBits encBits) (encPair encUnary encBool)) encBits) encBits :=
    S.state_poly.comp hconv
  have haux : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        encPair (encPair encBits encBits) (encPair encNat encBool)
          ((p.1.1.1, p.1.1.2), (p.1.2.1, p.1.2.2)))
      (encPair (encPair (encPair encBits encBits) (encPair encUnary encBool)) encBits) encBits :=
    ComputableInPolyTime.encoding_comp hconv.fst'
  have htp : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (ℕ × Bool)) × List Bool =>
        S.tapeFn (encPair (encPair encBits encBits) (encPair encNat encBool)
          ((p.1.1.1, p.1.1.2), (p.1.2.1, p.1.2.2)), p.2))
      (encPair (encPair (encPair encBits encBits) (encPair encUnary encBool)) encBits) encBits :=
    S.tape_poly.comp (haux.prod (ComputableInPolyTime.snd _ _))
  exact hst.prod htp

theorem computableInPolyTime_guardedProcessAnswers (R : NonAdaptiveStrongRound) :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × (List Bool × List Bool × List Bool) =>
        guardedProcessAnswers R p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encBits encUnary) (encPair encBits (encPair encBits encBits)))
      (encPair encBool (encPair encBits encBits)) := by
  unfold guardedProcessAnswers
  let encDom := encPair (encPair encBits encUnary) (encPair encBits (encPair encBits encBits))
  let encSt := encPair encBool (encPair encBits encBits)
  have hinitApply : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × (List Bool × List Bool × List Bool) =>
        R.initStep.apply p.1.1 0 false p.2.1 p.2.2.1) encDom (encPair encBits encBits) :=
    (computableInPolyTime_inPlaceRoundStep_apply R.initStep).comp
      (by fun_prop : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × (List Bool × List Bool × List Bool) =>
          (((p.1.1, p.2.1), (0, false)), p.2.2.1))
        encDom
        (encPair (encPair (encPair encBits encBits) (encPair encUnary encBool)) encBits))
  have hinitSt : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × (List Bool × List Bool × List Bool) =>
        let init := R.initStep.apply p.1.1 0 false p.2.1 p.2.2.1
        if init.1.length ≤ p.1.2 then (true, init) else (false, [], p.2.2.1))
      encDom encSt := by
    have h1 := hinitApply.fst'
    fun_prop
  have hstep : ComputableInPolyTime
      (fun q : ((List Bool × ℕ) × (Bool × List Bool × List Bool)) × (Bool × ℕ) =>
        guardedAnsStep R q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encBits encUnary) encSt) (encPair encBool encUnary)) encSt := by
    unfold guardedAnsStep
    have ha := (computableInPolyTime_inPlaceRoundStep_apply R.ansStep).comp
      (by fun_prop : ComputableInPolyTime
        (fun q : ((List Bool × ℕ) × (Bool × List Bool × List Bool)) × (Bool × ℕ) =>
          (((q.1.1.1, q.1.2.2.1), (q.2.2, q.2.1)), q.1.2.2.2))
        (encPair (encPair (encPair encBits encUnary) encSt) (encPair encBool encUnary))
        (encPair (encPair (encPair encBits encBits) (encPair encUnary encBool)) encBits))
    have ha1 := ha.fst'
    fun_prop
  have hlist : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × (List Bool × List Bool × List Bool) => p.2.2.2.zipIdx)
      encDom (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp
      (ComputableInPolyTime.bitsToList.comp (by fun_prop))
  have hsize : PolyBounded (fun p : (List Bool × ℕ) × (List Bool × List Bool × List Bool) =>
      (encDom p).length) (fun p => 2 * p.1.2 + p.2.2.1.length + 10) := by
    have h : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × (List Bool × List Bool × List Bool) =>
          2 * p.1.2 + p.2.2.1.length + 10) encDom encUnary := by fun_prop
    exact h.polyBounded
  exact (ComputableInPolyTime.foldlWith_spec (encP := encPair encBits encUnary)
    (encA := encPair encBool encUnary) (encB := encSt) (encL := encList (encPair encBool encUnary))
    (par := Prod.fst) (list := fun p => p.2.2.2.zipIdx)
    (init := fun p =>
      let init := R.initStep.apply p.1.1 0 false p.2.1 p.2.2.1
      if init.1.length ≤ p.1.2 then (true, init) else (false, [], p.2.2.1))
    (step := fun par st el => guardedAnsStep R par.1 par.2 st el)
    (ComputableInPolyTime.fst _ _) hlist hinitSt hstep
    (fun p _ st => st.2.1.length ≤ p.1.2 ∧ st.2.2.length = p.2.2.1.length)
    (fun p => by
      dsimp only
      split_ifs with h
      · exact ⟨h, R.initStep.apply_snd_length _ _ _ _ _⟩
      · exact ⟨Nat.zero_le _, rfl⟩)
    (fun p _ st el _ ⟨h1, h2⟩ => by
      unfold guardedAnsStep
      cases hst : st.1
      · simp only [Bool.not_false, ↓reduceIte]; exact ⟨h1, h2⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hle
        · exact ⟨hle, (R.ansStep.apply_snd_length _ _ _ _ _).trans h2⟩
        · exact ⟨Nat.zero_le _, h2⟩)
    hsize
    (fun p _ st _ ⟨h1, h2⟩ => by
      simp only [encSt, length_encPair, encBool_apply, encBits_apply, List.length_singleton]
      omega)).1

/-- Total stage-halting-time bound for a `CatalyticNonAdaptiveStrongMachine`: summing the halting
times of all `k + 1` stages across all `τ₀ : Fin catLen → Bool`. -/
theorem sum_stageHaltTime_le {k kWork catLen s uBound : ℕ} {State : Type} [Fintype State]
    {M : CatalyticNonAdaptiveStrongMachine k kWork State} {A : Set (List Bool)}
    {x : List Bool} {POut : List Bool → Prop}
    (hvalid : M.ValidOn A x catLen s uBound POut)
    (hout_fin : ∀ out, POut out → out.length ≤ max uBound 1) :
    ∃ stageTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ,
      (∀ τ₀, (∀ j : Fin (k + 1),
          let prev := M.stageRun A x catLen stageTime τ₀ j.val (by omega)
          let inp := encPair encBits encBits (x, prev.1)
          let cfg := (M.stage j).run inp prev.2 (stageTime j τ₀)
          prev.1.length ≤ uBound ∧ cfg.tapes.state = none ∧
          (M.stage j).workSpace ((M.stage j).initCfg inp prev.2) (stageTime j τ₀) ≤ s ∧
          (∀ hl : j.val < k,
            cfg.tapes.output.length ≤ uBound ∧
            let R := M.round ⟨j.val, hl⟩
            let qs := R.qGen ((x, cfg.tapes.output), List.ofFn cfg.catTape)
            let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
            let init := R.initStep.apply x 0 false cfg.tapes.output (List.ofFn cfg.catTape)
            ∀ i ≤ ans.length,
              ((ans.zipIdx.take i).foldl
                (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2) init).1.length ≤ uBound)) ∧
        (M.stageRun A x catLen stageTime τ₀ (k + 1) le_rfl).2 = τ₀ ∧
        POut (M.stageRun A x catLen stageTime τ₀ (k + 1) le_rfl).1) ∧
      (∀ (j : Fin (k + 1)) (τ₀ : Fin catLen → Bool),
        let prev := M.stageRun A x catLen stageTime τ₀ j.val (by omega)
        let inp := encPair encBits encBits (x, prev.1)
        ∀ u < stageTime j τ₀, ((M.stage j).run inp prev.2 u).tapes.state ≠ none) ∧
      ∑ τ₀ : Fin catLen → Bool, ∑ j : Fin (k + 1), stageTime j τ₀ ≤
        ((k + 1) * 2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1) * (2 * x.length + uBound + 3) *
          storageBound Bool State kWork (kWork * s) * (catLen + 2)) * 2 ^ catLen := by
  classical
  obtain ⟨stTime0, hst0⟩ := hvalid
  let stTime (j : Fin (k + 1)) (τ₀ : Fin catLen → Bool) : ℕ :=
    let prev := M.stageRun A x catLen stTime0 τ₀ j.val (by omega)
    let inp := encPair encBits encBits (x, prev.1)
    Nat.find (⟨stTime0 j τ₀, ((hst0 τ₀).1 j).2.1⟩ :
      ∃ u, ((M.stage j).run inp prev.2 u).tapes.state = none)
  have hst_le : ∀ j τ₀, stTime j τ₀ ≤ stTime0 j τ₀ := fun j τ₀ =>
    Nat.find_min' _ ((hst0 τ₀).1 j).2.1
  have hrun_eq : ∀ τ₀ j (hj : j ≤ k + 1),
      M.stageRun A x catLen stTime τ₀ j hj = M.stageRun A x catLen stTime0 τ₀ j hj := by
    intro τ₀ j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp_rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
      rw [ih (by omega)]
      let jFin : Fin (k + 1) := ⟨j, by omega⟩
      have hhalt_min : ((M.stage jFin).run
          (encPair encBits encBits (x, (M.stageRun A x catLen stTime0 τ₀ jFin.val (by omega)).1))
          (M.stageRun A x catLen stTime0 τ₀ jFin.val (by omega)).2 (stTime jFin τ₀)).tapes.state =
          none :=
        Nat.find_spec (⟨stTime0 jFin τ₀, ((hst0 τ₀).1 jFin).2.1⟩ :
          ∃ u, ((M.stage jFin).run
            (encPair encBits encBits (x, (M.stageRun A x catLen stTime0 τ₀ jFin.val (by omega)).1))
            (M.stageRun A x catLen stTime0 τ₀ jFin.val (by omega)).2 u).tapes.state = none)
      have hcfg_eq : (M.stage jFin).run _ _ (stTime jFin τ₀) =
          (M.stage jFin).run _ _ (stTime0 jFin τ₀) :=
        ((M.stage jFin).runFrom_eq_of_halted _ (hst_le jFin τ₀) hhalt_min).symm
      rw [hcfg_eq]
  have hst_valid : ∀ τ₀, (∀ j : Fin (k + 1),
      let prev := M.stageRun A x catLen stTime τ₀ j.val (by omega)
      let inp := encPair encBits encBits (x, prev.1)
      let cfg := (M.stage j).run inp prev.2 (stTime j τ₀)
      prev.1.length ≤ uBound ∧ cfg.tapes.state = none ∧
      (M.stage j).workSpace ((M.stage j).initCfg inp prev.2) (stTime j τ₀) ≤ s ∧
      (∀ hl : j.val < k,
        cfg.tapes.output.length ≤ uBound ∧
        let R := M.round ⟨j.val, hl⟩
        let qs := R.qGen ((x, cfg.tapes.output), List.ofFn cfg.catTape)
        let ans := qs.map fun q => decide (q ∈ A)
        let init := R.initStep.apply x 0 false cfg.tapes.output (List.ofFn cfg.catTape)
        ∀ i ≤ ans.length,
          ((ans.zipIdx.take i).foldl
            (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2) init).1.length ≤ uBound)) ∧
      (M.stageRun A x catLen stTime τ₀ (k + 1) le_rfl).2 = τ₀ ∧
      POut (M.stageRun A x catLen stTime τ₀ (k + 1) le_rfl).1 := by
    intro τ₀
    refine ⟨fun j => ?_, by rw [hrun_eq]; exact (hst0 τ₀).2.1,
      by rw [hrun_eq]; exact (hst0 τ₀).2.2⟩
    have h0 := (hst0 τ₀).1 j
    have hp := hrun_eq τ₀ j.val (by omega)
    have hhalt_min : ((M.stage j).run
        (encPair encBits encBits (x, (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).1))
        (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).2 (stTime j τ₀)).tapes.state = none :=
      Nat.find_spec (⟨stTime0 j τ₀, h0.2.1⟩ :
        ∃ u, ((M.stage j).run
          (encPair encBits encBits (x, (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).1))
          (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).2 u).tapes.state = none)
    have hcfg_eq : (M.stage j).run
        (encPair encBits encBits (x, (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).1))
        (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).2 (stTime j τ₀) =
      (M.stage j).run
        (encPair encBits encBits (x, (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).1))
        (M.stageRun A x catLen stTime0 τ₀ j.val (by omega)).2 (stTime0 j τ₀) :=
      ((M.stage j).runFrom_eq_of_halted _ (hst_le j τ₀) hhalt_min).symm
    dsimp only
    rw [hp]
    refine ⟨h0.1, hhalt_min, ((M.stage j).workSpace_mono _ (hst_le j τ₀)).trans h0.2.2.1,
      fun hl => by rw [hcfg_eq]; exact h0.2.2.2 hl⟩
  have hst_min : ∀ (j : Fin (k + 1)) (τ₀ : Fin catLen → Bool),
      let prev := M.stageRun A x catLen stTime τ₀ j.val (by omega)
      let inp := encPair encBits encBits (x, prev.1)
      ∀ u < stTime j τ₀, ((M.stage j).run inp prev.2 u).tapes.state ≠ none := by
    intro j τ₀ prev inp u hu
    dsimp only [prev, inp]
    rw [hrun_eq]
    exact Nat.find_min _ hu
  let Target := Fin (k + 1) × BoundedBits uBound ×
    BoundedBits (max uBound 1) × Fin (2 * x.length + uBound + 3) ×
    BoundedStorage Bool State (fun _ : Fin kWork => s) × Fin (catLen + 2) × (Fin catLen → Bool)
  have hout_le : ∀ (τ₀ : Fin catLen → Bool) (j : Fin (k + 1)) (u : ℕ), u ≤ stTime j τ₀ →
      let prev := M.stageRun A x catLen stTime τ₀ j.val (by omega)
      let inp := encPair encBits encBits (x, prev.1)
      ((M.stage j).run inp prev.2 u).tapes.output.length ≤ max uBound 1 := by
    intro τ₀ j u hu
    have hmono : ∀ a₁ b₁, a₁ ≤ b₁ →
        ((M.stage j).run (encPair encBits encBits (x,
          (M.stageRun A x catLen stTime τ₀ j.val (by omega)).1))
          (M.stageRun A x catLen stTime τ₀ j.val (by omega)).2 a₁).tapes.output.length ≤
        ((M.stage j).run (encPair encBits encBits (x,
          (M.stageRun A x catLen stTime τ₀ j.val (by omega)).1))
          (M.stageRun A x catLen stTime τ₀ j.val (by omega)).2 b₁).tapes.output.length := by
      intro a₁ b₁ hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => simp
      | succ d ih =>
        refine Nat.le_trans ih ?_
        dsimp only [CatalyticTM.run_eq]
        rw [← Nat.add_assoc, CatalyticTM.runFrom_succ]
        dsimp only [CatalyticTM.step_eq]
        cases ((M.stage j).runFrom _ (a₁ + d)).tapes.state with
        | none => exact le_rfl
        | some q =>
          dsimp only [CatalyticAction.apply_eq, Action.apply]
          cases ((M.stage j).tr q _ _ _).base.output <;> simp
    refine (hmono u (stTime j τ₀) hu).trans ?_
    by_cases hlt : j.val < k
    · exact (((hst_valid τ₀).1 j).2.2.2 hlt).1.trans (le_max_left _ _)
    · have hjk : j.val = k := by omega
      have hfin := hout_fin _ (hst_valid τ₀).2.2
      rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ] at hfin
      simp only [Nat.lt_irrefl, ↓reduceDIte] at hfin
      have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      subst hj_eq
      exact hfin
  let proj : (Σ (τ₀ : Fin catLen → Bool) (j : Fin (k + 1)), Fin (stTime j τ₀)) → Target :=
    fun ⟨τ₀, j, u⟩ =>
      let prev := M.stageRun A x catLen stTime τ₀ j.val (by omega)
      let inp := encPair encBits encBits (x, prev.1)
      let c := (M.stage j).run inp prev.2 u.val
      have hinp_le : inp.length + 2 ≤ 2 * x.length + uBound + 3 := by
        have hprev : prev.1.length ≤ uBound := ((hst_valid τ₀).1 j).1
        simp only [inp, length_encPair, encBits_apply]
        omega
      (j, ⟨prev.1, ((hst_valid τ₀).1 j).1⟩, ⟨c.tapes.output, hout_le τ₀ j u.val u.isLt.le⟩,
        ⟨c.tapes.inputPos.val, lt_of_lt_of_le c.tapes.inputPos.isLt hinp_le⟩,
        c.tapes.storage.toBounded (fun _ => s), c.catPos, c.catTape)
  have hinj : Function.Injective proj := by
    rintro ⟨τ₁, j₁, u₁⟩ ⟨τ₂, j₂, u₂⟩ h
    have h1 : j₁ = j₂ := congrArg Prod.fst h
    subst h1
    have hprev1 : (⟨(M.stageRun A x catLen stTime τ₁ j₁.val (by omega)).1,
        ((hst_valid τ₁).1 j₁).1⟩ : BoundedBits uBound) =
        ⟨(M.stageRun A x catLen stTime τ₂ j₁.val (by omega)).1, ((hst_valid τ₂).1 j₁).1⟩ :=
      congrArg (fun p => p.2.1) h
    have hout_eq : (⟨((M.stage j₁).run (encPair encBits encBits
          (x, (M.stageRun A x catLen stTime τ₁ j₁.val (by omega)).1))
          (M.stageRun A x catLen stTime τ₁ j₁.val (by omega)).2 u₁.val).tapes.output,
          hout_le τ₁ j₁ u₁.val u₁.isLt.le⟩ : BoundedBits (max uBound 1)) =
        ⟨((M.stage j₁).run (encPair encBits encBits
          (x, (M.stageRun A x catLen stTime τ₂ j₁.val (by omega)).1))
          (M.stageRun A x catLen stTime τ₂ j₁.val (by omega)).2 u₂.val).tapes.output,
          hout_le τ₂ j₁ u₂.val u₂.isLt.le⟩ :=
      congrArg (fun p => p.2.2.1) h
    have hip_eq := congrArg (fun p => p.2.2.2.1) h
    have hstor_b := congrArg (fun p => p.2.2.2.2.1) h
    have hcp_eq := congrArg (fun p => p.2.2.2.2.2.1) h
    have hct_eq := congrArg (fun p => p.2.2.2.2.2.2) h
    dsimp only [proj] at hip_eq hstor_b hcp_eq hct_eq
    have hp1 : (M.stageRun A x catLen stTime τ₁ j₁.val (by omega)).1 =
        (M.stageRun A x catLen stTime τ₂ j₁.val (by omega)).1 :=
      congrArg BoundedBits.val hprev1
    set prev₁ := M.stageRun A x catLen stTime τ₁ j₁.val (by omega)
    set prev₂ := M.stageRun A x catLen stTime τ₂ j₁.val (by omega)
    set inp := encPair encBits encBits (x, prev₁.1)
    have hinp_eq : encPair encBits encBits (x, prev₂.1) = inp := by rw [← hp1]
    set c₁ := (M.stage j₁).run inp prev₁.2 u₁.val
    set c₂ := (M.stage j₁).run inp prev₂.2 u₂.val
    have hcfg_eq : c₁ = c₂ := by
      have hf1 : c₁.tapes.storage.FitsIn (fun _ => s) :=
        (M.stage j₁).storage_fitsIn prev₁.2 ((hst_valid τ₁).1 j₁).2.2.1 u₁.isLt.le
      have hf2 : c₂.tapes.storage.FitsIn (fun _ => s) := by
        have hws2 := ((hst_valid τ₂).1 j₁).2.2.1
        dsimp only [prev₂] at hinp_eq ⊢
        rw [hinp_eq] at hws2
        exact (M.stage j₁).storage_fitsIn prev₂.2 hws2 u₂.isLt.le
      have hstor_b' : c₁.tapes.storage.toBounded (fun _ => s) =
          c₂.tapes.storage.toBounded (fun _ => s) := by
        dsimp only [c₁, c₂, inp]; rw [← hp1] at hstor_b; exact hstor_b
      have hstor := Storage.toBounded_injOn (fun _ : Fin kWork => s) hf1 hf2 hstor_b'
      have hip' : c₁.tapes.inputPos = c₂.tapes.inputPos := Fin.ext (by
        have := congrArg Fin.val hip_eq
        dsimp only at this
        dsimp only [c₁, c₂, inp]; rw [← hp1] at this; exact this)
      have hout' : c₁.tapes.output = c₂.tapes.output := by
        have := congrArg BoundedBits.val hout_eq
        dsimp only at this
        dsimp only [c₁, c₂, inp]; rw [← hp1] at this; exact this
      have hcp' : c₁.catPos = c₂.catPos := by
        dsimp only [c₁, c₂, inp]; rw [← hp1] at hcp_eq; exact hcp_eq
      have hct' : c₁.catTape = c₂.catTape := by
        dsimp only [c₁, c₂, inp]; rw [← hp1] at hct_eq; exact hct_eq
      exact CatalyticCfg.ext
        (Cfg.ext (congrArg Storage.state hstor) hip' (congrArg Storage.workTapes hstor)
          (congrArg Storage.workTapePos hstor) hout') hct' hcp'
    have hrem : stTime j₁ τ₁ - u₁.val = stTime j₁ τ₂ - u₂.val := by
      have hh1 : ((M.stage j₁).runFrom c₁ (stTime j₁ τ₁ - u₁.val)).tapes.state = none := by
        have : u₁.val + (stTime j₁ τ₁ - u₁.val) = stTime j₁ τ₁ := by have := u₁.isLt; omega
        dsimp only [c₁]; dsimp only [CatalyticTM.run_eq]
        rw [← CatalyticTM.runFrom_add, this]; exact ((hst_valid τ₁).1 j₁).2.1
      have hh2 : ((M.stage j₁).runFrom c₂ (stTime j₁ τ₂ - u₂.val)).tapes.state = none := by
        have : u₂.val + (stTime j₁ τ₂ - u₂.val) = stTime j₁ τ₂ := by have := u₂.isLt; omega
        dsimp only [c₂]; dsimp only [CatalyticTM.run_eq]
        rw [← CatalyticTM.runFrom_add, this]
        have h2 := ((hst_valid τ₂).1 j₁).2.1
        dsimp only [prev₂] at hinp_eq ⊢
        rwa [hinp_eq] at h2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rw [hcfg_eq] at hh1
        have hbad :
            ((M.stage j₁).run inp prev₂.2 (u₂.val + (stTime j₁ τ₁ - u₁.val))).tapes.state =
            none := by
          dsimp only [CatalyticTM.run_eq]; rw [CatalyticTM.runFrom_add]; exact hh1
        have hmin2 := hst_min j₁ τ₂ (u₂.val + (stTime j₁ τ₁ - u₁.val)) (by omega)
        dsimp only [prev₂] at hinp_eq ⊢
        rw [hinp_eq] at hmin2
        exact hmin2 hbad
      · rw [← hcfg_eq] at hh2
        have hbad :
            ((M.stage j₁).run inp prev₁.2 (u₁.val + (stTime j₁ τ₂ - u₂.val))).tapes.state =
            none := by
          dsimp only [CatalyticTM.run_eq]; rw [CatalyticTM.runFrom_add]; exact hh2
        exact hst_min j₁ τ₁ (u₁.val + (stTime j₁ τ₂ - u₂.val)) (by omega) hbad
    have hhalt_cfg_eq : (M.stage j₁).run inp prev₁.2 (stTime j₁ τ₁) =
        (M.stage j₁).run inp prev₂.2 (stTime j₁ τ₂) := by
      have h1 : stTime j₁ τ₁ = u₁.val + (stTime j₁ τ₁ - u₁.val) := by have := u₁.isLt; omega
      have h2 : stTime j₁ τ₂ = u₂.val + (stTime j₁ τ₂ - u₂.val) := by have := u₂.isLt; omega
      dsimp only [CatalyticTM.run_eq]
      rw [h1, h2, CatalyticTM.runFrom_add, CatalyticTM.runFrom_add]
      change (M.stage j₁).runFrom c₁ (stTime j₁ τ₁ - u₁.val) =
        (M.stage j₁).runFrom c₂ (stTime j₁ τ₂ - u₂.val)
      rw [hcfg_eq, hrem]
    have hstage_eq : ∀ r (hr : r ≤ k + 1), j₁.val + 1 ≤ r →
        M.stageRun A x catLen stTime τ₁ r hr = M.stageRun A x catLen stTime τ₂ r hr := by
      intro r hr hjr
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases heq : r = j₁.val
        · subst heq
          rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
          dsimp only
          have hfin_eq : (⟨j₁.val, by omega⟩ : Fin (k + 1)) = j₁ := Fin.ext rfl
          rw [hfin_eq]
          change (if hlt : j₁.val < k then
              let after := (M.round ⟨j₁.val, hlt⟩).exec A x
                ((M.stage j₁).run inp prev₁.2 (stTime j₁ τ₁)).tapes.output
                (List.ofFn ((M.stage j₁).run inp prev₁.2 (stTime j₁ τ₁)).catTape)
              (after.1, listToTape catLen after.2)
            else
              (((M.stage j₁).run inp prev₁.2 (stTime j₁ τ₁)).tapes.output,
                ((M.stage j₁).run inp prev₁.2 (stTime j₁ τ₁)).catTape)) =
            (if hlt : j₁.val < k then
              let after := (M.round ⟨j₁.val, hlt⟩).exec A x
                ((M.stage j₁).run (encPair encBits encBits (x, prev₂.1)) prev₂.2
                  (stTime j₁ τ₂)).tapes.output
                (List.ofFn ((M.stage j₁).run (encPair encBits encBits (x, prev₂.1)) prev₂.2
                  (stTime j₁ τ₂)).catTape)
              (after.1, listToTape catLen after.2)
            else
              (((M.stage j₁).run (encPair encBits encBits (x, prev₂.1)) prev₂.2
                  (stTime j₁ τ₂)).tapes.output,
                ((M.stage j₁).run (encPair encBits encBits (x, prev₂.1)) prev₂.2
                  (stTime j₁ τ₂)).catTape))
          rw [hinp_eq, hhalt_cfg_eq]
        · simp_rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
          rw [ih (by omega) (by omega)]
          let rFin : Fin (k + 1) := ⟨r, by omega⟩
          have hrun_r : (M.stage rFin).run
              (encPair encBits encBits (x, (M.stageRun A x catLen stTime τ₂ r (by omega)).1))
              (M.stageRun A x catLen stTime τ₂ r (by omega)).2 (stTime rFin τ₁) =
            (M.stage rFin).run
              (encPair encBits encBits (x, (M.stageRun A x catLen stTime τ₂ r (by omega)).1))
              (M.stageRun A x catLen stTime τ₂ r (by omega)).2 (stTime rFin τ₂) := by
            have hh1 := ((hst_valid τ₁).1 rFin).2.1
            have hh2 := ((hst_valid τ₂).1 rFin).2.1
            rw [ih (by omega) (by omega)] at hh1
            rcases le_total (stTime rFin τ₁) (stTime rFin τ₂) with hle | hle
            · exact ((M.stage rFin).runFrom_eq_of_halted _ hle hh1).symm
            · exact (M.stage rFin).runFrom_eq_of_halted _ hle hh2
          rw [hrun_r]
    have hτ_eq : τ₁ = τ₂ := by
      have hfinal := congrArg Prod.snd (hstage_eq (k + 1) le_rfl (by omega))
      rw [(hst_valid τ₁).2.1, (hst_valid τ₂).2.1] at hfinal
      exact hfinal
    subst hτ_eq
    have hu_eq : u₁ = u₂ := Fin.ext (by have := u₁.isLt; have := u₂.isLt; omega)
    subst hu_eq; rfl
  refine ⟨stTime, hst_valid, hst_min, ?_⟩
  have hsum_card : ∑ τ₀ : Fin catLen → Bool, ∑ j : Fin (k + 1), stTime j τ₀ =
      Fintype.card (Σ (τ₀ : Fin catLen → Bool) (j : Fin (k + 1)), Fin (stTime j τ₀)) := by
    simp [Fintype.card_sigma]
  rw [hsum_card]
  refine (Fintype.card_le_of_injective proj hinj).trans ?_
  have hcb : Fintype.card (BoundedStorage Bool State (fun _ : Fin kWork => s)) ≤
      storageBound Bool State kWork (kWork * s) :=
    card_boundedStorage_le (by simp [Finset.sum_const, smul_eq_mul])
  have hl1 := card_boundedBits_le uBound
  have hl2 := card_boundedBits_le (max uBound 1)
  have hct : Fintype.card Target =
      (k + 1) * Fintype.card (BoundedBits uBound) *
      Fintype.card (BoundedBits (max uBound 1)) *
      (2 * x.length + uBound + 3) *
      Fintype.card (BoundedStorage Bool State (fun _ : Fin kWork => s)) *
      (catLen + 2) * 2 ^ catLen := by
    simp only [Target, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
    ring
  rw [hct]
  gcongr

/-- Explicit polynomial time cap `pTime` bounding `2 * B` from `sum_stageHaltTime_le`. -/
@[expose] noncomputable def nonAdaptivePTime (k kWork nQ cs₁ cs₂ cu₁ cu₂ : ℕ)
    (pCat : Polynomial ℕ) : Polynomial ℕ :=
  let E := storageBoundExp Bool kWork
  let B0 := storageBoundBase Bool (Fin nQ) kWork
  Polynomial.C (2 * (k + 1) * 2 ^ (2 * cu₂ + 3) * B0 * 2 ^ (E * kWork * cs₂)) *
    (Polynomial.X + Polynomial.C 1) ^ (2 * cu₁ + E * kWork * cs₁) *
    (Polynomial.C (2 + cu₁) * Polynomial.X + Polynomial.C (cu₂ + 3)) *
    (pCat + Polynomial.C 2)

theorem nonAdaptivePTime_ge (k kWork nQ cs₁ cs₂ cu₁ cu₂ : ℕ) (pCat : Polynomial ℕ) (n : ℕ) :
    let uBound := cu₁ * Nat.log2 n + cu₂
    let s := cs₁ * Nat.log2 n + cs₂
    2 * ((k + 1) * 2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1) * (2 * n + uBound + 3) *
      storageBound Bool (Fin nQ) kWork (kWork * s) * (pCat.eval n + 2)) ≤
      (nonAdaptivePTime k kWork nQ cs₁ cs₂ cu₁ cu₂ pCat).eval n := by
  intro uBound s
  let E := storageBoundExp Bool kWork
  let B0 := storageBoundBase Bool (Fin nQ) kWork
  have hlog_le : Nat.log2 n ≤ n := by
    by_cases hn : n = 0
    · subst hn; simp
    · rw [Nat.log2_eq_log_two]; exact (Nat.log_lt_self 2 (by omega)).le
  have hpow_u : 2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1) ≤
      2 ^ (2 * cu₂ + 3) * (n + 1) ^ (2 * cu₁) := by
    have hmax : max uBound 1 + 1 ≤ uBound + 2 :=
      Nat.add_le_add_right (max_le (Nat.le_succ uBound) (Nat.succ_pos uBound)) 1
    calc 2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1)
        ≤ 2 ^ (uBound + 1) * 2 ^ (uBound + 2) := by gcongr
      _ = 2 ^ (2 * cu₂ + 3) * 2 ^ ((2 * cu₁) * Nat.log2 n) := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [uBound]; ring
      _ ≤ 2 ^ (2 * cu₂ + 3) * (n + 1) ^ (2 * cu₁) :=
          Nat.mul_le_mul_left _ (oc_two_pow_mul_log2_le (2 * cu₁) n)
  have hsb := storageBound_le_base_mul_pow (Symbol := Bool) (State := Fin nQ) (k := kWork)
    (kWork * s)
  have hsb' : storageBound Bool (Fin nQ) kWork (kWork * s) ≤
      B0 * (2 ^ (E * kWork * cs₂) * (n + 1) ^ (E * kWork * cs₁)) := by
    refine hsb.trans (Nat.mul_le_mul_left B0 ?_)
    have hexp : E * (kWork * s) = E * kWork * cs₂ + (E * kWork * cs₁) * Nat.log2 n := by
      dsimp only [s]; ring
    rw [hexp, pow_add]
    exact Nat.mul_le_mul_left _ (oc_two_pow_mul_log2_le (E * kWork * cs₁) n)
  have hlin : 2 * n + uBound + 3 ≤ (2 + cu₁) * n + (cu₂ + 3) := by
    dsimp only [uBound]; have := Nat.mul_le_mul_left cu₁ hlog_le; nlinarith
  simp only [nonAdaptivePTime, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  calc 2 * ((k + 1) * 2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1) * (2 * n + uBound + 3) *
        storageBound Bool (Fin nQ) kWork (kWork * s) * (pCat.eval n + 2))
      = 2 * (k + 1) * (2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1)) * (2 * n + uBound + 3) *
        storageBound Bool (Fin nQ) kWork (kWork * s) * (pCat.eval n + 2) := by ring
    _ ≤ 2 * (k + 1) * (2 ^ (2 * cu₂ + 3) * (n + 1) ^ (2 * cu₁)) * ((2 + cu₁) * n + (cu₂ + 3)) *
        (B0 * (2 ^ (E * kWork * cs₂) * (n + 1) ^ (E * kWork * cs₁))) * (pCat.eval n + 2) := by
        gcongr
    _ = 2 * (k + 1) * 2 ^ (2 * cu₂ + 3) * B0 * 2 ^ (E * kWork * cs₂) *
        ((n + 1) ^ (2 * cu₁) * (n + 1) ^ (E * kWork * cs₁)) *
        ((2 + cu₁) * n + (cu₂ + 3)) * (pCat.eval n + 2) := by ring
    _ = 2 * (k + 1) * 2 ^ (2 * cu₂ + 3) * B0 * 2 ^ (E * kWork * cs₂) *
        (n + 1) ^ (2 * cu₁ + E * kWork * cs₁) *
        ((2 + cu₁) * n + (cu₂ + 3)) * (pCat.eval n + 2) := by rw [← pow_add]

/-- Deterministic flat simulator for stage `j` of a `CatalyticNonAdaptiveStrongMachine`. -/
@[expose] def nonAdaptiveSimStage {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pTime : Polynomial ℕ)
    (j : Fin (k + 1)) (x u τ : List Bool) : Bool × List Bool × List Bool :=
  let n := x.length
  let s := cs₁ * Nat.log 2 n + cs₂
  let uCap := max (cu₁ * Nat.log 2 n + cu₂) 1
  let par : FlatSimPar := ⟨encPair encBits encBits (x, u), s, uCap⟩
  let trTbl := trTableOf hnQ (CatalyticOracleTM.liftCatalytic (M'.stage j))
  let res := (flatDetStep kWork trTbl par)^[pTime.eval n]
    (flatInitCfg kWork (M'.stage j).q₀.val s τ)
  if res.ok && !res.st.isSome && decide (res.out.length ≤ uCap) then
    (true, res.out, res.catTape)
  else (false, [], τ)

theorem computableInPolyTime_nonAdaptiveSimStage {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pTime : Polynomial ℕ) (j : Fin (k + 1)) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool =>
        nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime j p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encBits))
      (encPair encBool (encPair encBits encBits)) := by
  let encDom := encPair encBits (encPair encBits encBits)
  let trTbl := trTableOf hnQ (CatalyticOracleTM.liftCatalytic (M'.stage j))
  let sFn (n : ℕ) : ℕ := cs₁ * Nat.log 2 n + cs₂
  let uFn (n : ℕ) : ℕ := cu₁ * Nat.log 2 n + cu₂
  have hlog : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      Nat.log 2 p.1.length) encDom encUnary :=
    ComputableInPolyTime.unary_log_two.comp (by fun_prop)
  have hsP : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      sFn p.1.length) encDom encUnary := by unfold sFn; fun_prop
  have huP : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      max (uFn p.1.length) 1) encDom encUnary := by unfold uFn; fun_prop
  have hparP : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      FlatSimPar.mk (encPair encBits encBits (p.1, p.2.1)) (sFn p.1.length)
        (max (uFn p.1.length) 1)) encDom encFlatSimPar := by
    have hinp : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
        encPair encBits encBits (p.1, p.2.1)) encDom encBits :=
      ComputableInPolyTime.encoding_comp (by fun_prop :
        ComputableInPolyTime (fun p : List Bool × List Bool × List Bool => (p.1, p.2.1))
          encDom (encPair encBits encBits))
    fun_prop
  have hinitP : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2) encDom encFlatCatCfg := by
    simp_rw [flatInitCfg_eq]; fun_prop
  have hcntP : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      pTime.eval p.1.length) encDom encUnary :=
    (ComputableInPolyTime.unary_eval pTime).comp (by fun_prop)
  have hsize : PolyBounded (fun p : List Bool × List Bool × List Bool => (encDom p).length)
      (fun p => 2 * (nQ + (encPair encBits encBits (p.1, p.2.1)).length + p.2.2.length +
        kWork * (2 * sFn p.1.length + 1) + max (uFn p.1.length) 1 + pTime.eval p.1.length) *
        6 + 60) := by
    have h : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
        2 * (nQ + (2 * p.1.length + 1 + p.2.1.length) + p.2.2.length +
          kWork * (2 * sFn p.1.length + 1) + max (uFn p.1.length) 1 + pTime.eval p.1.length) *
          6 + 60) encDom encUnary := by fun_prop
    simpa only [length_encPair, encBits_apply] using h.polyBounded
  have hit := ComputableInPolyTime.iterateWith_spec (encIn := encDom)
    (encState := encFlatCatCfg) (encPar := encFlatSimPar)
    (par := fun p => ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
      max (uFn p.1.length) 1⟩)
    (count := fun p => pTime.eval p.1.length)
    (init := fun p => flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)
    (step := flatDetStep kWork trTbl)
    hparP hcntP hinitP (computableInPolyTime_flatDetStep kWork trTbl)
    (fun p i flat => FlatInv kWork nQ p.2.2.length
      ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length, max (uFn p.1.length) 1⟩ i flat)
    (fun p => flatInv_init (M'.stage j).q₀.isLt.le rfl)
    (fun p i flat _ hinv => flatInv_step_det hnQ (M'.stage j) hinv)
    hsize
    (fun p i flat hi hinv => by
      have h1 := length_encFlatCatCfg_le_of_inv hinv
      dsimp only at h1; omega)
  unfold nonAdaptiveSimStage
  have hres := hit.1
  have hok : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      ((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).ok) encDom encBool :=
    encFlatCatCfg_ok_polyTime hres
  have hst : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      !((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).st.isSome) encDom encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.optionIsSome (encFlatCatCfg_st_polyTime hres))
  have hout : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      ((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).out) encDom encBits :=
    encFlatCatCfg_out_polyTime hres
  have hcat : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      ((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).catTape) encDom encBits :=
    encFlatCatCfg_catTape_polyTime hres
  have hle : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      decide (((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).out.length ≤
        max (uFn p.1.length) 1)) encDom encBool :=
    ComputableInPolyTime.unary_le' (ComputableInPolyTime.length_bits.comp hout) huP
  have hcond : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      ((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).ok &&
      !((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).st.isSome &&
      decide (((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
        max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
        (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).out.length ≤
        max (uFn p.1.length) 1)) encDom encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hok hst) hle
  have hthen : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      (true,
        ((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
          max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
          (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).out,
        ((flatDetStep kWork trTbl ⟨encPair encBits encBits (p.1, p.2.1), sFn p.1.length,
          max (uFn p.1.length) 1⟩)^[pTime.eval p.1.length]
          (flatInitCfg kWork (M'.stage j).q₀.val (sFn p.1.length) p.2.2)).catTape))
      encDom (encPair encBool (encPair encBits encBits)) :=
    (ComputableInPolyTime.const true).prod (hout.prod hcat)
  have helse : ComputableInPolyTime (fun p : List Bool × List Bool × List Bool =>
      (false, ([] : List Bool), p.2.2))
      encDom (encPair encBool (encPair encBits encBits)) :=
    (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.const []).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  exact ComputableInPolyTime.ite_decide hcond hthen helse

theorem nonAdaptiveSimStage_exact {k kWork nQ catLen : ℕ} (hnQ : 0 < nQ)
    {M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ)}
    {A : Set (List Bool)} {x : List Bool} {cs₁ cs₂ cu₁ cu₂ : ℕ} {pTime : Polynomial ℕ}
    {stTime : Fin (k + 1) → (Fin catLen → Bool) → ℕ} {outFin : List Bool}
    (hst_valid : ∀ τ₀, (∀ j : Fin (k + 1),
        let prev := M'.stageRun A x catLen stTime τ₀ j.val (by omega)
        let inp := encPair encBits encBits (x, prev.1)
        let cfg := (M'.stage j).run inp prev.2 (stTime j τ₀)
        prev.1.length ≤ cu₁ * Nat.log 2 x.length + cu₂ ∧ cfg.tapes.state = none ∧
        (M'.stage j).workSpace ((M'.stage j).initCfg inp prev.2) (stTime j τ₀) ≤
          cs₁ * Nat.log 2 x.length + cs₂ ∧
        (∀ hl : j.val < k,
          cfg.tapes.output.length ≤ cu₁ * Nat.log 2 x.length + cu₂ ∧
          let R := M'.round ⟨j.val, hl⟩
          let qs := R.qGen ((x, cfg.tapes.output), List.ofFn cfg.catTape)
          let ans := qs.map fun q => @decide (q ∈ A) (Classical.propDecidable _)
          let init := R.initStep.apply x 0 false cfg.tapes.output (List.ofFn cfg.catTape)
          ∀ i ≤ ans.length,
            ((ans.zipIdx.take i).foldl
              (fun st p => R.ansStep.apply x p.2 p.1 st.1 st.2) init).1.length ≤
              cu₁ * Nat.log 2 x.length + cu₂)) ∧
      (M'.stageRun A x catLen stTime τ₀ (k + 1) le_rfl).2 = τ₀ ∧
      (M'.stageRun A x catLen stTime τ₀ (k + 1) le_rfl).1 = outFin)
    (hout_len : outFin.length ≤ max (cu₁ * Nat.log 2 x.length + cu₂) 1)
    (hst_min : ∀ (j : Fin (k + 1)) (τ₀ : Fin catLen → Bool),
      let prev := M'.stageRun A x catLen stTime τ₀ j.val (by omega)
      let inp := encPair encBits encBits (x, prev.1)
      ∀ u < stTime j τ₀, ((M'.stage j).run inp prev.2 u).tapes.state ≠ none)
    (r : Fin catLen → Bool) (j : Fin (k + 1)) :
    let prev := M'.stageRun A x catLen stTime r j.val (by omega)
    let inp := encPair encBits encBits (x, prev.1)
    let cfgH := (M'.stage j).run inp prev.2 (stTime j r)
    let res := nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime j x prev.1 (List.ofFn prev.2)
    (stTime j r ≤ pTime.eval x.length → res = (true, cfgH.tapes.output, List.ofFn cfgH.catTape)) ∧
    (pTime.eval x.length < stTime j r → res.1 = false) := by
  intro prev inp cfgH res
  set s := cs₁ * Nat.log 2 x.length + cs₂
  set uBound := cu₁ * Nat.log 2 x.length + cu₂
  have hj := (hst_valid r).1 j
  have hwsT : (M'.stage j).workSpace ((M'.stage j).initCfg inp prev.2) (pTime.eval x.length) ≤
    s := by
    rcases le_total (pTime.eval x.length) (stTime j r) with hle | hle
    · exact ((M'.stage j).workSpace_mono _ hle).trans hj.2.2.1
    · rw [(M'.stage j).workSpace_eq_of_halted _ hle hj.2.1]; exact hj.2.2.1
  have hout_fin_j : cfgH.tapes.output.length ≤ max uBound 1 := by
    by_cases hlt : j.val < k
    · exact (hj.2.2.2 hlt).1.trans (le_max_left _ _)
    · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
      subst hj_eq
      have hfin := (hst_valid r).2.2
      rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ] at hfin
      simp only [Nat.lt_irrefl, ↓reduceDIte] at hfin
      change cfgH.tapes.output = outFin at hfin
      rw [hfin]; exact hout_len
  have houtT :
      ((M'.stage j).run inp prev.2 (pTime.eval x.length)).tapes.output.length ≤ max uBound 1 := by
    rcases le_total (pTime.eval x.length) (stTime j r) with hle | hle
    · have hmono : ∀ a₁ b₁, a₁ ≤ b₁ →
          ((M'.stage j).run inp prev.2 a₁).tapes.output.length ≤
          ((M'.stage j).run inp prev.2 b₁).tapes.output.length := by
        intro a₁ b₁ hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction d with
        | zero => simp
        | succ d ih =>
          refine Nat.le_trans ih ?_
          dsimp only [CatalyticTM.run_eq]
          rw [← Nat.add_assoc, CatalyticTM.runFrom_succ]
          dsimp only [CatalyticTM.step_eq]
          cases hst : ((M'.stage j).runFrom _ (a₁ + d)).tapes.state with
          | none => exact Nat.le_refl _
          | some q =>
            dsimp only [CatalyticAction.apply_eq, Action.apply]
            cases ((M'.stage j).tr q _ _ _).base.output <;> simp
      exact (hmono _ _ hle).trans hout_fin_j
    · dsimp only [CatalyticTM.run_eq]
      rw [(M'.stage j).runFrom_eq_of_halted _ hle hj.2.1]; exact hout_fin_j
  have hfm := flatDet_iterate_matches hnQ (M'.stage j) inp prev.2 hwsT houtT
  constructor
  · intro hle
    have hrun_eq : (M'.stage j).run inp prev.2 (pTime.eval x.length) = cfgH :=
      (M'.stage j).runFrom_eq_of_halted _ hle hj.2.1
    unfold res nonAdaptiveSimStage
    dsimp only
    rw [hfm.1, hfm.2.1, hfm.2.2.2.2.1, hfm.2.2.2.2.2.2.2.2.2.2.1, hrun_eq, hj.2.1]
    simp only [Option.map_none, Option.isSome_none, Bool.not_false, Bool.and_self,
      show decide (cfgH.tapes.output.length ≤ max (cu₁ * Nat.log 2 x.length + cu₂) 1) = true from
        decide_eq_true hout_fin_j, ↓reduceIte]
  · intro hlt
    have hst_ne : ((M'.stage j).run inp prev.2 (pTime.eval x.length)).tapes.state ≠ none :=
      hst_min j r (pTime.eval x.length) hlt
    have hflat_isSome : ((flatDetStep kWork
        (trTableOf hnQ (CatalyticOracleTM.liftCatalytic (M'.stage j)))
        ⟨inp, s, max uBound 1⟩)^[pTime.eval x.length]
        (flatInitCfg kWork (M'.stage j).q₀.val s (List.ofFn prev.2))).st.isSome = true := by
      rw [hfm.2.1]
      cases hq : ((M'.stage j).run inp prev.2 (pTime.eval x.length)).tapes.state with
      | none => exact absurd hq hst_ne
      | some _ => rfl
    unfold res nonAdaptiveSimStage
    dsimp only
    rw [hflat_isSome]
    simp

end NonAdaptiveShared

/-! ### 2. `lem:cltoz` and Remark 1: `CL^A_{k-round} ⊆ ZPP^A` (`oracle.tex:188-227`) -/

section LemmaCLToZ

attribute [local irreducible] ComputableInPolyTime nonAdaptiveSimStage

/-- Query a list of words sequentially against the oracle, returning the list of Boolean answers. -/
private def queryListProg (qs : List (List Bool)) : WordQueryComp Unit (List Bool) :=
  (fun p => p.2.reverse) <$>
    OracleComp.iterate qs.length
      (fun p : List (List Bool) × List Bool =>
        match p.1 with
        | [] => (pure ([], p.2) : WordQueryComp Unit (List (List Bool) × List Bool))
        | q :: rest => (fun b => (rest, b :: p.2)) <$> queryBit q)
      (qs, [])

private theorem interpret_queryListProg (A : Set (List Bool)) (qs : List (List Bool)) :
    OracleComp.interpret (m := Id) (languageOracle A) (queryListProg qs) =
      qs.map (fun q => @decide (q ∈ A) (Classical.propDecidable _)) := by
  classical
  have hind : ∀ (l : List (List Bool)) (acc : List Bool),
      OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate l.length
          (fun p : List (List Bool) × List Bool =>
            match p.1 with
            | [] => (pure ([], p.2) : WordQueryComp Unit (List (List Bool) × List Bool))
            | q :: rest => (fun b => (rest, b :: p.2)) <$> queryBit q)
          (l, acc)) =
        ([], (l.map fun q => decide (q ∈ A)).reverse ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons q rest ih =>
      intro acc
      simp only [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.interpret_bind,
        OracleComp.interpret_map, interpret_queryBit]
      change OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate rest.length _ (rest, decide (q ∈ A) :: acc)) = _
      rw [ih (decide (q ∈ A) :: acc)]
      simp
  unfold queryListProg
  rw [OracleComp.interpret_map, hind qs []]
  change ((qs.map fun q => decide (q ∈ A)).reverse ++ []).reverse = _
  simp

private theorem isOraclePPTOn_queryListProg :
    IsOraclePPTOn (encList encBits) encBits
      (fun qs => OracleComp.interpret ProbOracleComp.query (queryListProg qs)) := by
  let stepP : List (List Bool) × List Bool →
      WordOracleComp Unit (List (List Bool) × List Bool) :=
    fun p =>
      if p.1.isEmpty then pure ([], p.2)
      else (fun b => (p.1.tail, b :: p.2)) <$>
        OracleComp.interpret ProbOracleComp.query (queryBit (p.1.headD []))
  have hstepPPT : IsOraclePPTOn (encPair (encList encBits) encBits)
      (encPair (encList encBits) encBits) stepP := by
    refine IsOraclePPTOn.cond (by fun_prop) (by
      exact (ComputableInPolyTime.const ([] : List (List Bool)) |>.prod
        (ComputableInPolyTime.snd _ _)).isOraclePPTOn) ?_
    refine (isOraclePPTOn_queryBit (by fun_prop :
      ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.1.headD [])
        (encPair (encList encBits) encBits) encBits)).map_with ?_
    have hcons : ComputableInPolyTime
        (fun p : (List (List Bool) × List Bool) × Bool => p.2 :: p.1.2)
        (encPair (encPair (encList encBits) encBits) encBool) encBits := by
      have : (fun p : (List (List Bool) × List Bool) × Bool => p.2 :: p.1.2) =
          fun p => [p.2] ++ p.1.2 := funext fun p => rfl
      rw [this]
      have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
        ComputableInPolyTime.of_finite _
      fun_prop
    exact (ComputableInPolyTime.listTail encBits |>.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod hcons
  have hstep_eq : ∀ p : List (List Bool) × List Bool,
      OracleComp.interpret ProbOracleComp.query
        (match p.1 with
         | [] => pure ([], p.2)
         | q :: rest => (fun b => (rest, b :: p.2)) <$> queryBit q) = stepP p := by
    rintro ⟨l, acc⟩
    cases l with
    | nil => simp [stepP]
    | cons q rest => simp [stepP, OracleComp.interpret_map]
  have hit := IsOraclePPTOn.iterate_spec (input := encList encBits)
    (stateEncoding := encPair (encList encBits) encBits)
    (count := List.length) (initial := fun qs => (qs, [])) (step := stepP)
    (ComputableInPolyTime.length_list encBits)
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
    hstepPPT
    (fun qs i st => (encList encBits st.1).length ≤ (encList encBits qs).length ∧ st.2.length ≤ i)
    (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun qs i st _ ⟨h1, h2⟩ next hnext => by
      unfold stepP at hnext
      split_ifs at hnext with hemp
      · have heq : next = ([], st.2) := by
          simpa [OracleComp.support] using hnext
        subst heq; exact ⟨by simp, h2.trans (Nat.le_succ i)⟩
      · obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        cases hst1 : st.1 with
        | nil => simp [hst1] at hemp
        | cons q rest =>
          have htl : (encList encBits rest).length ≤ (encList encBits (q :: rest)).length := by
            simp [encList_cons, length_frame]
          exact ⟨(hst1 ▸ htl).trans h1, by simp; omega⟩)
    (size := fun qs => 3 * (encList encBits qs).length + 4)
    (by
      have h : ComputableInPolyTime (fun qs : List (List Bool) =>
          3 * (encList encBits qs).length + 4) (encList encBits) encUnary := by
        have hl := ComputableInPolyTime.encoding_length (encList encBits)
        fun_prop
      exact h.polyBounded)
    (fun qs i st hi ⟨h1, h2⟩ => by
      have hlen : qs.length ≤ (encList encBits qs).length :=
        SizedListEncoding.length_le (encA := encBits) (encL := encList encBits) qs
      simp only [length_encPair, encBits_apply]
      omega)
  have hrev : ComputableInPolyTime (fun p : List (List Bool) × List Bool => p.2.reverse)
      (encPair (encList encBits) encBits) encBits :=
    ComputableInPolyTime.bitsReverse.comp (ComputableInPolyTime.snd _ _)
  refine (hit.1.map hrev).congr fun qs State oracle s => ?_
  unfold queryListProg
  rw [OracleComp.interpret_map, OracleComp.interpret_iterate]
  have hf : (fun p : List (List Bool) × List Bool =>
      OracleComp.interpret ProbOracleComp.query
        (match p.1 with
         | [] => pure ([], p.2)
         | q :: rest => (fun b => (rest, b :: p.2)) <$> queryBit q)) = stepP :=
    funext hstep_eq
  rw [hf]

/-- Execute the first `r ≤ k` stages and oracle rounds of `M'` inside a `WordQueryComp`. -/
private def nonAdaptiveRunRounds {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pTime : Polynomial ℕ) :
    (r : ℕ) → r ≤ k → List Bool → Bool × List Bool × List Bool →
      WordQueryComp Unit (Bool × List Bool × List Bool)
  | 0, _, _, st => pure st
  | r + 1, hr, x, st => do
    let st1 ← nonAdaptiveRunRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pTime r (by omega) x st
    if !st1.1 then pure st1
    else
      let rFin : Fin k := ⟨r, by omega⟩
      let stStage := nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨r, by omega⟩ x
        st1.2.1 st1.2.2
      if !stStage.1 then pure (false, [], st1.2.2)
      else
        let qs := (M'.round rFin).qGen ((x, stStage.2.1), stStage.2.2)
        let ans ← queryListProg qs
        pure (guardedProcessAnswers (M'.round rFin) x (cu₁ * Nat.log 2 x.length + cu₂)
          stStage.2.1 stStage.2.2 ans)

private theorem isOraclePPTOn_nonAdaptiveRunRounds {k kWork nQ : ℕ} (hnQ : 0 < nQ)
    (M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ))
    (cs₁ cs₂ cu₁ cu₂ : ℕ) (pTime : Polynomial ℕ) (r : ℕ) (hr : r ≤ k) :
    IsOraclePPTOn (encPair encBits (encPair encBool (encPair encBits encBits)))
      (encPair encBool (encPair encBits encBits))
      (fun p => OracleComp.interpret ProbOracleComp.query
        (nonAdaptiveRunRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pTime r hr p.1 p.2)) := by
  induction r with
  | zero => exact (ComputableInPolyTime.snd _ _).isOraclePPTOn
  | succ r ih =>
    let rFin : Fin k := ⟨r, by omega⟩
    let jFin : Fin (k + 1) := ⟨r, by omega⟩
    let encSt := encPair encBool (encPair encBits encBits)
    let encIn := encPair encBits encSt
    have hfirst := ih (by omega)
    have harg : ComputableInPolyTime
        (fun p : (List Bool × (Bool × List Bool × List Bool)) ×
            (Bool × List Bool × List Bool) =>
          (p.1.1, p.2.2.1, p.2.2.2))
        (encPair encIn encSt) (encPair encBits (encPair encBits encBits)) :=
      ((ComputableInPolyTime.fst encBits encSt).comp (ComputableInPolyTime.fst encIn encSt)).prod
        ((ComputableInPolyTime.snd encBool (encPair encBits encBits)).comp
          (ComputableInPolyTime.snd encIn encSt))
    have hstageP : ComputableInPolyTime
        (fun p : (List Bool × (Bool × List Bool × List Bool)) ×
            (Bool × List Bool × List Bool) =>
          nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin p.1.1 p.2.2.1 p.2.2.2)
        (encPair encIn encSt) encSt :=
      (computableInPolyTime_nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin).comp harg
    have hqsP : ComputableInPolyTime
        (fun p : (List Bool × (Bool × List Bool × List Bool)) ×
            (Bool × List Bool × List Bool) =>
          let stStage :=
            nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin p.1.1 p.2.2.1 p.2.2.2
          (M'.round rFin).qGen ((p.1.1, stStage.2.1), stStage.2.2))
        (encPair encIn encSt) (encList encBits) :=
      (M'.round rFin).qGen_poly.comp
        ((((ComputableInPolyTime.fst encBits encSt).comp
            (ComputableInPolyTime.fst encIn encSt)).prod
          hstageP.snd'.fst').prod hstageP.snd'.snd')
    have hqProg : IsOraclePPTOn (encPair encIn encSt) encSt
        (fun p =>
          (fun ans =>
            let stStage :=
              nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin p.1.1 p.2.2.1 p.2.2.2
            guardedProcessAnswers (M'.round rFin) p.1.1 (cu₁ * Nat.log 2 p.1.1.length + cu₂)
              stStage.2.1 stStage.2.2 ans) <$>
          OracleComp.interpret ProbOracleComp.query
            (queryListProg ((M'.round rFin).qGen
              ((p.1.1, (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin
                  p.1.1 p.2.2.1 p.2.2.2).2.1),
                (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin
                  p.1.1 p.2.2.1 p.2.2.2).2.2)))) := by
      refine (isOraclePPTOn_queryListProg.preprocess hqsP).map_with ?_
      have hx : ComputableInPolyTime
          (fun q : ((List Bool × (Bool × List Bool × List Bool)) ×
              (Bool × List Bool × List Bool)) × List Bool => q.1.1.1)
          (encPair (encPair encIn encSt) encBits) encBits :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
      have hst1 := hstageP.comp (ComputableInPolyTime.fst (encPair encIn encSt) encBits)
      have hlog : ComputableInPolyTime
          (fun q : ((List Bool × (Bool × List Bool × List Bool)) ×
              (Bool × List Bool × List Bool)) × List Bool =>
            Nat.log 2 q.1.1.1.length)
          (encPair (encPair encIn encSt) encBits) encUnary :=
        ComputableInPolyTime.unary_log_two.comp (ComputableInPolyTime.length_bits.comp hx)
      have huP : ComputableInPolyTime
          (fun q : ((List Bool × (Bool × List Bool × List Bool)) ×
              (Bool × List Bool × List Bool)) × List Bool =>
            cu₁ * Nat.log 2 q.1.1.1.length + cu₂)
          (encPair (encPair encIn encSt) encBits) encUnary :=
        ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.unary_mul.comp
            ((ComputableInPolyTime.const cu₁).prod hlog)).prod (ComputableInPolyTime.const cu₂))
      exact (computableInPolyTime_guardedProcessAnswers (M'.round rFin)).comp
        ((hx.prod huP).prod
          (hst1.snd'.fst'.prod
            (hst1.snd'.snd'.prod (ComputableInPolyTime.snd (encPair encIn encSt) encBits))))
    let stepR (a : List Bool × (Bool × List Bool × List Bool))
        (st1 : Bool × List Bool × List Bool) :
        WordOracleComp Unit (Bool × List Bool × List Bool) :=
      if !st1.1 then pure st1
      else if !(nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin
          a.1 st1.2.1 st1.2.2).1 then
        pure (false, [], st1.2.2)
      else
        (fun ans =>
          let stStage :=
            nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin a.1 st1.2.1 st1.2.2
          guardedProcessAnswers (M'.round rFin) a.1 (cu₁ * Nat.log 2 a.1.length + cu₂)
            stStage.2.1 stStage.2.2 ans) <$>
        OracleComp.interpret ProbOracleComp.query
          (queryListProg ((M'.round rFin).qGen
            ((a.1, (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin
                a.1 st1.2.1 st1.2.2).2.1),
              (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin
                a.1 st1.2.1 st1.2.2).2.2)))
    have hinner : IsOraclePPTOn (encPair encIn encSt) encSt (fun p => stepR p.1 p.2) := by
      have hc1 : ComputableInPolyTime
          (fun p : (List Bool × (Bool × List Bool × List Bool)) ×
              (Bool × List Bool × List Bool) => !p.2.1)
          (encPair encIn encSt) encBool :=
        ComputableInPolyTime.bool_not.comp
          ((ComputableInPolyTime.fst encBool (encPair encBits encBits)).comp
            (ComputableInPolyTime.snd encIn encSt))
      have hc2 : ComputableInPolyTime
          (fun p : (List Bool × (Bool × List Bool × List Bool)) ×
              (Bool × List Bool × List Bool) =>
            !(nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime jFin
              p.1.1 p.2.2.1 p.2.2.2).1)
          (encPair encIn encSt) encBool :=
        ComputableInPolyTime.bool_not.comp hstageP.fst'
      refine IsOraclePPTOn.cond hc1 (ComputableInPolyTime.snd encIn encSt).isOraclePPTOn ?_
      refine IsOraclePPTOn.cond hc2
        ((ComputableInPolyTime.const false).prod
          ((ComputableInPolyTime.const []).prod
            ((ComputableInPolyTime.snd encBits encBits).comp
              ((ComputableInPolyTime.snd encBool (encPair encBits encBits)).comp
                (ComputableInPolyTime.snd encIn encSt))))).isOraclePPTOn
        hqProg
    refine (hfirst.bind_with hinner).congr fun p St oracle s => ?_
    have hcomp : OracleComp.interpret ProbOracleComp.query
          (nonAdaptiveRunRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pTime (r + 1) hr p.1 p.2) =
        OracleComp.interpret ProbOracleComp.query
          (nonAdaptiveRunRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pTime r (by omega) p.1 p.2) >>=
        stepR p := by
      conv_lhs => unfold nonAdaptiveRunRounds
      rw [OracleComp.interpret_bind]
      congr 1
      funext st1
      dsimp only [stepR]
      split_ifs
      · exact OracleComp.interpret_pure _ _
      · exact OracleComp.interpret_pure _ _
      · rw [OracleComp.interpret_bind, map_eq_pure_bind]
        congr 1
    rw [hcomp]

/-- **Remark 1 (`oracle.tex:226`)**: The stronger `inplaceFL` variant of `CL^A_{k-round}` is
contained in `ZPP^A` for every `k` and oracle `A`. -/
theorem CLNonAdaptiveRoundsStrong_subset_ZPPWithOracle (k : ℕ) (A : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) : CLNonAdaptiveRoundsStrong k A enc ⊆ ZPPWithOracle A enc := by
  classical
  rintro L ⟨f, pc, kWork, State, hfin, M, cs₁, cs₂, cu₁, cu₂, cc₁, cc₂, hLf, hM⟩
  let _ : Finite State := hfin
  let _ : Fintype State := Fintype.ofFinite State
  let nQ := Fintype.card State
  let eQ : State ≃ Fin nQ := Fintype.equivFin State
  have hnQ : 0 < nQ := Fin.pos (eQ (M.stage ⟨0, Nat.zero_lt_succ k⟩).q₀)
  let stage' : Fin (k + 1) → CatalyticTM kWork (Fin nQ) := fun j => reindexTM eQ (M.stage j)
  let M' : CatalyticNonAdaptiveStrongMachine k kWork (Fin nQ) :=
    { stage := stage', round := M.round }
  have hM' : ∀ a, M'.ValidOn A (enc a) (cc₁ * pc.eval (enc a).length + cc₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂) (cu₁ * Nat.log2 (enc a).length + cu₂)
      (· = encBool (f a)) := by
    intro a
    obtain ⟨stTime, hst⟩ := hM a
    refine ⟨stTime, fun τ₀ => ?_⟩
    have hsr : ∀ j (hj : j ≤ k + 1),
        M'.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀ j hj =
        M.stageRun A (enc a) (cc₁ * pc.eval (enc a).length + cc₂) stTime τ₀ j hj := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
        rw [ih (by omega)]
        dsimp only [M', stage']
        rw [run_reindexTM]; rfl
    refine ⟨fun j => ?_, by rw [hsr]; exact (hst τ₀).2.1, by rw [hsr]; exact (hst τ₀).2.2⟩
    have hj := (hst τ₀).1 j
    dsimp only [M', stage']
    rw [hsr j.val (by omega), run_reindexTM, workSpace_reindexTM]
    refine ⟨hj.1, by dsimp only [CatalyticCfg.mapState_eq, Cfg.mapState]; exact
        Option.map_eq_none_iff.mpr hj.2.1, hj.2.2.1, fun hl => hj.2.2.2 hl⟩
  let pCat : Polynomial ℕ := Polynomial.C cc₁ * pc + Polynomial.C cc₂
  have hpCat_eval : ∀ n, pCat.eval n = cc₁ * pc.eval n + cc₂ := fun n => by simp [pCat]
  let pTime := nonAdaptivePTime k kWork nQ cs₁ cs₂ cu₁ cu₂ pCat
  let sFn (n : ℕ) : ℕ := cs₁ * Nat.log 2 n + cs₂
  let uFn (n : ℕ) : ℕ := cu₁ * Nat.log 2 n + cu₂
  have hsFn_eq : ∀ n, sFn n = cs₁ * Nat.log2 n + cs₂ := fun n => by
    unfold sFn; by_cases hn : n = 0; · subst hn; simp
    · rw [Nat.log2_eq_log_two]
  have huFn_eq : ∀ n, uFn n = cu₁ * Nat.log2 n + cu₂ := fun n => by
    unfold uFn; by_cases hn : n = 0; · subst hn; simp
    · rw [Nat.log2_eq_log_two]
  let simStage := nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime
  have hsimStage_poly : ∀ j : Fin (k + 1),
      ComputableInPolyTime
        (fun p : List Bool × List Bool × List Bool => simStage j p.1 p.2.1 p.2.2)
        (encPair encBits (encPair encBits encBits))
        (encPair encBool (encPair encBits encBits)) :=
    fun j => computableInPolyTime_nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime j
  let runRounds := nonAdaptiveRunRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pTime
  have hrunRounds_ppt : ∀ (r : ℕ) (hr : r ≤ k),
      IsOraclePPTOn (encPair encBits (encPair encBool (encPair encBits encBits)))
        (encPair encBool (encPair encBits encBits))
        (fun p => OracleComp.interpret ProbOracleComp.query (runRounds r hr p.1 p.2)) :=
    fun r hr => isOraclePPTOn_nonAdaptiveRunRounds hnQ M' cs₁ cs₂ cu₁ cu₂ pTime r hr
  let finishStage (x : List Bool) (st : Bool × List Bool × List Bool) : Option Bool :=
    if !st.1 then none
    else
      let res := simStage ⟨k, Nat.lt_succ_self k⟩ x st.2.1 st.2.2
      if !res.1 then none
      else if res.2.1 == encBool true then some true
      else if res.2.1 == encBool false then some false
      else none
  let prog (p : α × List Bool) : WordQueryComp Unit (Option Bool) :=
    finishStage (enc p.1) <$> runRounds k le_rfl (enc p.1) (true, [], p.2)
  let V (p : α × List Bool) : Option Bool :=
    OracleComp.interpret (m := Id) (languageOracle A) (prog p)
  have hppt : IsOraclePPTOn (encPair enc encBits) (encOption encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (prog p)) := by
    have hprep : ComputableInPolyTime (fun p : α × List Bool => (enc p.1, (true, [], p.2)))
        (encPair enc encBits) (encPair encBits (encPair encBool (encPair encBits encBits))) := by
      have h1 := ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
      fun_prop
    have hfinP : ComputableInPolyTime
        (fun q : (α × List Bool) × (Bool × List Bool × List Bool) =>
          finishStage (enc q.1.1) q.2)
        (encPair (encPair enc encBits) (encPair encBool (encPair encBits encBits)))
        (encOption encBool) := by
      unfold finishStage
      let encF := encPair (encPair enc encBits) (encPair encBool (encPair encBits encBits))
      have h1 : ComputableInPolyTime
          (fun q : (α × List Bool) × (Bool × List Bool × List Bool) => enc q.1.1)
          encF encBits :=
        ComputableInPolyTime.encoding_comp
          ((ComputableInPolyTime.fst enc encBits).comp
            (ComputableInPolyTime.fst (encPair enc encBits)
              (encPair encBool (encPair encBits encBits))))
      have harg : ComputableInPolyTime
          (fun q : (α × List Bool) × (Bool × List Bool × List Bool) =>
            (enc q.1.1, q.2.2.1, q.2.2.2))
          encF (encPair encBits (encPair encBits encBits)) :=
        h1.prod ((ComputableInPolyTime.snd encBool (encPair encBits encBits)).comp
          (ComputableInPolyTime.snd (encPair enc encBits)
            (encPair encBool (encPair encBits encBits))))
      have hres := (hsimStage_poly ⟨k, Nat.lt_succ_self k⟩).comp harg
      have hc0 : ComputableInPolyTime
          (fun q : (α × List Bool) × (Bool × List Bool × List Bool) => !q.2.1) encF encBool :=
        ComputableInPolyTime.bool_not.comp
          ((ComputableInPolyTime.fst encBool (encPair encBits encBits)).comp
            (ComputableInPolyTime.snd (encPair enc encBits)
              (encPair encBool (encPair encBits encBits))))
      have hc1 : ComputableInPolyTime
          (fun q : (α × List Bool) × (Bool × List Bool × List Bool) =>
            !(simStage ⟨k, Nat.lt_succ_self k⟩ (enc q.1.1) q.2.2.1 q.2.2.2).1) encF encBool :=
        ComputableInPolyTime.bool_not.comp hres.fst'
      have hc2 : ComputableInPolyTime
          (fun q : (α × List Bool) × (Bool × List Bool × List Bool) =>
            (simStage ⟨k, Nat.lt_succ_self k⟩ (enc q.1.1) q.2.2.1 q.2.2.2).2.1 == encBool true)
          encF encBool :=
        ComputableInPolyTime.beq hres.snd'.fst' (ComputableInPolyTime.const (encBool true))
      have hc3 : ComputableInPolyTime
          (fun q : (α × List Bool) × (Bool × List Bool × List Bool) =>
            (simStage ⟨k, Nat.lt_succ_self k⟩ (enc q.1.1) q.2.2.1 q.2.2.2).2.1 == encBool false)
          encF encBool :=
        ComputableInPolyTime.beq hres.snd'.fst' (ComputableInPolyTime.const (encBool false))
      exact ComputableInPolyTime.ite_decide hc0 (ComputableInPolyTime.const none)
        (ComputableInPolyTime.ite_decide hc1 (ComputableInPolyTime.const none)
          (ComputableInPolyTime.ite_decide hc2 (ComputableInPolyTime.const (some true))
            (ComputableInPolyTime.ite_decide hc3 (ComputableInPolyTime.const (some false))
              (ComputableInPolyTime.const none))))
    simpa only [prog, OracleComp.interpret_map] using
      ((hrunRounds_ppt k le_rfl).preprocess hprep).map_with hfinP
  refine ⟨pCat, V, ⟨prog, hppt, fun _ => rfl⟩, fun a => ?_⟩
  set n := (enc a).length
  set catLen := pCat.eval n
  have hcatLen : catLen = cc₁ * pc.eval n + cc₂ := hpCat_eval n
  set s := sFn n
  set uBound := uFn n
  have hs_eq : s = cs₁ * Nat.log2 n + cs₂ := hsFn_eq n
  have hu_eq : uBound = cu₁ * Nat.log2 n + cu₂ := huFn_eq n
  have hM'_a : M'.ValidOn A (enc a) catLen s uBound (· = encBool (f a)) := by
    rw [hcatLen, hs_eq, hu_eq]; exact hM' a
  obtain ⟨stTime, hst_valid, hst_min, hsum⟩ := sum_stageHaltTime_le hM'_a
    (fun out hout => by rw [hout]; simp)
  have hsim_exact := nonAdaptiveSimStage_exact (pTime := pTime) hnQ hst_valid (by simp) hst_min
  have hrounds_exact : ∀ (τ₀ : Fin catLen → Bool) (r : ℕ) (hr : r ≤ k),
      let res := OracleComp.interpret (m := Id) (languageOracle A)
        (runRounds r hr (enc a) (true, [], List.ofFn τ₀))
      ((∀ j : Fin (k + 1), j.val < r → stTime j τ₀ ≤ pTime.eval n) →
        res = (true, (M'.stageRun A (enc a) catLen stTime τ₀ r (by omega)).1,
          List.ofFn (M'.stageRun A (enc a) catLen stTime τ₀ r (by omega)).2)) ∧
      ((∃ j : Fin (k + 1), j.val < r ∧ pTime.eval n < stTime j τ₀) → res.1 = false) := by
    intro τ₀ r hr
    induction r with
    | zero =>
      exact ⟨fun _ => rfl, fun ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩
    | succ r ih =>
      have ih' := ih (by omega)
      set prev := OracleComp.interpret (m := Id) (languageOracle A)
        (runRounds r (by omega) (enc a) (true, [], List.ofFn τ₀))
      have hstep_eval : OracleComp.interpret (m := Id) (languageOracle A)
          (runRounds (r + 1) hr (enc a) (true, [], List.ofFn τ₀)) =
        if !prev.1 then prev
        else
          let rFin : Fin k := ⟨r, by omega⟩
          let stStage := simStage ⟨r, by omega⟩ (enc a) prev.2.1 prev.2.2
          if !stStage.1 then (false, [], prev.2.2)
          else
            let qs := (M'.round rFin).qGen ((enc a, stStage.2.1), stStage.2.2)
            let ans := qs.map fun q => decide (q ∈ A)
            guardedProcessAnswers (M'.round rFin) (enc a) uBound
              stStage.2.1 stStage.2.2 ans := by
        change OracleComp.interpret (m := Id) (languageOracle A)
          (runRounds r (by omega) (enc a) (true, [], List.ofFn τ₀) >>= _) = _
        rw [OracleComp.interpret_bind]
        change OracleComp.interpret (m := Id) (languageOracle A)
          (if !prev.1 then pure prev
          else
            let stStage := simStage ⟨r, by omega⟩ (enc a) prev.2.1 prev.2.2
            if !stStage.1 then pure (false, [], prev.2.2)
            else
              queryListProg ((M'.round ⟨r, by omega⟩).qGen ((enc a, stStage.2.1), stStage.2.2)) >>=
                fun ans =>
                  pure (guardedProcessAnswers (M'.round ⟨r, by omega⟩) (enc a) uBound
                    stStage.2.1 stStage.2.2 ans)) = _
        split_ifs
        · rfl
        · dsimp only
          split_ifs
          · rfl
          · rw [OracleComp.interpret_bind, interpret_queryListProg]; rfl
      constructor
      · intro hall
        have hprev := ih'.1 fun j hj => hall j (by omega)
        have hsr_r := (hsim_exact τ₀ ⟨r, by omega⟩).1 (hall ⟨r, by omega⟩ (Nat.lt_succ_self r))
        rw [hstep_eval, hprev]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        dsimp only [simStage]
        simp only [hsr_r, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hbd := (((hst_valid τ₀).1 ⟨r, by omega⟩).2.2.2 (by dsimp; omega)).2
        rw [guardedProcessAnswers_eq_of_bounded _ _ _ _ _ _ hbd]
        conv_rhs => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
        dsimp only
        simp only [show r < k by omega, ↓reduceDIte, NonAdaptiveStrongRound.exec_eq]
        rw [ofFn_listToTape (by simp [NonAdaptiveStrongRound.processAnswers_snd_length])]
      · rintro ⟨j, hjlt, hgt⟩
        by_cases hjr : j.val < r
        · have hprev := ih'.2 ⟨j, hjr, hgt⟩
          rw [hstep_eval]; simp [hprev]
        · have hjeq : j = ⟨r, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
          rw [hjeq] at hgt
          by_cases hprev_ok : prev.1 = false
          · rw [hstep_eval]; simp [hprev_ok]
          · have hall_prev : ∀ j' : Fin (k + 1), j'.val < r → stTime j' τ₀ ≤ pTime.eval n := by
              intro j' hj'
              by_contra hlt'; push Not at hlt'
              exact hprev_ok (ih'.2 ⟨j', hj', hlt'⟩)
            have hprev := ih'.1 hall_prev
            have hfail := (hsim_exact τ₀ ⟨r, by omega⟩).2 hgt
            rw [hstep_eval, hprev]
            dsimp only [simStage]
            simp [hfail]
  constructor
  · intro r b hb
    have hV_eq : V (a, List.ofFn r) = finishStage (enc a)
        (OracleComp.interpret (m := Id) (languageOracle A)
          (runRounds k le_rfl (enc a) (true, [], List.ofFn r))) := by
      unfold V prog; rw [OracleComp.interpret_map]; rfl
    rw [hV_eq] at hb
    by_cases hall : ∀ j : Fin (k + 1), stTime j r ≤ pTime.eval n
    · have hrr := (hrounds_exact r k le_rfl).1 fun j _ => hall j
      have hfk := (hsim_exact r ⟨k, Nat.lt_succ_self k⟩).1 (hall ⟨k, Nat.lt_succ_self k⟩)
      rw [hrr] at hb
      unfold finishStage at hb
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
      change (if !(nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩ (enc a)
          (M'.stageRun A (enc a) catLen stTime r k (by omega)).1
          (List.ofFn (M'.stageRun A (enc a) catLen stTime r k (by omega)).2)).1 then none
        else if (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩ (enc a)
          (M'.stageRun A (enc a) catLen stTime r k (by omega)).1
          (List.ofFn (M'.stageRun A (enc a) catLen stTime r k (by omega)).2)).2.1 == encBool true
          then some true
        else if (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩ (enc a)
          (M'.stageRun A (enc a) catLen stTime r k (by omega)).1
          (List.ofFn (M'.stageRun A (enc a) catLen stTime r k (by omega)).2)).2.1 == encBool false
          then some false else none) = some b at hb
      rw [hfk] at hb
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
      have hout_eq : ((M'.stage ⟨k, Nat.lt_succ_self k⟩).run
          (encPair encBits encBits (enc a, (M'.stageRun A (enc a) catLen stTime r k (by omega)).1))
          (M'.stageRun A (enc a) catLen stTime r k (by omega)).2
          (stTime ⟨k, Nat.lt_succ_self k⟩ r)).tapes.output = encBool (f a) := by
        have hfin := (hst_valid r).2.2
        conv_lhs at hfin => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
        simpa only [Nat.lt_irrefl, ↓reduceDIte] using hfin
      rw [hout_eq] at hb
      cases hfa : f a
      · rw [hfa] at hb
        have hbf : b = false := by simpa [encBool] using hb.symm
        simp [hLf a, hfa, hbf]
      · rw [hfa] at hb
        have hbt : b = true := by simpa [encBool] using hb.symm
        simp [hLf a, hfa, hbt]
    · push Not at hall
      obtain ⟨j, hgt⟩ := hall
      by_cases hjk : j.val < k
      · have hfail := (hrounds_exact r k le_rfl).2 ⟨j, hjk, hgt⟩
        unfold finishStage at hb
        simp [hfail] at hb
      · have hjeq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hjeq] at hgt
        by_cases hprev_all : ∀ j' : Fin (k + 1), j'.val < k → stTime j' r ≤ pTime.eval n
        · have hrr := (hrounds_exact r k le_rfl).1 hprev_all
          have hfk := (hsim_exact r ⟨k, Nat.lt_succ_self k⟩).2 hgt
          rw [hrr] at hb
          unfold finishStage at hb
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
          change (if !(nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩
              (enc a) (M'.stageRun A (enc a) catLen stTime r k (by omega)).1
              (List.ofFn (M'.stageRun A (enc a) catLen stTime r k (by omega)).2)).1 then none
            else _) = some b at hb
          simp [hfk] at hb
        · push Not at hprev_all
          obtain ⟨j', hj', hgt'⟩ := hprev_all
          have hfail := (hrounds_exact r k le_rfl).2 ⟨j', hj', hgt'⟩
          unfold finishStage at hb
          simp [hfail] at hb
  · have hmarkov := markov_fin_bool (fun r => ∑ j : Fin (k + 1), stTime j r) hsum
    have hB_le : 2 * ((k + 1) * 2 ^ (uBound + 1) * 2 ^ (max uBound 1 + 1) *
        (2 * n + uBound + 3) * storageBound Bool (Fin nQ) kWork (kWork * s) * (catLen + 2)) ≤
        pTime.eval n := by
      rw [hs_eq, hu_eq]; exact nonAdaptivePTime_ge k kWork nQ cs₁ cs₂ cu₁ cu₂ pCat n
    refine hmarkov.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r hr => ?_))
    have hall : ∀ j : Fin (k + 1), stTime j r ≤ pTime.eval n := fun j =>
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.mem_filter.mp hr).2).trans hB_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hV_eq : V (a, List.ofFn r) = finishStage (enc a)
        (OracleComp.interpret (m := Id) (languageOracle A)
          (runRounds k le_rfl (enc a) (true, [], List.ofFn r))) := by
      unfold V prog; rw [OracleComp.interpret_map]; rfl
    rw [hV_eq]
    have hrr := (hrounds_exact r k le_rfl).1 fun j _ => hall j
    have hfk := (hsim_exact r ⟨k, Nat.lt_succ_self k⟩).1 (hall ⟨k, Nat.lt_succ_self k⟩)
    rw [hrr]
    unfold finishStage
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    change (if !(nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩ (enc a)
        (M'.stageRun A (enc a) catLen stTime r k (by omega)).1
        (List.ofFn (M'.stageRun A (enc a) catLen stTime r k (by omega)).2)).1 then none
      else if (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩ (enc a)
        (M'.stageRun A (enc a) catLen stTime r k (by omega)).1
        (List.ofFn (M'.stageRun A (enc a) catLen stTime r k (by omega)).2)).2.1 == encBool true
        then some true
      else if (nonAdaptiveSimStage hnQ M' cs₁ cs₂ cu₁ cu₂ pTime ⟨k, Nat.lt_succ_self k⟩ (enc a)
        (M'.stageRun A (enc a) catLen stTime r k (by omega)).1
        (List.ofFn (M'.stageRun A (enc a) catLen stTime r k (by omega)).2)).2.1 == encBool false
        then some false else none).isSome = true
    rw [hfk]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hout_eq : ((M'.stage ⟨k, Nat.lt_succ_self k⟩).run
        (encPair encBits encBits (enc a, (M'.stageRun A (enc a) catLen stTime r k (by omega)).1))
        (M'.stageRun A (enc a) catLen stTime r k (by omega)).2
        (stTime ⟨k, Nat.lt_succ_self k⟩ r)).tapes.output = encBool (f a) := by
      have hfin := (hst_valid r).2.2
      conv_lhs at hfin => rw [CatalyticNonAdaptiveStrongMachine.stageRun_succ]
      simpa only [Nat.lt_irrefl, ↓reduceDIte] using hfin
    rw [hout_eq]
    cases f a <;> simp

/-- **`lem:cltoz` (`oracle.tex:188-221`)**: For every `k` and oracle `A`,
`CL^A_{k-round} ⊆ ZPP^A`. -/
theorem CLNonAdaptiveRounds_subset_ZPPWithOracle (k : ℕ) (A : Set (List Bool)) {α : Type}
    (enc : α ↪ List Bool) : CLNonAdaptiveRounds k A enc ⊆ ZPPWithOracle A enc :=
  (CLNonAdaptiveRounds_subset_Strong k A enc).trans
    (CLNonAdaptiveRoundsStrong_subset_ZPPWithOracle k A enc)

end LemmaCLToZ

end Papers.arxiv_2512_09374
