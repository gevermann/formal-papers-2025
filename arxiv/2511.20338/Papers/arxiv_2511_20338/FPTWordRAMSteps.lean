module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.FPTWordRAMDP
public import Papers.arxiv_2511_20338.FPTWordRAMEnum
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Subroutines, Realization, and Admissibility for Section 5 FPT Algorithms

Defines the modular Word-RAM loop steps (`dpColStep`, `phase1Step`, `minFinalStep`,
`backtrackStep`) and the top-level combined program `fptTemporalProg` realizing Algorithms 1 and 2
of *Maintaining Bipartite Colourings on Temporal Graphs on a Budget* (`arXiv:2511.20338`), together
with their exact-basis realization certificates, basic frame/frontier lemmas, and `ValidHistory`
admissibility proofs.

## Main definitions

* `Papers.arxiv_2511_20338.dpColStep`
* `Papers.arxiv_2511_20338.phase1Step`
* `Papers.arxiv_2511_20338.minFinalStep`
* `Papers.arxiv_2511_20338.backtrackStep`
* `Papers.arxiv_2511_20338.fptTemporalProg`

## Main results

* `Papers.arxiv_2511_20338.ColoringsAt.of_mem_eq`
* `Papers.arxiv_2511_20338.dpColStep_basic`, `Papers.arxiv_2511_20338.phase1Step_basic`
* `Papers.arxiv_2511_20338.minFinalLoop_spec`, `Papers.arxiv_2511_20338.backtrackStep_basic`
* `Papers.arxiv_2511_20338.validHistory_phase1Step`,
  `Papers.arxiv_2511_20338.validHistory_minFinalLoop`,
  `Papers.arxiv_2511_20338.validHistory_backtrackLoop`
* `Papers.arxiv_2511_20338.fptTemporalProg_realizes`
-/

public section

namespace Papers.arxiv_2511_20338

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.OddCycleTransversal
  (fillRange fillRange_realizes preservesAt_fillRange memoryCost_fillRange_le
   copyRange copyRange_realizes copyRange_spec preservesAt_copyRange memoryCost_copyRange_le)

attribute [local client_simps] StateTransitionSpec.clientState runClient_read runClient_write
  runClient_allocDirty runClient_ite StateTransitionSpec.clientState_map
  memoryCost_bind' memoryCost_pure memoryCost_ite

/-- Transfer `ColoringsAt` across memory states agreeing on the colouring table. -/
theorem ColoringsAt.of_mem_eq {n numCols outBase : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {s₁ s₂ : Memory.State}
    (h : ColoringsAt G numCols outBase s₁)
    (heq : ∀ m < numCols, ∀ v : Fin n, s₂.mem (outBase + m * n + v.1) =
      s₁.mem (outBase + m * n + v.1)) :
    ColoringsAt G numCols outBase s₂ := by
  obtain ⟨h01, hpr, hinj, hsurj⟩ := h
  have hfn : ∀ m < numCols,
      (fun v : Fin n => s₂.mem (outBase + m * n + v.1) == 1) =
      (fun v : Fin n => s₁.mem (outBase + m * n + v.1) == 1) := fun m hm => by
    funext v; rw [heq m hm v]
  refine ⟨fun m hm v => by rw [heq m hm v]; exact h01 m hm v,
    fun m hm => by rw [hfn m hm]; exact hpr m hm,
    fun m₁ hm₁ m₂ hm₂ h' => hinj m₁ hm₁ m₂ hm₂ (by rw [← hfn m₁ hm₁, ← hfn m₂ hm₂]; exact h'),
    fun ψ hψ => let ⟨m, hm, h'⟩ := hsurj ψ hψ; ⟨m, hm, (hfn m hm).trans h'⟩⟩

/-! ### Phase 1 Column Step (`dpColStep`) -/

/-- Single target-colouring step computing `B[m, t]` and predecessor pointer `pred[m, t]` for
snapshot `t > 0` via `dpEntryProg`. -/
@[expose] def dpColStep :
    (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((((n, prevCount), costCap), ((prevDpBase, prevColsBase), (curDpBase, curPredBase))),
      (m, curRowBase)) => do
    let res ← dpEntryProg (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase))
    Memory.write (curDpBase + m) res.1
    Memory.write (curPredBase + m) res.2
    pure (m + 1, curRowBase + n)

private theorem dpColStep_realizes :
    Realizes .exact dpColStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ =>
        let ((((n, prevCount), costCap),
          ((prevDpBase, prevColsBase), (curDpBase, curPredBase))), (m, curRowBase)) := d
        Fits w (curRowBase + n) ∧ Fits w (prevDpBase + prevCount) ∧
          Fits w (prevColsBase + prevCount * n) ∧ Fits w (costCap + n) ∧
          Fits w (curDpBase + m + 1) ∧ Fits w (curPredBase + m + 1))
      (fun _ _ => 0) := by
  unfold dpColStep
  realize [dpEntryProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨n, prevCount⟩, costCap⟩,
      ⟨⟨prevDpBase, prevColsBase⟩, ⟨curDpBase, curPredBase⟩⟩⟩, ⟨m, curRowBase⟩⟩
    dsimp only at *
    obtain ⟨hcur, hdp, hcols, hcap, hcdp, hcpr⟩ := h
    first
    | exact hcur.of_le (by omega)
    | exact hdp.of_le (by omega)
    | exact hcols.of_le (by omega)
    | exact hcap.of_le (by omega)
    | exact hcdp.of_le (by omega)
    | exact hcpr.of_le (by omega)

theorem dpColStep_basic
    (ctx : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) (m curRowBase : ℕ) (s : Memory.State) :
    let (((n, prevCount), _), ((_, _), (curDpBase, curPredBase))) := ctx
    let res := (Memory.spec 0).clientResult s (dpColStep (ctx, (m, curRowBase)))
    let s' := (Memory.spec 0).clientState s (dpColStep (ctx, (m, curRowBase)))
    res.1 = m + 1 ∧
    res.2 = curRowBase + n ∧
    s'.frontier = s.frontier ∧
    memoryCost (dpColStep (ctx, (m, curRowBase))) s ≤ (2 * n + 1) * prevCount + 2 ∧
    ∀ a, a ≠ curDpBase + m → a ≠ curPredBase + m → s'.mem a = s.mem a := by
  rcases ctx with ⟨⟨⟨n, prevCount⟩, costCap⟩,
    ⟨⟨prevDpBase, prevColsBase⟩, ⟨curDpBase, curPredBase⟩⟩⟩
  obtain ⟨_, _, hst, hcost⟩ := dpEntryProg_result_le
    (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase)) s
  dsimp only [StateTransitionSpec.clientState] at hst
  unfold dpColStep
  simp only [client_simps, hst]
  refine ⟨trivial, trivial, trivial, by omega, fun a h1 h2 => ?_⟩
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

private theorem validHistory_dpColLoop {w n prevCount costCap prevDpBase prevColsBase
    curDpBase curPredBase curColsBase numCols : ℕ} {s : Memory.State}
    (hcur : curColsBase + numCols * n ≤ s.frontier)
    (hpdp : prevDpBase + prevCount ≤ s.frontier)
    (hpcols : prevColsBase + prevCount * n ≤ s.frontier)
    (hcdp : curDpBase + numCols ≤ s.frontier)
    (hcpr : curPredBase + numCols ≤ s.frontier)
    (hcap_fit : Fits w (costCap + n))
    (hpc_fit : Fits w prevCount) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (iterate dpColStep
          (((n, prevCount), costCap),
            ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
          numCols (0, curColsBase))) := by
  let ctx := (((n, prevCount), costCap), ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
  have hinv : ∀ rem (st : ℕ × ℕ) (t : Memory.State),
      st.1 + rem = numCols → st.2 = curColsBase + st.1 * n → t.frontier = s.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate dpColStep ctx rem st)) := by
    intro rem
    induction rem with
    | zero => intro st t _ _ _; exact validHistory_pure w t st
    | succ rem ih =>
      rintro ⟨m, curRowBase⟩ t hsum hrow hfr
      dsimp only at hsum hrow
      have hrow_le : curRowBase + n ≤ t.frontier := by
        have h1 : (m + 1) * n ≤ numCols * n := Nat.mul_le_mul_right n (by omega)
        nlinarith
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (dpColStep (ctx, (m, curRowBase)))) := by
        unfold dpColStep
        refine validHistory_bind_step
          (validHistory_dpEntryProg hrow_le (by omega) (by omega)) ?_
        obtain ⟨hbc, hbp, hst, _⟩ := dpEntryProg_result_le
          (((n, prevCount), costCap), ((curRowBase, prevDpBase), prevColsBase)) t
        rw [hst]
        refine validHistory_write_bind (by omega) (hcap_fit.of_le hbc) ?_
        exact validHistory_write_bind (by dsimp only; omega)
          (hpc_fit.of_le hbp) (validHistory_pure w _ _)
      refine validHistory_bind_step hstep ?_
      have hb := dpColStep_basic ctx m curRowBase t
      dsimp only at hb
      exact ih _ _ (by rw [hb.1]; omega) (by rw [hb.1, hb.2.1, hrow]; ring) (hb.2.2.1.trans hfr)
  exact hinv numCols (0, curColsBase) s (Nat.zero_add numCols) (by simp) rfl

private theorem one_le_memoryCost_dpColStep
    (x : ((((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (dpColStep x) s := by
  rcases x with ⟨⟨⟨⟨n, prevCount⟩, costCap⟩, ⟨⟨prevDpBase, prevColsBase⟩,
    ⟨curDpBase, curPredBase⟩⟩⟩, ⟨m, curRowBase⟩⟩
  unfold dpColStep
  simp only [client_simps]
  omega

private def dpColLoop :
    (((((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((ctx, st), numCols) => iterate dpColStep ctx numCols st

private theorem dpColLoop_realizes :
    Realizes .exact dpColLoop
      (WordEncoding.encode (α :=
        ((((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s =>
        iterationSafe dpColStep
          (fun w x _ =>
            let ((((n, prevCount), costCap),
              ((prevDpBase, prevColsBase), (curDpBase, curPredBase))), (m, curRowBase)) := x
            Fits w (curRowBase + n) ∧ Fits w (prevDpBase + prevCount) ∧
              Fits w (prevColsBase + prevCount * n) ∧ Fits w (costCap + n) ∧
              Fits w (curDpBase + m + 1) ∧ Fits w (curPredBase + m + 1))
          w d.1.1 d.2 d.1.2 s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ _ _ dpColStep_realizes one_le_memoryCost_dpColStep

/-! ### Phase 1 Snapshot Loop (`phase1Step`) -/

/-- One snapshot iteration of Algorithm 1 (`main.tex:489–511`): runs `bipartiteBFSProg` on snapshot
`t`, enumerates all `2 ^ numComp` proper `2`-colourings into `curColsBase`, and computes DP column
`B[·, t]` and predecessor pointers `pred[·, t]`. -/
@[expose] def phase1Step :
    ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) ×
      ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) ×
    (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) →
      Memory.Prog (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ))
  | (((((n, k), (M, S)), (Sn, costCap)),
      ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase))),
     (((t, offBase), ((curColsBase, curDpBase), curPredBase)),
      ((prevColsBase, prevDpBase), prevCount))) => do
    let numComp ← bipartiteBFSProg
      (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
    if numComp ≤ k then
      let numCols ← pow2Prog numComp
      Memory.write (numColsBase + t) numCols
      if numCols ≤ S then
        enumColoringsProg
          (((n, numComp, numCols), (compBase, colBase)), (bitsBase, curColsBase))
        if t = 0 then
          fillRange ((curDpBase, 0), numCols)
          pure (((t + 1, offBase + n + 1),
            ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
            ((curColsBase, curDpBase), numCols))
        else if 0 < prevCount ∧ prevCount ≤ S then
          let _ ← iterate dpColStep
            (((n, prevCount), costCap),
              ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
            numCols (0, curColsBase)
          pure (((t + 1, offBase + n + 1),
            ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
            ((curColsBase, curDpBase), numCols))
        else
          pure (((t + 1, offBase + n + 1),
            ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
            ((curColsBase, curDpBase), numCols))
      else
        pure (((t + 1, offBase + n + 1),
          ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
          ((curColsBase, curDpBase), 0))
    else
      pure (((t + 1, offBase + n + 1),
        ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
        ((curColsBase, curDpBase), 0))

private theorem phase1Step_realizes :
    Realizes .exact phase1Step
      (WordEncoding.encode (α :=
        ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) ×
        (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ))))
      (WordEncoding.encode (α := (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ))))
      (fun w d _ =>
        let (((((n, k), (M, S)), (Sn, costCap)),
          ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase))),
          (((t, offBase), ((curColsBase, curDpBase), curPredBase)),
            ((prevColsBase, prevDpBase), _))) := d
        S = 2 ^ k ∧ Sn = S * n ∧
        Fits w (offBase + n + 1) ∧ Fits w (arcBase + M) ∧ Fits w (compBase + n) ∧
        Fits w (colBase + n) ∧ Fits w (queueBase + n) ∧ Fits w (bitsBase + n) ∧
        Fits w (numColsBase + t + 1) ∧ Fits w (curColsBase + Sn) ∧
        Fits w (curDpBase + S) ∧ Fits w (curPredBase + S) ∧
        Fits w (prevColsBase + Sn) ∧ Fits w (prevDpBase + S) ∧ Fits w (costCap + n))
      (fun _ _ => 0) := by
  change Realizes .exact
    (fun
      | (((((n, k), (M, S)), (Sn, costCap)),
          ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase))),
         (((t, offBase), ((curColsBase, curDpBase), curPredBase)),
          ((prevColsBase, prevDpBase), prevCount))) => do
        let numComp ← bipartiteBFSProg
          (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
        if numComp ≤ k then
          let numCols ← pow2Prog numComp
          Memory.write (numColsBase + t) numCols
          if numCols ≤ S then
            enumColoringsProg
              (((n, numComp, numCols), (compBase, colBase)), (bitsBase, curColsBase))
            if t = 0 then
              fillRange ((curDpBase, 0), numCols)
              pure (((t + 1, offBase + n + 1),
                ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
                ((curColsBase, curDpBase), numCols))
            else if 0 < prevCount ∧ prevCount ≤ S then
              let _ ← dpColLoop
                (((((n, prevCount), costCap),
                  ((prevDpBase, prevColsBase), (curDpBase, curPredBase))),
                  (0, curColsBase)), numCols)
              pure (((t + 1, offBase + n + 1),
                ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
                ((curColsBase, curDpBase), numCols))
            else
              pure (((t + 1, offBase + n + 1),
                ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
                ((curColsBase, curDpBase), numCols))
          else
            pure (((t + 1, offBase + n + 1),
              ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
              ((curColsBase, curDpBase), 0))
        else
          pure (((t + 1, offBase + n + 1),
            ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
            ((curColsBase, curDpBase), 0)))
    _ _ _ _
  realize [bipartiteBFSProg_realizes, pow2Prog_realizes, enumColoringsProg_realizes,
    fillRange_realizes, dpColLoop_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨n, k⟩, ⟨M, S⟩⟩, ⟨Sn, costCap⟩⟩,
      ⟨⟨arcBase, ⟨compBase, colBase⟩⟩, ⟨⟨queueBase, bitsBase⟩, numColsBase⟩⟩⟩,
      ⟨⟨⟨t, offBase⟩, ⟨⟨curColsBase, curDpBase⟩, curPredBase⟩⟩,
        ⟨⟨prevColsBase, prevDpBase⟩, prevCount⟩⟩⟩
    dsimp only at *
    obtain ⟨hS, hSn, hoff, harc, hcomp, hcol, hq, hbits, hnc, hcc, hcdp, hcpr, hpc, hpdp, hcap⟩ := h
    let numComp := (Memory.spec 0).clientResult s
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))
    let s1 := (Memory.spec 0).clientState s
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))
    let numCols := (Memory.spec 0).clientResult s1 (pow2Prog numComp)
    try exact hoff.of_le (by omega)
    try exact harc.of_le (by omega)
    try exact hcomp.of_le (by omega)
    try exact hcol.of_le (by omega)
    try exact hq.of_le (by omega)
    try exact hnc.of_le (by omega)
    try exact hcc.of_le (by omega)
    try exact hcdp.of_le (by omega)
    try exact hcpr.of_le (by omega)
    try exact hcdp.of_le (by
      have hpow : 2 ^ numComp ≤ S := by
        rw [hS]; exact Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [numComp] at hpow
      omega)
    try exact hbits.of_le (by
      have hle_n : numComp ≤ n := (bipartiteBFSProg_result_le
        (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) s).1
      dsimp only [numComp] at hle_n
      omega)
    try exact hcc.of_le (by
      have hmul : numCols * n ≤ Sn := by
        rw [hSn]
        refine Nat.mul_le_mul_right n ?_
        dsimp only [numCols, s1, numComp]; omega
      dsimp only [numCols, s1, numComp] at hmul
      omega)
  refine iterationSafe_of_stepInv _ _ w _ (n := numCols) (a := (0, curColsBase))
    (fun rem (st : ℕ × ℕ) _ => st.1 + rem = numCols ∧ st.2 = curColsBase + st.1 * n)
    ?_ ⟨Nat.zero_add _, by simp⟩
  intro rem st t' ⟨hsum, hrow⟩
  dsimp only [numCols, s1, numComp] at hsum
  have hb := dpColStep_basic
    (((n, prevCount), costCap), ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
    st.1 st.2 t'
  dsimp only at hb ⊢
  have hmul1 : st.1 * n + n ≤ Sn := by
    have h1 : (st.1 + 1) * n ≤ S * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (st.1 + 1) * n = st.1 * n + n := by ring
    omega
  have hmul2 : prevCount * n ≤ Sn := by
    rw [hSn]; exact Nat.mul_le_mul_right n (by omega)
  refine ⟨⟨hcc.of_le (by omega), hpdp.of_le (by omega), hpc.of_le (by omega),
    hcap, hcdp.of_le (by omega), hcpr.of_le (by omega)⟩, ?_, ?_⟩
  · dsimp only [numCols, s1, numComp]; rw [hb.1]; omega
  · rw [hb.1, hb.2.1, hrow]; ring

/-- Exact one-step evaluation of `dpColStep` when `dpEntryProg` preserves the memory state. -/
theorem dpColStep_eval
    (n prevCount costCap prevDpBase prevColsBase curDpBase curPredBase m curRowBase : ℕ)
    (s : Memory.State)
    (hdp_st : (Memory.spec 0).clientState s
      (dpEntryProg (((n, prevCount), costCap),
        ((curRowBase, prevDpBase), prevColsBase))) = s) :
    let ctx := (((n, prevCount), costCap),
      ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
    let resE := (Memory.spec 0).clientResult s
      (dpEntryProg (((n, prevCount), costCap),
        ((curRowBase, prevDpBase), prevColsBase)))
    (Memory.spec 0).clientResult s (dpColStep (ctx, (m, curRowBase))) = (m + 1, curRowBase + n) ∧
    ((Memory.spec 0).clientState s (dpColStep (ctx, (m, curRowBase)))).mem =
      Function.update (Function.update s.mem (curDpBase + m) resE.1) (curPredBase + m) resE.2 := by
  unfold dpColStep
  simp only [client_simps]
  dsimp only [StateTransitionSpec.clientState] at hdp_st
  rw [hdp_st]
  exact ⟨trivial, rfl⟩

/-- Exact evaluation of `phase1Step` at `t = 0` when `numComp ≤ k` and `2 ^ numComp ≤ S`. -/
theorem phase1Step_eval_zero
    {n k M S Sn costCap arcBase compBase colBase queueBase bitsBase numColsBase
      offBase curColsBase curDpBase curPredBase prevColsBase prevDpBase prevCount : ℕ}
    (s : Memory.State)
    (hck : (Memory.spec 0).clientResult s
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))) ≤ k)
    (hcs : 2 ^ ((Memory.spec 0).clientResult s
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))) ≤ S) :
    let ctx := ((((n, k), (M, S)), (Sn, costCap)),
      ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase)))
    let st := (((0, offBase), ((curColsBase, curDpBase), curPredBase)),
      ((prevColsBase, prevDpBase), prevCount))
    let bfs := bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
    let numComp := (Memory.spec 0).clientResult s bfs; let numCols := 2 ^ numComp
    let t1 := (Memory.spec 0).clientState s bfs
    let t2 : Memory.State := ⟨Function.update t1.mem (numColsBase + 0) numCols, t1.frontier⟩
    let enumP := enumColoringsProg
      (((n, numComp, numCols), (compBase, colBase)), (bitsBase, curColsBase))
    let t3 := (Memory.spec 0).clientState t2 enumP; let fillP := fillRange ((curDpBase, 0), numCols)
    (Memory.spec 0).clientResult s (phase1Step (ctx, st)) =
      (((1, offBase + n + 1), ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
        ((curColsBase, curDpBase), numCols)) ∧
    (Memory.spec 0).clientState s (phase1Step (ctx, st)) = (Memory.spec 0).clientState t3 fillP ∧
    memoryCost (phase1Step (ctx, st)) s = memoryCost bfs s + memoryCost (pow2Prog numComp) t1 + 1 +
      memoryCost enumP t2 + memoryCost fillP t3 := by
  intro ctx st bfs numComp numCols t1 t2 enumP t3 fillP
  obtain ⟨hpow_res, hpow_st, _⟩ := pow2Prog_spec numComp t1
  unfold phase1Step; simp only [ctx, st, hck, ↓reduceIte, client_simps]
  dsimp only [t1, numComp, bfs, StateTransitionSpec.clientState] at hpow_res hpow_st
  rw [hpow_res, hpow_st]
  simp only [hcs, ↓reduceIte, client_simps]
  dsimp only [t3, t2, t1, enumP, fillP, numCols, numComp, bfs, StateTransitionSpec.clientState]
  refine ⟨rfl, rfl, by omega⟩

/-- Exact evaluation of `phase1Step` at `t ≠ 0` when `numComp ≤ k`, `2 ^ numComp ≤ S`, and
`0 < prevCount ≤ S`. -/
theorem phase1Step_eval_pos
    {n k M S Sn costCap arcBase compBase colBase queueBase bitsBase numColsBase
      t offBase curColsBase curDpBase curPredBase prevColsBase prevDpBase prevCount : ℕ}
    (s : Memory.State) (ht0 : t ≠ 0)
    (hck : (Memory.spec 0).clientResult s
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))) ≤ k)
    (hcs : 2 ^ ((Memory.spec 0).clientResult s
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))) ≤ S)
    (hpc : 0 < prevCount ∧ prevCount ≤ S) :
    let ctx := ((((n, k), (M, S)), (Sn, costCap)),
      ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase)))
    let st := (((t, offBase), ((curColsBase, curDpBase), curPredBase)),
      ((prevColsBase, prevDpBase), prevCount))
    let bfs := bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))
    let numComp := (Memory.spec 0).clientResult s bfs; let numCols := 2 ^ numComp
    let t1 := (Memory.spec 0).clientState s bfs
    let t2 : Memory.State := ⟨Function.update t1.mem (numColsBase + t) numCols, t1.frontier⟩
    let enumP := enumColoringsProg
      (((n, numComp, numCols), (compBase, colBase)), (bitsBase, curColsBase))
    let t3 := (Memory.spec 0).clientState t2 enumP
    let dpCtx := (((n, prevCount), costCap), ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
    let dpP := iterate dpColStep dpCtx numCols (0, curColsBase)
    (Memory.spec 0).clientResult s (phase1Step (ctx, st)) =
      (((t + 1, offBase + n + 1), ((curColsBase + Sn, curDpBase + S), curPredBase + S)),
        ((curColsBase, curDpBase), numCols)) ∧
    (Memory.spec 0).clientState s (phase1Step (ctx, st)) = (Memory.spec 0).clientState t3 dpP ∧
    memoryCost (phase1Step (ctx, st)) s = memoryCost bfs s + memoryCost (pow2Prog numComp) t1 + 1 +
      memoryCost enumP t2 + memoryCost dpP t3 := by
  intro ctx st bfs numComp numCols t1 t2 enumP t3 dpCtx dpP
  obtain ⟨hpow_res, hpow_st, _⟩ := pow2Prog_spec numComp t1
  unfold phase1Step; simp only [ctx, st, hck, ↓reduceIte, client_simps]
  dsimp only [t1, numComp, bfs, StateTransitionSpec.clientState] at hpow_res hpow_st
  rw [hpow_res, hpow_st]
  simp only [hcs, ht0, hpc, and_self, ↓reduceIte, client_simps]
  dsimp only [t3, t2, t1, enumP, dpP, dpCtx, numCols, numComp, bfs, StateTransitionSpec.clientState]
  refine ⟨rfl, rfl, by omega⟩

theorem phase1Step_basic
    (ctx : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)))
    (st : ((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) (s : Memory.State) :
    let ((((n, _), (_, S)), (Sn, _)), _) := ctx
    let res := (Memory.spec 0).clientResult s (phase1Step (ctx, st))
    let s' := (Memory.spec 0).clientState s (phase1Step (ctx, st))
    res.1.1.1 = st.1.1.1 + 1 ∧
    res.1.1.2 = st.1.1.2 + n + 1 ∧
    res.1.2.1.1 = st.1.2.1.1 + Sn ∧
    res.1.2.1.2 = st.1.2.1.2 + S ∧
    res.1.2.2 = st.1.2.2 + S ∧
    res.2.1.1 = st.1.2.1.1 ∧
    res.2.1.2 = st.1.2.1.2 ∧
    res.2.2 ≤ S ∧
    s'.frontier = s.frontier := by
  rcases ctx with ⟨⟨⟨⟨n, k⟩, ⟨M, S⟩⟩, ⟨Sn, costCap⟩⟩,
    ⟨⟨arcBase, ⟨compBase, colBase⟩⟩, ⟨⟨queueBase, bitsBase⟩, numColsBase⟩⟩⟩
  rcases st with ⟨⟨⟨t, offBase⟩, ⟨⟨curColsBase, curDpBase⟩, curPredBase⟩⟩,
    ⟨⟨prevColsBase, prevDpBase⟩, prevCount⟩⟩
  have hbfs_fr := (bipartiteBFSProg_result_le
    (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) s).2
  dsimp only [StateTransitionSpec.clientState] at hbfs_fr
  unfold phase1Step
  simp only [client_simps]
  set s1 := ((Memory.spec 0).runClient s
    (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))).2.1
  set numComp := (Memory.spec 0).clientResult s
    (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))
  by_cases hck : numComp ≤ k
  · simp only [hck, ↓reduceIte, client_simps]
    obtain ⟨_, hpow_st, _⟩ := pow2Prog_spec numComp s1
    dsimp only [StateTransitionSpec.clientState] at hpow_st
    set numCols := (Memory.spec 0).clientResult s1 (pow2Prog numComp)
    rw [hpow_st]
    by_cases hcs : numCols ≤ S
    · simp only [hcs, ↓reduceIte, client_simps]
      set s2 : Memory.State := ⟨Function.update s1.mem (numColsBase + t) numCols, s1.frontier⟩
      have henum_fr : ((Memory.spec 0).clientState s2
          (enumColoringsProg (((n, numComp, numCols), (compBase, colBase)),
            (bitsBase, curColsBase)))).frontier = s.frontier :=
        (frontier_enumColoringsProg _ s2).trans hbfs_fr
      by_cases ht0 : t = 0
      · simp only [ht0, ↓reduceIte, client_simps]
        have hfr_f := frontier_fillRange ((curDpBase, 0), numCols)
          ((Memory.spec 0).clientState s2
            (enumColoringsProg (((n, numComp, numCols), (compBase, colBase)),
              (bitsBase, curColsBase))))
        dsimp only [StateTransitionSpec.clientState] at henum_fr hfr_f
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcs,
          hfr_f.trans henum_fr⟩
      · simp only [ht0, ↓reduceIte, client_simps]
        by_cases hpc : 0 < prevCount ∧ prevCount ≤ S
        · simp only [hpc, and_self, ↓reduceIte, client_simps]
          have hfr_d := iterate_invariant_of dpColStep
            (((n, prevCount), costCap), ((prevDpBase, prevColsBase), (curDpBase, curPredBase)))
            (fun _ _ t' => t'.frontier = s.frontier)
            (fun _ x t' ht' => (dpColStep_basic _ x.1 x.2 t').2.2.1.trans ht')
            (n := numCols) (a := (0, curColsBase))
            (s := (Memory.spec 0).clientState s2
              (enumColoringsProg (((n, numComp, numCols), (compBase, colBase)),
                (bitsBase, curColsBase)))) henum_fr
          dsimp only [StateTransitionSpec.clientState] at hfr_d
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcs, hfr_d⟩
        · simp only [hpc, ↓reduceIte, client_simps]
          dsimp only [StateTransitionSpec.clientState] at henum_fr
          exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hcs, henum_fr⟩
    · simp only [hcs, ↓reduceIte, client_simps]
      exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, Nat.zero_le S, hbfs_fr⟩
  · simp only [hck, ↓reduceIte, client_simps]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, Nat.zero_le S, hbfs_fr⟩

theorem validHistory_phase1Step {w n k M S Sn costCap arcBase compBase colBase
    queueBase bitsBase numColsBase t offBase curColsBase curDpBase curPredBase
    prevColsBase prevDpBase prevCount : ℕ} {s : Memory.State}
    (hS : S = 2 ^ k) (hSn : Sn = S * n)
    (hoff : offBase + n + 1 ≤ s.frontier) (harc : arcBase + M ≤ s.frontier)
    (hcomp : compBase + n ≤ s.frontier) (hcol : colBase + n ≤ s.frontier)
    (hq : queueBase + n ≤ s.frontier) (hbits : bitsBase + n ≤ s.frontier)
    (hnc : numColsBase + t + 1 ≤ s.frontier) (hcc : curColsBase + Sn ≤ s.frontier)
    (hcdp : curDpBase + S ≤ s.frontier) (hcpr : curPredBase + S ≤ s.frontier)
    (hpc : prevColsBase + Sn ≤ s.frontier) (hpdp : prevDpBase + S ≤ s.frontier)
    (hpos : 0 < s.frontier)
    (hn_fit : Fits w n) (hS_fit : Fits w S) (hcap_fit : Fits w (costCap + n))
    (h1_fit : Fits w 1) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (phase1Step
          (((((n, k), (M, S)), (Sn, costCap)),
            ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase))),
           (((t, offBase), ((curColsBase, curDpBase), curPredBase)),
            ((prevColsBase, prevDpBase), prevCount))))) := by
  unfold phase1Step
  refine validHistory_bind_step
    (validHistory_bipartiteBFSProg hoff harc hcomp hcol hq hn_fit h1_fit) ?_
  have hbfs_le := bipartiteBFSProg_result_le
    (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) s
  dsimp only at hbfs_le
  set s1 := (Memory.spec 0).clientState s
    (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))
  set numComp := (Memory.spec 0).clientResult s
    (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)))
  by_cases hck : numComp ≤ k
  · simp only [hck, ↓reduceIte]
    refine validHistory_bind_step (validHistory_pow2Prog (by rw [hbfs_le.2]; exact hpos)) ?_
    obtain ⟨hpow_res, hpow_st, _⟩ := pow2Prog_spec numComp s1
    rw [hpow_res, hpow_st]
    have hpow_le : 2 ^ numComp ≤ S := by rw [hS]; exact Nat.pow_le_pow_right (by decide) hck
    refine validHistory_write_bind (by rw [hbfs_le.2]; omega) (hS_fit.of_le hpow_le) ?_
    by_cases hcs : 2 ^ numComp ≤ S
    · simp only [hcs, ↓reduceIte]
      set s2 : Memory.State := ⟨Function.update s1.mem (numColsBase + t) (2 ^ numComp), s1.frontier⟩
      have hs2_fr : s2.frontier = s.frontier := hbfs_le.2
      have hmul : 2 ^ numComp * n ≤ Sn := by rw [hSn]; exact Nat.mul_le_mul_right n hcs
      refine validHistory_bind_step (validHistory_enumColoringsProg
        (by rw [hs2_fr]; omega)
        (by rw [hs2_fr]; omega)
        (by rw [hs2_fr]; omega)
        (by dsimp only; rw [hs2_fr]; have := hbfs_le.1; omega)
        (by dsimp only; rw [hs2_fr]; omega) h1_fit) ?_
      have henum_fr : ((Memory.spec 0).clientState s2
          (enumColoringsProg (((n, numComp, 2 ^ numComp), (compBase, colBase)),
            (bitsBase, curColsBase)))).frontier = s.frontier :=
        (frontier_enumColoringsProg _ s2).trans hs2_fr
      by_cases ht0 : t = 0
      · simp only [ht0, ↓reduceIte]
        refine validHistory_bind_step
          (validHistory_fillRange_general (by rw [henum_fr]; omega) (fits_zero w))
          (validHistory_pure w _ _)
      · simp only [ht0, ↓reduceIte]
        by_cases hpc' : 0 < prevCount ∧ prevCount ≤ S
        · simp only [hpc', and_self, ↓reduceIte]
          have hpmul : prevCount * n ≤ Sn := by rw [hSn]; exact Nat.mul_le_mul_right n hpc'.2
          refine validHistory_bind_step
            (validHistory_dpColLoop (by rw [henum_fr]; omega) (by rw [henum_fr]; omega)
              (by rw [henum_fr]; omega) (by rw [henum_fr]; omega) (by rw [henum_fr]; omega)
              hcap_fit (hS_fit.of_le hpc'.2))
            (validHistory_pure w _ _)
        · simp only [hpc', ↓reduceIte]; exact validHistory_pure w _ _
    · simp only [hcs, ↓reduceIte]; exact validHistory_pure w _ _
  · simp only [hck, ↓reduceIte]; exact validHistory_pure w _ _

/-! ### Phase 2 Final-Column Minimum (`minFinalStep`) and Phase 3 Backtracking (`backtrackStep`) -/

/-- One step scanning the final DP column `B[·, T - 1]` to find `(optCost, mBest)`. -/
@[expose] def minFinalStep : ℕ × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (lastDpBase, (m, (bestCost, bestIdx))) => do
    let v ← Memory.read (lastDpBase + m)
    if m = 0 then
      pure (m + 1, (v, m))
    else if v < bestCost then
      pure (m + 1, (v, m))
    else
      pure (m + 1, (bestCost, bestIdx))

private theorem minFinalStep_realizes :
    Realizes .exact minFinalStep
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w d _ => Fits w (d.1 + d.2.1 + 1)) (fun _ _ => 0) := by
  unfold minFinalStep
  realize
  all_goals
    rcases d with ⟨lastDpBase, ⟨m, ⟨bc, bi⟩⟩⟩
    dsimp only at *
    exact h.of_le (by omega)

theorem minFinalLoop_spec (lastDpBase count : ℕ) (hpos : 0 < count) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s (iterate minFinalStep lastDpBase count (0, (0, 0)))
    res.2.2 < count ∧
    res.2.1 = s.mem (lastDpBase + res.2.2) ∧
    (∀ m < count, res.2.1 ≤ s.mem (lastDpBase + m)) ∧
    (Memory.spec 0).clientState s (iterate minFinalStep lastDpBase count (0, (0, 0))) = s ∧
    memoryCost (iterate minFinalStep lastDpBase count (0, (0, 0))) s ≤ count := by
  let Inv : ℕ → ℕ × (ℕ × ℕ) → Memory.State → Prop := fun rem st t =>
    t = s ∧ st.1 + rem = count ∧
    (0 < st.1 → st.2.2 < st.1 ∧ st.2.1 = s.mem (lastDpBase + st.2.2) ∧
      ∀ j < st.1, st.2.1 ≤ s.mem (lastDpBase + j))
  have hinv := iterate_invariant_of minFinalStep lastDpBase Inv
    (fun rem st t ⟨ht, hsum, hopt⟩ => by
      subst t
      rcases st with ⟨m, ⟨bc, bi⟩⟩
      dsimp only at hsum hopt
      unfold minFinalStep
      simp only [client_simps]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, client_simps]
        dsimp only [Inv]
        refine ⟨rfl, by omega, fun _ => ⟨Nat.zero_lt_one, rfl, fun j hj => ?_⟩⟩
        have hj0 : j = 0 := by omega
        subst hj0; exact le_rfl
      · simp only [hm0, ↓reduceIte, client_simps]
        obtain ⟨hbi, hbc, hmin⟩ := hopt (by omega)
        by_cases hlt : s.mem (lastDpBase + m) < bc
        · simp only [hlt, ↓reduceIte, client_simps]
          dsimp only [Inv]
          refine ⟨rfl, by omega, fun _ => ⟨by omega, rfl, fun j hj => ?_⟩⟩
          by_cases hjm : j < m
          · exact (le_of_lt hlt).trans (hmin j hjm)
          · have hjeq : j = m := (by omega)
            subst hjeq; exact le_rfl
        · simp only [hlt, ↓reduceIte, client_simps]
          dsimp only [Inv]
          refine ⟨rfl, by omega, fun _ => ⟨by omega, hbc, fun j hj => ?_⟩⟩
          by_cases hjm : j < m
          · exact hmin j hjm
          · have hjeq : j = m := (by omega)
            subst hjeq; omega)
    (n := count) (a := (0, (0, 0))) (s := s)
    ⟨rfl, Nat.zero_add count, fun h => absurd h (Nat.lt_irrefl _)⟩
  have hcost : memoryCost (iterate minFinalStep lastDpBase count (0, (0, 0))) s ≤ count := by
    have h1 := memoryCost_iterate_le_of minFinalStep 1 lastDpBase
      (fun st t => by
        rcases st with ⟨m, ⟨bc, bi⟩⟩
        unfold minFinalStep; simp only [client_simps]
        split_ifs <;> omega) count (0, (0, 0)) s
    omega
  obtain ⟨hst, hsum, hopt⟩ := hinv
  have hm : ((Memory.spec 0).clientResult s
      (iterate minFinalStep lastDpBase count (0, (0, 0)))).1 = count := by omega
  obtain ⟨h1, h2, h3⟩ := hopt (by omega)
  rw [hm] at h1 h3
  exact ⟨h1, h2, h3, hst, hcost⟩

theorem validHistory_minFinalLoop {w lastDpBase count : ℕ} {s : Memory.State}
    (hfr : lastDpBase + count ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (iterate minFinalStep lastDpBase count (0, (0, 0)))) := by
  have hinv : ∀ rem st, st.1 + rem = count →
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (iterate minFinalStep lastDpBase rem st)) := by
    intro rem
    induction rem with
    | zero => intro st _; exact validHistory_pure w s st
    | succ rem ih =>
      rintro ⟨m, ⟨bc, bi⟩⟩ hsum
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (minFinalStep (lastDpBase, (m, (bc, bi))))) := by
        unfold minFinalStep
        refine validHistory_read_bind (by omega) ?_
        split_ifs <;> exact validHistory_pure w s _
      refine validHistory_bind_step hstep ?_
      have hst : (Memory.spec 0).clientState s (minFinalStep (lastDpBase, (m, (bc, bi)))) = s := by
        unfold minFinalStep; simp only [client_simps]; split_ifs <;> simp only [client_simps]
      have hm : ((Memory.spec 0).clientResult s (minFinalStep (lastDpBase, (m, (bc, bi))))).1 =
          m + 1 := by
        unfold minFinalStep; simp only [client_simps]; split_ifs <;> simp only [client_simps]
      rw [hst]
      exact ih _ (by rw [hm]; omega)
  exact hinv count (0, (0, 0)) (Nat.zero_add count)

/-- One backtracking step of Algorithm 2 (`alg:get_colour`, `main.tex:551–574`): copies the chosen
optimal colouring for snapshot `tCur` into `curOutBase` and follows `dpPred[tCur, mCur]`. -/
@[expose] def backtrackStep :
    ((ℕ × ℕ) × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) →
      Memory.Prog (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)
  | (((n, S), Sn), (((tCur, curColsBase), (curPredBase, curOutBase)), mCur)) => do
    if mCur < S then
      copyRange ((curColsBase + mCur * n, curOutBase), n)
      if 0 < tCur then
        let nextM ← Memory.read (curPredBase + mCur)
        pure (((tCur - 1, curColsBase - Sn), (curPredBase - S, curOutBase - n)), nextM)
      else
        pure (((0, curColsBase), (curPredBase, curOutBase)), mCur)
    else
      pure (((0, curColsBase), (curPredBase, curOutBase)), 0)

private theorem backtrackStep_realizes :
    Realizes .exact backtrackStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)))
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)))
      (fun w d _ =>
        let (((n, S), Sn), (((tCur, curColsBase), (curPredBase, curOutBase)), _)) := d
        Sn = S * n ∧ Fits w tCur ∧ Fits w (curColsBase + Sn) ∧
          Fits w (curPredBase + S) ∧ Fits w (curOutBase + n) ∧
          (0 < tCur → Sn ≤ curColsBase ∧ S ≤ curPredBase ∧ n ≤ curOutBase))
      (fun _ _ => 0) := by
  unfold backtrackStep
  realize [copyRange_realizes]
  all_goals
    rcases d with ⟨⟨⟨n, S⟩, Sn⟩, ⟨⟨⟨tCur, curColsBase⟩, ⟨curPredBase, curOutBase⟩⟩, mCur⟩⟩
    dsimp only at *
    obtain ⟨hSn, ht, hcc, hcpr, hout, hsub⟩ := h
    have hmul : mCur * n + n ≤ Sn := by
      by_cases hm : mCur < S
      · have h1 : (mCur + 1) * n ≤ S * n := Nat.mul_le_mul_right n (by omega)
        nlinarith [hSn]
      · omega
    first
    | omega
    | exact hcc.of_le (by omega)
    | exact hcpr.of_le (by omega)

theorem backtrackStep_basic
    (n S Sn tCur curColsBase curPredBase curOutBase mCur : ℕ) (s : Memory.State) :
    let res := (Memory.spec 0).clientResult s
      (backtrackStep (((n, S), Sn), (((tCur, curColsBase), (curPredBase, curOutBase)), mCur)))
    let s' := (Memory.spec 0).clientState s
      (backtrackStep (((n, S), Sn), (((tCur, curColsBase), (curPredBase, curOutBase)), mCur)))
    res.1.1.1 ≤ tCur ∧
    res.1.1.2 ≤ curColsBase ∧
    res.1.2.1 ≤ curPredBase ∧
    res.1.2.2 ≤ curOutBase ∧
    s'.frontier = s.frontier ∧
    memoryCost
      (backtrackStep (((n, S), Sn), (((tCur, curColsBase), (curPredBase, curOutBase)), mCur))) s ≤
      2 * n + 1 := by
  unfold backtrackStep
  simp only [client_simps]
  by_cases hm : mCur < S
  · simp only [hm, ↓reduceIte, client_simps]
    have hfr := frontier_copyRange ((curColsBase + mCur * n, curOutBase), n) s
    have hmc := memoryCost_copyRange_le ((curColsBase + mCur * n, curOutBase), n) s
    dsimp only [StateTransitionSpec.clientState] at hfr
    by_cases ht : 0 < tCur
    · simp only [ht, ↓reduceIte, client_simps]
      exact ⟨by omega, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, hfr, by omega⟩
    · simp only [ht, ↓reduceIte, client_simps]
      exact ⟨Nat.zero_le _, le_rfl, le_rfl, le_rfl, hfr, by omega⟩
  · simp only [hm, ↓reduceIte, client_simps]
    exact ⟨Nat.zero_le _, le_rfl, le_rfl, le_rfl, trivial, Nat.zero_le _⟩

theorem validHistory_backtrackLoop {w n S Sn T allColsBase dpPredBase optOutBase mBest : ℕ}
    {s : Memory.State} (hSn : Sn = S * n) (hT : 1 ≤ T) (hwf : Memory.WellFormed w s)
    (hcols : allColsBase + T * Sn ≤ s.frontier)
    (hpred : dpPredBase + T * S ≤ s.frontier)
    (hout : optOutBase + T * n ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (iterate backtrackStep ((n, S), Sn) T
          (((T - 1, allColsBase + (T - 1) * Sn),
            (dpPredBase + (T - 1) * S, optOutBase + (T - 1) * n)), mBest))) := by
  have hinv : ∀ rem st (t : Memory.State),
      st.1.1.1 < T → st.1.1.2 ≤ allColsBase + (T - 1) * Sn →
      st.1.2.1 ≤ dpPredBase + (T - 1) * S → st.1.2.2 ≤ optOutBase + (T - 1) * n →
      t.frontier = s.frontier → Memory.WellFormed w t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate backtrackStep ((n, S), Sn) rem st)) := by
    intro rem
    induction rem with
    | zero => intro st t _ _ _ _ _ _; exact validHistory_pure w t st
    | succ rem ih =>
      rintro ⟨⟨⟨tCur, curColsBase⟩, ⟨curPredBase, curOutBase⟩⟩, mCur⟩ t
        htCur hcc hcpr hout' hfr hwf'
      dsimp only at htCur hcc hcpr hout'
      dsimp only [iterate]
      have hstep : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t
            (backtrackStep (((n, S), Sn),
              (((tCur, curColsBase), (curPredBase, curOutBase)), mCur)))) := by
        unfold backtrackStep
        by_cases hm : mCur < S
        · simp only [hm, ↓reduceIte]
          have hmul : mCur * n + n ≤ Sn := by
            have h1 : (mCur + 1) * n ≤ S * n := Nat.mul_le_mul_right n (by omega)
            nlinarith [hSn]
          have hsrc : curColsBase + mCur * n + n ≤ t.frontier := by
            have : (T - 1) * Sn + Sn = T * Sn := by
              have hT1 : T - 1 + 1 = T := by omega
              calc (T - 1) * Sn + Sn = (T - 1 + 1) * Sn := by ring
                _ = T * Sn := by rw [hT1]
            omega
          have hdst : curOutBase + n ≤ t.frontier := by
            have : (T - 1) * n + n = T * n := by
              have hT1 : T - 1 + 1 = T := by omega
              calc (T - 1) * n + n = (T - 1 + 1) * n := by ring
                _ = T * n := by rw [hT1]
            omega
          refine validHistory_bind_step (validHistory_copyRange_general hsrc hdst hwf') ?_
          have hfr_c := frontier_copyRange ((curColsBase + mCur * n, curOutBase), n) t
          by_cases ht0 : 0 < tCur
          · simp only [ht0, ↓reduceIte]
            have hpr : curPredBase + mCur < t.frontier := by
              have : (T - 1) * S + S = T * S := by
                have hT1 : T - 1 + 1 = T := by omega
                calc (T - 1) * S + S = (T - 1 + 1) * S := by ring
                  _ = T * S := by rw [hT1]
              omega
            exact validHistory_read_bind (by rw [hfr_c]; exact hpr) (validHistory_pure w _ _)
          · simp only [ht0, ↓reduceIte]; exact validHistory_pure w _ _
        · simp only [hm, ↓reduceIte]; exact validHistory_pure w t _
      refine validHistory_bind_step hstep ?_
      have hb := backtrackStep_basic n S Sn tCur curColsBase curPredBase curOutBase mCur t
      have hwf'' := wellFormed_clientState hwf' hstep
      exact ih _ _ (by omega) (by omega) (by omega) (by omega) (hb.2.2.2.2.1.trans hfr) hwf''
  exact hinv T _ s (by dsimp only; omega) le_rfl le_rfl le_rfl rfl hwf

/-! ### Top-Level Temporal FPT Program (`fptTemporalProg`) & Realization -/

/-- Top-level uniform Word-RAM program implementing **Algorithm 1** (`alg:bipartite_colour`,
`main.tex:489–511`) and **Algorithm 2** (`alg:get_colour`, `main.tex:551–574`): computes the exact
minimum temporal recolouring cost `𝒢.minCost Bool` and writes a proper minimum-cost temporal
sequence `2`-colouring to `tmpOptOutBase n T (totalArcs 𝒢) (2 ^ k)`. -/
@[expose] def fptTemporalProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let T ← Memory.read 2
  let k ← Memory.read 3
  let M ← Memory.read 4
  if 0 < T then
    let S ← pow2Prog k
    let Sn := S * n
    let TS := T * S
    let TSn := TS * n
    let Tn := T * n
    let arcBase := 5 + T * (n + 1)
    let workBase := arcBase + M
    let compBase := workBase
    let colBase := workBase + n
    let queueBase := workBase + 2 * n
    let bitsBase := workBase + 3 * n
    let numColsBase := workBase + 4 * n
    let allColsBase := numColsBase + T
    let dpBBase := allColsBase + TSn
    let dpPredBase := dpBBase + TS
    let optOutBase := dpPredBase + TS
    let _ ← Memory.allocDirty (4 * n + T + TSn + 2 * TS + Tn)
    let ph1 ← iterate phase1Step
      ((((n, k), (M, S)), (Sn, Tn)),
        ((arcBase, (compBase, colBase)), ((queueBase, bitsBase), numColsBase)))
      T (((0, 5), ((allColsBase, dpBBase), dpPredBase)), ((allColsBase, dpBBase), 0))
    let lastCount := ph1.2.2
    let lastDpBase := dpBBase + (T - 1) * S
    if 0 < lastCount ∧ lastCount ≤ S then
      let fin ← iterate minFinalStep lastDpBase lastCount (0, (0, 0))
      let optCost := fin.2.1
      let mBest := fin.2.2
      let _ ← iterate backtrackStep ((n, S), Sn) T
        (((T - 1, allColsBase + (T - 1) * Sn),
          (dpPredBase + (T - 1) * S, optOutBase + (T - 1) * n)), mBest)
      pure optCost
    else
      pure 0
  else
    pure 0

private theorem one_le_memoryCost_phase1Step
    (x : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ((ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ))) ×
      (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (phase1Step x) s := by
  rcases x with ⟨⟨⟨⟨⟨n, k⟩, ⟨M, S⟩⟩, ⟨Sn, costCap⟩⟩,
    ⟨⟨arcBase, ⟨compBase, colBase⟩⟩, ⟨⟨queueBase, bitsBase⟩, numColsBase⟩⟩⟩,
    ⟨⟨⟨t, offBase⟩, ⟨⟨curColsBase, curDpBase⟩, curPredBase⟩⟩,
      ⟨⟨prevColsBase, prevDpBase⟩, prevCount⟩⟩⟩
  have hnc := (bipartiteBFSProg_result_le
    (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase)) s).1
  dsimp only at hnc
  unfold phase1Step
  simp only [client_simps]
  by_cases hck : (Memory.spec 0).clientResult s
      (bipartiteBFSProg (((n, M), (offBase, arcBase)), ((compBase, colBase), queueBase))) ≤ k
  · simp only [hck, ↓reduceIte, client_simps]; omega
  · simp only [hck, ↓reduceIte, client_simps]
    have hpos := memoryCost_bipartiteBFSProg_pos (n := n) (M := M) (offBase := offBase)
      (arcBase := arcBase) (compBase := compBase) (colBase := colBase) (queueBase := queueBase)
      (by omega) s
    omega

private def phase1Run :
    ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ →
      Memory.Prog (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ))
  | (((n, T), (k, M)), S) => do
    let arcBase ← pure (5 + T * (n + 1))
    let workBase ← pure (arcBase + M)
    let allColsBase ← pure (workBase + 4 * n + T)
    let dpBBase ← pure (allColsBase + T * S * n)
    let dpPredBase ← pure (dpBBase + T * S)
    iterate phase1Step
      ((((n, k), (M, S)), (S * n, T * n)),
        ((arcBase, (workBase, workBase + n)),
          ((workBase + 2 * n, workBase + 3 * n), workBase + 4 * n)))
      T (((0, 5), ((allColsBase, dpBBase), dpPredBase)), ((allColsBase, dpBBase), 0))

private theorem phase1Run_memoryCost_ge
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    d.1.1.2 ≤ memoryCost (phase1Run d) s := by
  rcases d with ⟨⟨⟨n, T⟩, ⟨k, M⟩⟩, S⟩
  dsimp only [phase1Run]
  have hge : ∀ rem ctx st t, rem ≤ memoryCost (iterate phase1Step ctx rem st) t := by
    intro rem
    induction rem with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ rem ih =>
      intro ctx st t
      dsimp only [iterate]
      rw [memoryCost_bind']
      have h1 := one_le_memoryCost_phase1Step (ctx, st) t
      have h2 := ih ctx ((Memory.spec 0).clientResult t (phase1Step (ctx, st)))
        ((Memory.spec 0).clientState t (phase1Step (ctx, st)))
      omega
  exact hge T _ _ s

private theorem phase1Run_realizes :
    Realizes .exact phase1Run
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ))))
      (fun w d _ =>
        let (((n, T), (k, M)), S) := d
        0 < T ∧ S = 2 ^ k ∧ Fits w (temporalWorkspace n T k M + k))
      (fun _ _ => 0) := by
  have hraw : Realizes .exact phase1Run
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := (((ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ))))
      (fun w d _ =>
        let (((n, T), (k, M)), S) := d
        0 < T ∧ S = 2 ^ k ∧ Fits w (temporalWorkspace n T k M + k))
      (fun d _ => d.1.1.2 + 20) := by
    unfold phase1Run
    realize [phase1Step_realizes]
    all_goals
      rcases d with ⟨⟨⟨n, T⟩, ⟨k, M⟩⟩, S⟩
      dsimp only at *
      rw [temporalWorkspace_eq_workBase_add] at h
      obtain ⟨hT, hS, hw⟩ := h
      subst S
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h1T : 1 * 2 ^ k ≤ T * 2 ^ k := Nat.mul_le_mul_right _ hT
      have h1Tn : 1 * (2 ^ k * n) ≤ T * 2 ^ k * n := by
        calc 1 * (2 ^ k * n) ≤ T * (2 ^ k * n) := Nat.mul_le_mul_right _ hT
          _ = T * 2 ^ k * n := by ring
      try (simp only [iterationWork_zero]; omega)
      try exact hw.of_le (by omega)
    refine iterationSafe_of_stepInv _ _ w _
      (fun rem st _ =>
        st.1.1.1 + rem = T ∧
        st.1.1.2 = 5 + st.1.1.1 * (n + 1) ∧
        st.1.2.1.1 = 5 + T * (n + 1) + M + 4 * n + T + st.1.1.1 * (2 ^ k * n) ∧
        st.1.2.1.2 = 5 + T * (n + 1) + M + 4 * n + T + T * 2 ^ k * n + st.1.1.1 * 2 ^ k ∧
        st.1.2.2 = 5 + T * (n + 1) + M + 4 * n + T + T * 2 ^ k * n + T * 2 ^ k + st.1.1.1 * 2 ^ k ∧
        st.2.1.1 ≤ 5 + T * (n + 1) + M + 4 * n + T + (T - 1) * (2 ^ k * n) ∧
        st.2.1.2 ≤ 5 + T * (n + 1) + M + 4 * n + T + T * 2 ^ k * n + (T - 1) * 2 ^ k)
      ?_ ⟨Nat.zero_add T, by simp, by simp, by simp, by simp,
        by dsimp only; omega, by dsimp only; omega⟩
    intro rem st t' ⟨hsum, hoff, hcc, hcdp, hcpr, hpc, hpdp⟩
    have hb := phase1Step_basic
      ((((n, k), (M, 2 ^ k)), (2 ^ k * n, T * n)),
        ((5 + T * (n + 1), (5 + T * (n + 1) + M, 5 + T * (n + 1) + M + n)),
          ((5 + T * (n + 1) + M + 2 * n, 5 + T * (n + 1) + M + 3 * n),
            5 + T * (n + 1) + M + 4 * n)))
      st t'
    dsimp only at hb ⊢
    have ht1_le : st.1.1.1 + 1 ≤ T := by omega
    have hmul_off : st.1.1.1 * (n + 1) + n + 1 ≤ T * (n + 1) := by
      calc st.1.1.1 * (n + 1) + n + 1 = (st.1.1.1 + 1) * (n + 1) := by ring
        _ ≤ T * (n + 1) := Nat.mul_le_mul_right (n + 1) ht1_le
    have hmul_Sn : st.1.1.1 * (2 ^ k * n) + 2 ^ k * n ≤ T * 2 ^ k * n := by
      calc st.1.1.1 * (2 ^ k * n) + 2 ^ k * n = (st.1.1.1 + 1) * (2 ^ k * n) := by ring
        _ ≤ T * (2 ^ k * n) := Nat.mul_le_mul_right _ ht1_le
        _ = T * 2 ^ k * n := by ring
    have hmul_S : st.1.1.1 * 2 ^ k + 2 ^ k ≤ T * 2 ^ k := by
      calc st.1.1.1 * 2 ^ k + 2 ^ k = (st.1.1.1 + 1) * 2 ^ k := by ring
        _ ≤ T * 2 ^ k := Nat.mul_le_mul_right _ ht1_le
    have hT_Sn : (T - 1) * (2 ^ k * n) + 2 ^ k * n = T * 2 ^ k * n := by
      have hT1 : T - 1 + 1 = T := by omega
      calc (T - 1) * (2 ^ k * n) + 2 ^ k * n = (T - 1 + 1) * (2 ^ k * n) := by ring
        _ = T * 2 ^ k * n := by rw [hT1]; ring
    have hT_S : (T - 1) * 2 ^ k + 2 ^ k = T * 2 ^ k := by
      have hT1 : T - 1 + 1 = T := by omega
      calc (T - 1) * 2 ^ k + 2 ^ k = (T - 1 + 1) * 2 ^ k := by ring
        _ = T * 2 ^ k := by rw [hT1]
    refine ⟨?_,
      by rw [hb.1]; omega,
      by rw [hb.1, hb.2.1, hoff]; ring,
      by rw [hb.1, hb.2.2.1, hcc]; ring,
      by rw [hb.1, hb.2.2.2.1, hcdp]; ring,
      by rw [hb.1, hb.2.2.2.2.1, hcpr]; ring,
      by
        rw [hb.2.2.2.2.2.1, hcc]
        have : st.1.1.1 * (2 ^ k * n) ≤ (T - 1) * (2 ^ k * n) :=
          Nat.mul_le_mul_right _ (by omega)
        omega,
      by
        rw [hb.2.2.2.2.2.2.1, hcdp]
        have : st.1.1.1 * 2 ^ k ≤ (T - 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        omega⟩
    repeat (first | exact rfl | exact hw.of_le (by omega) | constructor)
  exact hraw.mono_mul 20 fun d s => by
    have := phase1Run_memoryCost_ge d s
    omega

private def phase23Run : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | (((n, T), (_, M)), (S, lastCount)) => do
    let workBase ← pure (5 + T * (n + 1) + M)
    let allColsBase ← pure (workBase + 4 * n + T)
    let dpBBase ← pure (allColsBase + T * S * n)
    let dpPredBase ← pure (dpBBase + T * S)
    let optOutBase ← pure (dpPredBase + T * S)
    let lastDpBase ← pure (dpBBase + (T - 1) * S)
    if 0 < lastCount ∧ lastCount ≤ S then
      let fin ← iterate minFinalStep lastDpBase lastCount (0, (0, 0))
      let optCost := fin.2.1
      let mBest := fin.2.2
      let _ ← iterate backtrackStep ((n, S), S * n) T
        (((T - 1, allColsBase + (T - 1) * (S * n)),
          (dpPredBase + (T - 1) * S, optOutBase + (T - 1) * n)), mBest)
      pure optCost
    else
      pure 0

private theorem phase23Run_realizes :
    Realizes .exact phase23Run
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ =>
        let (((n, T), (k, M)), (S, _)) := d
        0 < T ∧ S = 2 ^ k ∧ Fits w (temporalWorkspace n T k M + k))
      (fun d _ => d.1.1.2 + 25) := by
  unfold phase23Run
  realize [minFinalStep_realizes, backtrackStep_realizes]
  all_goals
    rcases d with ⟨⟨⟨n, T⟩, ⟨k, M⟩⟩, ⟨S, lastCount⟩⟩
    dsimp only at *
    rw [temporalWorkspace_eq_workBase_add] at h
    obtain ⟨hT, hS, hw⟩ := h
    subst S
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h1T : 1 * 2 ^ k ≤ T * 2 ^ k := Nat.mul_le_mul_right _ hT
    have hT_Sn : (T - 1) * (2 ^ k * n) + 2 ^ k * n = T * 2 ^ k * n := by
      have hT1 : T - 1 + 1 = T := by omega
      calc (T - 1) * (2 ^ k * n) + 2 ^ k * n = (T - 1 + 1) * (2 ^ k * n) := by ring
        _ = T * 2 ^ k * n := by rw [hT1]; ring
    have hT_S : (T - 1) * 2 ^ k + 2 ^ k = T * 2 ^ k := by
      have hT1 : T - 1 + 1 = T := by omega
      calc (T - 1) * 2 ^ k + 2 ^ k = (T - 1 + 1) * 2 ^ k := by ring
        _ = T * 2 ^ k := by rw [hT1]
    have hT_n : (T - 1) * n + n = T * n := by
      have hT1 : T - 1 + 1 = T := by omega
      calc (T - 1) * n + n = (T - 1 + 1) * n := by ring
        _ = T * n := by rw [hT1]
    try (simp only [iterationWork_zero]; split_ifs <;> omega)
    try omega
    try exact hw.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (st : ℕ × (ℕ × ℕ)) _ => st.1 + rem = lastCount) ?_ (Nat.zero_add _)
    intro rem st t' hsum
    dsimp only
    refine ⟨hw.of_le (by omega), ?_⟩
    unfold minFinalStep; simp only [client_simps]
    split_ifs <;> simp only [client_simps] <;> omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem st _ =>
        st.1.1.1 < T ∧
        st.1.1.2 ≤ 5 + T * (n + 1) + M + 4 * n + T + (T - 1) * (2 ^ k * n) ∧
        st.1.2.1 ≤ 5 + T * (n + 1) + M + 4 * n + T + T * 2 ^ k * n + T * 2 ^ k + (T - 1) * 2 ^ k ∧
        st.1.2.2 ≤ 5 + T * (n + 1) + M + 4 * n + T + T * 2 ^ k * n + 2 * (T * 2 ^ k) + (T - 1) * n ∧
        st.1.1.1 * (2 ^ k * n) ≤ st.1.1.2 ∧
        st.1.1.1 * 2 ^ k ≤ st.1.2.1 ∧
        st.1.1.1 * n ≤ st.1.2.2)
      ?_ ⟨by dsimp only; omega, le_rfl, le_rfl, by dsimp only; omega,
        by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    rintro rem ⟨⟨⟨tCur, curColsBase⟩, ⟨curPredBase, curOutBase⟩⟩, mCur⟩ t'
      ⟨htCur, hcc, hcpr, hout, hlb_cc, hlb_pr, hlb_out⟩
    dsimp only at htCur hcc hcpr hout hlb_cc hlb_pr hlb_out
    have hb := backtrackStep_basic n (2 ^ k) (2 ^ k * n)
      tCur curColsBase curPredBase curOutBase mCur t'
    have hsub_ok : 0 < tCur →
        2 ^ k * n ≤ curColsBase ∧ 2 ^ k ≤ curPredBase ∧ n ≤ curOutBase := by
      intro ht0
      have h1 : 1 * (2 ^ k * n) ≤ tCur * (2 ^ k * n) := Nat.mul_le_mul_right _ ht0
      have h2 : 1 * 2 ^ k ≤ tCur * 2 ^ k := Nat.mul_le_mul_right _ ht0
      have h3 : 1 * n ≤ tCur * n := Nat.mul_le_mul_right _ ht0
      omega
    have hlb_next :
        let res := (Memory.spec 0).clientResult t'
          (backtrackStep (((n, 2 ^ k), 2 ^ k * n),
            (((tCur, curColsBase), (curPredBase, curOutBase)), mCur)))
        res.1.1.1 * (2 ^ k * n) ≤ res.1.1.2 ∧
        res.1.1.1 * 2 ^ k ≤ res.1.2.1 ∧
        res.1.1.1 * n ≤ res.1.2.2 := by
      unfold backtrackStep; simp only [client_simps]
      by_cases hm : mCur < 2 ^ k
      · simp only [hm, ↓reduceIte, client_simps]
        by_cases ht0 : 0 < tCur
        · simp only [ht0, ↓reduceIte, client_simps]
          have h1 : (tCur - 1) * (2 ^ k * n) + 2 ^ k * n = tCur * (2 ^ k * n) := by
            have h' : tCur - 1 + 1 = tCur := by omega
            calc (tCur - 1) * (2 ^ k * n) + 2 ^ k * n = (tCur - 1 + 1) * (2 ^ k * n) := by ring
              _ = tCur * (2 ^ k * n) := by rw [h']
          have h2 : (tCur - 1) * 2 ^ k + 2 ^ k = tCur * 2 ^ k := by
            have h' : tCur - 1 + 1 = tCur := by omega
            calc (tCur - 1) * 2 ^ k + 2 ^ k = (tCur - 1 + 1) * 2 ^ k := by ring
              _ = tCur * 2 ^ k := by rw [h']
          have h3 : (tCur - 1) * n + n = tCur * n := by
            have h' : tCur - 1 + 1 = tCur := by omega
            calc (tCur - 1) * n + n = (tCur - 1 + 1) * n := by ring
              _ = tCur * n := by rw [h']
          omega
        · simp only [ht0, ↓reduceIte, client_simps]; simp
      · simp only [hm, ↓reduceIte, client_simps]; simp
    dsimp only
    refine ⟨?_,
      by omega, by omega, by omega, by omega, hlb_next.1, hlb_next.2.1, hlb_next.2.2⟩
    repeat (first | exact hsub_ok | exact hw.of_le (by omega) | constructor)

private theorem fptTemporalProg_realizes_work :
    Realizes .exact fptTemporalProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        let n := s.mem 1
        let T := s.mem 2
        let k := s.mem 3
        let M := s.mem 4
        Fits w (temporalWorkspace n T k M + k))
      (fun _ s => s.mem 2 + 40) := by
  change Realizes .exact
    (fun (_ : Unit) => do
      let n ← Memory.read 1
      let T ← Memory.read 2
      let k ← Memory.read 3
      let M ← Memory.read 4
      if 0 < T then
        let S ← pow2Prog k
        let _ ← Memory.allocDirty (4 * n + T + (T * S) * n + 2 * (T * S) + T * n)
        let ph1 ← phase1Run (((n, T), (k, M)), S)
        phase23Run (((n, T), (k, M)), (S, ph1.2.2))
      else
        pure 0)
    _ _ _ _
  realize [pow2Prog_realizes, phase1Run_realizes, phase23Run_realizes]
  all_goals
    dsimp only at h
    rw [temporalWorkspace_eq_workBase_add] at h
    try rw [temporalWorkspace_eq_workBase_add]
    set n := s.mem 1
    set T := s.mem 2
    set k := s.mem 3
    set M := s.mem 4
    have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    try rw [(pow2Prog_spec k s).1]
    try (split_ifs <;> omega)
    try omega
    try exact h.of_le (by omega)
  exact h.of_le (by
    have h1T : 1 * 2 ^ k ≤ T * 2 ^ k := Nat.mul_le_mul_right _ hc
    omega)

theorem fptTemporalProg_realizes :
    Realizes .exact fptTemporalProg
      (WordEncoding.encode (α := Unit))
      (WordEncoding.encode (α := ℕ))
      (fun w _ s =>
        let n := s.mem 1
        let T := s.mem 2
        let k := s.mem 3
        let M := s.mem 4
        Fits w (temporalWorkspace n T k M + k))
      (fun _ _ => 0) := by
  refine fptTemporalProg_realizes_work.mono_mul 40 fun u s => ?_
  cases u
  by_cases hT : 0 < s.mem 2
  · have hge : s.mem 2 ≤ memoryCost (fptTemporalProg PUnit.unit) s := by
      change s.mem 2 ≤ memoryCost (do
        let n ← Memory.read 1
        let T ← Memory.read 2
        let k ← Memory.read 3
        let M ← Memory.read 4
        if 0 < T then
          let S ← pow2Prog k
          let _ ← Memory.allocDirty (4 * n + T + (T * S) * n + 2 * (T * S) + T * n)
          let ph1 ← phase1Run (((n, T), (k, M)), S)
          phase23Run (((n, T), (k, M)), (S, ph1.2.2))
        else
          pure 0) s
      simp only [hT, ↓reduceIte, client_simps]
      have hph := phase1Run_memoryCost_ge
        (((s.mem 1, s.mem 2), (s.mem 3, s.mem 4)),
          (Memory.spec 0).clientResult s (pow2Prog (s.mem 3)))
        ((Memory.spec 0).clientState ((Memory.spec 0).clientState s (pow2Prog (s.mem 3)))
          (Memory.allocDirty
            (4 * s.mem 1 + s.mem 2 +
              s.mem 2 * (Memory.spec 0).clientResult s (pow2Prog (s.mem 3)) * s.mem 1 +
              2 * (s.mem 2 * (Memory.spec 0).clientResult s (pow2Prog (s.mem 3))) +
              s.mem 2 * s.mem 1)))
      simp only [client_simps] at hph
      omega
    omega
  · omega

/-- Exact evaluation of `backtrackStep` when `mCur < S` and `0 < tCur`. -/
theorem backtrackStep_eval_pos {n S Sn tCur curColsBase curPredBase curOutBase mCur : ℕ}
    (hm : mCur < S) (ht0 : 0 < tCur) (u : Memory.State) :
    let u1 := (Memory.spec 0).clientState u (copyRange ((curColsBase + mCur * n, curOutBase), n))
    (Memory.spec 0).clientResult u (backtrackStep (((n, S), Sn),
        (((tCur, curColsBase), (curPredBase, curOutBase)), mCur))) =
      (((tCur - 1, curColsBase - Sn), (curPredBase - S, curOutBase - n)),
        u1.mem (curPredBase + mCur)) ∧
    (Memory.spec 0).clientState u (backtrackStep (((n, S), Sn),
        (((tCur, curColsBase), (curPredBase, curOutBase)), mCur))) = u1 := by
  unfold backtrackStep; simp only [hm, ht0, ↓reduceIte, client_simps]; exact ⟨trivial, trivial⟩

/-- Exact evaluation of `backtrackStep` when `mCur < S` and `tCur = 0`. -/
theorem backtrackStep_eval_zero {n S Sn tCur curColsBase curPredBase curOutBase mCur : ℕ}
    (hm : mCur < S) (ht0 : ¬ 0 < tCur) (u : Memory.State) :
    let u1 := (Memory.spec 0).clientState u (copyRange ((curColsBase + mCur * n, curOutBase), n))
    (Memory.spec 0).clientResult u (backtrackStep (((n, S), Sn),
        (((tCur, curColsBase), (curPredBase, curOutBase)), mCur))) =
      (((0, curColsBase), (curPredBase, curOutBase)), mCur) ∧
    (Memory.spec 0).clientState u (backtrackStep (((n, S), Sn),
        (((tCur, curColsBase), (curPredBase, curOutBase)), mCur))) = u1 := by
  unfold backtrackStep; simp only [hm, ht0, ↓reduceIte, client_simps]; exact ⟨trivial, trivial⟩

/-- Exact abstract-state evaluation and memory-query cost of `fptTemporalProg`. -/
theorem fptTemporalProg_eval (s : Memory.State) (hT : 0 < s.mem 2)
    (hlc :
      let n := s.mem 1; let T := s.mem 2; let k := s.mem 3; let M := s.mem 4
      let S := 2 ^ k; let Sn := S * n; let TS := T * S; let TSn := TS * n; let Tn := T * n
      let arcBase := 5 + T * (n + 1); let workBase := arcBase + M
      let allColsBase := workBase + 4 * n + T
      let dpBBase := allColsBase + TSn; let dpPredBase := dpBBase + TS
      let ph1Ctx := ((((n, k), (M, S)), (Sn, Tn)),
        ((arcBase, (workBase, workBase + n)),
          ((workBase + 2 * n, workBase + 3 * n), workBase + 4 * n)))
      let ph1Init := (((0, 5), ((allColsBase, dpBBase), dpPredBase)), ((allColsBase, dpBBase), 0))
      let s1 := (Memory.spec 0).clientState s (Memory.allocDirty (4 * n + T + TSn + 2 * TS + Tn))
      let lc := ((Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)).2.2
      0 < lc ∧ lc ≤ S) :
    let n := s.mem 1; let T := s.mem 2; let k := s.mem 3; let M := s.mem 4
    let S := 2 ^ k; let Sn := S * n; let TS := T * S; let TSn := TS * n; let Tn := T * n
    let arcBase := 5 + T * (n + 1); let workBase := arcBase + M
    let allColsBase := workBase + 4 * n + T
    let dpBBase := allColsBase + TSn; let dpPredBase := dpBBase + TS
    let optOutBase := dpPredBase + TS
    let ph1Ctx := ((((n, k), (M, S)), (Sn, Tn)),
      ((arcBase, (workBase, workBase + n)),
        ((workBase + 2 * n, workBase + 3 * n), workBase + 4 * n)))
    let ph1Init := (((0, 5), ((allColsBase, dpBBase), dpPredBase)), ((allColsBase, dpBBase), 0))
    let s1 := (Memory.spec 0).clientState s (Memory.allocDirty (4 * n + T + TSn + 2 * TS + Tn))
    let ph1Prog := iterate phase1Step ph1Ctx T ph1Init
    let lc := ((Memory.spec 0).clientResult s1 ph1Prog).2.2
    let s2 := (Memory.spec 0).clientState s1 ph1Prog
    let minProg := iterate minFinalStep (dpBBase + (T - 1) * S) lc (0, (0, 0))
    let fin := (Memory.spec 0).clientResult s2 minProg
    let btProg := iterate backtrackStep ((n, S), Sn) T
      (((T - 1, allColsBase + (T - 1) * Sn),
        (dpPredBase + (T - 1) * S, optOutBase + (T - 1) * n)), fin.2.2)
    (Memory.spec 0).clientResult s (fptTemporalProg ()) = fin.2.1 ∧
    ((Memory.spec 0).clientState s (fptTemporalProg ())).mem =
      ((Memory.spec 0).clientState s2 btProg).mem ∧
    memoryCost (fptTemporalProg ()) s =
      5 + memoryCost (pow2Prog k) s + memoryCost ph1Prog s1 +
        memoryCost minProg s2 + memoryCost btProg s2 := by
  intro n T k M S Sn TS TSn Tn arcBase workBase allColsBase dpBBase dpPredBase optOutBase
    ph1Ctx ph1Init s1 ph1Prog lc s2 minProg fin btProg
  obtain ⟨hpow_res, hpow_st, _⟩ := pow2Prog_spec k s
  have hmin_st : (Memory.spec 0).clientState s2 minProg = s2 :=
    (minFinalLoop_spec (dpBBase + (T - 1) * S) lc hlc.1 s2).2.2.2.1
  unfold fptTemporalProg
  simp only [client_simps, hT, ↓reduceIte]
  dsimp only [StateTransitionSpec.clientState] at hpow_st hmin_st
  dsimp only [k] at hpow_res hpow_st
  rw [hpow_res, hpow_st]
  have hlc' : 0 < lc ∧ lc ≤ S := hlc
  dsimp only [lc, ph1Prog, ph1Ctx, ph1Init, s1, S, Sn, TS, TSn, Tn, arcBase, workBase,
    allColsBase, dpBBase, dpPredBase, n, T, k, M] at hlc'
  simp only [client_simps] at hlc'
  simp only [hlc', and_self, ↓reduceIte, client_simps]
  change fin.2.1 = fin.2.1 ∧
    ((Memory.spec 0).clientState ((Memory.spec 0).clientState s2 minProg) btProg).mem =
      ((Memory.spec 0).clientState s2 btProg).mem ∧
    1 + (1 + (1 + (1 + (memoryCost (pow2Prog k) s +
      (1 + (memoryCost ph1Prog s1 +
        (memoryCost minProg s2 +
          (memoryCost btProg ((Memory.spec 0).clientState s2 minProg) + 0)))))))) =
      5 + memoryCost (pow2Prog k) s + memoryCost ph1Prog s1 +
        memoryCost minProg s2 + memoryCost btProg s2
  dsimp only [StateTransitionSpec.clientState]
  rw [hmin_st]
  exact ⟨rfl, rfl, by omega⟩

/-- Memory-history admissibility of `fptTemporalProg` whenever `temporalWorkspace + k` fits. -/
theorem validHistory_fptTemporalProg {w : ℕ} {s : Memory.State}
    (hT : 1 ≤ s.mem 2)
    (hfr : s.frontier = 5 + s.mem 2 * (s.mem 1 + 1) + s.mem 4)
    (hwf : Memory.WellFormed w s)
    (hw : Fits w (temporalWorkspace (s.mem 1) (s.mem 2) (s.mem 3) (s.mem 4) + s.mem 3)) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (fptTemporalProg ())) := by
  let n := s.mem 1; let T := s.mem 2; let k := s.mem 3; let M := s.mem 4
  let S := 2 ^ k; let Sn := S * n; let TS := T * S; let TSn := TS * n; let Tn := T * n
  let arcBase := 5 + T * (n + 1); let workBase := arcBase + M
  let allColsBase := workBase + 4 * n + T
  let dpBBase := allColsBase + TSn; let dpPredBase := dpBBase + TS
  let optOutBase := dpPredBase + TS
  let ph1Ctx := ((((n, k), (M, S)), (Sn, Tn)),
    ((arcBase, (workBase, workBase + n)),
      ((workBase + 2 * n, workBase + 3 * n), workBase + 4 * n)))
  let ph1Init := (((0, 5), ((allColsBase, dpBBase), dpPredBase)), ((allColsBase, dpBBase), 0))
  have hS_pos : 1 ≤ S := Nat.one_le_pow k 2 (by decide)
  have hws_eq : optOutBase + Tn = temporalWorkspace n T k M := by
    rw [temporalWorkspace_eq_workBase_add]
    dsimp only [optOutBase, dpPredBase, dpBBase, allColsBase, workBase, arcBase, TSn, TS, Tn, S]
    ring
  let s1 : Memory.State := ⟨s.mem, s.frontier + (4 * n + T + TSn + 2 * TS + Tn)⟩
  have hs1_fr : s1.frontier = temporalWorkspace n T k M := by
    dsimp only [s1]; rw [hfr, ← hws_eq]
    dsimp only [optOutBase, dpPredBase, dpBBase, allColsBase, workBase, arcBase, n, T, k, M]; omega
  have hph1_vh : (Memory.spec w).ValidHistory s1
      ((Memory.spec w).clientHistory s1 (iterate phase1Step ph1Ctx T ph1Init)) := by
    have hinv : ∀ rem st (t' : Memory.State),
        st.1.1.1 + rem = T → st.1.1.2 = 5 + st.1.1.1 * (n + 1) →
        st.1.2.1.1 = allColsBase + st.1.1.1 * Sn → st.1.2.1.2 = dpBBase + st.1.1.1 * S →
        st.1.2.2 = dpPredBase + st.1.1.1 * S → st.2.1.1 ≤ allColsBase + (T - 1) * Sn →
        st.2.1.2 ≤ dpBBase + (T - 1) * S → t'.frontier = temporalWorkspace n T k M →
        (Memory.spec w).ValidHistory t'
          ((Memory.spec w).clientHistory t' (iterate phase1Step ph1Ctx rem st)) := by
      intro rem
      induction rem with
      | zero => intro st t' _ _ _ _ _ _ _ _; exact validHistory_pure w t' st
      | succ rem ih =>
        rintro ⟨⟨⟨t, offBase⟩, ⟨⟨curColsBase, curDpBase⟩, curPredBase⟩⟩,
          ⟨⟨prevColsBase, prevDpBase⟩, prevCount⟩⟩
          t' hsum hoff hcc hcdp hcpr hpc hpdp hfr'
        dsimp only at hsum hoff hcc hcdp hcpr hpc hpdp; dsimp only [iterate]
        have ht1 : t + 1 ≤ T := by omega
        have hT1 : T - 1 + 1 = T := by omega
        have hmul_off : (t + 1) * (n + 1) ≤ T * (n + 1) := Nat.mul_le_mul_right _ ht1
        have hmul_Sn : (t + 1) * Sn ≤ TSn :=
          (Nat.mul_le_mul_right _ ht1).trans_eq (by dsimp only [TSn, TS]; ring)
        have hmul_S : (t + 1) * S ≤ TS := Nat.mul_le_mul_right S ht1
        have hT_Sn : (T - 1) * Sn + Sn = TSn := by
          calc (T - 1) * Sn + Sn = (T - 1 + 1) * Sn := by ring
            _ = TSn := by rw [hT1]; dsimp only [TSn, TS, Sn]; ring
        have hT_S : (T - 1) * S + S = TS := by
          calc (T - 1) * S + S = (T - 1 + 1) * S := by ring
            _ = TS := by rw [hT1]
        have hoff_step : t * (n + 1) + (n + 1) = (t + 1) * (n + 1) := by ring
        have hSn_step : t * Sn + Sn = (t + 1) * Sn := by ring
        have hS_step : t * S + S = (t + 1) * S := by ring
        have hS_le_TS : S ≤ TS := Nat.le_mul_of_pos_left S (by omega)
        have hfr_exp : t'.frontier =
            5 + T * (n + 1) + M + 4 * n + T + TSn + TS + TS + Tn := by
          rw [hfr', ← hws_eq]
        have hw_exp : Fits w (5 + T * (n + 1) + M + 4 * n + T + TSn + TS + TS + Tn + k) := by
          have hws' : 5 + T * (n + 1) + M + 4 * n + T + TSn + TS + TS + Tn =
              temporalWorkspace (s.mem 1) (s.mem 2) (s.mem 3) (s.mem 4) := hws_eq
          rw [hws']; exact hw
        have hstep : (Memory.spec w).ValidHistory t'
            ((Memory.spec w).clientHistory t' (phase1Step (ph1Ctx,
              (((t, offBase), ((curColsBase, curDpBase), curPredBase)),
                ((prevColsBase, prevDpBase), prevCount))))) := by
          refine validHistory_phase1Step rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          all_goals first
            | exact hw_exp.of_le (by omega)
            | (rw [hfr_exp]
               dsimp only [dpPredBase, dpBBase, allColsBase, workBase, arcBase]
                 at hoff hcc hcdp hcpr hpc hpdp ⊢
               omega)
        refine validHistory_bind_step hstep ?_
        have hb := phase1Step_basic ph1Ctx
          (((t, offBase), ((curColsBase, curDpBase), curPredBase)),
            ((prevColsBase, prevDpBase), prevCount)) t'
        dsimp only at hb
        exact ih _ _ (by rw [hb.1]; omega)
          (by rw [hb.1, hb.2.1, hoff]; ring) (by rw [hb.1, hb.2.2.1, hcc]; ring)
          (by rw [hb.1, hb.2.2.2.1, hcdp]; ring) (by rw [hb.1, hb.2.2.2.2.1, hcpr]; ring)
          (by rw [hb.2.2.2.2.2.1, hcc]
              have : t * Sn ≤ (T - 1) * Sn := Nat.mul_le_mul_right Sn (by omega); omega)
          (by rw [hb.2.2.2.2.2.2.1, hcdp]
              have : t * S ≤ (T - 1) * S := Nat.mul_le_mul_right S (by omega); omega)
          (hb.2.2.2.2.2.2.2.2.trans hfr')
    exact hinv T ph1Init s1 (Nat.zero_add T) (by simp [ph1Init]) (by simp [ph1Init])
      (by simp [ph1Init]) (by simp [ph1Init]) (by simp [ph1Init]) (by simp [ph1Init]) hs1_fr
  unfold fptTemporalProg
  refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
    (validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)))
  have hT_pos : 0 < s.mem 2 := by omega
  simp only [hT_pos, ↓reduceIte]
  refine validHistory_bind_step (validHistory_pow2Prog (by rw [hfr]; omega)) ?_
  obtain ⟨hpow_res, hpow_st, _⟩ := pow2Prog_spec k s
  dsimp only [k] at hpow_res hpow_st; rw [hpow_res, hpow_st]
  have halloc_fit : Fits w (s.frontier + (4 * n + T + TSn + 2 * TS + Tn)) := by
    rw [hfr]; exact hw.of_le (by
      rw [← hws_eq]
      dsimp only [optOutBase, dpPredBase, dpBBase, allColsBase, workBase, arcBase, n, T, k, M]
      omega)
  have halloc : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (Memory.allocDirty (4 * n + T + TSn + 2 * TS + Tn))) :=
    validHistory_allocDirty_bind halloc_fit (validHistory_pure w _ _)
  refine validHistory_allocDirty_bind halloc_fit ?_
  refine validHistory_bind_step hph1_vh ?_
  have hwf1 : Memory.WellFormed w s1 := wellFormed_clientState hwf halloc
  have hwf2 : Memory.WellFormed w
      ((Memory.spec 0).clientState s1 (iterate phase1Step ph1Ctx T ph1Init)) :=
    wellFormed_clientState hwf1 hph1_vh
  have hfr2 : ((Memory.spec 0).clientState s1
      (iterate phase1Step ph1Ctx T ph1Init)).frontier = temporalWorkspace n T k M :=
    iterate_invariant_of phase1Step ph1Ctx (fun _ _ t' => t'.frontier = temporalWorkspace n T k M)
      (fun _ st t' ht' => (phase1Step_basic ph1Ctx st t').2.2.2.2.2.2.2.2.trans ht') hs1_fr
  set lastCount := ((Memory.spec 0).clientResult s1 (iterate phase1Step ph1Ctx T ph1Init)).2.2
  by_cases hlc : 0 < lastCount ∧ lastCount ≤ 2 ^ s.mem 3
  · simp only [hlc, and_self, ↓reduceIte]
    have hT_S : (T - 1) * S + S = TS := by
      have hT1 : T - 1 + 1 = T := by omega
      calc (T - 1) * S + S = (T - 1 + 1) * S := by ring
        _ = TS := by rw [hT1]
    have hfr2_exp : ((Memory.spec 0).clientState s1
        (iterate phase1Step ph1Ctx T ph1Init)).frontier =
        5 + s.mem 2 * (s.mem 1 + 1) + s.mem 4 + 4 * s.mem 1 + s.mem 2 +
          s.mem 2 * 2 ^ s.mem 3 * s.mem 1 + s.mem 2 * 2 ^ s.mem 3 +
          s.mem 2 * 2 ^ s.mem 3 + s.mem 2 * s.mem 1 := by
      rw [hfr2, ← hws_eq]
    refine validHistory_bind_step (validHistory_minFinalLoop (by
      rw [hfr2_exp]; dsimp only [TS, S, n, T, k] at hT_S; omega)) ?_
    have hmin_st : (Memory.spec 0).clientState
        ((Memory.spec 0).clientState s1 (iterate phase1Step ph1Ctx T ph1Init))
        (iterate minFinalStep (dpBBase + (T - 1) * S) lastCount (0, (0, 0))) =
        (Memory.spec 0).clientState s1 (iterate phase1Step ph1Ctx T ph1Init) :=
      (minFinalLoop_spec _ _ hlc.1 _).2.2.2.1
    dsimp only [s1, ph1Ctx, ph1Init, optOutBase, dpPredBase, dpBBase, allColsBase, workBase,
      arcBase, TSn, TS, Tn, Sn, S, n, T, k, M] at hmin_st
    rw [hmin_st]
    have hTSn : T * Sn = TSn := by dsimp only [TSn, TS, Sn]; ring
    dsimp only [TSn, TS, Sn, S, n, T, k] at hTSn
    refine validHistory_bind_step (validHistory_backtrackLoop rfl hT hwf2
      (by rw [hfr2_exp]; omega) (by rw [hfr2_exp]; omega) (by rw [hfr2_exp]))
      (validHistory_pure w _ _)
  · simp only [hlc, ↓reduceIte]; exact validHistory_pure w _ _

end Papers.arxiv_2511_20338
