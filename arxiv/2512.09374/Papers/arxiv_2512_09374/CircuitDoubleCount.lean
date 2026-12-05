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

public import Papers.arxiv_2512_09374.CircuitDoubleCountStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full Unambiguity and Correctness of `circuitDCQM`

Combines `CircuitDoubleCountStep` (`nextLayer_spec`) with the base-layer tally (`baseLayer0_spec`),
outer layer loop (`layerLoop_spec`), and `init` dispatch (`phase = 0, 1`) to prove:

* `circuitDCQM_reject_init`: invalid `init` halts with `acceptCount = 0`.
* `circuitDCQM_valid_spec`: on any valid normal-form circuit context `ctx : CDCCtx`,
  `circuitDCQM B` halts within `tInit + 1 + cdcBodyFuel ...` abstract steps with
  `acceptCount = if cdcAcceptPred C w targetLayer evalMode targetGate targetW then 1 else 0`
  (hence `acceptCount ≤ 1` ALWAYS, and `acceptCount = 1` iff `IsMinIsolatingLe C w targetLayer`
  together with the exact `evalMode ∈ {0, 1, 2}` predicate).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

section FullCircuitDoubleCount

variable {E SInit SGate SOr SWeight : Type}
  {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
  {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
  {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}

/-- Unified acceptance predicate of `circuitDCQM` across `evalMode = 0` (isolation check),
`evalMode = 1` (isolation + exact minimum proof-tree weight `targetW` at `targetGate`), and
`evalMode ≥ 2` (isolation + evaluation `C.Eval targetGate`). -/
@[expose] def cdcAcceptPred {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (w : Fin N → ℕ)
    (targetLayer evalMode targetGate targetW : ℕ) : Prop :=
  IsMinIsolatingLe C w targetLayer ∧
    if evalMode = 0 then True
    else ∃ hTG : targetGate < N, C.layer ⟨targetGate, hTG⟩ ≤ targetLayer ∧
      C.Eval ⟨targetGate, hTG⟩ ∧
      (evalMode = 1 → minTreeWeight C w ⟨targetGate, hTG⟩ = targetW)

theorem cdcAcceptPred_iff {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (w : Fin N → ℕ)
    (targetLayer evalMode targetGate targetW : ℕ) :
    cdcAcceptPred C w targetLayer evalMode targetGate targetW ↔
      IsMinIsolatingLe C w targetLayer ∧
        if evalMode = 0 then True
        else ∃ hTG : targetGate < N, C.layer ⟨targetGate, hTG⟩ ≤ targetLayer ∧
          C.Eval ⟨targetGate, hTG⟩ ∧
          (evalMode = 1 → minTreeWeight C w ⟨targetGate, hTG⟩ = targetW) := Iff.rfl

private theorem isMinIsolatingLe_succ_iff_no_tie {N : ℕ}
    {C : LayeredSemiUnboundedCircuit (Fin N)} (hnorm : C.InNormalForm)
    {w : Fin N → ℕ} {l : ℕ} (hprev : IsMinIsolatingLe C w l) :
    IsMinIsolatingLe C w (l + 1) ↔
      ∀ x : Fin N, C.layer x = l + 1 → C.kind x = .or → C.Eval x →
        (bestChildPrefix C w x N).2.2 = false := by
  rcases Nat.even_or_odd l with hEv | hOd
  · refine ⟨fun _ x hxl hxk _ => ?_, fun _ => isMinIsolatingLe_succ_and hnorm hEv hprev⟩
    obtain ⟨_, hEvX⟩ := hnorm.pos_even_of_or hxk
    rw [hxl] at hEvX
    rcases hEv with ⟨m, hm⟩; rcases hEvX with ⟨k, hk⟩; omega
  · refine (isMinIsolatingLe_or_iff_no_tie C w hnorm hOd hprev).trans
      ⟨fun h x hx _ hev => h x hx hev, fun h x hx hev => ?_⟩
    have hpos : 0 < C.layer x := by omega
    have hevX : Even (C.layer x) := by rcases hOd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    exact h x hx (hnorm.or_of_pos_even hpos hevX) hev

private theorem isMinIsolatingLe_mono_down {G : Type*} {C : LayeredSemiUnboundedCircuit G}
    {w : G → ℕ} {l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) (h : IsMinIsolatingLe C w l₂) :
    IsMinIsolatingLe C w l₁ :=
  fun g hgl hev => h g (hgl.trans hle) hev

/-- Phase-7 decision helper at `l = targetLayer` (when `IsMinIsolatingLe C w targetLayer` holds). -/
private theorem phase7_done_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {nC nS g cI tLG eW : ℕ} {eH : Bool} {sc : CDCScan} {chk : CDCChk} {dfs : CDCDfs}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight}
    (hiso : IsMinIsolatingLe ctx.C ctx.w ctx.targetLayer)
    (htgSpec : ctx.evalMode ≠ 0 →
      ∃ hTG : ctx.targetGate < ctx.N,
        tLG = ctx.C.layer ⟨ctx.targetGate, hTG⟩ ∧ tLG ≤ ctx.targetLayer)
    (heInv : ctx.evalMode ≠ 0 → ∀ (hTG : ctx.targetGate < ctx.N),
      eH = @decide (ctx.C.Eval ⟨ctx.targetGate, hTG⟩) (Classical.propDecidable _) ∧
      eW = @ite _ (ctx.C.Eval ⟨ctx.targetGate, hTG⟩) (Classical.propDecidable _)
        (minTreeWeight ctx.C ctx.w ⟨ctx.targetGate, hTG⟩) 0)
    (hLbase : ctx.targetLayer ≤ ctx.ValMax ∧
      circuitLayerCount ctx.C ctx.targetLayer ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w ctx.targetLayer ≤ ctx.ValMax ∧
      nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (hscE : sc.2.2.2.2.1 = eH) (hscW : sc.2.2.2.2.2.1 = eW)
    (hS : CDCScanBound ctx.ValMax sc) (hC : CDCChkBound ctx.ValMax chk)
    (hD : CDCDfsBound ctx.ValMax dfs)
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true 2
      (ctx.params, (7, ctx.targetLayer, circuitLayerCount ctx.C ctx.targetLayer,
        circuitLayerWeightSum ctx.C ctx.w ctx.targetLayer, nC, nS, g, cI),
        sc, chk, dfs, sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input 2
      (ctx.params, (7, ctx.targetLayer, circuitLayerCount ctx.C ctx.targetLayer,
        circuitLayerWeightSum ctx.C ctx.w ctx.targetLayer, nC, nS, g, cI),
        sc, chk, dfs, sI, sG, sO, sW) [] =
    @ite _ (cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW)
      (Classical.propDecidable _) 1 0 := by
  classical
  have h22 : 22 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h21 : 21 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h7 : 7 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C ctx.targetLayer
  set sL := circuitLayerWeightSum ctx.C ctx.w ctx.targetLayer
  have hsz7 := ctx.state_len_le (lay := (7, ctx.targetLayer, cL, sL, nC, nS, g, cI))
    ⟨h7, hLbase⟩ hS hC hD hSub
  have hact7 : (circuitDCQM B).action
      (ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) =
      .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
  have hsz21 := ctx.state_len_le (lay := (21, ctx.targetLayer, cL, sL, nC, nS, g, cI))
    ⟨h21, hLbase⟩ hS hC hD hSub
  have hsz22 := ctx.state_len_le (lay := (22, ctx.targetLayer, cL, sL, nC, nS, g, cI))
    ⟨h22, hLbase⟩ hS hC hD hSub
  have hact21 : (circuitDCQM B).action
      (ctx.params, (21, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) =
      .emitAccept := by simp [circuitDCQM_action, CDCCtx.params_eq]
  have hact22 : (circuitDCQM B).action
      (ctx.params, (22, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) =
      .emitReject := by simp [circuitDCQM_action, CDCCtx.params_eq]
  by_cases hem0 : ctx.evalMode = 0
  · have hpred :
        cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW :=
      ⟨hiso, by simp [hem0]⟩
    have hnxt7 : (circuitDCQM B).next
        ((ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW),
          none) =
        (ctx.params, (21, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
          sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, hem0]
    simp only [hpred, ↓reduceIte]
    refine ⟨.nop hsz7 hact7 (by rw [hnxt7]; exact .emitAccept hsz21 hact21), ?_⟩
    rw [acceptCount_nop _ _ _ hact7, hnxt7, acceptCount_emitAccept _ _ _ hact21]
  · obtain ⟨hTG, htLGeq, htLGle⟩ := htgSpec hem0
    obtain ⟨heH, heW⟩ := heInv hem0 hTG
    by_cases hem1 : ctx.evalMode = 1
    · have hokIff : (eH && decide (eW = ctx.targetW)) = true ↔
          cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW := by
        unfold cdcAcceptPred
        simp only [hem1, Nat.one_ne_zero, ↓reduceIte, true_imp_iff, hiso, true_and]
        by_cases hev : ctx.C.Eval ⟨ctx.targetGate, hTG⟩
        · simp only [heH, heW, hev, decide_true, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
          exact ⟨fun hw => ⟨hTG, htLGeq ▸ htLGle, trivial, hw⟩, fun ⟨_, _, _, hw⟩ => hw⟩
        · simp only [heH, hev, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
          rintro ⟨_, _, hF, _⟩; exact hF
      by_cases hok : (eH && decide (eW = ctx.targetW)) = true
      · have hpred := hokIff.mp hok
        have hok' : eH = true ∧ eW = ctx.targetW := by simpa using hok
        have hnxt7 : (circuitDCQM B).next
            ((ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW), none) =
            (ctx.params, (21, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, hem1, hscE, hscW, hok'.1, hok'.2]
        simp only [hpred, ↓reduceIte]
        refine ⟨.nop hsz7 hact7 (by rw [hnxt7]; exact .emitAccept hsz21 hact21), ?_⟩
        rw [acceptCount_nop _ _ _ hact7, hnxt7, acceptCount_emitAccept _ _ _ hact21]
      · have hnotPred : ¬ cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate
            ctx.targetW := fun h => hok (hokIff.mpr h)
        have hok' : eH = true → eW ≠ ctx.targetW := fun h1 h2 => hok (by simp [h1, h2])
        have hnxt7 : (circuitDCQM B).next
            ((ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW), none) =
            (ctx.params, (22, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW) := by
          simpa [circuitDCQM_next, CDCCtx.params_eq, hem1, hscE, hscW] using hok'
        simp only [hnotPred, ↓reduceIte]
        refine ⟨.nop hsz7 hact7 (by rw [hnxt7]; exact .emitReject hsz22 hact22), ?_⟩
        rw [acceptCount_nop _ _ _ hact7, hnxt7, acceptCount_emitReject _ _ _ hact22]
    · have hokIff : eH = true ↔
          cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW := by
        unfold cdcAcceptPred
        simp only [hem0, hem1, ↓reduceIte, false_imp_iff, and_true, hiso, true_and, heH,
          decide_eq_true_eq]
        exact ⟨fun hev => ⟨hTG, htLGeq ▸ htLGle, hev⟩, fun ⟨_, _, hev⟩ => hev⟩
      by_cases hok : eH = true
      · have hpred := hokIff.mp hok
        have hnxt7 : (circuitDCQM B).next
            ((ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW), none) =
            (ctx.params, (21, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, hem0, hem1, hscE, hok]
        simp only [hpred, ↓reduceIte]
        refine ⟨.nop hsz7 hact7 (by rw [hnxt7]; exact .emitAccept hsz21 hact21), ?_⟩
        rw [acceptCount_nop _ _ _ hact7, hnxt7, acceptCount_emitAccept _ _ _ hact21]
      · have hnotPred : ¬ cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate
            ctx.targetW := fun h => hok (hokIff.mpr h)
        have hokF : eH = false := Bool.eq_false_iff.mpr hok
        have hnxt7 : (circuitDCQM B).next
            ((ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW), none) =
            (ctx.params, (22, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
              sI, sG, sO, sW) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, hem0, hem1, hscE, hokF]
        simp only [hnotPred, ↓reduceIte]
        refine ⟨.nop hsz7 hact7 (by rw [hnxt7]; exact .emitReject hsz22 hact22), ?_⟩
        rw [acceptCount_nop _ _ _ hact7, hnxt7, acceptCount_emitReject _ _ _ hact22]

/-- Outer layer loop (`phase = 5, 6, 7`): starting at layer `l ≤ targetLayer` with `IsMinIsolatingLe
C w l` and exact layer tallies `(circuitLayerCount C l, circuitLayerWeightSum C w l)`, advances
through layers `l, …, targetLayer`, recording `(evalHit, evalW)` at layer `tLG` when `evalMode ≠ 0`,
and halts with `acceptCount = if cdcAcceptPred ... then 1 else 0`. -/
theorem layerLoop_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {tLG : ℕ} (htLGVal : tLG ≤ ctx.ValMax)
    (htgSpec : ctx.evalMode ≠ 0 →
      ∃ hTG : ctx.targetGate < ctx.N,
        tLG = ctx.C.layer ⟨ctx.targetGate, hTG⟩ ∧ tLG ≤ ctx.targetLayer)
    (rem : ℕ) :
    ∀ {l nC nS g cI : ℕ} {sc : CDCScan} {chk : CDCChk} {dfs : CDCDfs}
      {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight},
      l + rem = ctx.targetLayer →
      IsMinIsolatingLe ctx.C ctx.w l →
      sc.2.2.2.2.2.2.1 = tLG →
      (ctx.evalMode ≠ 0 → ∀ (hTG : ctx.targetGate < ctx.N), tLG < l →
        sc.2.2.2.2.1 = @decide (ctx.C.Eval ⟨ctx.targetGate, hTG⟩) (Classical.propDecidable _) ∧
        sc.2.2.2.2.2.1 = @ite _ (ctx.C.Eval ⟨ctx.targetGate, hTG⟩) (Classical.propDecidable _)
          (minTreeWeight ctx.C ctx.w ⟨ctx.targetGate, hTG⟩) 0) →
      nC ≤ ctx.ValMax → nS ≤ ctx.ValMax → g ≤ ctx.ValMax → cI ≤ ctx.ValMax →
      CDCScanBound ctx.ValMax sc → sc.2.2.2.2.2.2.2 ≤ 31 →
      CDCChkBound ctx.ValMax chk → CDCDfsBound ctx.ValMax dfs →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG sO sW →
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true
        ((rem + 1) * layerLoopStepUnit ctx.N ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr
          ctx.tWeight + 4)
        (ctx.params, (5, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) [] ∧
      (circuitDCQM B).acceptCount input
        ((rem + 1) * layerLoopStepUnit ctx.N ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr
          ctx.tWeight + 4)
        (ctx.params, (5, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) [] =
      @ite _ (cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW)
        (Classical.propDecidable _) 1 0 := by
  classical
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h7 : 7 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h6 : 6 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h5 : 5 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set loopU := layerLoopStepUnit ctx.N ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  set targetAns : ℕ :=
    if cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW then 1
    else 0
  induction rem with
  | zero =>
    intro l nC nS g cI sc chk dfs sI sG sO sW hl hiso hscT heInv hnC hnS hg hcI hS hsubR hC hD
      hSub
    have hlEq : l = ctx.targetLayer := by omega
    subst hlEq
    set cL := circuitLayerCount ctx.C ctx.targetLayer
    set sL := circuitLayerWeightSum ctx.C ctx.w ctx.targetLayer
    have hlVal : ctx.targetLayer ≤ ctx.ValMax := ctx.htargetLayer_le.trans ctx.hValLay
    have hcLVal : cL ≤ ctx.ValMax := by
      dsimp only [cL]; rw [← circuitLayerCountPrefix_all]
      exact (circuitLayerCountPrefix_le _ _ le_rfl).trans ctx.hValN
    have hsLVal : sL ≤ ctx.ValMax := by
      dsimp only [sL]; rw [← circuitLayerWeightSumPrefix_all]
      exact (circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le ctx.targetLayer le_rfl).trans
        ctx.hValSum
    have hLbase : ctx.targetLayer ≤ ctx.ValMax ∧ cL ≤ ctx.ValMax ∧ sL ≤ ctx.ValMax ∧
        nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax :=
      ⟨hlVal, hcLVal, hsLVal, hnC, hnS, hg, hcI⟩
    have hsz5 := ctx.state_len_le (lay := (5, ctx.targetLayer, cL, sL, nC, nS, g, cI))
      ⟨h5, hLbase⟩ hS hC hD hSub
    have hact5 : (circuitDCQM B).action
        (ctx.params, (5, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) =
        .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    by_cases hHit : ctx.evalMode ≠ 0 ∧ tLG = ctx.targetLayer
    · obtain ⟨hTG, htLGeq, _⟩ := htgSpec hHit.1
      set tg : Fin ctx.N := ⟨ctx.targetGate, hTG⟩
      have htgLay : ctx.C.layer tg = ctx.targetLayer := htLGeq.symm.trans hHit.2
      have hnxt5 : (circuitDCQM B).next
          ((ctx.params, (5, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
            sI, sG, sO, sW), none) =
          (ctx.params, (13, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc,
            (ctx.targetGate, 0, 0, 0, 0, 6, false), dfs, sI, sG, sO, sW) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, hHit.1, hHit.2, hscT]
      have hqWVal : (if ctx.C.Eval tg then minTreeWeight ctx.C ctx.w tg else 0) ≤ ctx.ValMax := by
        split_ifs with hev
        · obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight ctx.C ctx.w hev
          have hle := proofTree_weight_le_nodeBudget ctx.hnorm ctx.hw_le t
          rw [htgLay, ht] at hle; exact hle.trans ctx.treeWMax_le
        · exact Nat.zero_le _
      have hCont6 : ∀ (subR' : ℕ) (dfs' : CDCDfs) (sI' : SInit) (sG' : SGate)
          (sO' : SOr) (sW' : SWeight),
          subR' ≤ 31 → CDCDfsBound ctx.ValMax dfs' →
          CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
            sI' sG' sO' sW' →
          let sc6 : CDCScan := (sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2.1,
            sc.2.2.2.2.2.1, sc.2.2.2.2.2.2.1, subR')
          let qH : Bool := decide (ctx.C.Eval tg)
          let qW : ℕ := if ctx.C.Eval tg then minTreeWeight ctx.C ctx.w tg else 0
          (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true 3
            (ctx.params, (6, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') [] ∧
          (circuitDCQM B).acceptCount input 3
            (ctx.params, (6, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') [] =
            targetAns := by
        intro subR' dfs' sI' sG' sO' sW' hsubR' hD' hSub' sc6 qH qW
        have hS6 : CDCScanBound ctx.ValMax sc6 :=
          ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hsubR'.trans h31⟩
        have hC6 : CDCChkBound ctx.ValMax (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH) :=
          ⟨ctx.hValTG, ctx.hValN, hcLVal, hsLVal, hqWVal, h6⟩
        have hsz6 := ctx.state_len_le (lay := (6, ctx.targetLayer, cL, sL, nC, nS, g, cI))
          ⟨h6, hLbase⟩ hS6 hC6 hD' hSub'
        have hact6 : (circuitDCQM B).action
            (ctx.params, (6, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') = .nop := by
          simp [circuitDCQM_action, CDCCtx.params_eq]
        set sc7 : CDCScan := (sc6.1, sc6.2.1, sc6.2.2.1, sc6.2.2.2.1, qH, qW, sc6.2.2.2.2.2.2.1,
          subR')
        have hS7 : CDCScanBound ctx.ValMax sc7 :=
          ⟨hS.1, hS.2.1, hqWVal, hS.2.2.2.1, hsubR'.trans h31⟩
        have hnxt6 : (circuitDCQM B).next
            ((ctx.params, (6, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW'), none) =
            (ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc7,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') := by
          simp [circuitDCQM_next, CDCCtx.params_eq, sc6, sc7]
        obtain ⟨hB7, hA7⟩ := phase7_done_spec ctx hiso htgSpec (fun _ _ => ⟨rfl, rfl⟩)
          hLbase rfl rfl hS7 hC6 hD' hSub'
        refine ⟨.nop hsz6 hact6 (by rw [hnxt6]; exact hB7), ?_⟩
        rw [acceptCount_nop _ _ _ hact6, hnxt6, hA7]
      obtain ⟨hB13, hA13⟩ := checkLayer_spec ctx le_rfl hiso (by omega) htgLay hLbase hS hsubR hD
        hSub (contFuel := 3) targetAns hCont6
      have hB5 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true
          (ctx.N * chkStepUnit ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + 3 + 1)
          (ctx.params, (5, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
            sI, sG, sO, sW) [] :=
        .nop hsz5 hact5 (by rw [hnxt5]; exact hB13)
      have hle : ctx.N * chkStepUnit ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight +
          2 + 3 + 1 ≤ (0 + 1) * loopU + 4 := by
        dsimp only [loopU]; rw [layerLoopStepUnit_eq]; omega
      refine ⟨hB5.mono_fuel hle, (hB5.acceptCount_eq_of_le hle).trans ?_⟩
      rw [acceptCount_nop _ _ _ hact5, hnxt5, hA13]
    · have hnxt5 : (circuitDCQM B).next
          ((ctx.params, (5, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
            sI, sG, sO, sW), none) =
          (ctx.params, (7, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
            sI, sG, sO, sW) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, hscT, hHit]
      have heInvDone : ctx.evalMode ≠ 0 → ∀ (hTG : ctx.targetGate < ctx.N),
          sc.2.2.2.2.1 = decide (ctx.C.Eval ⟨ctx.targetGate, hTG⟩) ∧
          sc.2.2.2.2.2.1 = if ctx.C.Eval ⟨ctx.targetGate, hTG⟩ then
            minTreeWeight ctx.C ctx.w ⟨ctx.targetGate, hTG⟩ else 0 := by
        intro hne hTG
        obtain ⟨_, _, htLe⟩ := htgSpec hne
        have htNe : tLG ≠ ctx.targetLayer := fun heq => hHit ⟨hne, heq⟩
        exact heInv hne hTG (by omega)
      obtain ⟨hB7, hA7⟩ := phase7_done_spec ctx hiso htgSpec heInvDone hLbase rfl rfl hS hC hD hSub
      have hB5 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true 3
          (ctx.params, (5, ctx.targetLayer, cL, sL, nC, nS, g, cI), sc, chk, dfs,
            sI, sG, sO, sW) [] :=
        .nop hsz5 hact5 (by rw [hnxt5]; exact hB7)
      have hle : 3 ≤ (0 + 1) * loopU + 4 := by omega
      refine ⟨hB5.mono_fuel hle, (hB5.acceptCount_eq_of_le hle).trans ?_⟩
      rw [acceptCount_nop _ _ _ hact5, hnxt5, hA7]
  | succ rem ih =>
    intro l nC nS g cI sc chk dfs sI sG sO sW hl hiso hscT heInv hnC hnS hg hcI hS hsubR hC hD
      hSub
    have hlLt : l < ctx.targetLayer := by omega
    set cL := circuitLayerCount ctx.C l
    set sL := circuitLayerWeightSum ctx.C ctx.w l
    set nextFuel : ℕ := (rem + 1) * loopU + 4
    set nlUnit := nextLayerStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
    have hlVal : l ≤ ctx.ValMax := (hlLt.le.trans ctx.htargetLayer_le).trans ctx.hValLay
    have hcLVal : cL ≤ ctx.ValMax := by
      dsimp only [cL]; rw [← circuitLayerCountPrefix_all]
      exact (circuitLayerCountPrefix_le _ _ le_rfl).trans ctx.hValN
    have hsLVal : sL ≤ ctx.ValMax := by
      dsimp only [sL]; rw [← circuitLayerWeightSumPrefix_all]
      exact ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le l le_rfl).trans
        (Nat.mul_le_mul_left ctx.N (Nat.mul_le_mul_right ctx.Wmax
          (nodeBudget_mono hlLt.le)))).trans ctx.hValSum
    have hLbase : l ≤ ctx.ValMax ∧ cL ≤ ctx.ValMax ∧ sL ≤ ctx.ValMax ∧
        nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax :=
      ⟨hlVal, hcLVal, hsLVal, hnC, hnS, hg, hcI⟩
    have hPhase7 : ∀ (sc7 : CDCScan) (chk7 : CDCChk) (dfs7 : CDCDfs)
        (sI7 : SInit) (sG7 : SGate) (sO7 : SOr) (sW7 : SWeight),
        sc7.2.2.2.2.2.2.1 = tLG →
        (ctx.evalMode ≠ 0 → ∀ (hTG : ctx.targetGate < ctx.N), tLG < l + 1 →
          sc7.2.2.2.2.1 = decide (ctx.C.Eval ⟨ctx.targetGate, hTG⟩) ∧
          sc7.2.2.2.2.2.1 = if ctx.C.Eval ⟨ctx.targetGate, hTG⟩ then
            minTreeWeight ctx.C ctx.w ⟨ctx.targetGate, hTG⟩ else 0) →
        CDCScanBound ctx.ValMax sc7 → sc7.2.2.2.2.2.2.2 ≤ 31 →
        CDCChkBound ctx.ValMax chk7 → CDCDfsBound ctx.ValMax dfs7 →
        CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
          sI7 sG7 sO7 sW7 →
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true (ctx.N * nlUnit + 2 + nextFuel + 1)
          (ctx.params, (7, l, cL, sL, nC, nS, g, cI), sc7, chk7, dfs7, sI7, sG7, sO7, sW7) [] ∧
        (circuitDCQM B).acceptCount input (ctx.N * nlUnit + 2 + nextFuel + 1)
          (ctx.params, (7, l, cL, sL, nC, nS, g, cI), sc7, chk7, dfs7, sI7, sG7, sO7, sW7) [] =
          targetAns := by
      intro sc7 chk7 dfs7 sI7 sG7 sO7 sW7 hsc7T heInv7 hS7 hsubR7 hC7 hD7 hSub7
      have hsz7 := ctx.state_len_le (lay := (7, l, cL, sL, nC, nS, g, cI))
        ⟨h7, hLbase⟩ hS7 hC7 hD7 hSub7
      have hact7 : (circuitDCQM B).action
          (ctx.params, (7, l, cL, sL, nC, nS, g, cI), sc7, chk7, dfs7, sI7, sG7, sO7, sW7) =
          .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
      have hnxt7 : (circuitDCQM B).next
          ((ctx.params, (7, l, cL, sL, nC, nS, g, cI), sc7, chk7, dfs7, sI7, sG7, sO7, sW7),
            none) =
          (ctx.params, (8, l, cL, sL, 0, 0, 0, 0), sc7, chk7, dfs7, sI7, sG7, sO7, sW7) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, hlLt]
      have hContNL : (∀ x : Fin ctx.N, ctx.C.layer x = l + 1 → ctx.C.kind x = .or → ctx.C.Eval x →
            (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) →
          ∀ (sc' : CDCScan) (chk' : CDCChk) (dfs' : CDCDfs)
            (sI' : SInit) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
          sc'.2.2.2.2.1 = sc7.2.2.2.2.1 → sc'.2.2.2.2.2.1 = sc7.2.2.2.2.2.1 →
          sc'.2.2.2.2.2.2.1 = tLG →
          CDCScanBound ctx.ValMax sc' → sc'.2.2.2.2.2.2.2 ≤ 31 →
          CDCChkBound ctx.ValMax chk' → CDCDfsBound ctx.ValMax dfs' →
          CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
            sI' sG' sO' sW' →
          (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true nextFuel
            (ctx.params, (5, l + 1, circuitLayerCount ctx.C (l + 1),
              circuitLayerWeightSum ctx.C ctx.w (l + 1), 0, 0, 0, 0),
              sc', chk', dfs', sI', sG', sO', sW') [] ∧
          (circuitDCQM B).acceptCount input nextFuel
            (ctx.params, (5, l + 1, circuitLayerCount ctx.C (l + 1),
              circuitLayerWeightSum ctx.C ctx.w (l + 1), 0, 0, 0, 0),
              sc', chk', dfs', sI', sG', sO', sW') [] = targetAns := by
        intro hnoTie sc' chk' dfs' sI' sG' sO' sW' he1 he2 he3 hS' hsr' hC' hD' hSub'
        have hiso1 : IsMinIsolatingLe ctx.C ctx.w (l + 1) :=
          (isMinIsolatingLe_succ_iff_no_tie ctx.hnorm hiso).mpr hnoTie
        exact ih (l := l + 1) (by omega) hiso1 he3
          (fun hne hTG hlt => by rw [he1, he2]; exact heInv7 hne hTG hlt)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hS' hsr' hC' hD' hSub'
      obtain ⟨hB8, hA8⟩ := nextLayer_spec ctx hlLt hiso hS7.2.2.1 htLGVal (contFuel := nextFuel)
        targetAns hContNL ctx.N (gIdx := 0) (cI := 0) (zero_add _)
        (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _) rfl rfl hsc7T hS7 hsubR7
        hC7 hD7 hSub7
      simp only [circuitLayerCountPrefix_zero, circuitLayerWeightSumPrefix_zero] at hB8 hA8
      refine ⟨.nop hsz7 hact7 (by rw [hnxt7]; exact hB8), ?_⟩
      rw [acceptCount_nop _ _ _ hact7, hnxt7, hA8]
      by_cases hnoTie : ∀ x : Fin ctx.N, 0 ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
          ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false
      · simp only [eq_true hnoTie, ↓reduceIte]
      · simp only [eq_false hnoTie, ↓reduceIte]
        have hnotIso1 : ¬ IsMinIsolatingLe ctx.C ctx.w (l + 1) := fun h =>
          hnoTie fun x _ => (isMinIsolatingLe_succ_iff_no_tie ctx.hnorm hiso).mp h x
        have hnotPred : ¬ cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate
            ctx.targetW := fun h => hnotIso1 (isMinIsolatingLe_mono_down hlLt h.1)
        dsimp only [targetAns]; simp only [hnotPred, ↓reduceIte]
    have hsz5 := ctx.state_len_le (lay := (5, l, cL, sL, nC, nS, g, cI))
      ⟨h5, hLbase⟩ hS hC hD hSub
    have hact5 : (circuitDCQM B).action
        (ctx.params, (5, l, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params_eq]
    have hnlLe : nlUnit ≤ nextLayerStepUnit ctx.N ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr
        ctx.tWeight := nextLayerStepUnit_mono hlLt.le
    have hchkLe : chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight ≤
        chkStepUnit ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight :=
      chkStepUnit_mono hlLt.le
    by_cases hHit : ctx.evalMode ≠ 0 ∧ tLG = l
    · obtain ⟨hTG, htLGeq, _⟩ := htgSpec hHit.1
      set tg : Fin ctx.N := ⟨ctx.targetGate, hTG⟩
      have htgLay : ctx.C.layer tg = l := htLGeq.symm.trans hHit.2
      have hnxt5 : (circuitDCQM B).next
          ((ctx.params, (5, l, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW), none) =
          (ctx.params, (13, l, cL, sL, nC, nS, g, cI), sc,
            (ctx.targetGate, 0, 0, 0, 0, 6, false), dfs, sI, sG, sO, sW) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, hHit.1, hHit.2, hscT]
      have hqWVal : (if ctx.C.Eval tg then minTreeWeight ctx.C ctx.w tg else 0) ≤ ctx.ValMax := by
        split_ifs with hev
        · obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight ctx.C ctx.w hev
          have hle := proofTree_weight_le_nodeBudget ctx.hnorm ctx.hw_le t
          rw [htgLay, ht] at hle
          exact (hle.trans (Nat.mul_le_mul_right ctx.Wmax
            (nodeBudget_mono hlLt.le))).trans ctx.treeWMax_le
        · exact Nat.zero_le _
      have hCont6 : ∀ (subR' : ℕ) (dfs' : CDCDfs) (sI' : SInit) (sG' : SGate)
          (sO' : SOr) (sW' : SWeight),
          subR' ≤ 31 → CDCDfsBound ctx.ValMax dfs' →
          CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
            sI' sG' sO' sW' →
          let sc6 : CDCScan := (sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2.1,
            sc.2.2.2.2.2.1, sc.2.2.2.2.2.2.1, subR')
          let qH : Bool := decide (ctx.C.Eval tg)
          let qW : ℕ := if ctx.C.Eval tg then minTreeWeight ctx.C ctx.w tg else 0
          (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (ctx.N * nlUnit + 2 + nextFuel + 2)
            (ctx.params, (6, l, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') [] ∧
          (circuitDCQM B).acceptCount input (ctx.N * nlUnit + 2 + nextFuel + 2)
            (ctx.params, (6, l, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') [] =
            targetAns := by
        intro subR' dfs' sI' sG' sO' sW' hsubR' hD' hSub' sc6 qH qW
        have hS6 : CDCScanBound ctx.ValMax sc6 :=
          ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, hsubR'.trans h31⟩
        have hC6 : CDCChkBound ctx.ValMax (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH) :=
          ⟨ctx.hValTG, ctx.hValN, hcLVal, hsLVal, hqWVal, h6⟩
        have hsz6 := ctx.state_len_le (lay := (6, l, cL, sL, nC, nS, g, cI))
          ⟨h6, hLbase⟩ hS6 hC6 hD' hSub'
        have hact6 : (circuitDCQM B).action
            (ctx.params, (6, l, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') = .nop := by
          simp [circuitDCQM_action, CDCCtx.params_eq]
        set sc7 : CDCScan := (sc6.1, sc6.2.1, sc6.2.2.1, sc6.2.2.2.1, qH, qW, sc6.2.2.2.2.2.2.1,
          subR')
        have hS7 : CDCScanBound ctx.ValMax sc7 :=
          ⟨hS.1, hS.2.1, hqWVal, hS.2.2.2.1, hsubR'.trans h31⟩
        have hnxt6 : (circuitDCQM B).next
            ((ctx.params, (6, l, cL, sL, nC, nS, g, cI), sc6,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW'), none) =
            (ctx.params, (7, l, cL, sL, nC, nS, g, cI), sc7,
              (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH), dfs', sI', sG', sO', sW') := by
          simp [circuitDCQM_next, CDCCtx.params_eq, sc6, sc7]
        obtain ⟨hB7, hA7⟩ := hPhase7 sc7 (ctx.targetGate, ctx.N, cL, sL, qW, 6, qH) dfs'
          sI' sG' sO' sW' hscT (fun _ _ _ => ⟨rfl, rfl⟩) hS7 hsubR' hC6 hD' hSub'
        refine ⟨.nop hsz6 hact6 (by rw [hnxt6]; exact hB7), ?_⟩
        rw [acceptCount_nop _ _ _ hact6, hnxt6, hA7]
      obtain ⟨hB13, hA13⟩ := checkLayer_spec ctx hlLt.le hiso (by omega) htgLay hLbase hS hsubR hD
        hSub (contFuel := ctx.N * nlUnit + 2 + nextFuel + 2) targetAns hCont6
      have hB5 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true
          (ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 +
            (ctx.N * nlUnit + 2 + nextFuel + 2) + 1)
          (ctx.params, (5, l, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) [] :=
        .nop hsz5 hact5 (by rw [hnxt5]; exact hB13)
      have hle : ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 +
          (ctx.N * nlUnit + 2 + nextFuel + 2) + 1 ≤ (rem + 1 + 1) * loopU + 4 := by
        have hstep : (rem + 1 + 1) * loopU = (rem + 1) * loopU + loopU := by
          rw [Nat.add_mul, one_mul]
        rw [hstep]
        dsimp only [nextFuel, loopU]; rw [layerLoopStepUnit_eq]
        have hm1 := Nat.mul_le_mul_left ctx.N hnlLe
        have hm2 := Nat.mul_le_mul_left ctx.N hchkLe
        dsimp only [nlUnit] at hm1 ⊢
        omega
      refine ⟨hB5.mono_fuel hle, (hB5.acceptCount_eq_of_le hle).trans ?_⟩
      rw [acceptCount_nop _ _ _ hact5, hnxt5, hA13]
    · have hnxt5 : (circuitDCQM B).next
          ((ctx.params, (5, l, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW), none) =
          (ctx.params, (7, l, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, hscT, hHit]
      have heInv7 : ctx.evalMode ≠ 0 → ∀ (hTG : ctx.targetGate < ctx.N), tLG < l + 1 →
          sc.2.2.2.2.1 = decide (ctx.C.Eval ⟨ctx.targetGate, hTG⟩) ∧
          sc.2.2.2.2.2.1 = if ctx.C.Eval ⟨ctx.targetGate, hTG⟩ then
            minTreeWeight ctx.C ctx.w ⟨ctx.targetGate, hTG⟩ else 0 := by
        intro hne hTG hlt
        have htNe : tLG ≠ l := fun heq => hHit ⟨hne, heq⟩
        exact heInv hne hTG (by omega)
      obtain ⟨hB7, hA7⟩ := hPhase7 sc chk dfs sI sG sO sW hscT heInv7 hS hsubR hC hD hSub
      have hB5 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true (ctx.N * nlUnit + 2 + nextFuel + 2)
          (ctx.params, (5, l, cL, sL, nC, nS, g, cI), sc, chk, dfs, sI, sG, sO, sW) [] :=
        .nop hsz5 hact5 (by rw [hnxt5]; exact hB7)
      have hle : ctx.N * nlUnit + 2 + nextFuel + 2 ≤ (rem + 1 + 1) * loopU + 4 := by
        have hstep : (rem + 1 + 1) * loopU = (rem + 1) * loopU + loopU := by
          rw [Nat.add_mul, one_mul]
        rw [hstep]
        dsimp only [nextFuel, loopU]; rw [layerLoopStepUnit_eq]
        have hm1 := Nat.mul_le_mul_left ctx.N hnlLe
        dsimp only [nlUnit] at hm1 ⊢
        omega
      refine ⟨hB5.mono_fuel hle, (hB5.acceptCount_eq_of_le hle).trans ?_⟩
      rw [acceptCount_nop _ _ _ hact5, hnxt5, hA7]

/-- Base-layer tally loop (`phase = 2, 3, 4`): scans `g = 0, …, N - 1`, counts `true` leaves at
layer `0` and sums their weights, then hands off to `phase = 5` at layer `0`. -/
theorem baseLayer0_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {tLG : ℕ} (htLGVal : tLG ≤ ctx.ValMax)
    {contFuel : ℕ} (K : ℕ)
    (hCont : ∀ (subR : ℕ) (dfs' : CDCDfs) (sI' : SInit) (sG' : SGate)
        (sO' : SOr) (sW' : SWeight),
      subR ≤ 31 → CDCDfsBound ctx.ValMax dfs' →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI' sG' sO' sW' →
      let sc' : CDCScan := (false, 0, false, 0, false, 0, tLG, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (5, 0, circuitLayerCount ctx.C 0, circuitLayerWeightSum ctx.C ctx.w 0,
          0, 0, ctx.N, 0), sc', (0, 0, 0, 0, 0, 0, false), dfs', sI', sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (5, 0, circuitLayerCount ctx.C 0, circuitLayerWeightSum ctx.C ctx.w 0,
          0, 0, ctx.N, 0), sc', (0, 0, 0, 0, 0, 0, false), dfs', sI', sG', sO', sW') [] = K)
    (rem : ℕ) :
    ∀ {gIdx subR : ℕ} {dfs : CDCDfs} {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight},
      gIdx + rem = ctx.N → subR ≤ 31 → CDCDfsBound ctx.ValMax dfs →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG sO sW →
      let sc : CDCScan := (false, 0, false, 0, false, 0, tLG, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true (rem * (ctx.tGate + ctx.tWeight + 10) + 2 + contFuel)
        (ctx.params, (2, 0, circuitLayerCountPrefix ctx.C 0 gIdx,
          circuitLayerWeightSumPrefix ctx.C ctx.w 0 gIdx, 0, 0, gIdx, 0),
          sc, (0, 0, 0, 0, 0, 0, false), dfs, sI, sG, sO, sW) [] ∧
      (circuitDCQM B).acceptCount input (rem * (ctx.tGate + ctx.tWeight + 10) + 2 + contFuel)
        (ctx.params, (2, 0, circuitLayerCountPrefix ctx.C 0 gIdx,
          circuitLayerWeightSumPrefix ctx.C ctx.w 0 gIdx, 0, 0, gIdx, 0),
          sc, (0, 0, 0, 0, 0, 0, false), dfs, sI, sG, sO, sW) [] = K := by
  classical
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h20 : 20 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h18 : 18 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h4 : 4 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h3 : 3 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h2 : 2 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have hC0 : CDCChkBound ctx.ValMax (0, 0, 0, 0, 0, 0, false) :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  induction rem with
  | zero =>
    intro gIdx subR dfs sI sG sO sW hg hsubR hD hSub sc
    have hgN : gIdx = ctx.N := by omega
    subst hgN
    have hcVal : circuitLayerCountPrefix ctx.C 0 ctx.N ≤ ctx.ValMax :=
      (circuitLayerCountPrefix_le _ _ le_rfl).trans ctx.hValN
    have hsVal : circuitLayerWeightSumPrefix ctx.C ctx.w 0 ctx.N ≤ ctx.ValMax :=
      ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le 0 le_rfl).trans
        (Nat.mul_le_mul_left ctx.N (Nat.mul_le_mul_right ctx.Wmax
          (nodeBudget_mono (Nat.zero_le _))))).trans ctx.hValSum
    have hS : CDCScanBound ctx.ValMax sc :=
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, htLGVal, hsubR.trans h31⟩
    have hsz2 := ctx.state_len_le
      (lay := (2, 0, circuitLayerCountPrefix ctx.C 0 ctx.N,
        circuitLayerWeightSumPrefix ctx.C ctx.w 0 ctx.N, 0, 0, ctx.N, 0))
      ⟨h2, Nat.zero_le _, hcVal, hsVal, Nat.zero_le _, Nat.zero_le _, ctx.hValN, Nat.zero_le _⟩
      hS hC0 hD hSub
    have hact2 : (circuitDCQM B).action
        (ctx.params, (2, 0, circuitLayerCountPrefix ctx.C 0 ctx.N,
          circuitLayerWeightSumPrefix ctx.C ctx.w 0 ctx.N, 0, 0, ctx.N, 0),
          sc, (0, 0, 0, 0, 0, 0, false), dfs, sI, sG, sO, sW) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params_eq]
    have hnxt2 : (circuitDCQM B).next
        ((ctx.params, (2, 0, circuitLayerCountPrefix ctx.C 0 ctx.N,
          circuitLayerWeightSumPrefix ctx.C ctx.w 0 ctx.N, 0, 0, ctx.N, 0),
          sc, (0, 0, 0, 0, 0, 0, false), dfs, sI, sG, sO, sW), none) =
        (ctx.params, (5, 0, circuitLayerCount ctx.C 0, circuitLayerWeightSum ctx.C ctx.w 0,
          0, 0, ctx.N, 0), sc, (0, 0, 0, 0, 0, 0, false), dfs, sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, circuitLayerCountPrefix_all,
        circuitLayerWeightSumPrefix_all]
    obtain ⟨hBc, hAc⟩ := hCont subR dfs sI sG sO sW hsubR hD hSub
    simp only [zero_mul, zero_add]
    rw [show 2 + contFuel = (contFuel + 1) + 1 by omega]
    refine ⟨.nop hsz2 hact2 (by rw [hnxt2]; exact hBc.mono_fuel (by omega)), ?_⟩
    rw [acceptCount_nop _ _ _ hact2, hnxt2]
    exact (hBc.acceptCount_eq_of_le (by omega)).trans hAc
  | succ rem ih =>
    intro gIdx subR dfs sI sG sO sW hg hsubR hD hSub sc
    have hgLt : gIdx < ctx.N := by omega
    set gv : Fin ctx.N := ⟨gIdx, hgLt⟩
    set c0 := circuitLayerCountPrefix ctx.C 0 gIdx
    set s0 := circuitLayerWeightSumPrefix ctx.C ctx.w 0 gIdx
    set remFuel := rem * (ctx.tGate + ctx.tWeight + 10) + 2 + contFuel
    have hcVal : c0 ≤ ctx.ValMax :=
      ((circuitLayerCountPrefix_le _ _ hgLt.le).trans hgLt.le).trans ctx.hValN
    have hsVal : s0 ≤ ctx.ValMax :=
      ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le 0 hgLt.le).trans
        (Nat.mul_le_mul hgLt.le (Nat.mul_le_mul_right ctx.Wmax
          (nodeBudget_mono (Nat.zero_le _))))).trans ctx.hValSum
    have hLbase : 0 ≤ ctx.ValMax ∧ c0 ≤ ctx.ValMax ∧ s0 ≤ ctx.ValMax ∧
        0 ≤ ctx.ValMax ∧ 0 ≤ ctx.ValMax ∧ gIdx ≤ ctx.ValMax ∧ 0 ≤ ctx.ValMax :=
      ⟨Nat.zero_le _, hcVal, hsVal, Nat.zero_le _, Nat.zero_le _, hgLt.le.trans ctx.hValN,
        Nat.zero_le _⟩
    have hS : CDCScanBound ctx.ValMax sc :=
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, htLGVal, hsubR.trans h31⟩
    set sc3 : CDCScan := (false, 0, false, 0, false, 0, tLG, 3)
    have hS3 : CDCScanBound ctx.ValMax sc3 :=
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, htLGVal, h3⟩
    have hsz2 := ctx.state_len_le (lay := (2, 0, c0, s0, 0, 0, gIdx, 0))
      ⟨h2, hLbase⟩ hS hC0 hD hSub
    have hact2 : (circuitDCQM B).action
        (ctx.params, (2, 0, c0, s0, 0, 0, gIdx, 0), sc, (0, 0, 0, 0, 0, 0, false),
          dfs, sI, sG, sO, sW) = .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    have hnxt2 : (circuitDCQM B).next
        ((ctx.params, (2, 0, c0, s0, 0, 0, gIdx, 0), sc, (0, 0, 0, 0, 0, 0, false),
          dfs, sI, sG, sO, sW), none) =
        (ctx.params, (18, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
          dfs, sI, B.startGate (ctx.env, gIdx), sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, hgLt, sc, sc3]
    obtain ⟨sG1, hrunG, hansG⟩ := ctx.hGate gv
    obtain ⟨hdG, hlenG⟩ := CDCCtx.detSubRun_end_len hrunG
    rcases hgt : gateKindTuple ctx.C gv with ⟨glv, gtv, gc1v, gc2v⟩
    obtain ⟨hglv, hgtv, hgc1v, hgc2v⟩ := gateKindTuple_bounds ctx.C gv hgt
    rw [hgt] at hansG
    set dfs3 : CDCDfs := (dfs.1, (glv, gtv, gc1v, gc2v, dfs.2.2.2.2.2))
    have hglvVal : glv ≤ ctx.ValMax := by rw [hglv]; exact (ctx.hlayer_le gv).trans ctx.hValLay
    have hD3 : CDCDfsBound ctx.ValMax dfs3 :=
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hglvVal,
        hgtv.trans (by have := ctx.hVal32; omega), hgc1v.le.trans ctx.hValN,
        hgc2v.le.trans ctx.hValN, hD.2.2.2.2.2.2.2.2⟩
    have hnxt18 : (circuitDCQM B).next
        ((ctx.params, (18, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
          dfs, sI, sG1, sO, sW), none) =
        (ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
          dfs3, sI, sG1, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, hdG, hansG, sc3, dfs3]
    have hsz3 := ctx.state_len_le (lay := (3, 0, c0, s0, 0, 0, gIdx, 0))
      ⟨h3, hLbase⟩ hS3 hC0 hD3 ⟨hSub.1, hlenG, hSub.2.2⟩
    have hact3 : (circuitDCQM B).action
        (ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
          dfs3, sI, sG1, sO, sW) = .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    have hLeafTrueIff : (glv = 0 ∧ gtv = 1) ↔ (ctx.C.layer gv = 0 ∧ ctx.C.Eval gv) := by
      constructor
      · rintro ⟨h0, h1⟩
        have hlay0 : ctx.C.layer gv = 0 := hglv.symm.trans h0
        obtain ⟨b, hb⟩ := ctx.hnorm.leaf_of_layer_zero hlay0
        cases b
        · rw [gateKindTuple_eq] at hgt; rw [hb] at hgt
          injection hgt with _ h2'; injection h2' with h2'' _; omega
        · exact ⟨hlay0, (ctx.C.eval_leaf hb).mpr rfl⟩
      · rintro ⟨hlay0, hev⟩
        obtain ⟨b, hb⟩ := ctx.hnorm.leaf_of_layer_zero hlay0
        have hbT : b = true := (ctx.C.eval_leaf hb).mp hev
        subst hbT
        rw [gateKindTuple_eq] at hgt; rw [hb, hlay0] at hgt
        injection hgt with h1 h2'; injection h2' with h2'' _
        exact ⟨h1.symm, h2''.symm⟩
    have h3spec :
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true (ctx.tWeight + 4 + remFuel)
          (ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
            dfs3, sI, sG1, sO, sW) [] ∧
        (circuitDCQM B).acceptCount input (ctx.tWeight + 4 + remFuel)
          (ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
            dfs3, sI, sG1, sO, sW) [] = K := by
      by_cases hlt0 : glv = 0 ∧ gtv = 1
      · obtain ⟨hlay0, hev⟩ := hLeafTrueIff.mp hlt0
        obtain ⟨b, hb⟩ := ctx.hnorm.leaf_of_layer_zero hlay0
        have hbT : b = true := (ctx.C.eval_leaf hb).mp hev
        subst hbT
        have hmw : minTreeWeight ctx.C ctx.w gv = ctx.w gv := minTreeWeight_leaf ctx.C ctx.w hb
        set sc4 : CDCScan := (false, 0, false, 0, false, 0, tLG, 4)
        have hS4 : CDCScanBound ctx.ValMax sc4 :=
          ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, htLGVal, h4⟩
        have hnxt3 : (circuitDCQM B).next
            ((ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
              dfs3, sI, sG1, sO, sW), none) =
            (ctx.params, (20, 0, c0, s0, 0, 0, gIdx, 0), sc4, (0, 0, 0, 0, 0, 0, false),
              dfs3, sI, sG1, sO, B.startWeight (ctx.env, gIdx)) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, dfs3, hlt0.1, hlt0.2, sc3, sc4]
        obtain ⟨sW1, hrunW, hansW⟩ := ctx.hWeight gv
        obtain ⟨hdW, hlenW⟩ := CDCCtx.detSubRun_end_len hrunW
        set dfs4 : CDCDfs := (dfs.1, (glv, gtv, gc1v, gc2v, ctx.w gv))
        have hD4 : CDCDfsBound ctx.ValMax dfs4 :=
          ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD3.2.2.2.2.1, hD3.2.2.2.2.2.1,
            hD3.2.2.2.2.2.2.1, hD3.2.2.2.2.2.2.2.1, (ctx.hw_le gv).trans ctx.hValW⟩
        have hnxt20 : (circuitDCQM B).next
            ((ctx.params, (20, 0, c0, s0, 0, 0, gIdx, 0), sc4, (0, 0, 0, 0, 0, 0, false),
              dfs3, sI, sG1, sO, sW1), none) =
            (ctx.params, (4, 0, c0, s0, 0, 0, gIdx, 0), sc4, (0, 0, 0, 0, 0, 0, false),
              dfs4, sI, sG1, sO, sW1) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, hdW, hansW, sc4, dfs3, dfs4]
        have hsz4 := ctx.state_len_le (lay := (4, 0, c0, s0, 0, 0, gIdx, 0))
          ⟨h4, hLbase⟩ hS4 hC0 hD4 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
        have hact4 : (circuitDCQM B).action
            (ctx.params, (4, 0, c0, s0, 0, 0, gIdx, 0), sc4, (0, 0, 0, 0, 0, 0, false),
              dfs4, sI, sG1, sO, sW1) = .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
        have hlay0' : ctx.C.layer ⟨gIdx, hgLt⟩ = 0 := hlay0
        have hev' : ctx.C.Eval ⟨gIdx, hgLt⟩ := hev
        have hmw' : minTreeWeight ctx.C ctx.w ⟨gIdx, hgLt⟩ = ctx.w gv := hmw
        have hc0' : c0 + 1 = circuitLayerCountPrefix ctx.C 0 (gIdx + 1) := by
          dsimp only [c0]; rw [circuitLayerCountPrefix_succ ctx.C 0 hgLt]; simp [hlay0', hev']
        have hs0' : s0 + ctx.w gv = circuitLayerWeightSumPrefix ctx.C ctx.w 0 (gIdx + 1) := by
          dsimp only [s0]; rw [circuitLayerWeightSumPrefix_succ ctx.C ctx.w 0 hgLt]
          simp [hlay0', hev', hmw']
        have hnxt4 : (circuitDCQM B).next
            ((ctx.params, (4, 0, c0, s0, 0, 0, gIdx, 0), sc4, (0, 0, 0, 0, 0, 0, false),
              dfs4, sI, sG1, sO, sW1), none) =
            (ctx.params, (2, 0, circuitLayerCountPrefix ctx.C 0 (gIdx + 1),
              circuitLayerWeightSumPrefix ctx.C ctx.w 0 (gIdx + 1), 0, 0, gIdx + 1, 0),
              sc4, (0, 0, 0, 0, 0, 0, false), dfs4, sI, sG1, sO, sW1) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, dfs4, hc0', hs0']
        obtain ⟨hBn, hAn⟩ := ih (gIdx := gIdx + 1) (subR := 4) (by omega) (by omega) hD4
          ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
        have hB4 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (remFuel + 1)
            (ctx.params, (4, 0, c0, s0, 0, 0, gIdx, 0), sc4, (0, 0, 0, 0, 0, 0, false),
              dfs4, sI, sG1, sO, sW1) [] := .nop hsz4 hact4 (by rw [hnxt4]; exact hBn)
        obtain ⟨hB20, hA20⟩ := circuitWeightSub_run B hrunW
          (fun sw hsw => ctx.state_len_le (lay := (20, 0, c0, s0, 0, 0, gIdx, 0))
            ⟨h20, hLbase⟩ hS4 hC0 hD3 ⟨hSub.1, hlenG, hSub.2.2.1, hsw⟩)
          (by rw [hnxt20]; exact hB4)
        have hB3 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (ctx.tWeight + 1 + (remFuel + 1) + 1)
            (ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
              dfs3, sI, sG1, sO, sW) [] := .nop hsz3 hact3 (by rw [hnxt3]; exact hB20)
        have hle : ctx.tWeight + 1 + (remFuel + 1) + 1 ≤ ctx.tWeight + 4 + remFuel := by omega
        refine ⟨hB3.mono_fuel hle, (hB3.acceptCount_eq_of_le hle).trans ?_⟩
        rw [acceptCount_nop _ _ _ hact3, hnxt3, hA20, hnxt20, acceptCount_nop _ _ _ hact4,
          hnxt4, hAn]
      · have hnotEv : ¬ (ctx.C.layer ⟨gIdx, hgLt⟩ = 0 ∧ ctx.C.Eval ⟨gIdx, hgLt⟩) := fun h =>
          hlt0 (hLeafTrueIff.mpr h)
        have hc0' : c0 = circuitLayerCountPrefix ctx.C 0 (gIdx + 1) := by
          dsimp only [c0]; rw [circuitLayerCountPrefix_succ ctx.C 0 hgLt]; simp [hnotEv]
        have hs0' : s0 = circuitLayerWeightSumPrefix ctx.C ctx.w 0 (gIdx + 1) := by
          dsimp only [s0]; rw [circuitLayerWeightSumPrefix_succ ctx.C ctx.w 0 hgLt]; simp [hnotEv]
        have hnxt3 : (circuitDCQM B).next
            ((ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
              dfs3, sI, sG1, sO, sW), none) =
            (ctx.params, (2, 0, circuitLayerCountPrefix ctx.C 0 (gIdx + 1),
              circuitLayerWeightSumPrefix ctx.C ctx.w 0 (gIdx + 1), 0, 0, gIdx + 1, 0),
              sc3, (0, 0, 0, 0, 0, 0, false), dfs3, sI, sG1, sO, sW) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, dfs3, hlt0, hc0', hs0']
        obtain ⟨hBn, hAn⟩ := ih (gIdx := gIdx + 1) (subR := 3) (by omega) (by omega) hD3
          ⟨hSub.1, hlenG, hSub.2.2⟩
        have hB3 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (remFuel + 1)
            (ctx.params, (3, 0, c0, s0, 0, 0, gIdx, 0), sc3, (0, 0, 0, 0, 0, 0, false),
              dfs3, sI, sG1, sO, sW) [] := .nop hsz3 hact3 (by rw [hnxt3]; exact hBn)
        have hle : remFuel + 1 ≤ ctx.tWeight + 4 + remFuel := by omega
        refine ⟨hB3.mono_fuel hle, (hB3.acceptCount_eq_of_le hle).trans ?_⟩
        rw [acceptCount_nop _ _ _ hact3, hnxt3, hAn]
    obtain ⟨hB18, hA18⟩ := gateSub_run B hrunG
      (fun sg hsg => ctx.state_len_le (lay := (18, 0, c0, s0, 0, 0, gIdx, 0))
        ⟨h18, hLbase⟩ hS3 hC0 hD ⟨hSub.1, hsg, hSub.2.2⟩)
      (by rw [hnxt18]; exact h3spec.1)
    have hB2 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true (ctx.tGate + 1 + (ctx.tWeight + 4 + remFuel) + 1)
        (ctx.params, (2, 0, c0, s0, 0, 0, gIdx, 0), sc, (0, 0, 0, 0, 0, 0, false),
          dfs, sI, sG, sO, sW) [] := .nop hsz2 hact2 (by rw [hnxt2]; exact hB18)
    have hfuelLe : ctx.tGate + 1 + (ctx.tWeight + 4 + remFuel) + 1 ≤
        (rem + 1) * (ctx.tGate + ctx.tWeight + 10) + 2 + contFuel := by
      dsimp only [remFuel]; rw [Nat.add_mul, one_mul]; omega
    refine ⟨hB2.mono_fuel hfuelLe, (hB2.acceptCount_eq_of_le hfuelLe).trans ?_⟩
    rw [acceptCount_nop _ _ _ hact2, hnxt2, hA18, hnxt18, h3spec.2]

/-- Invalid-`init` rejection theorem: if `B`'s initialization halts with `initOk sI1 = false`, then
`circuitDCQM B` halts within `tInit + 3` steps with `acceptCount = 0`. -/
theorem circuitDCQM_reject_init
    (B : CircuitDCBackend E SInit SGate SOr SWeight)
    {Smax PosMax envMax subIMax subGMax subOMax subWMax tInit : ℕ} {sI1 : SInit}
    (hInit : DetSubRun encI B.initDone B.actInit B.nextInit input subIMax PosMax tInit
      B.initState sI1)
    (hBad : B.initOk sI1 = false)
    (hEnv : (encE B.defaultEnv).length ≤ envMax)
    (hG : (encG B.defaultGate).length ≤ subGMax)
    (hO : (encO B.defaultOr).length ≤ subOMax)
    (hW : (encW B.defaultWeight).length ≤ subWMax)
    (hSmax : 800 * (encNat 32).length + 16 * envMax + 16 * subIMax + 16 * subGMax +
      16 * subOMax + 16 * subWMax + 600 ≤ Smax) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      Smax PosMax true (tInit + 3) (circuitDCQM B).init [] ∧
    (circuitDCQM B).acceptCount input (tInit + 3) (circuitDCQM B).init [] = 0 := by
  have hlen0 : ∀ (ph : ℕ) (sI : SInit), ph ≤ 32 → (encI sI).length ≤ subIMax →
      (encCDCState encE encI encG encO encW
        (defaultCDCParams B.defaultEnv, (ph, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
          ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI, B.defaultGate, B.defaultOr, B.defaultWeight)).length
        ≤ Smax := by
    intro ph sI hph hsI
    have h0le : (encNat 0).length ≤ (encNat 32).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size (Nat.zero_le 32)
    have hphle : (encNat ph).length ≤ (encNat 32).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hph
    exact (encCDCState_length_le (encE := encE) (encI := encI) (encG := encG) (encO := encO)
      (encW := encW) (B := (encNat 32).length) (envMax := envMax) (subIMax := subIMax)
      (subGMax := subGMax) (subOMax := subOMax) (subWMax := subWMax)
      h0le h0le h0le h0le h0le h0le hEnv hphle h0le h0le h0le h0le h0le h0le h0le
      h0le h0le h0le h0le h0le h0le h0le h0le h0le h0le h0le
      h0le h0le h0le h0le h0le h0le h0le h0le h0le hsI hG hO hW).trans hSmax
  obtain ⟨hdI, hlenI⟩ := CDCCtx.detSubRun_end_len hInit
  have hsz22 := hlen0 22 sI1 (by omega) hlenI
  have hact22 : (circuitDCQM B).action
      (defaultCDCParams B.defaultEnv, (22, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
        ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight) =
      .emitReject := by simp [circuitDCQM_action, defaultCDCParams_eq]
  have hnxt0 : (circuitDCQM B).next
      ((defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
        ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight), none) =
      (defaultCDCParams B.defaultEnv, (22, 0, 0, 0, 0, 0, 0, 0),
        (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
        ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight) := by
    simp [circuitDCQM_next, defaultCDCParams_eq, hdI, hBad]
  have hRej22 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input Smax
      PosMax true 2 ((circuitDCQM B).next
        ((defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
          ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight),
          none)) [] := by
    rw [hnxt0]; exact .emitReject hsz22 hact22
  obtain ⟨hB, hA⟩ := circuitInitSub_run B hInit (fun si hsi => hlen0 0 si (by omega) hsi) hRej22
  rw [show tInit + 3 = tInit + 1 + 2 by omega]
  refine ⟨hB, hA.trans ?_⟩
  rw [hnxt0, acceptCount_emitReject _ _ _ hact22]

/-- **Main unambiguity and correctness theorem for `circuitDCQM B`**: on any valid normal-form
circuit context `ctx : CDCCtx`, `circuitDCQM B` halts within
`tInit + 1 + cdcBodyFuel ctx.N ctx.bitsN ctx.targetLayer ctx.tGate ctx.tOr ctx.tWeight` steps with
`acceptCount = if cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW
then 1 else 0` (so ALWAYS `≤ 1`). -/
theorem circuitDCQM_valid_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {tInit : ℕ} {sI1 : SInit}
    (hInit : DetSubRun encI B.initDone B.actInit B.nextInit input ctx.subIMax ctx.PosMax tInit
      B.initState sI1)
    (hOk : B.initOk sI1 = true) (hParams : B.initParams sI1 = ctx.params)
    (hEnv0 : (encE B.defaultEnv).length ≤ ctx.envMax)
    (hG0 : (encG B.defaultGate).length ≤ ctx.subGMax)
    (hO0 : (encO B.defaultOr).length ≤ ctx.subOMax)
    (hW0 : (encW B.defaultWeight).length ≤ ctx.subWMax) :
    let fuel := tInit + 1 +
      cdcBodyFuel ctx.N ctx.bitsN ctx.targetLayer ctx.tGate ctx.tOr ctx.tWeight
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true fuel (circuitDCQM B).init [] ∧
    (circuitDCQM B).acceptCount input fuel (circuitDCQM B).init [] =
      @ite _ (cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW)
        (Classical.propDecidable _) 1 0 := by
  classical
  have h22 : 22 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h18 : 18 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h1 : 1 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  obtain ⟨hdI, hlenI⟩ := CDCCtx.detSubRun_end_len hInit
  have hSub0 : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI1 B.defaultGate B.defaultOr B.defaultWeight := ⟨hlenI, hG0, hO0, hW0⟩
  have hC0 : CDCChkBound ctx.ValMax (0, 0, 0, 0, 0, 0, false) :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hD0 : CDCDfsBound ctx.ValMax ((0, 0, 0, 0), (0, 0, 0, 0, 0)) :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hS0 : CDCScanBound ctx.ValMax (false, 0, false, 0, false, 0, 0, 0) :=
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hL0 : ∀ ph : ℕ, ph ≤ ctx.ValMax → CDCLayBound ctx.ValMax (ph, 0, 0, 0, 0, 0, 0, 0) :=
    fun ph hph => ⟨hph, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _⟩
  have hlenInit : ∀ sI : SInit, (encI sI).length ≤ ctx.subIMax →
      (encCDCState encE encI encG encO encW
        (defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
          ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI, B.defaultGate, B.defaultOr, B.defaultWeight)).length
        ≤ ctx.Smax := by
    intro sI hsI
    have h0le : (encNat 0).length ≤ (encNat ctx.ValMax).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size (Nat.zero_le _)
    exact (encCDCState_length_le (encE := encE) (encI := encI) (encG := encG) (encO := encO)
      (encW := encW) (B := (encNat ctx.ValMax).length) (envMax := ctx.envMax)
      (subIMax := ctx.subIMax) (subGMax := ctx.subGMax) (subOMax := ctx.subOMax)
      (subWMax := ctx.subWMax)
      h0le h0le h0le h0le h0le h0le hEnv0 h0le h0le h0le h0le h0le h0le h0le h0le
      h0le h0le h0le h0le h0le h0le h0le h0le h0le h0le h0le
      h0le h0le h0le h0le h0le h0le h0le h0le h0le hsI hG0 hO0 hW0).trans ctx.hSmax
  set bodyF := cdcBodyFuel ctx.N ctx.bitsN ctx.targetLayer ctx.tGate ctx.tOr ctx.tWeight
  set loopF := (ctx.targetLayer + 1) *
    layerLoopStepUnit ctx.N ctx.targetLayer ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 4
  set baseF := ctx.N * (ctx.tGate + ctx.tWeight + 10) + 2 + loopF
  set targetAns : ℕ :=
    if cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate ctx.targetW then 1
    else 0
  have hRunFromBase : ∀ (tLG : ℕ) (dfs : CDCDfs) (sG : SGate),
      tLG ≤ ctx.ValMax →
      (ctx.evalMode ≠ 0 →
        ∃ hTG : ctx.targetGate < ctx.N,
          tLG = ctx.C.layer ⟨ctx.targetGate, hTG⟩ ∧ tLG ≤ ctx.targetLayer) →
      CDCDfsBound ctx.ValMax dfs → (encG sG).length ≤ ctx.subGMax →
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true baseF
        (ctx.params, (2, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, false, 0, false, 0, tLG, 0), (0, 0, 0, 0, 0, 0, false),
          dfs, sI1, sG, B.defaultOr, B.defaultWeight) [] ∧
      (circuitDCQM B).acceptCount input baseF
        (ctx.params, (2, 0, 0, 0, 0, 0, 0, 0),
          (false, 0, false, 0, false, 0, tLG, 0), (0, 0, 0, 0, 0, 0, false),
          dfs, sI1, sG, B.defaultOr, B.defaultWeight) [] = targetAns := by
    intro tLG dfs sG htLGVal htgSpec hD hsG
    have hCont5 : ∀ (subR : ℕ) (dfs' : CDCDfs) (sI' : SInit) (sG' : SGate)
        (sO' : SOr) (sW' : SWeight),
        subR ≤ 31 → CDCDfsBound ctx.ValMax dfs' →
        CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
          sI' sG' sO' sW' →
        let sc' : CDCScan := (false, 0, false, 0, false, 0, tLG, subR)
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true loopF
          (ctx.params, (5, 0, circuitLayerCount ctx.C 0, circuitLayerWeightSum ctx.C ctx.w 0,
            0, 0, ctx.N, 0), sc', (0, 0, 0, 0, 0, 0, false), dfs', sI', sG', sO', sW') [] ∧
        (circuitDCQM B).acceptCount input loopF
          (ctx.params, (5, 0, circuitLayerCount ctx.C 0, circuitLayerWeightSum ctx.C ctx.w 0,
            0, 0, ctx.N, 0), sc', (0, 0, 0, 0, 0, 0, false), dfs', sI', sG', sO', sW') [] =
          targetAns := by
      intro subR dfs' sI' sG' sO' sW' hsubR hD' hSub' sc'
      have hS' : CDCScanBound ctx.ValMax sc' :=
        ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, htLGVal,
          hsubR.trans (by have := ctx.hVal32; omega)⟩
      exact layerLoop_spec ctx htLGVal htgSpec ctx.targetLayer (l := 0) (zero_add _)
        (isMinIsolatingUpto_zero ctx.C ctx.hnorm ctx.w) rfl
        (fun _ _ hlt => absurd hlt (Nat.not_lt_zero _))
        (Nat.zero_le _) (Nat.zero_le _) ctx.hValN (Nat.zero_le _) hS' hsubR hC0 hD' hSub'
    have hBase := baseLayer0_spec ctx htLGVal (contFuel := loopF) targetAns hCont5 ctx.N
      (gIdx := 0) (subR := 0) (zero_add _) (Nat.zero_le _) hD ⟨hlenI, hsG, hO0, hW0⟩
    simpa only [circuitLayerCountPrefix_zero, circuitLayerWeightSumPrefix_zero] using hBase
  have hNB : (ctx.N = 0 || ctx.bitsN = 0) = false := by
    have h1n : ctx.N ≠ 0 := Nat.ne_of_gt ctx.hNpos
    have h2b : ctx.bitsN ≠ 0 := Nat.ne_of_gt ctx.hbitsPos
    simp [h1n, h2b]
  have hBodySpec :
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true bodyF
        ((circuitDCQM B).next
          ((defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
            ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight),
            none)) [] ∧
      (circuitDCQM B).acceptCount input bodyF
        ((circuitDCQM B).next
          ((defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
            ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight),
            none)) [] = targetAns := by
    by_cases hem0 : ctx.evalMode = 0
    · have hnxt0 : (circuitDCQM B).next
          ((defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
            (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
            ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight),
            none) =
          (ctx.params, (2, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, 0, 0),
            (0, 0, 0, 0, 0, 0, false), ((0, 0, 0, 0), (0, 0, 0, 0, 0)),
            sI1, B.defaultGate, B.defaultOr, B.defaultWeight) := by
        simp [circuitDCQM_next, defaultCDCParams_eq, hdI, hOk, hParams, CDCCtx.params_eq,
          Nat.ne_of_gt ctx.hNpos, Nat.ne_of_gt ctx.hbitsPos, hem0]
      rw [hnxt0]
      obtain ⟨hB, hA⟩ := hRunFromBase 0 ((0, 0, 0, 0), (0, 0, 0, 0, 0)) B.defaultGate
        (Nat.zero_le _) (fun h => absurd hem0 h) hD0 hG0
      have hle : baseF ≤ bodyF := by dsimp only [baseF, loopF, bodyF]; rw [cdcBodyFuel_eq]; omega
      exact ⟨hB.mono_fuel hle, (hB.acceptCount_eq_of_le hle).trans hA⟩
    · by_cases hTG : ctx.targetGate < ctx.N
      · set tg : Fin ctx.N := ⟨ctx.targetGate, hTG⟩
        set sc1 : CDCScan := (false, 0, false, 0, false, 0, 0, 1)
        have hS1 : CDCScanBound ctx.ValMax sc1 :=
          ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, h1⟩
        have hnxt0 : (circuitDCQM B).next
            ((defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
              ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight),
              none) =
            (ctx.params, (18, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
              ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.startGate (ctx.env, ctx.targetGate),
              B.defaultOr, B.defaultWeight) := by
          simp [circuitDCQM_next, defaultCDCParams_eq, hdI, hOk, hParams, CDCCtx.params_eq,
            Nat.ne_of_gt ctx.hNpos, Nat.ne_of_gt ctx.hbitsPos, hem0, hTG, sc1]
        rw [hnxt0]
        obtain ⟨sG1, hrunG, hansG⟩ := ctx.hGate tg
        obtain ⟨hdG, hlenG⟩ := CDCCtx.detSubRun_end_len hrunG
        rcases hgt : gateKindTuple ctx.C tg with ⟨glv, gtv, gc1v, gc2v⟩
        obtain ⟨hglv, hgtv, hgc1v, hgc2v⟩ := gateKindTuple_bounds ctx.C tg hgt
        rw [hgt] at hansG
        set dfs1 : CDCDfs := ((0, 0, 0, 0), (glv, gtv, gc1v, gc2v, 0))
        have hglvVal : glv ≤ ctx.ValMax := by
          rw [hglv]; exact (ctx.hlayer_le tg).trans ctx.hValLay
        have hD1 : CDCDfsBound ctx.ValMax dfs1 :=
          ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hglvVal,
            hgtv.trans (by have := ctx.hVal32; omega), hgc1v.le.trans ctx.hValN,
            hgc2v.le.trans ctx.hValN, Nat.zero_le _⟩
        have hnxt18 : (circuitDCQM B).next
            ((ctx.params, (18, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
              ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, sG1, B.defaultOr, B.defaultWeight), none) =
            (ctx.params, (1, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
              dfs1, sI1, sG1, B.defaultOr, B.defaultWeight) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, hdG, hansG, sc1, dfs1]
        have hsz1 := ctx.state_len_le (lay := (1, 0, 0, 0, 0, 0, 0, 0))
          (hL0 1 h1) hS1 hC0 hD1 ⟨hlenI, hlenG, hO0, hW0⟩
        have hact1 : (circuitDCQM B).action
            (ctx.params, (1, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
              dfs1, sI1, sG1, B.defaultOr, B.defaultWeight) = .nop := by
          simp [circuitDCQM_action, CDCCtx.params_eq]
        have h1spec :
            (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
              ctx.Smax ctx.PosMax true (baseF + 2)
              (ctx.params, (1, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
                dfs1, sI1, sG1, B.defaultOr, B.defaultWeight) [] ∧
            (circuitDCQM B).acceptCount input (baseF + 2)
              (ctx.params, (1, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
                dfs1, sI1, sG1, B.defaultOr, B.defaultWeight) [] = targetAns := by
          by_cases hgtL : ctx.targetLayer < glv
          · have hnotPred : ¬ cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate
                ctx.targetW := by
              rintro ⟨_, h2⟩
              simp only [hem0, ↓reduceIte] at h2
              obtain ⟨hTG', hle, _, _⟩ := h2
              have : ctx.C.layer ⟨ctx.targetGate, hTG'⟩ = glv := hglv.symm
              omega
            have hnxt1 : (circuitDCQM B).next
                ((ctx.params, (1, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
                  dfs1, sI1, sG1, B.defaultOr, B.defaultWeight), none) =
                (ctx.params, (22, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
                  dfs1, sI1, sG1, B.defaultOr, B.defaultWeight) := by
              simp [circuitDCQM_next, CDCCtx.params_eq, dfs1, hgtL]
            have hsz22 := ctx.state_len_le (lay := (22, 0, 0, 0, 0, 0, 0, 0))
              (hL0 22 h22) hS1 hC0 hD1 ⟨hlenI, hlenG, hO0, hW0⟩
            have hact22 : (circuitDCQM B).action
                (ctx.params, (22, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
                  dfs1, sI1, sG1, B.defaultOr, B.defaultWeight) = .emitReject := by
              simp [circuitDCQM_action, CDCCtx.params_eq]
            refine ⟨.nop hsz1 hact1 (by rw [hnxt1]; exact .emitReject hsz22 hact22), ?_⟩
            rw [acceptCount_nop _ _ _ hact1, hnxt1, acceptCount_emitReject _ _ _ hact22]
            dsimp only [targetAns]; simp only [hnotPred, ↓reduceIte]
          · have hleL : glv ≤ ctx.targetLayer := by omega
            have hnxt1 : (circuitDCQM B).next
                ((ctx.params, (1, 0, 0, 0, 0, 0, 0, 0), sc1, (0, 0, 0, 0, 0, 0, false),
                  dfs1, sI1, sG1, B.defaultOr, B.defaultWeight), none) =
                (ctx.params, (2, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, glv, 0),
                  (0, 0, 0, 0, 0, 0, false), dfs1, sI1, sG1, B.defaultOr, B.defaultWeight) := by
              simp [circuitDCQM_next, CDCCtx.params_eq, dfs1, hgtL]
            obtain ⟨hB, hA⟩ := hRunFromBase glv dfs1 sG1 hglvVal
              (fun _ => ⟨hTG, hglv, hleL⟩) hD1 hlenG
            refine ⟨.nop hsz1 hact1 (by rw [hnxt1]; exact hB.mono_fuel (by omega)), ?_⟩
            rw [acceptCount_nop _ _ _ hact1, hnxt1]
            exact (hB.acceptCount_eq_of_le (by omega)).trans hA
        obtain ⟨hB18, hA18⟩ := gateSub_run B hrunG
          (fun sg hsg => ctx.state_len_le (lay := (18, 0, 0, 0, 0, 0, 0, 0))
            (hL0 18 h18) hS1 hC0 hD0 ⟨hlenI, hsg, hO0, hW0⟩)
          (by rw [hnxt18]; exact h1spec.1)
        have hle : ctx.tGate + 1 + (baseF + 2) ≤ bodyF := by
          dsimp only [baseF, loopF, bodyF]; rw [cdcBodyFuel_eq]; omega
        exact ⟨hB18.mono_fuel hle, (hB18.acceptCount_eq_of_le hle).trans (by
          rw [hA18, hnxt18, h1spec.2])⟩
      · have hnotPred : ¬ cdcAcceptPred ctx.C ctx.w ctx.targetLayer ctx.evalMode ctx.targetGate
            ctx.targetW := by
          rintro ⟨_, h2⟩; simp only [hem0, ↓reduceIte] at h2; obtain ⟨hTG', _⟩ := h2; exact hTG hTG'
        have hnxt0 : (circuitDCQM B).next
            ((defaultCDCParams B.defaultEnv, (0, 0, 0, 0, 0, 0, 0, 0),
              (false, 0, false, 0, false, 0, 0, 0), (0, 0, 0, 0, 0, 0, false),
              ((0, 0, 0, 0), (0, 0, 0, 0, 0)), sI1, B.defaultGate, B.defaultOr, B.defaultWeight),
              none) =
            (ctx.params, (22, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, false), ((0, 0, 0, 0), (0, 0, 0, 0, 0)),
              sI1, B.defaultGate, B.defaultOr, B.defaultWeight) := by
          simp [circuitDCQM_next, defaultCDCParams_eq, hdI, hOk, hParams, CDCCtx.params_eq,
            Nat.ne_of_gt ctx.hNpos, Nat.ne_of_gt ctx.hbitsPos, hem0, hTG]
        rw [hnxt0]
        have hsz22 := ctx.state_len_le (lay := (22, 0, 0, 0, 0, 0, 0, 0))
          (hL0 22 h22) hS0 hC0 hD0 hSub0
        have hact22 : (circuitDCQM B).action
            (ctx.params, (22, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, false), ((0, 0, 0, 0), (0, 0, 0, 0, 0)),
              sI1, B.defaultGate, B.defaultOr, B.defaultWeight) = .emitReject := by
          simp [circuitDCQM_action, CDCCtx.params_eq]
        have hle : 1 ≤ bodyF := by dsimp only [bodyF]; rw [cdcBodyFuel_eq]; omega
        have hB22 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true 1
            (ctx.params, (22, 0, 0, 0, 0, 0, 0, 0), (false, 0, false, 0, false, 0, 0, 0),
              (0, 0, 0, 0, 0, 0, false), ((0, 0, 0, 0), (0, 0, 0, 0, 0)),
              sI1, B.defaultGate, B.defaultOr, B.defaultWeight) [] := .emitReject hsz22 hact22
        refine ⟨hB22.mono_fuel hle, (hB22.acceptCount_eq_of_le hle).trans ?_⟩
        rw [acceptCount_emitReject _ _ _ hact22]
        dsimp only [targetAns]; simp only [hnotPred, ↓reduceIte]
  obtain ⟨hB, hA⟩ := circuitInitSub_run B hInit hlenInit hBodySpec.1
  exact ⟨hB, hA.trans hBodySpec.2⟩

end FullCircuitDoubleCount

end Papers.arxiv_2512_09374
