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

public import Papers.arxiv_2512_09374.CircuitDoubleCountCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# OR-Child Scanner and Layer Transition Correctness for `circuitDCQM`

Proves the two inner layer-advancement engines of `circuitDCQM`:

* `orScan_spec` (`phase = 23`): scans `cIdx = 0, …, N` for an OR gate `g` at layer `l + 1`,
  maintaining `bestChildPrefix`, rejecting immediately with `acceptCount = 0` on a minimum-weight
  tie, and otherwise advancing to `phase = 8` at `g + 1`.
* `nextLayer_spec` (`phase = 8`): scans `g = 0, …, N` to advance exact layer tallies from layer `l`
  to layer `l + 1`, rejecting iff some evaluating OR gate at layer `l + 1` has a tie.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

section LayerTransitionHelpers

variable {E SInit SGate SOr SWeight : Type}
  {encE : E ↪ List Bool} {encI : SInit ↪ List Bool} {encG : SGate ↪ List Bool}
  {encO : SOr ↪ List Bool} {encW : SWeight ↪ List Bool}
  {B : CircuitDCBackend E SInit SGate SOr SWeight} {input : List Bool}

/-- Step budget per OR-child in `orScan_spec`. -/
@[expose] def orScanStepUnit (N l bitsN tGate tOr tWeight : ℕ) : ℕ :=
  tOr + (N * chkStepUnit l bitsN tGate tOr tWeight + 2) + 8

theorem orScanStepUnit_eq (N l bitsN tGate tOr tWeight : ℕ) :
    orScanStepUnit N l bitsN tGate tOr tWeight =
      tOr + (N * chkStepUnit l bitsN tGate tOr tWeight + 2) + 8 := rfl

/-- Step budget per gate in `nextLayer_spec`. -/
@[expose] def nextLayerStepUnit (N l bitsN tGate tOr tWeight : ℕ) : ℕ :=
  tGate + tWeight + N * orScanStepUnit N l bitsN tGate tOr tWeight +
    2 * (N * chkStepUnit l bitsN tGate tOr tWeight + 2) + 20

theorem nextLayerStepUnit_eq (N l bitsN tGate tOr tWeight : ℕ) :
    nextLayerStepUnit N l bitsN tGate tOr tWeight =
      tGate + tWeight + N * orScanStepUnit N l bitsN tGate tOr tWeight +
        2 * (N * chkStepUnit l bitsN tGate tOr tWeight + 2) + 20 := rfl

/-- Step budget per outer layer in `layerLoop_spec`. -/
@[expose] def layerLoopStepUnit (N targetLayer bitsN tGate tOr tWeight : ℕ) : ℕ :=
  N * nextLayerStepUnit N targetLayer bitsN tGate tOr tWeight +
    N * chkStepUnit targetLayer bitsN tGate tOr tWeight + 30

theorem layerLoopStepUnit_eq (N targetLayer bitsN tGate tOr tWeight : ℕ) :
    layerLoopStepUnit N targetLayer bitsN tGate tOr tWeight =
      N * nextLayerStepUnit N targetLayer bitsN tGate tOr tWeight +
        N * chkStepUnit targetLayer bitsN tGate tOr tWeight + 30 := rfl

/-- Total body fuel for `circuitDCQM` after `init` finishes. -/
@[expose] def cdcBodyFuel (N bitsN targetLayer tGate tOr tWeight : ℕ) : ℕ :=
  (tGate + 4) + (N * (tGate + tWeight + 10) + 6) +
    ((targetLayer + 1) * layerLoopStepUnit N targetLayer bitsN tGate tOr tWeight + 20)

theorem cdcBodyFuel_eq (N bitsN targetLayer tGate tOr tWeight : ℕ) :
    cdcBodyFuel N bitsN targetLayer tGate tOr tWeight =
      (tGate + 4) + (N * (tGate + tWeight + 10) + 6) +
        ((targetLayer + 1) * layerLoopStepUnit N targetLayer bitsN tGate tOr tWeight + 20) := rfl

theorem chkStepUnit_mono {l₁ l₂ bitsN tGate tOr tWeight : ℕ} (h : l₁ ≤ l₂) :
    chkStepUnit l₁ bitsN tGate tOr tWeight ≤ chkStepUnit l₂ bitsN tGate tOr tWeight := by
  rw [chkStepUnit_eq]
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (nodeBudget_mono h)) _) _

theorem orScanStepUnit_mono {N l₁ l₂ bitsN tGate tOr tWeight : ℕ} (h : l₁ ≤ l₂) :
    orScanStepUnit N l₁ bitsN tGate tOr tWeight ≤ orScanStepUnit N l₂ bitsN tGate tOr tWeight := by
  unfold orScanStepUnit
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left N (chkStepUnit_mono h)) 2) _) _

theorem nextLayerStepUnit_mono {N l₁ l₂ bitsN tGate tOr tWeight : ℕ} (h : l₁ ≤ l₂) :
    nextLayerStepUnit N l₁ bitsN tGate tOr tWeight ≤
      nextLayerStepUnit N l₂ bitsN tGate tOr tWeight := by
  unfold nextLayerStepUnit
  have h1 := orScanStepUnit_mono (N := N) (bitsN := bitsN) (tGate := tGate) (tOr := tOr)
    (tWeight := tWeight) h
  have h2 := chkStepUnit_mono (bitsN := bitsN) (tGate := tGate) (tOr := tOr) (tWeight := tWeight) h
  have hm1 := Nat.mul_le_mul_left N h1
  have hm2 := Nat.mul_le_mul_left N h2
  omega

theorem bestChildPrefix_weight_le {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) {w : Fin N → ℕ} {Wmax : ℕ} (hw : ∀ g, w g ≤ Wmax)
    {g : Fin N} {l : ℕ} (hk : C.kind g = .or) (hgl : C.layer g = l + 1) (m : ℕ) :
    (bestChildPrefix C w g m).2.1 ≤ nodeBudget l * Wmax := by
  have hsp := bestChildPrefix_spec C w g m
  rcases hp : bestChildPrefix C w g m with ⟨f, bW, ti⟩
  rw [hp] at hsp
  dsimp only at hsp ⊢
  cases f
  · have h0 := bestChildPrefix_fst_false_snd C w g m (by rw [hp])
    rw [hp] at h0; dsimp only at h0; omega
  · obtain ⟨⟨c, _, hch, hev, hcw⟩, _, _⟩ := hsp.2 rfl
    obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight C w hev
    have hlc : C.layer c = l := by have := C.layer_orChild hk hch; omega
    have hle := proofTree_weight_le_nodeBudget hnorm hw t
    rw [hlc, ht, hcw] at hle
    exact hle

/-- OR-gate child scanner (`phase = 23`): scans `cIdx = 0, …, N`, tracking `bestChildPrefix` via
`OrSub` and `CheckLayer`. Rejects with `acceptCount = 0` on a minimum-weight tie; otherwise
advances to `phase = 8` at `g + 1` with updated `(nextC', nextS')`. -/
theorem orScan_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l nC nS eW tLG : ℕ} {eH : Bool}
    (hlLt : l < ctx.targetLayer) (hiso : IsMinIsolatingLe ctx.C ctx.w l)
    {g : Fin ctx.N} (hgl : ctx.C.layer g = l + 1) (hgk : ctx.C.kind g = .or)
    (hnC : nC = circuitLayerCountPrefix ctx.C (l + 1) g.val)
    (hnS : nS = circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) g.val)
    (heW : eW ≤ ctx.ValMax) (htLG : tLG ≤ ctx.ValMax)
    {contFuel : ℕ} (K : ℕ)
    (hCont : ((bestChildPrefix ctx.C ctx.w g ctx.N).1 &&
        (bestChildPrefix ctx.C ctx.w g ctx.N).2.2) = false →
      ∀ (f bT : Bool) (bW subR : ℕ) (chk' : CDCChk) (dfs' : CDCDfs)
        (sI' : SInit) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
      bW ≤ ctx.ValMax → subR ≤ 31 →
      CDCChkBound ctx.ValMax chk' → CDCDfsBound ctx.ValMax dfs' →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI' sG' sO' sW' →
      let sc' : CDCScan := (f, bW, bT, ctx.w g, eH, eW, tLG, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (8, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          circuitLayerCountPrefix ctx.C (l + 1) (g.val + 1),
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (g.val + 1), g.val + 1, ctx.N),
          sc', chk', dfs', sI', sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (8, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          circuitLayerCountPrefix ctx.C (l + 1) (g.val + 1),
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (g.val + 1), g.val + 1, ctx.N),
          sc', chk', dfs', sI', sG', sO', sW') [] = K)
    (rem : ℕ) :
    ∀ {cIdx subR : ℕ} {chk : CDCChk} {dfs : CDCDfs}
      {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight},
      cIdx + rem = ctx.N → subR ≤ 31 →
      CDCChkBound ctx.ValMax chk → CDCDfsBound ctx.ValMax dfs →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG sO sW →
      let bp := bestChildPrefix ctx.C ctx.w g cIdx
      let sc : CDCScan := (bp.1, bp.2.1, bp.2.2, ctx.w g, eH, eW, tLG, subR)
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true
        (rem * orScanStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 4 + contFuel)
        (ctx.params, (23, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g.val, cIdx), sc, chk, dfs, sI, sG, sO, sW) [] ∧
      (circuitDCQM B).acceptCount input
        (rem * orScanStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 4 + contFuel)
        (ctx.params, (23, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          nC, nS, g.val, cIdx), sc, chk, dfs, sI, sG, sO, sW) [] =
      if (bestChildPrefix ctx.C ctx.w g ctx.N).1 && (bestChildPrefix ctx.C ctx.w g ctx.N).2.2 then 0
      else K := by
  classical
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h26 : 26 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h24 : 24 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h23 : 23 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h22 : 22 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h19 : 19 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C l
  set sL := circuitLayerWeightSum ctx.C ctx.w l
  set oUnit := orScanStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  set cUnit := chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  have hlVal : l ≤ ctx.ValMax := (hlLt.le.trans ctx.htargetLayer_le).trans ctx.hValLay
  have hcLVal : cL ≤ ctx.ValMax := by
    dsimp only [cL]; rw [← circuitLayerCountPrefix_all]
    exact (circuitLayerCountPrefix_le _ _ le_rfl).trans ctx.hValN
  have hsLVal : sL ≤ ctx.ValMax := by
    dsimp only [sL]; rw [← circuitLayerWeightSumPrefix_all]
    exact ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le l le_rfl).trans
      (Nat.mul_le_mul_left ctx.N (Nat.mul_le_mul_right ctx.Wmax
        (nodeBudget_mono hlLt.le)))).trans ctx.hValSum
  have hnCVal : nC ≤ ctx.ValMax := by
    rw [hnC]; exact ((circuitLayerCountPrefix_le _ _ g.isLt.le).trans g.isLt.le).trans ctx.hValN
  have hnSVal : nS ≤ ctx.ValMax := by
    rw [hnS]
    exact ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le (l + 1) g.isLt.le).trans
      (Nat.mul_le_mul g.isLt.le (Nat.mul_le_mul_right ctx.Wmax
        (nodeBudget_mono hlLt)))).trans ctx.hValSum
  have hgVal : g.val ≤ ctx.ValMax := g.isLt.le.trans ctx.hValN
  have hwgVal : ctx.w g ≤ ctx.ValMax := (ctx.hw_le g).trans ctx.hValW
  have hnbLe : nodeBudget l ≤ nodeBudget ctx.targetLayer := nodeBudget_mono hlLt.le
  induction rem with
  | zero =>
    intro cIdx subR chk dfs sI sG sO sW hci hsubR hC hD hSub bp sc
    have hciN : cIdx = ctx.N := by omega
    subst hciN
    have hbpW : bp.2.1 ≤ ctx.ValMax :=
      ((bestChildPrefix_weight_le ctx.C ctx.hnorm ctx.hw_le hgk hgl ctx.N).trans
        (Nat.mul_le_mul_right ctx.Wmax hnbLe)).trans ctx.treeWMax_le
    have hL23 : CDCLayBound ctx.ValMax (23, l, cL, sL, nC, nS, g.val, ctx.N) :=
      ⟨h23, hlVal, hcLVal, hsLVal, hnCVal, hnSVal, hgVal, ctx.hValN⟩
    have hSsc : CDCScanBound ctx.ValMax sc := ⟨hbpW, hwgVal, heW, htLG, hsubR.trans h31⟩
    have hsz23 := ctx.state_len_le (lay := (23, l, cL, sL, nC, nS, g.val, ctx.N))
      hL23 hSsc hC hD hSub
    have hact23 : (circuitDCQM B).action
        (ctx.params, (23, l, cL, sL, nC, nS, g.val, ctx.N), sc, chk, dfs, sI, sG, sO, sW) =
        .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    simp only [zero_mul, zero_add]
    by_cases htie : bp.1 && bp.2.2
    · have htie' : ((bestChildPrefix ctx.C ctx.w g ctx.N).1 &&
          (bestChildPrefix ctx.C ctx.w g ctx.N).2.2) = true := htie
      simp only [htie', ↓reduceIte]
      have htie1 := (Bool.and_eq_true _ _).mp htie
      have hnxt23 : (circuitDCQM B).next
          ((ctx.params, (23, l, cL, sL, nC, nS, g.val, ctx.N), sc, chk, dfs, sI, sG, sO, sW),
            none) =
          (ctx.params, (22, l, cL, sL, nC, nS, g.val, ctx.N), sc, chk, dfs, sI, sG, sO, sW) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, sc, htie1.1, htie1.2]
      have hsz22 := ctx.state_len_le (lay := (22, l, cL, sL, nC, nS, g.val, ctx.N))
        ⟨h22, hL23.2⟩ hSsc hC hD hSub
      have hact22 : (circuitDCQM B).action
          (ctx.params, (22, l, cL, sL, nC, nS, g.val, ctx.N), sc, chk, dfs, sI, sG, sO, sW) =
          .emitReject := by simp [circuitDCQM_action, CDCCtx.params_eq]
      rw [show 4 + contFuel = (contFuel + 2) + 1 + 1 by omega]
      refine ⟨.nop hsz23 hact23 (by rw [hnxt23]; exact .emitReject hsz22 hact22), ?_⟩
      simp only [StackNondetQM.acceptCount_succ, hact23, hnxt23, hact22]
    · have htieF : ((bestChildPrefix ctx.C ctx.w g ctx.N).1 &&
          (bestChildPrefix ctx.C ctx.w g ctx.N).2.2) = false := Bool.eq_false_iff.mpr htie
      simp only [htieF, Bool.false_eq_true, ↓reduceIte]
      have hsp := bestChildPrefix_spec ctx.C ctx.w g ctx.N
      have hbfIff : bp.1 = true ↔ ctx.C.Eval g := by
        rw [ctx.C.eval_or hgk]
        exact hsp.1.trans ⟨fun ⟨c, _, hc, he⟩ => ⟨c, hc, he⟩,
          fun ⟨c, hc, he⟩ => ⟨c, c.isLt, hc, he⟩⟩
      have hnC' : (if bp.1 = true then nC + 1 else nC) =
          circuitLayerCountPrefix ctx.C (l + 1) (g.val + 1) := by
        rw [hnC, circuitLayerCountPrefix_succ ctx.C (l + 1) g.isLt]
        cases h1 : bp.1
        · have hne : ¬ ctx.C.Eval g := fun h => by rw [← hbfIff, h1] at h; cases h
          simp [hne]
        · have hev : ctx.C.Eval g := hbfIff.mp h1
          simp [hgl, hev]
      have hnS' : (if bp.1 = true then nS + ctx.w g + bp.2.1 else nS) =
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (g.val + 1) := by
        rw [hnS, circuitLayerWeightSumPrefix_succ ctx.C ctx.w (l + 1) g.isLt]
        cases h1 : bp.1
        · have hne : ¬ ctx.C.Eval g := fun h => by rw [← hbfIff, h1] at h; cases h
          simp [hne]
        · have hev : ctx.C.Eval g := hbfIff.mp h1
          have hmw : minTreeWeight ctx.C ctx.w g = ctx.w g + bp.2.1 :=
            minTreeWeight_or_eq ctx.C ctx.w hgk hev
          simp only [hgl, hev, and_self, ↓reduceIte, hmw, Nat.add_assoc]
      have htieBpF : (bp.1 && bp.2.2) = false := Bool.eq_false_iff.mpr htie
      have hnxt23 : (circuitDCQM B).next
          ((ctx.params, (23, l, cL, sL, nC, nS, g.val, ctx.N), sc, chk, dfs, sI, sG, sO, sW),
            none) =
          (ctx.params, (8, l, cL, sL,
            circuitLayerCountPrefix ctx.C (l + 1) (g.val + 1),
            circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (g.val + 1), g.val + 1, ctx.N),
            sc, chk, dfs, sI, sG, sO, sW) := by
        simp only [circuitDCQM_next, CDCCtx.params_eq, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
          lt_irrefl,
          ↓reduceIte, sc, htieBpF, Bool.false_eq_true, hnC', hnS']
      obtain ⟨hBc, hAc⟩ := hCont (Bool.eq_false_iff.mpr htie)
        bp.1 bp.2.2 bp.2.1 subR chk dfs sI sG sO sW hbpW hsubR hC hD hSub
      rw [show 4 + contFuel = (contFuel + 3) + 1 by omega]
      refine ⟨.nop hsz23 hact23 (by rw [hnxt23]; exact hBc.mono_fuel (by omega)), ?_⟩
      rw [acceptCount_nop _ _ _ hact23, hnxt23]
      exact (hBc.acceptCount_eq_of_le (by omega)).trans hAc
  | succ rem ih =>
    intro cIdx subR chk dfs sI sG sO sW hci hsubR hC hD hSub bp sc
    have hciLt : cIdx < ctx.N := by omega
    set c : Fin ctx.N := ⟨cIdx, hciLt⟩
    have hciVal : cIdx ≤ ctx.ValMax := hciLt.le.trans ctx.hValN
    have hbpW : bp.2.1 ≤ ctx.ValMax :=
      ((bestChildPrefix_weight_le ctx.C ctx.hnorm ctx.hw_le hgk hgl cIdx).trans
        (Nat.mul_le_mul_right ctx.Wmax hnbLe)).trans ctx.treeWMax_le
    have hLbase : l ≤ ctx.ValMax ∧ cL ≤ ctx.ValMax ∧ sL ≤ ctx.ValMax ∧
        nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ g.val ≤ ctx.ValMax ∧ cIdx ≤ ctx.ValMax :=
      ⟨hlVal, hcLVal, hsLVal, hnCVal, hnSVal, hgVal, hciVal⟩
    have hSsc : CDCScanBound ctx.ValMax sc := ⟨hbpW, hwgVal, heW, htLG, hsubR.trans h31⟩
    set sc24 : CDCScan := (bp.1, bp.2.1, bp.2.2, ctx.w g, eH, eW, tLG, 24)
    have hS24 : CDCScanBound ctx.ValMax sc24 := ⟨hbpW, hwgVal, heW, htLG, h24⟩
    have hsz23 := ctx.state_len_le (lay := (23, l, cL, sL, nC, nS, g.val, cIdx))
      ⟨h23, hLbase⟩ hSsc hC hD hSub
    have hact23 : (circuitDCQM B).action
        (ctx.params, (23, l, cL, sL, nC, nS, g.val, cIdx), sc, chk, dfs, sI, sG, sO, sW) =
        .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    have hnxt23 : (circuitDCQM B).next
        ((ctx.params, (23, l, cL, sL, nC, nS, g.val, cIdx), sc, chk, dfs, sI, sG, sO, sW), none) =
        (ctx.params, (19, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs,
          sI, sG, B.startOr (ctx.env, g.val, cIdx), sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, hciLt, sc, sc24]
    obtain ⟨sO1, hrunO, hansO⟩ := ctx.hOr g c
    obtain ⟨hdO, hlenO⟩ := CDCCtx.detSubRun_end_len hrunO
    set ansN : ℕ := if B.orAns sO1 then 1 else 0
    have hansNVal : ansN ≤ ctx.ValMax := by dsimp only [ansN]; split_ifs <;> omega
    set dfs24 : CDCDfs := (dfs.1, (dfs.2.1, dfs.2.2.1, dfs.2.2.2.1, dfs.2.2.2.2.1, ansN))
    have hD24 : CDCDfsBound ctx.ValMax dfs24 :=
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hansNVal⟩
    have hnxt19 : (circuitDCQM B).next
        ((ctx.params, (19, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs, sI, sG, sO1, sW),
          none) =
        (ctx.params, (24, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs24, sI, sG, sO1, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, hdO, sc24, dfs24, ansN]
    have hsz24 := ctx.state_len_le (lay := (24, l, cL, sL, nC, nS, g.val, cIdx))
      ⟨h24, hLbase⟩ hS24 hC hD24 ⟨hSub.1, hSub.2.1, hlenO, hSub.2.2.2⟩
    have hact24 : (circuitDCQM B).action
        (ctx.params, (24, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs24, sI, sG, sO1, sW) =
        .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    set remFuel : ℕ := rem * oUnit + 4 + contFuel
    have h24spec :
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true ((ctx.N * cUnit + 2) + 2 + remFuel)
          (ctx.params, (24, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs24,
            sI, sG, sO1, sW) [] ∧
        (circuitDCQM B).acceptCount input ((ctx.N * cUnit + 2) + 2 + remFuel)
          (ctx.params, (24, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs24,
            sI, sG, sO1, sW) [] =
        if (bestChildPrefix ctx.C ctx.w g ctx.N).1 && (bestChildPrefix ctx.C ctx.w g ctx.N).2.2 then
          0
        else K := by
      cases ho : B.orAns sO1
      · have hnotCh : ¬ ctx.C.orChild g c := fun h => by rw [← hansO, ho] at h; cases h
        have hbpEq : bestChildPrefix ctx.C ctx.w g (cIdx + 1) = bp :=
          bestChildPrefix_succ_of_not ctx.C ctx.w g hciLt (fun h => hnotCh h.1)
        have hans0 : ansN = 0 := by simp [ansN, ho]
        have hnxt24 : (circuitDCQM B).next
            ((ctx.params, (24, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs24,
              sI, sG, sO1, sW), none) =
            (ctx.params, (23, l, cL, sL, nC, nS, g.val, cIdx + 1), sc24, chk, dfs24,
              sI, sG, sO1, sW) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, dfs24, hans0]
        obtain ⟨hBnext, hAnext⟩ := ih (cIdx := cIdx + 1) (subR := 24) (chk := chk) (dfs := dfs24)
          (sI := sI) (sG := sG) (sO := sO1) (sW := sW) (by omega) (by omega) hC hD24
          ⟨hSub.1, hSub.2.1, hlenO, hSub.2.2.2⟩
        rw [hbpEq] at hBnext hAnext
        rw [show (ctx.N * cUnit + 2) + 2 + remFuel =
            ((ctx.N * cUnit + 2) + 1 + remFuel) + 1 by omega]
        refine ⟨.nop hsz24 hact24 (by rw [hnxt24]; exact hBnext.mono_fuel (by omega)), ?_⟩
        rw [acceptCount_nop _ _ _ hact24, hnxt24]
        exact (hBnext.acceptCount_eq_of_le (by omega)).trans hAnext
      · have hch : ctx.C.orChild g c := hansO.mp ho
        have hlc : ctx.C.layer c = l := by have := ctx.C.layer_orChild hgk hch; omega
        have hans1 : ansN = 1 := by simp [ansN, ho]
        have hnxt24 : (circuitDCQM B).next
            ((ctx.params, (24, l, cL, sL, nC, nS, g.val, cIdx), sc24, chk, dfs24,
              sI, sG, sO1, sW), none) =
            (ctx.params, (13, l, cL, sL, nC, nS, g.val, cIdx), sc24,
              (cIdx, 0, 0, 0, 0, 26, false), dfs24, sI, sG, sO1, sW) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, dfs24, hans1]
        set K26 : ℕ :=
          if (bestChildPrefix ctx.C ctx.w g ctx.N).1 && (bestChildPrefix ctx.C ctx.w g ctx.N).2.2
          then 0 else K
        have hqWAnsVal :
            (if ctx.C.Eval c then minTreeWeight ctx.C ctx.w c else 0) ≤ ctx.ValMax := by
          split_ifs with hev
          · obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight ctx.C ctx.w hev
            have hle := proofTree_weight_le_nodeBudget ctx.hnorm ctx.hw_le t
            rw [hlc, ht] at hle
            exact (hle.trans (Nat.mul_le_mul_right ctx.Wmax hnbLe)).trans ctx.treeWMax_le
          · exact Nat.zero_le _
        have hCont26 : ∀ (subR' : ℕ) (dfs' : CDCDfs) (sI' : SInit)
            (sG' : SGate) (sO' : SOr) (sW' : SWeight),
            subR' ≤ 31 → CDCDfsBound ctx.ValMax dfs' →
            CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
              sI' sG' sO' sW' →
            let sc' : CDCScan := (bp.1, bp.2.1, bp.2.2, ctx.w g, eH, eW, tLG, subR')
            let qHitAns : Bool := decide (ctx.C.Eval c)
            let qWAns : ℕ := if ctx.C.Eval c then minTreeWeight ctx.C ctx.w c else 0
            (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
              ctx.Smax ctx.PosMax true (remFuel + 1)
              (ctx.params, (26, l, cL, sL, nC, nS, g.val, cIdx), sc',
                (cIdx, ctx.N, cL, sL, qWAns, 26, qHitAns), dfs', sI', sG', sO', sW') [] ∧
            (circuitDCQM B).acceptCount input (remFuel + 1)
              (ctx.params, (26, l, cL, sL, nC, nS, g.val, cIdx), sc',
                (cIdx, ctx.N, cL, sL, qWAns, 26, qHitAns), dfs', sI', sG', sO', sW') [] = K26 := by
          intro subR' dfs' sI' sG' sO' sW' hsubR' hD' hSub' sc' qHitAns qWAns
          have hS' : CDCScanBound ctx.ValMax sc' := ⟨hbpW, hwgVal, heW, htLG, hsubR'.trans h31⟩
          have hC' : CDCChkBound ctx.ValMax (cIdx, ctx.N, cL, sL, qWAns, 26, qHitAns) :=
            ⟨hciVal, ctx.hValN, hcLVal, hsLVal, hqWAnsVal, h26⟩
          have hsz26 := ctx.state_len_le (lay := (26, l, cL, sL, nC, nS, g.val, cIdx))
            ⟨h26, hLbase⟩ hS' hC' hD' hSub'
          have hact26 : (circuitDCQM B).action
              (ctx.params, (26, l, cL, sL, nC, nS, g.val, cIdx), sc',
                (cIdx, ctx.N, cL, sL, qWAns, 26, qHitAns), dfs', sI', sG', sO', sW') = .nop := by
            simp [circuitDCQM_action, CDCCtx.params_eq]
          have hbpNext : (if qHitAns = true then updateBestChild bp qWAns else bp) =
              bestChildPrefix ctx.C ctx.w g (cIdx + 1) := by
            by_cases hev : ctx.C.Eval c
            · simp only [qHitAns, qWAns, hev, decide_true, ↓reduceIte]
              exact (bestChildPrefix_succ_of_eval ctx.C ctx.w g hciLt hch hev).symm
            · simp only [qHitAns, hev, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact (bestChildPrefix_succ_of_not ctx.C ctx.w g hciLt (fun h => hev h.2)).symm
          set bp1 := bestChildPrefix ctx.C ctx.w g (cIdx + 1)
          have hnxt26 : (circuitDCQM B).next
              ((ctx.params, (26, l, cL, sL, nC, nS, g.val, cIdx), sc',
                (cIdx, ctx.N, cL, sL, qWAns, 26, qHitAns), dfs', sI', sG', sO', sW'), none) =
              (ctx.params, (23, l, cL, sL, nC, nS, g.val, cIdx + 1),
                (bp1.1, bp1.2.1, bp1.2.2, ctx.w g, eH, eW, tLG, subR'),
                (cIdx, ctx.N, cL, sL, qWAns, 26, qHitAns), dfs', sI', sG', sO', sW') := by
            simp only [circuitDCQM_next, CDCCtx.params_eq, OfNat.ofNat_ne_zero, ↓reduceIte,
              Nat.reduceEqDiff, sc', bp1, ← hbpNext]
          obtain ⟨hBnext, hAnext⟩ := ih (cIdx := cIdx + 1) (subR := subR')
            (chk := (cIdx, ctx.N, cL, sL, qWAns, 26, qHitAns)) (dfs := dfs')
            (sI := sI') (sG := sG') (sO := sO') (sW := sW') (by omega) hsubR' hC' hD' hSub'
          refine ⟨.nop hsz26 hact26 (by rw [hnxt26]; exact hBnext), ?_⟩
          rw [acceptCount_nop _ _ _ hact26, hnxt26, hAnext]
        obtain ⟨hB13, hA13⟩ := checkLayer_spec ctx hlLt.le hiso (by omega) hlc hLbase hS24
          (by dsimp only [sc24]; omega) hD24 ⟨hSub.1, hSub.2.1, hlenO, hSub.2.2.2⟩
          (contFuel := remFuel + 1) K26 hCont26
        rw [show (ctx.N * cUnit + 2) + 2 + remFuel =
            (ctx.N * cUnit + 2 + (remFuel + 1)) + 1 by omega]
        refine ⟨.nop hsz24 hact24 (by rw [hnxt24]; exact hB13), ?_⟩
        rw [acceptCount_nop _ _ _ hact24, hnxt24, hA13]
    obtain ⟨hB19, hA19⟩ := orSub_run B hrunO
      (fun so hso => ctx.state_len_le (lay := (19, l, cL, sL, nC, nS, g.val, cIdx))
        ⟨h19, hLbase⟩ hS24 hC hD ⟨hSub.1, hSub.2.1, hso, hSub.2.2.2⟩)
      (by rw [hnxt19]; exact h24spec.1)
    have hB23 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true (ctx.tOr + 1 + ((ctx.N * cUnit + 2) + 2 + remFuel) + 1)
        (ctx.params, (23, l, cL, sL, nC, nS, g.val, cIdx), sc, chk, dfs, sI, sG, sO, sW) [] :=
      .nop hsz23 hact23 (by rw [hnxt23]; exact hB19)
    have hfuelLe : ctx.tOr + 1 + ((ctx.N * cUnit + 2) + 2 + remFuel) + 1 ≤
        (rem + 1) * oUnit + 4 + contFuel := by
      dsimp only [remFuel, oUnit, orScanStepUnit, cUnit]; rw [Nat.add_mul, one_mul]; omega
    refine ⟨hB23.mono_fuel hfuelLe, ?_⟩
    rw [hB23.acceptCount_eq_of_le hfuelLe, acceptCount_nop _ _ _ hact23, hnxt23, hA19, hnxt19,
      h24spec.2]

/-! ### 2. `phase = 10` Per-Kind Dispatch Helpers & `nextLayer_spec` (`phase = 8`) -/

private abbrev NextLayerCont
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    (l gIdx : ℕ) (eH : Bool) (eW tLG contFuel K : ℕ) : Prop :=
  ∀ {cI : ℕ} {sc : CDCScan} {chk : CDCChk} {dfs : CDCDfs}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight},
    cI ≤ ctx.ValMax →
    sc.2.2.2.2.1 = eH → sc.2.2.2.2.2.1 = eW → sc.2.2.2.2.2.2.1 = tLG →
    CDCScanBound ctx.ValMax sc → sc.2.2.2.2.2.2.2 ≤ 31 →
    CDCChkBound ctx.ValMax chk → CDCDfsBound ctx.ValMax dfs →
    CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW →
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true contFuel
      (ctx.params, (8, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        circuitLayerCountPrefix ctx.C (l + 1) gIdx,
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gIdx, gIdx, cI),
        sc, chk, dfs, sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input contFuel
      (ctx.params, (8, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        circuitLayerCountPrefix ctx.C (l + 1) gIdx,
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gIdx, gIdx, cI),
        sc, chk, dfs, sI, sG, sO, sW) [] = K

private theorem nextLayer_phase10_andUnary
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cI eW tLG remFuel K : ℕ} {eH : Bool}
    (hlLt : l < ctx.targetLayer) (hiso : IsMinIsolatingLe ctx.C ctx.w l)
    {gv c : Fin ctx.N} (hgvL : ctx.C.layer gv = l + 1) (hk : ctx.C.kind gv = .and (.unary c))
    {sc : CDCScan} {chk : CDCChk} {dfs : CDCDfs}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight}
    (hLbase : l ≤ ctx.ValMax ∧ circuitLayerCount ctx.C l ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w l ≤ ctx.ValMax ∧
      circuitLayerCountPrefix ctx.C (l + 1) gv.val ≤ ctx.ValMax ∧
      circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val ≤ ctx.ValMax ∧
      gv.val ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (heH : sc.2.2.2.2.1 = eH) (heW : sc.2.2.2.2.2.1 = eW) (htLG : sc.2.2.2.2.2.2.1 = tLG)
    (hS : CDCScanBound ctx.ValMax sc) (hsubR : sc.2.2.2.2.2.2.2 ≤ 31)
    (hC : CDCChkBound ctx.ValMax chk)
    (hD : CDCDfsBound ctx.ValMax (dfs.1, (l + 1, 2, c.val, 0, ctx.w gv)))
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hNext : NextLayerCont ctx l (gv.val + 1) eH eW tLG remFuel K) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      ((ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2) + 2 + remFuel)
      (ctx.params, (10, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        circuitLayerCountPrefix ctx.C (l + 1) gv.val,
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 2, c.val, 0, ctx.w gv)), sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input
      ((ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2) + 2 + remFuel)
      (ctx.params, (10, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        circuitLayerCountPrefix ctx.C (l + 1) gv.val,
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 2, c.val, 0, ctx.w gv)), sI, sG, sO, sW) [] = K := by
  classical
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h11 : 11 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h10 : 10 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C l
  set sL := circuitLayerWeightSum ctx.C ctx.w l
  set nC := circuitLayerCountPrefix ctx.C (l + 1) gv.val
  set nS := circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val
  have hlc : ctx.C.layer c = l := by have := ctx.C.layer_andUnary hk; omega
  have hcVal : c.val ≤ ctx.ValMax := c.isLt.le.trans ctx.hValN
  have hwgVal : ctx.w gv ≤ ctx.ValMax := (ctx.hw_le gv).trans ctx.hValW
  have hnbLe : nodeBudget l ≤ nodeBudget ctx.targetLayer := nodeBudget_mono hlLt.le
  set sc' : CDCScan := (sc.1, sc.2.1, sc.2.2.1, ctx.w gv, sc.2.2.2.2.1, sc.2.2.2.2.2.1,
    sc.2.2.2.2.2.2.1, sc.2.2.2.2.2.2.2)
  have hS' : CDCScanBound ctx.ValMax sc' := ⟨hS.1, hwgVal, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
  have hsz10 := ctx.state_len_le (lay := (10, l, cL, sL, nC, nS, gv.val, cI))
    ⟨h10, hLbase⟩ hS hC hD hSub
  have hact10 : (circuitDCQM B).action
      (ctx.params, (10, l, cL, sL, nC, nS, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 2, c.val, 0, ctx.w gv)), sI, sG, sO, sW) = .nop := by
    simp [circuitDCQM_action, CDCCtx.params_eq]
  have hnxt10 : (circuitDCQM B).next
      ((ctx.params, (10, l, cL, sL, nC, nS, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 2, c.val, 0, ctx.w gv)), sI, sG, sO, sW), none) =
      (ctx.params, (13, l, cL, sL, nC, nS, gv.val, cI), sc',
        (c.val, 0, 0, 0, 0, 11, false), (dfs.1, (l + 1, 2, c.val, 0, ctx.w gv)),
        sI, sG, sO, sW) := by
    simp [circuitDCQM_next, CDCCtx.params_eq, sc']
  have hqWVal : (if ctx.C.Eval c then minTreeWeight ctx.C ctx.w c else 0) ≤ ctx.ValMax := by
    split_ifs with hev
    · obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight ctx.C ctx.w hev
      have hle := proofTree_weight_le_nodeBudget ctx.hnorm ctx.hw_le t
      rw [hlc, ht] at hle
      exact (hle.trans (Nat.mul_le_mul_right ctx.Wmax hnbLe)).trans ctx.treeWMax_le
    · exact Nat.zero_le _
  have hCont11 : ∀ (subR' : ℕ) (dfs' : CDCDfs) (sI' : SInit) (sG' : SGate)
      (sO' : SOr) (sW' : SWeight),
      subR' ≤ 31 → CDCDfsBound ctx.ValMax dfs' →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI' sG' sO' sW' →
      let sc11 : CDCScan := (sc'.1, sc'.2.1, sc'.2.2.1, sc'.2.2.2.1, sc'.2.2.2.2.1,
        sc'.2.2.2.2.2.1, sc'.2.2.2.2.2.2.1, subR')
      let qHitAns : Bool := decide (ctx.C.Eval c)
      let qWAns : ℕ := if ctx.C.Eval c then minTreeWeight ctx.C ctx.w c else 0
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true (remFuel + 1)
        (ctx.params, (11, l, cL, sL, nC, nS, gv.val, cI), sc11,
          (c.val, ctx.N, cL, sL, qWAns, 11, qHitAns), dfs', sI', sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input (remFuel + 1)
        (ctx.params, (11, l, cL, sL, nC, nS, gv.val, cI), sc11,
          (c.val, ctx.N, cL, sL, qWAns, 11, qHitAns), dfs', sI', sG', sO', sW') [] = K := by
    intro subR' dfs' sI' sG' sO' sW' hsubR' hD' hSub' sc11 qHitAns qWAns
    have hS11 : CDCScanBound ctx.ValMax sc11 :=
      ⟨hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hsubR'.trans h31⟩
    have hC11 : CDCChkBound ctx.ValMax (c.val, ctx.N, cL, sL, qWAns, 11, qHitAns) :=
      ⟨hcVal, ctx.hValN, hLbase.2.1, hLbase.2.2.1, hqWVal, h11⟩
    have hsz11 := ctx.state_len_le (lay := (11, l, cL, sL, nC, nS, gv.val, cI))
      ⟨h11, hLbase⟩ hS11 hC11 hD' hSub'
    have hact11 : (circuitDCQM B).action
        (ctx.params, (11, l, cL, sL, nC, nS, gv.val, cI), sc11,
          (c.val, ctx.N, cL, sL, qWAns, 11, qHitAns), dfs', sI', sG', sO', sW') = .nop := by
      simp [circuitDCQM_action, CDCCtx.params_eq]
    have hnC' : (if qHitAns = true then nC + 1 else nC) =
        circuitLayerCountPrefix ctx.C (l + 1) (gv.val + 1) := by
      dsimp only [nC, qHitAns]; rw [circuitLayerCountPrefix_succ ctx.C (l + 1) gv.isLt]
      by_cases hc : ctx.C.Eval c
      · have hg : ctx.C.Eval gv := (ctx.C.eval_andUnary hk).mpr hc
        simp [hc, hg, hgvL]
      · have hg : ¬ ctx.C.Eval gv := fun h => hc ((ctx.C.eval_andUnary hk).mp h)
        simp [hc, hg]
    have hnS' : (if qHitAns = true then nS + ctx.w gv + qWAns else nS) =
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gv.val + 1) := by
      dsimp only [nS, qHitAns, qWAns]
      rw [circuitLayerWeightSumPrefix_succ ctx.C ctx.w (l + 1) gv.isLt]
      by_cases hc : ctx.C.Eval c
      · have hg : ctx.C.Eval gv := (ctx.C.eval_andUnary hk).mpr hc
        have hmw := minTreeWeight_andUnary ctx.C ctx.w hk hc
        simp [hc, hg, hgvL, hmw, Nat.add_assoc]
      · have hg : ¬ ctx.C.Eval gv := fun h => hc ((ctx.C.eval_andUnary hk).mp h)
        simp [hc, hg]
    have hnxt11 : (circuitDCQM B).next
        ((ctx.params, (11, l, cL, sL, nC, nS, gv.val, cI), sc11,
          (c.val, ctx.N, cL, sL, qWAns, 11, qHitAns), dfs', sI', sG', sO', sW'), none) =
        (ctx.params, (8, l, cL, sL,
          circuitLayerCountPrefix ctx.C (l + 1) (gv.val + 1),
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gv.val + 1), gv.val + 1, cI),
          sc11, (c.val, ctx.N, cL, sL, qWAns, 11, qHitAns), dfs', sI', sG', sO', sW') := by
      simp only [circuitDCQM_next, CDCCtx.params_eq, OfNat.ofNat_ne_zero, ↓reduceIte,
        Nat.reduceEqDiff,
        sc11, sc', hnC', hnS']
    obtain ⟨hBn, hAn⟩ := hNext (sc := sc11) hLbase.2.2.2.2.2.2 heH heW htLG hS11 hsubR' hC11 hD'
      hSub'
    refine ⟨.nop hsz11 hact11 (by rw [hnxt11]; exact hBn), ?_⟩
    rw [acceptCount_nop _ _ _ hact11, hnxt11, hAn]
  obtain ⟨hB13, hA13⟩ := checkLayer_spec ctx hlLt.le hiso (by omega) hlc hLbase hS' hsubR hD hSub
    (contFuel := remFuel + 1) K hCont11
  rw [show (ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2) + 2 + remFuel =
      (ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + (remFuel + 1)) + 1 by
    omega]
  refine ⟨.nop hsz10 hact10 (by rw [hnxt10]; exact hB13), ?_⟩
  rw [acceptCount_nop _ _ _ hact10, hnxt10, hA13]

private theorem nextLayer_phase10_andBinary
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l cI eW tLG remFuel K : ℕ} {eH : Bool}
    (hlLt : l < ctx.targetLayer) (hiso : IsMinIsolatingLe ctx.C ctx.w l)
    {gv c1 c2 : Fin ctx.N} (hgvL : ctx.C.layer gv = l + 1)
    (hk : ctx.C.kind gv = .and (.binary c1 c2))
    {sc : CDCScan} {chk : CDCChk} {dfs : CDCDfs}
    {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight}
    (hLbase : l ≤ ctx.ValMax ∧ circuitLayerCount ctx.C l ≤ ctx.ValMax ∧
      circuitLayerWeightSum ctx.C ctx.w l ≤ ctx.ValMax ∧
      circuitLayerCountPrefix ctx.C (l + 1) gv.val ≤ ctx.ValMax ∧
      circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val ≤ ctx.ValMax ∧
      gv.val ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax)
    (heH : sc.2.2.2.2.1 = eH) (heW : sc.2.2.2.2.2.1 = eW) (htLG : sc.2.2.2.2.2.2.1 = tLG)
    (hS : CDCScanBound ctx.ValMax sc) (hsubR : sc.2.2.2.2.2.2.2 ≤ 31)
    (hC : CDCChkBound ctx.ValMax chk)
    (hD : CDCDfsBound ctx.ValMax (dfs.1, (l + 1, 3, c1.val, c2.val, ctx.w gv)))
    (hSub : CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
      sI sG sO sW)
    (hNext : NextLayerCont ctx l (gv.val + 1) eH eW tLG remFuel K) :
    (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
      ctx.Smax ctx.PosMax true
      (2 * (ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2) + 4 + remFuel)
      (ctx.params, (10, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        circuitLayerCountPrefix ctx.C (l + 1) gv.val,
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 3, c1.val, c2.val, ctx.w gv)), sI, sG, sO, sW) [] ∧
    (circuitDCQM B).acceptCount input
      (2 * (ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2) + 4 + remFuel)
      (ctx.params, (10, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
        circuitLayerCountPrefix ctx.C (l + 1) gv.val,
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 3, c1.val, c2.val, ctx.w gv)), sI, sG, sO, sW) [] = K := by
  classical
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h25 : 25 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h12 : 12 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h10 : 10 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C l
  set sL := circuitLayerWeightSum ctx.C ctx.w l
  set nC := circuitLayerCountPrefix ctx.C (l + 1) gv.val
  set nS := circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gv.val
  set chkF := ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2
  have hlr := ctx.C.layer_andBinary hk
  have hlc1 : ctx.C.layer c1 = l := by omega
  have hlc2 : ctx.C.layer c2 = l := by omega
  have hc1Val : c1.val ≤ ctx.ValMax := c1.isLt.le.trans ctx.hValN
  have hc2Val : c2.val ≤ ctx.ValMax := c2.isLt.le.trans ctx.hValN
  have hwgVal : ctx.w gv ≤ ctx.ValMax := (ctx.hw_le gv).trans ctx.hValW
  have hnbLe : nodeBudget l ≤ nodeBudget ctx.targetLayer := nodeBudget_mono hlLt.le
  have hLbase2 : l ≤ ctx.ValMax ∧ cL ≤ ctx.ValMax ∧ sL ≤ ctx.ValMax ∧
      nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ gv.val ≤ ctx.ValMax ∧ c2.val ≤ ctx.ValMax :=
    ⟨hLbase.1, hLbase.2.1, hLbase.2.2.1, hLbase.2.2.2.1, hLbase.2.2.2.2.1,
      hLbase.2.2.2.2.2.1, hc2Val⟩
  set sc' : CDCScan := (sc.1, sc.2.1, sc.2.2.1, ctx.w gv, sc.2.2.2.2.1, sc.2.2.2.2.2.1,
    sc.2.2.2.2.2.2.1, sc.2.2.2.2.2.2.2)
  have hS' : CDCScanBound ctx.ValMax sc' := ⟨hS.1, hwgVal, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2⟩
  have hsz10 := ctx.state_len_le (lay := (10, l, cL, sL, nC, nS, gv.val, cI))
    ⟨h10, hLbase⟩ hS hC hD hSub
  have hact10 : (circuitDCQM B).action
      (ctx.params, (10, l, cL, sL, nC, nS, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 3, c1.val, c2.val, ctx.w gv)), sI, sG, sO, sW) = .nop := by
    simp [circuitDCQM_action, CDCCtx.params_eq]
  have hnxt10 : (circuitDCQM B).next
      ((ctx.params, (10, l, cL, sL, nC, nS, gv.val, cI),
        sc, chk, (dfs.1, (l + 1, 3, c1.val, c2.val, ctx.w gv)), sI, sG, sO, sW), none) =
      (ctx.params, (13, l, cL, sL, nC, nS, gv.val, c2.val), sc',
        (c1.val, 0, 0, 0, 0, 12, false), (dfs.1, (l + 1, 3, c1.val, c2.val, ctx.w gv)),
        sI, sG, sO, sW) := by
    simp [circuitDCQM_next, CDCCtx.params_eq, sc']
  have hminVal : ∀ c : Fin ctx.N, ctx.C.layer c = l →
      (if ctx.C.Eval c then minTreeWeight ctx.C ctx.w c else 0) ≤ ctx.ValMax := by
    intro c hlc
    split_ifs with hev
    · obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight ctx.C ctx.w hev
      have hle := proofTree_weight_le_nodeBudget ctx.hnorm ctx.hw_le t
      rw [hlc, ht] at hle
      exact (hle.trans (Nat.mul_le_mul_right ctx.Wmax hnbLe)).trans ctx.treeWMax_le
    · exact Nat.zero_le _
  have hCont12 : ∀ (subR1 : ℕ) (dfs1 : CDCDfs) (sI1 : SInit) (sG1 : SGate)
      (sO1 : SOr) (sW1 : SWeight),
      subR1 ≤ 31 → CDCDfsBound ctx.ValMax dfs1 →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI1 sG1 sO1 sW1 →
      let sc12 : CDCScan := (sc'.1, sc'.2.1, sc'.2.2.1, sc'.2.2.2.1, sc'.2.2.2.2.1,
        sc'.2.2.2.2.2.1, sc'.2.2.2.2.2.2.1, subR1)
      let qH1 : Bool := decide (ctx.C.Eval c1)
      let qW1 : ℕ := if ctx.C.Eval c1 then minTreeWeight ctx.C ctx.w c1 else 0
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true (chkF + 2 + remFuel)
        (ctx.params, (12, l, cL, sL, nC, nS, gv.val, c2.val), sc12,
          (c1.val, ctx.N, cL, sL, qW1, 12, qH1), dfs1, sI1, sG1, sO1, sW1) [] ∧
      (circuitDCQM B).acceptCount input (chkF + 2 + remFuel)
        (ctx.params, (12, l, cL, sL, nC, nS, gv.val, c2.val), sc12,
          (c1.val, ctx.N, cL, sL, qW1, 12, qH1), dfs1, sI1, sG1, sO1, sW1) [] = K := by
    intro subR1 dfs1 sI1 sG1 sO1 sW1 hsubR1 hD1 hSub1 sc12 qH1 qW1
    have hS12 : CDCScanBound ctx.ValMax sc12 :=
      ⟨hS'.1, hS'.2.1, hS'.2.2.1, hS'.2.2.2.1, hsubR1.trans h31⟩
    have hC12 : CDCChkBound ctx.ValMax (c1.val, ctx.N, cL, sL, qW1, 12, qH1) :=
      ⟨hc1Val, ctx.hValN, hLbase.2.1, hLbase.2.2.1, hminVal c1 hlc1, h12⟩
    have hsz12 := ctx.state_len_le (lay := (12, l, cL, sL, nC, nS, gv.val, c2.val))
      ⟨h12, hLbase2⟩ hS12 hC12 hD1 hSub1
    have hact12 : (circuitDCQM B).action
        (ctx.params, (12, l, cL, sL, nC, nS, gv.val, c2.val), sc12,
          (c1.val, ctx.N, cL, sL, qW1, 12, qH1), dfs1, sI1, sG1, sO1, sW1) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params_eq]
    by_cases hc1 : ctx.C.Eval c1
    · have hqH1 : qH1 = true := by simp [qH1, hc1]
      have hqW1 : qW1 = minTreeWeight ctx.C ctx.w c1 := by simp [qW1, hc1]
      set sc12b : CDCScan := (sc12.1, qW1, sc12.2.2.1, ctx.w gv, sc'.2.2.2.2.1,
        sc'.2.2.2.2.2.1, sc'.2.2.2.2.2.2.1, subR1)
      have hS12b : CDCScanBound ctx.ValMax sc12b :=
        ⟨hminVal c1 hlc1, hwgVal, hS'.2.2.1, hS'.2.2.2.1, hsubR1.trans h31⟩
      have hnxt12 : (circuitDCQM B).next
          ((ctx.params, (12, l, cL, sL, nC, nS, gv.val, c2.val), sc12,
            (c1.val, ctx.N, cL, sL, qW1, 12, qH1), dfs1, sI1, sG1, sO1, sW1), none) =
          (ctx.params, (13, l, cL, sL, nC, nS, gv.val, c2.val), sc12b,
            (c2.val, 0, 0, 0, 0, 25, false), dfs1, sI1, sG1, sO1, sW1) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, hqH1, sc12, sc12b, sc']
      have hCont25 : ∀ (subR2 : ℕ) (dfs2 : CDCDfs) (sI2 : SInit) (sG2 : SGate)
          (sO2 : SOr) (sW2 : SWeight),
          subR2 ≤ 31 → CDCDfsBound ctx.ValMax dfs2 →
          CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
            sI2 sG2 sO2 sW2 →
          let sc25 : CDCScan := (sc12b.1, sc12b.2.1, sc12b.2.2.1, sc12b.2.2.2.1,
            sc12b.2.2.2.2.1, sc12b.2.2.2.2.2.1, sc12b.2.2.2.2.2.2.1, subR2)
          let qH2 : Bool := decide (ctx.C.Eval c2)
          let qW2 : ℕ := if ctx.C.Eval c2 then minTreeWeight ctx.C ctx.w c2 else 0
          (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (remFuel + 1)
            (ctx.params, (25, l, cL, sL, nC, nS, gv.val, c2.val), sc25,
              (c2.val, ctx.N, cL, sL, qW2, 25, qH2), dfs2, sI2, sG2, sO2, sW2) [] ∧
          (circuitDCQM B).acceptCount input (remFuel + 1)
            (ctx.params, (25, l, cL, sL, nC, nS, gv.val, c2.val), sc25,
              (c2.val, ctx.N, cL, sL, qW2, 25, qH2), dfs2, sI2, sG2, sO2, sW2) [] = K := by
        intro subR2 dfs2 sI2 sG2 sO2 sW2 hsubR2 hD2 hSub2 sc25 qH2 qW2
        have hS25 : CDCScanBound ctx.ValMax sc25 :=
          ⟨hS12b.1, hS12b.2.1, hS12b.2.2.1, hS12b.2.2.2.1, hsubR2.trans h31⟩
        have hC25 : CDCChkBound ctx.ValMax (c2.val, ctx.N, cL, sL, qW2, 25, qH2) :=
          ⟨hc2Val, ctx.hValN, hLbase.2.1, hLbase.2.2.1, hminVal c2 hlc2, h25⟩
        have hsz25 := ctx.state_len_le (lay := (25, l, cL, sL, nC, nS, gv.val, c2.val))
          ⟨h25, hLbase2⟩ hS25 hC25 hD2 hSub2
        have hact25 : (circuitDCQM B).action
            (ctx.params, (25, l, cL, sL, nC, nS, gv.val, c2.val), sc25,
              (c2.val, ctx.N, cL, sL, qW2, 25, qH2), dfs2, sI2, sG2, sO2, sW2) = .nop := by
          simp [circuitDCQM_action, CDCCtx.params_eq]
        have hnC' : (if qH2 = true then nC + 1 else nC) =
            circuitLayerCountPrefix ctx.C (l + 1) (gv.val + 1) := by
          dsimp only [nC, qH2]; rw [circuitLayerCountPrefix_succ ctx.C (l + 1) gv.isLt]
          by_cases hc2 : ctx.C.Eval c2
          · have hg : ctx.C.Eval gv := (ctx.C.eval_andBinary hk).mpr ⟨hc1, hc2⟩
            simp [hc2, hg, hgvL]
          · have hg : ¬ ctx.C.Eval gv := fun h => hc2 ((ctx.C.eval_andBinary hk).mp h).2
            simp [hc2, hg]
        have hnS' : (if qH2 = true then nS + ctx.w gv + qW1 + qW2 else nS) =
            circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gv.val + 1) := by
          dsimp only [nS, qH2, qW2]
          rw [circuitLayerWeightSumPrefix_succ ctx.C ctx.w (l + 1) gv.isLt]
          by_cases hc2 : ctx.C.Eval c2
          · have hg : ctx.C.Eval gv := (ctx.C.eval_andBinary hk).mpr ⟨hc1, hc2⟩
            have hmw := minTreeWeight_andBinary ctx.C ctx.w hk hc1 hc2
            simp [hc2, hg, hgvL, hqW1, hmw, Nat.add_assoc]
          · have hg : ¬ ctx.C.Eval gv := fun h => hc2 ((ctx.C.eval_andBinary hk).mp h).2
            simp [hc2, hg]
        have hnxt25 : (circuitDCQM B).next
            ((ctx.params, (25, l, cL, sL, nC, nS, gv.val, c2.val), sc25,
              (c2.val, ctx.N, cL, sL, qW2, 25, qH2), dfs2, sI2, sG2, sO2, sW2), none) =
            (ctx.params, (8, l, cL, sL,
              circuitLayerCountPrefix ctx.C (l + 1) (gv.val + 1),
              circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gv.val + 1), gv.val + 1, c2.val),
              sc25, (c2.val, ctx.N, cL, sL, qW2, 25, qH2), dfs2, sI2, sG2, sO2, sW2) := by
          simp only [circuitDCQM_next, CDCCtx.params_eq, OfNat.ofNat_ne_zero, ↓reduceIte,
            Nat.reduceEqDiff,
            sc25, sc12b, hnC', hnS']
        obtain ⟨hBn, hAn⟩ := hNext (sc := sc25) hc2Val heH heW htLG hS25 hsubR2 hC25 hD2 hSub2
        refine ⟨.nop hsz25 hact25 (by rw [hnxt25]; exact hBn), ?_⟩
        rw [acceptCount_nop _ _ _ hact25, hnxt25, hAn]
      obtain ⟨hB13b, hA13b⟩ := checkLayer_spec ctx hlLt.le hiso (by omega) hlc2 hLbase2 hS12b
        hsubR1 hD1 hSub1 (contFuel := remFuel + 1) K hCont25
      rw [show chkF + 2 + remFuel = (chkF + (remFuel + 1)) + 1 by omega]
      refine ⟨.nop hsz12 hact12 (by rw [hnxt12]; exact hB13b), ?_⟩
      rw [acceptCount_nop _ _ _ hact12, hnxt12, hA13b]
    · have hqH1 : qH1 = false := by simp [qH1, hc1]
      have hgNot : ¬ ctx.C.Eval gv := fun h => hc1 ((ctx.C.eval_andBinary hk).mp h).1
      have hnCEq : nC = circuitLayerCountPrefix ctx.C (l + 1) (gv.val + 1) := by
        dsimp only [nC]; rw [circuitLayerCountPrefix_succ ctx.C (l + 1) gv.isLt]; simp [hgNot]
      have hnSEq : nS = circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gv.val + 1) := by
        dsimp only [nS]; rw [circuitLayerWeightSumPrefix_succ ctx.C ctx.w (l + 1) gv.isLt]
        simp [hgNot]
      have hnxt12 : (circuitDCQM B).next
          ((ctx.params, (12, l, cL, sL, nC, nS, gv.val, c2.val), sc12,
            (c1.val, ctx.N, cL, sL, qW1, 12, qH1), dfs1, sI1, sG1, sO1, sW1), none) =
          (ctx.params, (8, l, cL, sL,
            circuitLayerCountPrefix ctx.C (l + 1) (gv.val + 1),
            circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gv.val + 1), gv.val + 1, c2.val),
            sc12, (c1.val, ctx.N, cL, sL, qW1, 12, qH1), dfs1, sI1, sG1, sO1, sW1) := by
        simp [circuitDCQM_next, CDCCtx.params_eq, hqH1, hnCEq, hnSEq]
      obtain ⟨hBn, hAn⟩ := hNext (sc := sc12) hc2Val heH heW htLG hS12 hsubR1 hC12 hD1 hSub1
      rw [show chkF + 2 + remFuel = (chkF + 1 + remFuel) + 1 by omega]
      refine ⟨.nop hsz12 hact12 (by rw [hnxt12]; exact hBn.mono_fuel (by omega)), ?_⟩
      rw [acceptCount_nop _ _ _ hact12, hnxt12]
      exact (hBn.acceptCount_eq_of_le (by omega)).trans hAn
  obtain ⟨hB13a, hA13a⟩ := checkLayer_spec ctx hlLt.le hiso (by omega) hlc1 hLbase2 hS' hsubR
    hD hSub (contFuel := chkF + 2 + remFuel) K hCont12
  rw [show 2 * chkF + 4 + remFuel = (chkF + (chkF + 2 + remFuel) + 1) + 1 by omega]
  refine ⟨.nop hsz10 hact10 (by rw [hnxt10]; exact hB13a.mono_fuel (by omega)), ?_⟩
  rw [acceptCount_nop _ _ _ hact10, hnxt10]
  exact (hB13a.acceptCount_eq_of_le (by omega)).trans hA13a

/-- Layer transition scanner (`phase = 8`): starting at gate index `gIdx` with exact prefix
tallies `(circuitLayerCountPrefix C (l+1) gIdx, circuitLayerWeightSumPrefix C w (l+1) gIdx)` and
no ties among OR gates `< gIdx`, scans `g = gIdx, …, N - 1` and advances to `phase = 5` at layer
`l + 1` iff every evaluating OR gate at layer `l + 1` with index `≥ gIdx` has no tie. -/
theorem nextLayer_spec
    (ctx : CDCCtx E SInit SGate SOr SWeight encE encI encG encO encW B input)
    {l eW tLG : ℕ} {eH : Bool}
    (hlLt : l < ctx.targetLayer) (hiso : IsMinIsolatingLe ctx.C ctx.w l)
    (heW : eW ≤ ctx.ValMax) (htLG : tLG ≤ ctx.ValMax)
    {contFuel : ℕ} (K : ℕ)
    (hCont : (∀ x : Fin ctx.N, ctx.C.layer x = l + 1 → ctx.C.kind x = .or → ctx.C.Eval x →
        (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) →
      ∀ (sc' : CDCScan) (chk' : CDCChk) (dfs' : CDCDfs)
        (sI' : SInit) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
      sc'.2.2.2.2.1 = eH → sc'.2.2.2.2.2.1 = eW → sc'.2.2.2.2.2.2.1 = tLG →
      CDCScanBound ctx.ValMax sc' → sc'.2.2.2.2.2.2.2 ≤ 31 →
      CDCChkBound ctx.ValMax chk' → CDCDfsBound ctx.ValMax dfs' →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI' sG' sO' sW' →
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true contFuel
        (ctx.params, (5, l + 1, circuitLayerCount ctx.C (l + 1),
          circuitLayerWeightSum ctx.C ctx.w (l + 1), 0, 0, 0, 0),
          sc', chk', dfs', sI', sG', sO', sW') [] ∧
      (circuitDCQM B).acceptCount input contFuel
        (ctx.params, (5, l + 1, circuitLayerCount ctx.C (l + 1),
          circuitLayerWeightSum ctx.C ctx.w (l + 1), 0, 0, 0, 0),
          sc', chk', dfs', sI', sG', sO', sW') [] = K)
    (rem : ℕ) :
    ∀ {gIdx cI : ℕ} {sc : CDCScan} {chk : CDCChk} {dfs : CDCDfs}
      {sI : SInit} {sG : SGate} {sO : SOr} {sW : SWeight},
      gIdx + rem = ctx.N →
      (∀ x : Fin ctx.N, x.val < gIdx → ctx.C.layer x = l + 1 → ctx.C.kind x = .or → ctx.C.Eval x →
        (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) →
      cI ≤ ctx.ValMax →
      sc.2.2.2.2.1 = eH → sc.2.2.2.2.2.1 = eW → sc.2.2.2.2.2.2.1 = tLG →
      CDCScanBound ctx.ValMax sc → sc.2.2.2.2.2.2.2 ≤ 31 →
      CDCChkBound ctx.ValMax chk → CDCDfsBound ctx.ValMax dfs →
      CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
        sI sG sO sW →
      (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true
        (rem * nextLayerStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
        (ctx.params, (8, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          circuitLayerCountPrefix ctx.C (l + 1) gIdx,
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gIdx, gIdx, cI),
          sc, chk, dfs, sI, sG, sO, sW) [] ∧
      (circuitDCQM B).acceptCount input
        (rem * nextLayerStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2 + contFuel)
        (ctx.params, (8, l, circuitLayerCount ctx.C l, circuitLayerWeightSum ctx.C ctx.w l,
          circuitLayerCountPrefix ctx.C (l + 1) gIdx,
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gIdx, gIdx, cI),
          sc, chk, dfs, sI, sG, sO, sW) [] =
      @ite _ (∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
          ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false)
        (Classical.propDecidable _) K 0 := by
  classical
  have h31 : 31 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h20 : 20 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h18 : 18 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h10 : 10 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h9 : 9 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  have h8 : 8 ≤ ctx.ValMax := by have := ctx.hVal32; omega
  set cL := circuitLayerCount ctx.C l
  set sL := circuitLayerWeightSum ctx.C ctx.w l
  set nlUnit := nextLayerStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  set oUnit := orScanStepUnit ctx.N l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight
  set chkF := ctx.N * chkStepUnit l ctx.bitsN ctx.tGate ctx.tOr ctx.tWeight + 2
  have hlVal : l ≤ ctx.ValMax := (hlLt.le.trans ctx.htargetLayer_le).trans ctx.hValLay
  have hl1Val : l + 1 ≤ ctx.ValMax :=
    (Nat.succ_le_of_lt (hlLt.trans_le ctx.htargetLayer_le)).trans ctx.hValLay
  have hcLVal : cL ≤ ctx.ValMax := by
    dsimp only [cL]; rw [← circuitLayerCountPrefix_all]
    exact (circuitLayerCountPrefix_le _ _ le_rfl).trans ctx.hValN
  have hsLVal : sL ≤ ctx.ValMax := by
    dsimp only [sL]; rw [← circuitLayerWeightSumPrefix_all]
    exact ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le l le_rfl).trans
      (Nat.mul_le_mul_left ctx.N (Nat.mul_le_mul_right ctx.Wmax
        (nodeBudget_mono hlLt.le)))).trans ctx.hValSum
  induction rem with
  | zero =>
    intro gIdx cI sc chk dfs sI sG sO sW hg hPrev hcI hscE hscW hscT hS hsubR hC hD hSub
    have hgN : gIdx = ctx.N := by omega
    subst hgN
    have hnCVal : circuitLayerCountPrefix ctx.C (l + 1) ctx.N ≤ ctx.ValMax :=
      (circuitLayerCountPrefix_le _ _ le_rfl).trans ctx.hValN
    have hnSVal : circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) ctx.N ≤ ctx.ValMax :=
      ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le (l + 1) le_rfl).trans
        (Nat.mul_le_mul_left ctx.N (Nat.mul_le_mul_right ctx.Wmax
          (nodeBudget_mono hlLt)))).trans ctx.hValSum
    have hsz8 := ctx.state_len_le
      (lay := (8, l, cL, sL, circuitLayerCountPrefix ctx.C (l + 1) ctx.N,
        circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) ctx.N, ctx.N, cI))
      ⟨h8, hlVal, hcLVal, hsLVal, hnCVal, hnSVal, ctx.hValN, hcI⟩ hS hC hD hSub
    have hact8 : (circuitDCQM B).action
        (ctx.params, (8, l, cL, sL, circuitLayerCountPrefix ctx.C (l + 1) ctx.N,
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) ctx.N, ctx.N, cI),
          sc, chk, dfs, sI, sG, sO, sW) = .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    have hnxt8 : (circuitDCQM B).next
        ((ctx.params, (8, l, cL, sL, circuitLayerCountPrefix ctx.C (l + 1) ctx.N,
          circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) ctx.N, ctx.N, cI),
          sc, chk, dfs, sI, sG, sO, sW), none) =
        (ctx.params, (5, l + 1, circuitLayerCount ctx.C (l + 1),
          circuitLayerWeightSum ctx.C ctx.w (l + 1), 0, 0, 0, 0),
          sc, chk, dfs, sI, sG, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, circuitLayerCountPrefix_all,
        circuitLayerWeightSumPrefix_all]
    have hAll : ∀ x : Fin ctx.N, ctx.C.layer x = l + 1 → ctx.C.kind x = .or → ctx.C.Eval x →
        (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false := fun x => hPrev x x.isLt
    obtain ⟨hBc, hAc⟩ := hCont hAll sc chk dfs sI sG sO sW hscE hscW hscT hS hsubR hC hD hSub
    have hVac : ∀ x : Fin ctx.N, ctx.N ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
        ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false := fun x hge =>
      absurd hge (not_le.mpr x.isLt)
    have hite : @ite _ (∀ x : Fin ctx.N, ctx.N ≤ x.val → ctx.C.layer x = l + 1 →
        ctx.C.kind x = .or → ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false)
        (Classical.propDecidable _) K 0 = K := by
      simp only [eq_true hVac, ↓reduceIte]
    simp only [zero_mul, zero_add]
    rw [hite, show 2 + contFuel = (contFuel + 1) + 1 by omega]
    refine ⟨.nop hsz8 hact8 (by rw [hnxt8]; exact hBc.mono_fuel (by omega)), ?_⟩
    rw [acceptCount_nop _ _ _ hact8, hnxt8]
    exact (hBc.acceptCount_eq_of_le (by omega)).trans hAc
  | succ rem ih =>
    intro gIdx cI sc chk dfs sI sG sO sW hg hPrev hcI hscE hscW hscT hS hsubR hC hD hSub
    have hgLt : gIdx < ctx.N := by omega
    set gv : Fin ctx.N := ⟨gIdx, hgLt⟩
    set nC := circuitLayerCountPrefix ctx.C (l + 1) gIdx
    set nS := circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) gIdx
    set remFuel : ℕ := rem * nlUnit + 2 + contFuel
    have hgVal : gIdx ≤ ctx.ValMax := hgLt.le.trans ctx.hValN
    have hnCVal : nC ≤ ctx.ValMax :=
      ((circuitLayerCountPrefix_le _ _ hgLt.le).trans hgLt.le).trans ctx.hValN
    have hnSVal : nS ≤ ctx.ValMax :=
      ((circuitLayerWeightSumPrefix_le ctx.C ctx.hnorm ctx.hw_le (l + 1) hgLt.le).trans
        (Nat.mul_le_mul hgLt.le (Nat.mul_le_mul_right ctx.Wmax
          (nodeBudget_mono hlLt)))).trans ctx.hValSum
    have hLbase : l ≤ ctx.ValMax ∧ cL ≤ ctx.ValMax ∧ sL ≤ ctx.ValMax ∧
        nC ≤ ctx.ValMax ∧ nS ≤ ctx.ValMax ∧ gIdx ≤ ctx.ValMax ∧ cI ≤ ctx.ValMax :=
      ⟨hlVal, hcLVal, hsLVal, hnCVal, hnSVal, hgVal, hcI⟩
    set sc9 : CDCScan := (sc.1, sc.2.1, sc.2.2.1, sc.2.2.2.1, sc.2.2.2.2.1, sc.2.2.2.2.2.1,
      sc.2.2.2.2.2.2.1, 9)
    have hS9 : CDCScanBound ctx.ValMax sc9 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h9⟩
    have hsz8 := ctx.state_len_le (lay := (8, l, cL, sL, nC, nS, gIdx, cI))
      ⟨h8, hLbase⟩ hS hC hD hSub
    have hact8 : (circuitDCQM B).action
        (ctx.params, (8, l, cL, sL, nC, nS, gIdx, cI), sc, chk, dfs, sI, sG, sO, sW) = .nop := by
      simp [circuitDCQM_action, CDCCtx.params_eq]
    have hnxt8 : (circuitDCQM B).next
        ((ctx.params, (8, l, cL, sL, nC, nS, gIdx, cI), sc, chk, dfs, sI, sG, sO, sW), none) =
        (ctx.params, (18, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs,
          sI, B.startGate (ctx.env, gIdx), sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, hgLt, sc9]
    obtain ⟨sG1, hrunG, hansG⟩ := ctx.hGate gv
    obtain ⟨hdG, hlenG⟩ := CDCCtx.detSubRun_end_len hrunG
    rcases hgt : gateKindTuple ctx.C gv with ⟨glv, gtv, gc1v, gc2v⟩
    obtain ⟨hglv, hgtv, hgc1v, hgc2v⟩ := gateKindTuple_bounds ctx.C gv hgt
    rw [hgt] at hansG
    set dfs9 : CDCDfs := (dfs.1, (glv, gtv, gc1v, gc2v, dfs.2.2.2.2.2))
    have hglvVal : glv ≤ ctx.ValMax := by rw [hglv]; exact (ctx.hlayer_le gv).trans ctx.hValLay
    have hD9 : CDCDfsBound ctx.ValMax dfs9 :=
      ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hglvVal,
        hgtv.trans (by have := ctx.hVal32; omega), hgc1v.le.trans ctx.hValN,
        hgc2v.le.trans ctx.hValN, hD.2.2.2.2.2.2.2.2⟩
    have hnxt18 : (circuitDCQM B).next
        ((ctx.params, (18, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs, sI, sG1, sO, sW), none) =
        (ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9, sI, sG1, sO, sW) := by
      simp [circuitDCQM_next, CDCCtx.params_eq, hdG, hansG, sc9, dfs9]
    have hsz9 := ctx.state_len_le (lay := (9, l, cL, sL, nC, nS, gIdx, cI))
      ⟨h9, hLbase⟩ hS9 hC hD9 ⟨hSub.1, hlenG, hSub.2.2⟩
    have hact9 : (circuitDCQM B).action
        (ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9, sI, sG1, sO, sW) =
        .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
    set targetK : ℕ :=
      @ite _ (∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
          ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false)
        (Classical.propDecidable _) K 0
    set f9 : ℕ := ctx.tWeight + ctx.N * oUnit + 2 * chkF + 10 + remFuel
    have h9spec :
        (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
          ctx.Smax ctx.PosMax true f9
          (ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9, sI, sG1, sO, sW) [] ∧
        (circuitDCQM B).acceptCount input f9
          (ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9, sI, sG1, sO, sW) [] =
          targetK := by
      by_cases hLayEq : ctx.C.layer gv = l + 1
      · have hglvEq : glv = l + 1 := hglv.trans hLayEq
        set sc10 : CDCScan := (sc9.1, sc9.2.1, sc9.2.2.1, sc9.2.2.2.1, sc9.2.2.2.2.1,
          sc9.2.2.2.2.2.1, sc9.2.2.2.2.2.2.1, 10)
        have hS10 : CDCScanBound ctx.ValMax sc10 := ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1, h10⟩
        have hnxt9 : (circuitDCQM B).next
            ((ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9, sI, sG1, sO, sW),
              none) =
            (ctx.params, (20, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs9,
              sI, sG1, sO, B.startWeight (ctx.env, gIdx)) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, dfs9, hglvEq, sc10]
        obtain ⟨sW1, hrunW, hansW⟩ := ctx.hWeight gv
        obtain ⟨hdW, hlenW⟩ := CDCCtx.detSubRun_end_len hrunW
        set dfs10 : CDCDfs := (dfs.1, (glv, gtv, gc1v, gc2v, ctx.w gv))
        have hD10 : CDCDfsBound ctx.ValMax dfs10 :=
          ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD9.2.2.2.2.1, hD9.2.2.2.2.2.1, hD9.2.2.2.2.2.2.1,
            hD9.2.2.2.2.2.2.2.1, (ctx.hw_le gv).trans ctx.hValW⟩
        have hnxt20 : (circuitDCQM B).next
            ((ctx.params, (20, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs9,
              sI, sG1, sO, sW1), none) =
            (ctx.params, (10, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs10,
              sI, sG1, sO, sW1) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, hdW, hansW, sc10, dfs9, dfs10]
        set f10 : ℕ := ctx.N * oUnit + 2 * chkF + 6 + remFuel
        have h10spec :
            (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
              ctx.Smax ctx.PosMax true f10
              (ctx.params, (10, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs10,
                sI, sG1, sO, sW1) [] ∧
            (circuitDCQM B).acceptCount input f10
              (ctx.params, (10, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs10,
                sI, sG1, sO, sW1) [] = targetK := by
          cases hkg : ctx.C.kind gv with
          | leaf b =>
            have h0 := ctx.hnorm.layer_zero_of_leaf hkg
            omega
          | and inp =>
            have hNotOr : ctx.C.kind gv ≠ .or := by rw [hkg]; rintro ⟨⟩
            have hPrev' : ∀ x : Fin ctx.N, x.val < gIdx + 1 → ctx.C.layer x = l + 1 →
                ctx.C.kind x = .or → ctx.C.Eval x →
                (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false := by
              intro x hx hxl hxk
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
              · exact hPrev x hlt hxl hxk
              · have : x = gv := Fin.ext heq; subst this; exact absurd hxk hNotOr
            have hCondIff :
                (∀ x : Fin ctx.N, gIdx + 1 ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
                  ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) ↔
                (∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
                  ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) := by
              constructor
              · intro hall x hx hxl hxk hev
                rcases Nat.lt_or_eq_of_le hx with hlt | heq
                · exact hall x hlt hxl hxk hev
                · have : x = gv := Fin.ext heq.symm; subst this; exact absurd hxk hNotOr
              · intro hall x hx; exact hall x (by omega)
            have hNextG : NextLayerCont ctx l (gIdx + 1) eH eW tLG remFuel targetK := by
              intro cI' sc' chk' dfs' sI' sG' sO' sW' hcI' he1 he2 he3 hS' hsr' hC' hD' hSub'
              obtain ⟨hB, hA⟩ := ih (gIdx := gIdx + 1) (by omega) hPrev' hcI' he1 he2 he3 hS' hsr'
                hC' hD' hSub'
              refine ⟨hB, hA.trans ?_⟩
              dsimp only [targetK]
              by_cases hCnd : ∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 →
                  ctx.C.kind x = .or → ctx.C.Eval x →
                  (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false
              · simp only [eq_true hCnd, eq_true (hCondIff.mpr hCnd), ↓reduceIte]
              · simp only [eq_false hCnd, eq_false (mt hCondIff.mp hCnd), ↓reduceIte]
            cases inp with
            | unary c =>
              have htup : glv = l + 1 ∧ gtv = 2 ∧ gc1v = c.val ∧ gc2v = 0 := by
                rw [gateKindTuple_eq] at hgt; rw [hkg, hLayEq] at hgt
                injection hgt with h1 h2; injection h2 with h2' h3; injection h3 with h3' h4
                exact ⟨h1.symm, h2'.symm, h3'.symm, h4.symm⟩
              rcases htup with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨hB, hA⟩ := nextLayer_phase10_andUnary ctx hlLt hiso hLayEq hkg (sc := sc10)
                hLbase hscE hscW hscT hS10 (by dsimp only [sc10]; omega) hC hD10
                ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩ hNextG
              have hle : chkF + 2 + remFuel ≤ f10 := by dsimp only [f10]; omega
              exact ⟨hB.mono_fuel hle, (hB.acceptCount_eq_of_le hle).trans hA⟩
            | binary c1 c2 =>
              have htup : glv = l + 1 ∧ gtv = 3 ∧ gc1v = c1.val ∧ gc2v = c2.val := by
                rw [gateKindTuple_eq] at hgt; rw [hkg, hLayEq] at hgt
                injection hgt with h1 h2; injection h2 with h2' h3; injection h3 with h3' h4
                exact ⟨h1.symm, h2'.symm, h3'.symm, h4.symm⟩
              rcases htup with ⟨rfl, rfl, rfl, rfl⟩
              obtain ⟨hB, hA⟩ := nextLayer_phase10_andBinary ctx hlLt hiso hLayEq hkg (sc := sc10)
                hLbase hscE hscW hscT hS10 (by dsimp only [sc10]; omega) hC hD10
                ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩ hNextG
              have hle : 2 * chkF + 4 + remFuel ≤ f10 := by dsimp only [f10]; omega
              exact ⟨hB.mono_fuel hle, (hB.acceptCount_eq_of_le hle).trans hA⟩
          | or =>
            have htup : glv = l + 1 ∧ gtv = 4 ∧ gc1v = 0 ∧ gc2v = 0 := by
              rw [gateKindTuple_eq] at hgt; rw [hkg, hLayEq] at hgt
              injection hgt with h1 h2; injection h2 with h2' h3; injection h3 with h3' h4
              exact ⟨h1.symm, h2'.symm, h3'.symm, h4.symm⟩
            rcases htup with ⟨rfl, rfl, rfl, rfl⟩
            have hsz10 := ctx.state_len_le (lay := (10, l, cL, sL, nC, nS, gIdx, cI))
              ⟨h10, hLbase⟩ hS10 hC hD10 ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
            have hact10 : (circuitDCQM B).action
                (ctx.params, (10, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs10,
                  sI, sG1, sO, sW1) = .nop := by simp [circuitDCQM_action, CDCCtx.params_eq]
            have hnxt10 : (circuitDCQM B).next
                ((ctx.params, (10, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs10,
                  sI, sG1, sO, sW1), none) =
                (ctx.params, (23, l, cL, sL, nC, nS, gIdx, 0),
                  (false, 0, false, ctx.w gv, eH, eW, tLG, 10), chk, dfs10,
                  sI, sG1, sO, sW1) := by
              simp [circuitDCQM_next, CDCCtx.params_eq, sc10, sc9, dfs10, hscE, hscW, hscT]
            have hbfIff : (bestChildPrefix ctx.C ctx.w gv ctx.N).1 = true ↔ ctx.C.Eval gv := by
              have hsp := bestChildPrefix_spec ctx.C ctx.w gv ctx.N
              rw [ctx.C.eval_or hkg]
              exact hsp.1.trans ⟨fun ⟨c, _, hc, he⟩ => ⟨c, hc, he⟩,
                fun ⟨c, hc, he⟩ => ⟨c, c.isLt, hc, he⟩⟩
            set Krest : ℕ :=
              @ite _ (∀ x : Fin ctx.N, gIdx + 1 ≤ x.val → ctx.C.layer x = l + 1 →
                  ctx.C.kind x = .or → ctx.C.Eval x →
                  (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false)
                (Classical.propDecidable _) K 0
            have hContOr : ((bestChildPrefix ctx.C ctx.w gv ctx.N).1 &&
                (bestChildPrefix ctx.C ctx.w gv ctx.N).2.2) = false →
                ∀ (f bT : Bool) (bW subR' : ℕ) (chk' : CDCChk) (dfs' : CDCDfs)
                  (sI' : SInit) (sG' : SGate) (sO' : SOr) (sW' : SWeight),
                bW ≤ ctx.ValMax → subR' ≤ 31 →
                CDCChkBound ctx.ValMax chk' → CDCDfsBound ctx.ValMax dfs' →
                CDCSubBound encI encG encO encW ctx.subIMax ctx.subGMax ctx.subOMax ctx.subWMax
                  sI' sG' sO' sW' →
                let sc' : CDCScan := (f, bW, bT, ctx.w gv, eH, eW, tLG, subR')
                (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
                  ctx.Smax ctx.PosMax true remFuel
                  (ctx.params, (8, l, cL, sL,
                    circuitLayerCountPrefix ctx.C (l + 1) (gIdx + 1),
                    circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gIdx + 1), gIdx + 1, ctx.N),
                    sc', chk', dfs', sI', sG', sO', sW') [] ∧
                (circuitDCQM B).acceptCount input remFuel
                  (ctx.params, (8, l, cL, sL,
                    circuitLayerCountPrefix ctx.C (l + 1) (gIdx + 1),
                    circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gIdx + 1), gIdx + 1, ctx.N),
                    sc', chk', dfs', sI', sG', sO', sW') [] = Krest := by
              intro hnoTie f bT bW subR' chk' dfs' sI' sG' sO' sW' hbW hsubR' hC' hD' hSub' sc'
              have hgvNoTie : ctx.C.Eval gv →
                  (bestChildPrefix ctx.C ctx.w gv ctx.N).2.2 = false := by
                intro hev
                have hf1 : (bestChildPrefix ctx.C ctx.w gv ctx.N).1 = true := hbfIff.mpr hev
                rw [hf1, Bool.true_and] at hnoTie; exact hnoTie
              have hPrev' : ∀ x : Fin ctx.N, x.val < gIdx + 1 → ctx.C.layer x = l + 1 →
                  ctx.C.kind x = .or → ctx.C.Eval x →
                  (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false := by
                intro x hx hxl hxk hev
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
                · exact hPrev x hlt hxl hxk hev
                · have : x = gv := Fin.ext heq; subst this; exact hgvNoTie hev
              have hS' : CDCScanBound ctx.ValMax sc' :=
                ⟨hbW, (ctx.hw_le gv).trans ctx.hValW, heW, htLG, hsubR'.trans h31⟩
              exact ih (gIdx := gIdx + 1) (by omega) hPrev' ctx.hValN rfl rfl rfl hS' hsubR'
                hC' hD' hSub'
            obtain ⟨hBor, hAor⟩ := orScan_spec ctx hlLt hiso hLayEq hkg rfl rfl heW htLG Krest
              hContOr ctx.N (cIdx := 0) (subR := 10) (chk := chk) (dfs := dfs10)
              (sI := sI) (sG := sG1) (sO := sO) (sW := sW1) (zero_add _) (by omega) hC hD10
              ⟨hSub.1, hlenG, hSub.2.2.1, hlenW⟩
            rw [bestChildPrefix_zero] at hBor hAor
            dsimp only at hBor hAor
            have hB10 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
                ctx.Smax ctx.PosMax true (ctx.N * oUnit + 4 + remFuel + 1)
                (ctx.params, (10, l, cL, sL, nC, nS, gIdx, cI), sc10, chk, dfs10,
                  sI, sG1, sO, sW1) [] :=
              .nop hsz10 hact10 (by rw [hnxt10]; exact hBor)
            have hle : ctx.N * oUnit + 4 + remFuel + 1 ≤ f10 := by dsimp only [f10]; omega
            refine ⟨hB10.mono_fuel hle, (hB10.acceptCount_eq_of_le hle).trans ?_⟩
            rw [acceptCount_nop _ _ _ hact10, hnxt10, hAor]
            by_cases htie : (bestChildPrefix ctx.C ctx.w gv ctx.N).1 &&
                (bestChildPrefix ctx.C ctx.w gv ctx.N).2.2
            · simp only [htie, ↓reduceIte]
              have hf1 : (bestChildPrefix ctx.C ctx.w gv ctx.N).1 = true :=
                (Bool.and_eq_true _ _).mp htie |>.1
              have ht1 : (bestChildPrefix ctx.C ctx.w gv ctx.N).2.2 = true :=
                (Bool.and_eq_true _ _).mp htie |>.2
              have hnotAll : ¬ ∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 →
                  ctx.C.kind x = .or → ctx.C.Eval x →
                  (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false := by
                intro hall
                have := hall gv le_rfl hLayEq hkg (hbfIff.mp hf1)
                rw [ht1] at this; cases this
              dsimp only [targetK]; simp only [hnotAll, ↓reduceIte]
            · have hnoTie := Bool.eq_false_iff.mpr htie
              simp only [hnoTie, Bool.false_eq_true, ↓reduceIte]
              have hgvNoTie : ctx.C.Eval gv →
                  (bestChildPrefix ctx.C ctx.w gv ctx.N).2.2 = false := by
                intro hev
                have hf1 : (bestChildPrefix ctx.C ctx.w gv ctx.N).1 = true := hbfIff.mpr hev
                rw [hf1, Bool.true_and] at hnoTie; exact hnoTie
              have hCondIff :
                  (∀ x : Fin ctx.N, gIdx + 1 ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
                    ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) ↔
                  (∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
                    ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) := by
                constructor
                · intro hall x hx hxl hxk hev
                  rcases Nat.lt_or_eq_of_le hx with hlt | heq
                  · exact hall x hlt hxl hxk hev
                  · have : x = gv := Fin.ext heq.symm; subst this; exact hgvNoTie hev
                · intro hall x hx; exact hall x (by omega)
              dsimp only [Krest, targetK]
              by_cases hCnd : ∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 →
                  ctx.C.kind x = .or → ctx.C.Eval x →
                  (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false
              · simp only [eq_true hCnd, eq_true (hCondIff.mpr hCnd), ↓reduceIte]
              · simp only [eq_false hCnd, eq_false (mt hCondIff.mp hCnd), ↓reduceIte]
        obtain ⟨hB20, hA20⟩ := circuitWeightSub_run B hrunW
          (fun sw hsw => ctx.state_len_le (lay := (20, l, cL, sL, nC, nS, gIdx, cI))
            ⟨h20, hLbase⟩ hS10 hC hD9 ⟨hSub.1, hlenG, hSub.2.2.1, hsw⟩)
          (by rw [hnxt20]; exact h10spec.1)
        have hB9 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (ctx.tWeight + 1 + f10 + 1)
            (ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9,
              sI, sG1, sO, sW) [] :=
          .nop hsz9 hact9 (by rw [hnxt9]; exact hB20)
        have hle : ctx.tWeight + 1 + f10 + 1 ≤ f9 := by dsimp only [f9, f10]; omega
        refine ⟨hB9.mono_fuel hle, (hB9.acceptCount_eq_of_le hle).trans ?_⟩
        rw [acceptCount_nop _ _ _ hact9, hnxt9, hA20, hnxt20, h10spec.2]
      · have hglvNe : glv ≠ l + 1 := fun h => hLayEq (hglv.symm.trans h)
        have hLayEq' : ctx.C.layer ⟨gIdx, hgLt⟩ ≠ l + 1 := hLayEq
        have hnCEq : nC = circuitLayerCountPrefix ctx.C (l + 1) (gIdx + 1) := by
          dsimp only [nC]; rw [circuitLayerCountPrefix_succ ctx.C (l + 1) hgLt]; simp [hLayEq']
        have hnSEq : nS = circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gIdx + 1) := by
          dsimp only [nS]; rw [circuitLayerWeightSumPrefix_succ ctx.C ctx.w (l + 1) hgLt]
          simp [hLayEq']
        have hnxt9 : (circuitDCQM B).next
            ((ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9, sI, sG1, sO, sW),
              none) =
            (ctx.params, (8, l, cL, sL,
              circuitLayerCountPrefix ctx.C (l + 1) (gIdx + 1),
              circuitLayerWeightSumPrefix ctx.C ctx.w (l + 1) (gIdx + 1), gIdx + 1, cI),
              sc9, chk, dfs9, sI, sG1, sO, sW) := by
          simp [circuitDCQM_next, CDCCtx.params_eq, dfs9, hglvNe, hnCEq, hnSEq]
        have hPrev' : ∀ x : Fin ctx.N, x.val < gIdx + 1 → ctx.C.layer x = l + 1 →
            ctx.C.kind x = .or → ctx.C.Eval x →
            (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false := by
          intro x hx hxl
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hlt | heq
          · exact hPrev x hlt hxl
          · have : x = gv := Fin.ext heq; subst this; exact absurd hxl hLayEq
        have hCondIff :
            (∀ x : Fin ctx.N, gIdx + 1 ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
              ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) ↔
            (∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 → ctx.C.kind x = .or →
              ctx.C.Eval x → (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false) := by
          constructor
          · intro hall x hx hxl hxk hev
            rcases Nat.lt_or_eq_of_le hx with hlt | heq
            · exact hall x hlt hxl hxk hev
            · have : x = gv := Fin.ext heq.symm; subst this; exact absurd hxl hLayEq
          · intro hall x hx; exact hall x (by omega)
        obtain ⟨hBn, hAn⟩ := ih (gIdx := gIdx + 1) (sc := sc9) (by omega) hPrev' hcI hscE hscW hscT
          hS9 (by dsimp only [sc9]; omega) hC hD9 ⟨hSub.1, hlenG, hSub.2.2⟩
        have hB9 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
            ctx.Smax ctx.PosMax true (remFuel + 1)
            (ctx.params, (9, l, cL, sL, nC, nS, gIdx, cI), sc9, chk, dfs9,
              sI, sG1, sO, sW) [] :=
          .nop hsz9 hact9 (by rw [hnxt9]; exact hBn)
        have hle : remFuel + 1 ≤ f9 := by dsimp only [f9]; omega
        refine ⟨hB9.mono_fuel hle, (hB9.acceptCount_eq_of_le hle).trans ?_⟩
        rw [acceptCount_nop _ _ _ hact9, hnxt9, hAn]
        dsimp only [targetK]
        by_cases hCnd : ∀ x : Fin ctx.N, gIdx ≤ x.val → ctx.C.layer x = l + 1 →
            ctx.C.kind x = .or → ctx.C.Eval x →
            (bestChildPrefix ctx.C ctx.w x ctx.N).2.2 = false
        · simp only [eq_true hCnd, eq_true (hCondIff.mpr hCnd), ↓reduceIte]
        · simp only [eq_false hCnd, eq_false (mt hCondIff.mp hCnd), ↓reduceIte]
    obtain ⟨hB18, hA18⟩ := gateSub_run B hrunG
      (fun sg hsg => ctx.state_len_le (lay := (18, l, cL, sL, nC, nS, gIdx, cI))
        ⟨h18, hLbase⟩ hS9 hC hD ⟨hSub.1, hsg, hSub.2.2⟩)
      (by rw [hnxt18]; exact h9spec.1)
    have hB8 : (circuitDCQM B).BoundedExec (encCDCState encE encI encG encO encW) input
        ctx.Smax ctx.PosMax true (ctx.tGate + 1 + f9 + 1)
        (ctx.params, (8, l, cL, sL, nC, nS, gIdx, cI), sc, chk, dfs, sI, sG, sO, sW) [] :=
      .nop hsz8 hact8 (by rw [hnxt8]; exact hB18)
    have hfuelLe : ctx.tGate + 1 + f9 + 1 ≤ (rem + 1) * nlUnit + 2 + contFuel := by
      dsimp only [f9, remFuel, nlUnit, nextLayerStepUnit, oUnit, chkF]
      rw [Nat.add_mul, one_mul]; omega
    refine ⟨hB8.mono_fuel hfuelLe, (hB8.acceptCount_eq_of_le hfuelLe).trans ?_⟩
    rw [acceptCount_nop _ _ _ hact8, hnxt8, hA18, hnxt18, h9spec.2]

end LayerTransitionHelpers

end Papers.arxiv_2512_09374
